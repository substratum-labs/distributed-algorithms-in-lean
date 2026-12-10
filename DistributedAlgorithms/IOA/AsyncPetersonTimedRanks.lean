import DistributedAlgorithms.IOA.AsyncPetersonPhases
import DistributedAlgorithms.IOA.AsyncPetersonTimedServices

namespace DistributedAlgorithms.AsyncPeterson

open IOA DistributedAlgorithms.Ring
open scoped NNReal

variable {n : Nat} [NeZero n]

def phaseCommands (phase : PhaseLayout n) (i : Fin n) : List Control :=
  match phase.active i with
  | none => [.relay,.relay]
  | some own => [.first,.second,
      if max own (phase.second (prev i)) < phase.first (prev i) then .advance else .retire]

def phaseControlHistory (blocks : List (PhaseLayout n)) (i : Fin n) : List Control :=
  blocks.flatMap (fun phase => phaseCommands phase i)

theorem stream_of_length (blocks : List (PhaseLayout n)) (e : Fin n) :
    (streamOf blocks e).length = 2*blocks.length := by
  induction blocks with
  | nil => rfl
  | cons phase later ih =>
    simp [streamOf,PhaseLayout.linkBlock] at ih ⊢
    omega

/-- The reference evaluator executes the precise local command block,
including the separate comparison and retirement actions. -/
theorem canonical_phase_block (phase : PhaseLayout n) (i : Fin n) {s : Local} {past : List Nat}
    (start : AtPhaseBoundary (phase.active i) past s) :
    ∃ t, ControlRun (withMoreInput s (phase.linkBlock (prev i))) (phaseCommands phase i) t ∧
        AtPhaseBoundary (phase.next i) (past ++ phase.linkBlock i) t := by
  cases active : phase.active i with
  | none =>
    have mode : (withMoreInput s (phase.linkBlock (prev i))).stage = .relay := by
      simpa [withMoreInput,active,phaseMode] using start.mode
    have input : (withMoreInput s (phase.linkBlock (prev i))).incoming =
        phase.first (prev i) :: phase.second (prev i) :: [] := by
      simp [withMoreInput,start.incoming,PhaseLayout.linkBlock]
    obtain ⟨t,ready,relay,inbox,_,produced⟩ := relay_phase_block mode input
    refine ⟨t,by simpa [phaseCommands,active] using ready,⟨?_,inbox,?_⟩⟩
    · simpa [PhaseLayout.next,phaseMode,active] using relay
    · simpa [withMoreInput,start.outgoing,active,PhaseLayout.next,PhaseLayout.linkBlock,
        phase.firstRelay i active,phase.secondRelay i active] using produced
  | some own =>
    have mode : (withMoreInput s (phase.linkBlock (prev i))).stage = .first own := by
      simpa [withMoreInput,active,phaseMode] using start.mode
    have input : (withMoreInput s (phase.linkBlock (prev i))).incoming =
        phase.first (prev i) :: phase.second (prev i) :: [] := by
      simp [withMoreInput,start.incoming,PhaseLayout.linkBlock]
    obtain ⟨t,ready,inbox,_,decision⟩ := active_phase_block mode input
    refine ⟨t,by simpa [phaseCommands,active] using ready,?_⟩
    by_cases keeps : max own (phase.second (prev i)) < phase.first (prev i)
    · rw [ite_eq_left keeps] at decision
      have next : phase.next i = some (phase.first (prev i)) := by
        simp only [PhaseLayout.next,active,Option.bind_some,keeps,ite_true]
      refine ⟨by simpa [next,phaseMode] using decision.1,inbox,?_⟩
      simpa [withMoreInput,start.outgoing,active,next,PhaseLayout.linkBlock,
        phase.firstActive i own active,phase.secondActive i own active,List.append_assoc] using decision.2
    · rw [ite_eq_right keeps] at decision
      have next : phase.next i = none := by
        simp only [PhaseLayout.next,active,Option.bind_some,keeps,ite_false]
      refine ⟨by simpa [next,phaseMode] using decision.1,inbox,?_⟩
      simpa [withMoreInput,start.outgoing,active,next,PhaseLayout.linkBlock,
        phase.firstActive i own active,phase.secondActive i own active] using decision.2

theorem PhaseChain.evaluate_canonical {active final : Fin n → Option Nat} {blocks : List (PhaseLayout n)}
    (chain : PhaseChain active blocks final) (i : Fin n) {s : Local} {past : List Nat}
    (start : AtPhaseBoundary (active i) past s) : ∃ t,
      ControlRun (withMoreInput s (streamOf blocks (prev i))) (phaseControlHistory blocks i) t ∧
        AtPhaseBoundary (final i) (past ++ streamOf blocks i) t := by
  induction chain generalizing s past with
  | nil active =>
    refine ⟨s,?_,?_⟩
    · simpa [streamOf,withMoreInput,phaseControlHistory] using ControlRun.nil s
    · simpa [streamOf] using start
  | @cons phase blocks final _ _ _ chain ind =>
    obtain ⟨t,block,boundary⟩ := canonical_phase_block phase i start
    obtain ⟨u,later,done⟩ := ind boundary
    have combined := (block.withMoreInput (streamOf blocks (prev i))).append later
    refine ⟨u,?_,?_⟩
    · simpa [withMoreInput,streamOf,phaseControlHistory,List.append_assoc] using combined
    · simpa [streamOf,List.append_assoc] using done

theorem PhaseChain.split_prefix {active final : Fin n → Option Nat}
    {past later : List (PhaseLayout n)} (chain : PhaseChain active (past++later) final) :
    ∃ mid, PhaseChain active past mid ∧ PhaseChain mid later final := by
  induction past generalizing active with
  | nil => exact ⟨active,.nil active,chain⟩
  | cons phase rest ih =>
    cases chain with
    | cons line activePresent distinct canonical tail =>
      obtain ⟨mid,prior,later⟩ := ih tail
      exact ⟨mid,.cons _ activePresent distinct canonical prior,later⟩

/-- Starting at the beginning of a certified phase, the real FIFO
ranks refer to the two occurrences per finished phase. The first
outgoing occurrence is already produced precisely at active nodes. -/
theorem reference_at_ranked_phase {uid : Fin n → Nat} {past future : List (PhaseLayout n)}
    {phase : PhaseLayout n}
    (chain : PhaseChain (fun x => some (uid x)) (past ++ phase::future) (fun _ => none))
    (i : Fin n) :
    let p := (phaseControlHistory past i).length
    let input := streamOf (past ++ phase::future) (prev i)
    let frame := referenceFrame (uid i) input p
    frame.stage = phaseMode (phase.active i) ∧
      frame.incoming = streamOf (phase::future) (prev i) ∧
      frame.outgoing = streamOf past i ++ (phase.active i).toList := by
  obtain ⟨mid,old,later⟩ := chain.split_prefix
  have atPhase : mid = phase.active := by cases later; rfl
  rw [atPhase] at old
  have start : AtPhaseBoundary (some (uid i)) [] (initial (uid i)) := ⟨rfl,rfl,rfl⟩
  obtain ⟨t,commands,atEnd⟩ := old.evaluate_canonical i start
  let suffix := streamOf (phase::future) (prev i)
  have executed := commands.withMoreInput suffix
  have fromStart : ControlRun (referenceFrame (uid i) (streamOf (past ++ phase::future) (prev i)) 0)
      (phaseControlHistory past i) (withMoreInput t suffix) := by
    simpa [streamOf,List.flatMap_append,referenceFrame,withMoreInput,initial,suffix] using executed
  have resulted : referenceFrame (uid i) (streamOf (past ++ phase::future) (prev i))
      (phaseControlHistory past i).length = withMoreInput t suffix := by
    simpa using fromStart.reference_replay
  dsimp only
  rw [resulted]
  refine ⟨atEnd.mode,?_,?_⟩
  · simp [withMoreInput,atEnd.incoming,suffix]
  · change t.outgoing = _
    simpa only [List.nil_append] using atEnd.outgoing

/-- The phase-relative first and second receive prerequisites and the
production ranks of both passages. The compare action needs no third
receive at an active process. -/
theorem ranked_phase_prerequisites {uid : Fin n → Nat} {past future : List (PhaseLayout n)}
    {phase : PhaseLayout n}
    (chain : PhaseChain (fun x => some (uid x)) (past ++ phase::future) (fun _ => none))
    (i : Fin n) :
    let p := (phaseControlHistory past i).length
    let input := streamOf (past ++ phase::future) (prev i)
    referenceInputsNeeded (uid i) input p = 2*past.length+1 ∧
      referenceInputsNeeded (uid i) input (p+1) = 2*past.length+2 ∧
      (referenceFrame (uid i) input p).outgoing.length = 2*past.length+(phase.active i).toList.length ∧
      (referenceFrame (uid i) input (p+1)).outgoing.length =
        2*past.length+(phase.active i).toList.length+1 ∧
      (referenceFrame (uid i) input (p+2)).outgoing.length = 2*past.length+2 ∧
      (phase.active i ≠ none → referenceInputsNeeded (uid i) input (p+2) = 2*past.length+2) ∧
      (phase.matchesAt i → (referenceFrame (uid i) input (p+1)).status ≠ .searching) := by
  let p := (phaseControlHistory past i).length
  let input := streamOf (past ++ phase::future) (prev i)
  let s := referenceFrame (uid i) input p
  let x := phase.first (prev i)
  let y := phase.second (prev i)
  let remaining := streamOf future (prev i)
  obtain ⟨mode,_,produced⟩ := reference_at_ranked_phase chain i
  have incoming : s.incoming = x :: y :: remaining := rfl.trans (by
    have h := (reference_at_ranked_phase chain i).2.1
    simpa [s,p,input,x,y,remaining,streamOf,PhaseLayout.linkBlock] using h)
  have total : input.length = 2*past.length+2+remaining.length := by
    dsimp [input,remaining]
    rw [stream_of_length,stream_of_length]
    simp only [List.length_append,List.length_cons]
    omega
  have outLen : s.outgoing.length = 2*past.length+(phase.active i).toList.length := by
    change s.outgoing = _ at produced
    rw [produced,List.length_append,stream_of_length]
  change referenceInputsNeeded (uid i) input p = _ ∧ _ ∧ s.outgoing.length = _ ∧ _
  cases activity : phase.active i with
  | none =>
    have relay : s.stage = .relay := by simpa [s,p,input,activity,phaseMode] using mode
    let s1 : Local := {s with incoming := y::remaining,outgoing := s.outgoing ++ [x]}
    let s2 : Local := {s1 with incoming := remaining,outgoing := s1.outgoing ++ [y]}
    have first : referenceFrame (uid i) input (p+1) = s1 := by
      change (perform s (nextControl s)).getD s = s1
      simp [nextControl,perform,relay,incoming,s1]
    have second : referenceFrame (uid i) input (p+2) = s2 := by
      rw [show p+2 = (p+1)+1 by omega,referenceFrame,first]
      simp [nextControl,perform,relay,s1,s2]
    rw [activity] at outLen
    refine ⟨?_,?_,outLen,?_,?_,by simp,by simp [PhaseLayout.matchesAt,activity]⟩
    · change input.length - s.incoming.length + (match s.stage with | .compare .. => 0 | _ => 1) = _
      simp [relay,incoming,total]
      omega
    · change input.length - (referenceFrame (uid i) input (p+1)).incoming.length +
        (match (referenceFrame (uid i) input (p+1)).stage with | .compare .. => 0 | _ => 1) = _
      rw [first]
      simp [s1,total,relay]
      omega
    · rw [first]
      simp [s1,outLen]
    · rw [second]
      simp [s2,s1,outLen]
  | some own =>
    have activeNow : s.stage = .first own := by simpa [s,p,input,activity,phaseMode] using mode
    let s1 : Local := {s with
      stage := .second own x
      incoming := y::remaining
      outgoing := s.outgoing ++ [x]
      status := if x=own ∧ s.status = .searching then .chosen else s.status}
    let s2 : Local := {s1 with stage := .compare own x y,incoming := remaining}
    have first : referenceFrame (uid i) input (p+1) = s1 := by
      change (perform s (nextControl s)).getD s = s1
      simp [nextControl,perform,activeNow,incoming,s1]
    have second : referenceFrame (uid i) input (p+2) = s2 := by
      rw [show p+2 = (p+1)+1 by omega,referenceFrame,first]
      simp [nextControl,perform,s1,s2]
    rw [activity] at outLen
    refine ⟨?_,?_,outLen,?_,?_,?_,?_⟩
    · change input.length - s.incoming.length + (match s.stage with | .compare .. => 0 | _ => 1) = _
      simp [activeNow,incoming,total]
      omega
    · change input.length - (referenceFrame (uid i) input (p+1)).incoming.length +
        (match (referenceFrame (uid i) input (p+1)).stage with | .compare .. => 0 | _ => 1) = _
      rw [first]
      simp [s1,total]
      omega
    · rw [first]
      simp [s1,outLen]
    · rw [second]
      simp [s2,s1,outLen]
    · intro _
      change input.length - (referenceFrame (uid i) input (p+2)).incoming.length +
        (match (referenceFrame (uid i) input (p+2)).stage with | .compare .. => 0 | _ => 1) = _
      rw [second]
      simp [s2,total]

    · intro matched
      change phase.active i = some x at matched
      rw [activity] at matched
      have equal : x = own := (Option.some.inj matched).symm
      rw [first]
      by_cases searching : s.status = .searching <;> simp [s1,equal,searching]

/-- At a matching phase, timing its first local read suffices to bound
the actual leader announcement with one additional task deadline. -/
theorem timed_ranked_phase_announcement {uid : Fin n → Nat} {past future : List (PhaseLayout n)}
    {phase : PhaseLayout n}
    (chain : PhaseChain (fun x => some (uid x)) (past ++ phase::future) (fun _ => none))
    {r : Path (Config n) (Act n)} {bound : (tasks uid).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network uid)) (live : NoStops r) (clock : r.Admissible (tasks uid) bound time)
    {i : Fin n} (matched : phase.matchesAt i) {limit : ℝ≥0} {outputCap : Duration}
    (deadline : bound (timedOutputTask uid i) = some outputCap)
    (firstRead : CountBy r time (internalAt i) ((phaseControlHistory past i).length+1) limit) :
    ∃ j t, r.events.get? j = some (.respond i (),t) ∧ time (j+1) ≤ limit+outputCap.val := by
  exact timed_announcement_from_reference (cert := certificate_of_phase_chain uid chain)
    run live clock deadline firstRead ((ranked_phase_prerequisites chain i).2.2.2.2.2.2 matched)

end DistributedAlgorithms.AsyncPeterson
