import DistributedAlgorithms.IOA.AsyncPetersonProgress

/-! Realization of the phase certificate at quiescent Peterson cuts. -/
namespace DistributedAlgorithms.AsyncPeterson

open IOA DistributedAlgorithms.Ring

variable {n : Nat} [NeZero n] {uid : Fin n → Nat}

/-- Expose the next enabled action of a local plan after a strict prefix. -/
private theorem ControlRun.frontier {s t : Local} {trace : List Control}
    (run : ControlRun s trace t) {k : Nat} (before : k < trace.length) :
    ∃ prior middle action next, prior.length = k ∧
      ControlRun s prior middle ∧ perform middle action = some next := by
  induction run generalizing k with
  | nil => simp at before
  | @cons s t u action rest move tail ih =>
    cases k with
    | zero => exact ⟨[],s,action,t,rfl,.nil _,move⟩
    | succ k =>
      obtain ⟨prior,middle,nextAction,next,len,replay,step⟩ := ih (by simpa using before)
      exact ⟨action::prior,middle,nextAction,next,by simp [len],.cons move replay,step⟩

private theorem perform_needs_input_or_comparison {s t : Local} {c : Control}
    (move : perform s c = some t) (empty : s.incoming = []) :
    ∃ x y z, s.stage = .compare x y z := by
  cases mode : s.stage with
  | compare x y z => exact ⟨x,y,z,rfl⟩
  | first | second | relay => cases c <;> simp [perform,mode,empty] at move

private theorem compare_has_action {s : Local} {a b c : Nat}
    (mode : s.stage = .compare a b c) : ∃ ctrl t, perform s ctrl = some t := by
  rcases compare_progress mode with ⟨t,move⟩ | ⟨t,move⟩
  · exact ⟨.advance,t,move⟩
  · exact ⟨.retire,t,move⟩

/-- With the supplied input already delivered, any finite plan of local
actions has been realized by a quiescent cut. Its outputs have been sent,
and any selection made by the plan has been reported. -/
theorem quiescent_local_plan {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last)) (i : Fin n)
    {supplied : List Nat} (delivered : supplied <+: history r (receiveOn (prev i)) last)
    {trace : List Control} {t : Local}
    (plan : ControlRun (withMoreInput (initial (uid i)) supplied) trace t) :
    t.outgoing <+: history r (sendOn i) last ∧
      (t.status ≠ .searching → (node (r.stateAt last) i).status = .reported) := by
  obtain ⟨more,arrived⟩ := delivered
  obtain ⟨future,remaining,agrees⟩ := stream_conformance (cert := cert) run live last i
  let tail := more ++ future
  have suppliedWithTail : supplied ++ tail = cert.stream (prev i) := by
    simpa [tail,← List.append_assoc,arrived] using remaining
  have reload : withMoreInput (withMoreInput (initial (uid i)) supplied) tail =
      referenceFrame (uid i) (cert.stream (prev i)) 0 := by
    simp [withMoreInput,initial,referenceFrame,suppliedWithTail]
  have quiet := quiescent_shape (fun j => never_stopped run live j last) disabled i
  let steps := (history r (internalAt i) last).length
  have planRuns : trace.length ≤ steps := by
    by_contra! missed
    obtain ⟨prior,middle,ctrl,next,count,priorRun,move⟩ := plan.frontier missed
    have extended := priorRun.withMoreInput tail
    rw [reload] at extended
    have frame : actualFrame uid cert r i last = withMoreInput middle tail := by
      have replay := extended.reference_replay (k := 0)
      simpa [actualFrame,steps,count] using replay
    have inbox := agrees.incoming
    rw [quiet.2.2.1,List.nil_append,frame] at inbox
    have empty : middle.incoming = [] := by
      have lengths := congrArg List.length inbox
      change future.length = (middle.incoming ++ (more ++ future)).length at lengths
      simp only [List.length_append] at lengths
      apply List.length_eq_zero_iff.mp
      omega
    obtain ⟨a,b,c,comparison⟩ := perform_needs_input_or_comparison move empty
    have mode := agrees.stage
    rw [frame] at mode
    obtain ⟨command,t,actual⟩ := compare_has_action (mode.trans comparison)
    rw [quiet.2.2.2.1 command] at actual
    contradiction
  have extended := plan.withMoreInput tail
  rw [reload] at extended
  have replay : referenceFrame (uid i) (cert.stream (prev i)) trace.length = withMoreInput t tail := by
    simpa using extended.reference_replay (k := 0)
  have agreesOutput := agrees.outgoing
  rw [quiet.1,List.append_nil] at agreesOutput
  refine ⟨?_,?_⟩
  · have produced := reference_output_mono (uid i) (cert.stream (prev i)) planRuns
    rw [replay] at produced
    change t.outgoing <+: (actualFrame uid cert r i last).outgoing at produced
    rwa [← agreesOutput] at produced
  · intro selected
    have notSearching : (node (r.stateAt last) i).status ≠ .searching := by
      intro searching
      have earlier := reference_unselected_before (uid i) (cert.stream (prev i))
        planRuns (agrees.unselected.mp searching)
      rw [replay] at earlier
      exact selected earlier
    cases status : (node (r.stateAt last) i).status
    · exact (notSearching status).elim
    · exact (quiet.2.2.2.2 status).elim
    · rfl

/-- The planned controls up to the start of an abstract phase. -/
def PhasePlans (uid : Fin n → Nat) (active : Fin n → Option Nat)
    (past : Fin n → List Nat) : Prop :=
  ∀ i, ∃ trace s, ControlRun (withMoreInput (initial (uid i)) (past (prev i))) trace s ∧
    AtPhaseBoundary (active i) (past i) s

private theorem phasePlans_init : PhasePlans uid (fun i => some (uid i)) (fun _ => []) := by
  intro i
  exact ⟨[],initial (uid i),.nil _,⟨rfl,rfl,rfl⟩⟩

private theorem splice_plan {s t : Local} {first second : List Control}
    {initialInput extra : List Nat} {own : Nat}
    (before : ControlRun (withMoreInput (initial own) initialInput) first s)
    (after : ControlRun (withMoreInput s extra) second t) :
    ControlRun (withMoreInput (initial own) (initialInput ++ extra)) (first ++ second) t := by
  simpa [withMoreInput,List.append_assoc] using (before.withMoreInput extra).append after

private theorem phasePlans_extend (phase : PhaseLayout n) {past : Fin n → List Nat}
    (plans : PhasePlans uid phase.active past) :
    PhasePlans uid phase.next (fun e => past e ++ phase.linkBlock e) := by
  intro i
  obtain ⟨trace,s,before,atPhase⟩ := plans i
  obtain ⟨next,t,after,ready,_⟩ := evaluate_phase_block phase i atPhase
  exact ⟨trace ++ next,t,splice_plan before after,ready⟩

/-- In a drained network each link's full received prefix is its send prefix. -/
private theorem quiescent_received_eq_sent {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last)) (e : Fin n) :
    history r (receiveOn e) last = history r (sendOn e) last := by
  have drained := (quiescent_shape (fun i => never_stopped run live i last) disabled e).2.1
  simpa [drained] using link_history_balance run e last

private theorem simulate_first_relay {s : Local} {value : Nat}
    (mode : s.stage = .relay) (empty : s.incoming = []) :
    ∃ t, ControlRun (withMoreInput s [value]) [.relay] t ∧ t.outgoing = s.outgoing ++ [value] := by
  let t := {s with outgoing := s.outgoing ++ [value]}
  have moved : perform (withMoreInput s [value]) .relay = some t := by
    simp [perform,withMoreInput,mode,empty,t]
  exact ⟨t,.cons moved (.nil _),rfl⟩

private theorem simulate_first_read {s : Local} {own value : Nat}
    (mode : s.stage = .first own) (empty : s.incoming = []) :
    ∃ t, ControlRun (withMoreInput s [value]) [.first] t ∧ t.outgoing = s.outgoing ++ [value] := by
  let t := {s with
    stage := .second own value
    status := if value = own ∧ s.status = Status.searching then Status.chosen else s.status
    outgoing := s.outgoing ++ [value]}
  have moved : perform (withMoreInput s [value]) .first = some t := by
    simp [perform,withMoreInput,mode,empty,t]
  exact ⟨t,.cons moved (.nil _),rfl⟩

/-- The first passage starts at active nodes' pre-queued candidates and
extends through each backward relay segment. -/
theorem quiescent_first_passage {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last))
    (phase : PhaseLayout n) (nonempty : ∃ i, phase.active i ≠ none)
    {past : Fin n → List Nat} (plans : PhasePlans uid phase.active past)
    (sent : ∀ i, past i <+: history r (sendOn i) last) (i : Fin n) :
    past i ++ [phase.first i] <+: history r (sendOn i) last := by
  suffices ∀ d e, activeDistance phase.active nonempty e = d →
      past e ++ [phase.first e] <+: history r (sendOn e) last by
    exact this _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i distance
    obtain ⟨trace,s,before,start⟩ := plans i
    cases atNode : phase.active i with
    | some own =>
      have delivered : past (prev i) <+: history r (receiveOn (prev i)) last := by
        rw [quiescent_received_eq_sent run live disabled]
        exact sent _
      have output := (quiescent_local_plan (cert := cert) run live disabled i delivered before).1
      simpa [start.outgoing,atNode,phase.firstActive i own atNode] using output
    | none =>
      have smaller : activeDistance phase.active nonempty (prev i) < d := by
        have eq := activeDistance_relay nonempty atNode
        omega
      have inbound := ih (activeDistance phase.active nonempty (prev i)) smaller (prev i) rfl
      rw [← quiescent_received_eq_sent run live disabled] at inbound
      have mode : s.stage = .relay := by simpa [phaseMode,atNode] using start.mode
      obtain ⟨t,after,produced⟩ :=
        simulate_first_relay (value := phase.first (prev i)) mode start.incoming
      have output := (quiescent_local_plan (cert := cert) run live disabled i inbound
        (splice_plan before after)).1
      simpa [produced,start.outgoing,atNode,phase.firstRelay i atNode] using output

/-- After the first passage, active nodes have their first read and the
second passage again extends through each relay segment. -/
theorem quiescent_second_passage {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last))
    (phase : PhaseLayout n) (nonempty : ∃ i, phase.active i ≠ none)
    {past : Fin n → List Nat} (plans : PhasePlans uid phase.active past)
    (first : ∀ i, past i ++ [phase.first i] <+: history r (sendOn i) last) (i : Fin n) :
    past i ++ phase.linkBlock i <+: history r (sendOn i) last := by
  suffices ∀ d e, activeDistance phase.active nonempty e = d →
      past e ++ phase.linkBlock e <+: history r (sendOn e) last by
    exact this _ i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i distance
    obtain ⟨trace,s,before,start⟩ := plans i
    cases atNode : phase.active i with
    | some own =>
      have mode : s.stage = .first own := by simpa [phaseMode,atNode] using start.mode
      obtain ⟨t,after,produced⟩ :=
        simulate_first_read (value := phase.first (prev i)) mode start.incoming
      have inbound := first (prev i)
      rw [← quiescent_received_eq_sent run live disabled] at inbound
      have output := (quiescent_local_plan (cert := cert) run live disabled i inbound
        (splice_plan before after)).1
      simpa [produced,start.outgoing,atNode,PhaseLayout.linkBlock,List.append_assoc,
        phase.firstActive i own atNode,phase.secondActive i own atNode] using output
    | none =>
      have smaller : activeDistance phase.active nonempty (prev i) < d := by
        have eq := activeDistance_relay nonempty atNode
        omega
      have inbound := ih (activeDistance phase.active nonempty (prev i)) smaller (prev i) rfl
      rw [← quiescent_received_eq_sent run live disabled] at inbound
      have mode : (withMoreInput s (phase.linkBlock (prev i))).stage = .relay := by
        simpa [phaseMode,atNode,withMoreInput] using start.mode
      have input : (withMoreInput s (phase.linkBlock (prev i))).incoming =
          phase.first (prev i) :: phase.second (prev i) :: [] := by
        simp [withMoreInput,PhaseLayout.linkBlock,start.incoming]
      obtain ⟨t,after,_,_,_,produced⟩ := relay_phase_block mode input
      have output := (quiescent_local_plan (cert := cert) run live disabled i inbound
        (splice_plan before after)).1
      simpa [produced,start.outgoing,atNode,withMoreInput,PhaseLayout.linkBlock,
        phase.firstRelay i atNode,phase.secondRelay i atNode] using output

private theorem quiescent_phase_chain {cert : StreamCertificate uid} {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last))
    {active final : Fin n → Option Nat} {blocks : List (PhaseLayout n)}
    (chain : PhaseChain active blocks final) {past : Fin n → List Nat}
    (plans : PhasePlans uid active past) (sent : ∀ i, past i <+: history r (sendOn i) last) :
    ∀ i, past i ++ streamOf blocks i <+: history r (sendOn i) last := by
  induction chain generalizing past with
  | nil active => simpa [streamOf] using sent
  | @cons phase rest final nonempty distinct canonical chain ind =>
    have waveOne := quiescent_first_passage (cert := cert) run live disabled phase nonempty plans sent
    have waveTwo := quiescent_second_passage (cert := cert) run live disabled phase nonempty plans waveOne
    have complete := ind (phasePlans_extend phase plans) waveTwo
    simpa [streamOf,List.append_assoc] using complete

/-- A stop-free quiescent execution has transmitted the entire certified
stream. This excludes early deadlock during either passage of a phase. -/
theorem quiescent_realizes_streams {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {last : Nat}
    (disabled : ∀ c, ¬ (tasks uid).Enabled c (r.stateAt last)) {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) (i : Fin n) :
    history r (sendOn i) last = streamOf blocks i := by
  have complete := quiescent_phase_chain (cert := certificate_of_phase_chain uid chain)
    run live disabled chain phasePlans_init (past := fun _ => []) (fun _ => ⟨_,rfl⟩) i
  have sound := sends_refine_stream (cert := certificate_of_phase_chain uid chain) run live i last
  apply sound.eq_of_length_le
  exact complete.length_le

/-- Every actual announcement has a matching first read in the certified
chain. This conclusion uses legality and no stops, without fairness. -/
theorem announcement_matches_phase {r : Path (Config n) (Act n)}
    (run : r.IsExecution (network uid)) (live : NoStops r) {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none))
    {i : Fin n} {k : Nat} {t : Config n} (hit : r.events.get? k = some (.respond i (),t)) :
    ∃ phase ∈ blocks, phase.matchesAt i := by
  classical
  let cert := certificate_of_phase_chain uid chain
  by_contra! neverMatches
  have start : AtPhaseBoundary (some (uid i)) [] (initial (uid i)) := ⟨rfl,rfl,rfl⟩
  obtain ⟨trace,u,plan,terminal,notices⟩ := chain.evaluate_selection i start
  have ready : ControlRun (referenceFrame (uid i) (cert.stream (prev i)) 0) trace u := by
    simpa [cert,certificate_of_phase_chain,referenceFrame,withMoreInput,initial] using plan
  have finalFrame : referenceFrame (uid i) (cert.stream (prev i)) trace.length = u := by
    simpa using ready.reference_replay
  have searches : (referenceFrame (uid i) (cert.stream (prev i)) trace.length).status = .searching := by
    rw [finalFrame]
    exact notices.mpr ⟨rfl,neverMatches⟩
  have refAlways (a : Nat) : (referenceFrame (uid i) (cert.stream (prev i)) a).status = .searching := by
    by_cases before : a ≤ trace.length
    · exact reference_unselected_before (uid i) (cert.stream (prev i)) before searches
    · have fixed : perform u (nextControl u) = none := by
        simp [perform,nextControl,terminal.mode,phaseMode,terminal.incoming]
      have stopAt : perform (referenceFrame (uid i) (cert.stream (prev i)) trace.length)
          (nextControl (referenceFrame (uid i) (cert.stream (prev i)) trace.length)) = none := by
        simpa [finalFrame] using fixed
      rw [reference_fixed_after (uid i) (cert.stream (prev i)) stopAt (by omega)]
      exact searches
  exact (announcer_reference_selected (cert := cert) run live hit) (refAlways _)

/-- Fairness supplies the actual announcement for every process selected
by a matching first read in the certified chain. -/
theorem phase_match_eventually_announces {r : Path (Config n) (Act n)}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r) {blocks : List (PhaseLayout n)}
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) {i : Fin n}
    (selected : ∃ phase ∈ blocks, phase.matchesAt i) :
    ∃ k t, r.events.get? k = some (.respond i (),t) := by
  let cert := certificate_of_phase_chain uid chain
  obtain ⟨last,_,disabled⟩ := eventually_quiescent (cert := cert) run live
    (phase_certificate_terminal chain)
  have allInput : streamOf blocks (prev i) <+: history r (receiveOn (prev i)) last := by
    rw [quiescent_received_eq_sent run.1 live disabled,quiescent_realizes_streams run.1 live disabled chain]
  have start : AtPhaseBoundary (some (uid i)) [] (initial (uid i)) := ⟨rfl,rfl,rfl⟩
  obtain ⟨trace,t,plan,_,noticed⟩ := chain.evaluate_selection i start
  have gotSelected : t.status ≠ .searching := by
    intro notSelected
    obtain ⟨phase,member,matchesHere⟩ := selected
    exact (noticed.mp notSelected).2 phase member matchesHere
  have reported := (quiescent_local_plan (cert := cert) run.1 live disabled i allInput plan).2 gotSelected
  exact reported_has_output run.1 i last reported

/-- A common selecting node holds the original maximum. It is the sole
possible announcer in legal failure-free executions and it announces on
every fair failure-free execution. -/
theorem election_correct (uid : Fin n → Nat) (distinct : Function.Injective uid)
    {top : Fin n} (maximum : ∀ i, uid i ≤ uid top) :
    ∃ leader blocks, PhaseChain (fun i => some (uid i)) blocks (fun _ => none) ∧
      (∃ phase ∈ blocks, phase.matchesAt leader ∧ phase.active leader = some (uid top)) ∧
      (∀ r : Path (Config n) (Act n), r.IsExecution (network uid) → NoStops r →
        ∀ i k t, r.events.get? k = some (.respond i (),t) → i = leader) ∧
      (∀ r : Path (Config n) (Act n), r.IsFairExecution (tasks uid) → NoStops r →
        ∃ k t, r.events.get? k = some (.respond leader (),t) ∧
          ∀ i j s, r.events.get? j = some (.respond i (),s) → i = leader ∧ j = k) := by
  have nonempty : ∃ i, (some (uid i) : Option Nat) ≠ none := ⟨top,by simp⟩
  have unique : distinctCandidates (fun i => some (uid i)) := by
    intro i j _ _ same
    exact distinct same
  have count : (activePositions (fun i => some (uid i))).card = n := by simp [activePositions]
  obtain ⟨blocks,chain,_⟩ := phase_chain_exists _ nonempty unique (Nat.clog 2 n)
    (by rw [count]; exact Nat.le_pow_clog (by decide) n)
  obtain ⟨leader,⟨phase,member,selected⟩,only⟩ := chain.unique_maximum_match rfl (uid top)
    ⟨top,rfl⟩ (fun i _ => maximum i)
  have safety (r : Path (Config n) (Act n)) (run : r.IsExecution (network uid)) (live : NoStops r)
      (i : Fin n) (k : Nat) (t : Config n) (hit : r.events.get? k = some (.respond i (),t)) :
      i = leader := by
    obtain ⟨p,inChain,matchThere⟩ := announcement_matches_phase run live chain hit
    exact (only i p inChain matchThere).1
  refine ⟨leader,blocks,chain,⟨phase,member,selected,(only leader phase member selected).2⟩,safety,?_⟩
  intro r run live
  obtain ⟨k,t,spoke⟩ := phase_match_eventually_announces run live chain ⟨phase,member,selected⟩
  refine ⟨k,t,spoke,?_⟩
  intro i j s other
  have same := safety r run.1 live i j s other
  subst i
  exact ⟨rfl,announce_once run.1 other spoke⟩

end DistributedAlgorithms.AsyncPeterson
