import DistributedAlgorithms.IOA.AsyncPetersonTimingGraph
import DistributedAlgorithms.IOA.AsyncPetersonElection

namespace DistributedAlgorithms.AsyncPeterson

open IOA DistributedAlgorithms.Ring
open scoped NNReal ENNReal

variable {n : Nat} [NeZero n]
variable {uid : Fin n → Nat} {blocks : List (PhaseLayout n)}

private theorem chain_head {active final : Fin n → Option Nat}
    {phase : PhaseLayout n} {tail : List (PhaseLayout n)}
    (chain : PhaseChain active (phase::tail) final) :
    active = phase.active ∧
      ∃ present : ∃ i, phase.active i ≠ none,
        phase = layoutOfActive phase.active present ∧ PhaseChain phase.next tail final := by
  cases chain with
  | cons _ present _ canonical remaining => exact ⟨rfl,present,canonical,remaining⟩

private theorem phase_split (phases : List (PhaseLayout n)) {k : Nat} (fits : k < phases.length) :
    phases.take k ++ phases[k] :: phases.drop (k+1) = phases := by
  rw [← List.drop_eq_getElem_cons fits, List.take_append_drop]

private theorem phase_present {active final : Fin n → Option Nat}
    (chain : PhaseChain active blocks final) {k : Nat} (fits : k < blocks.length) :
    ∃ i, blocks[k].active i ≠ none := by
  have cut := chain
  rw [← phase_split blocks fits] at cut
  obtain ⟨_,_,later⟩ := cut.split_prefix
  obtain ⟨_,present,_,_⟩ := chain_head later
  exact present

private noncomputable def chainMarks (origin : Fin n)
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) : TimingMarks n :=
  fun k => if h : k < blocks.length then physicalMarks origin blocks[k].active (phase_present chain h)
    else physicalMarks origin (fun i => some (uid i)) ⟨origin,by simp⟩

private theorem chain_marks_at (origin : Fin n)
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none))
    {k : Nat} (valid : k < blocks.length) :
    chainMarks origin chain k = physicalMarks origin blocks[k].active (phase_present chain valid) := by
  simp [chainMarks,valid]

private theorem chain_marks_separated (origin : Fin n)
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none))
    {k : Nat} (valid : k+1 < blocks.length) :
    (chainMarks origin chain k).Separated (chainMarks origin chain (k+1)) := by
  have earlier : k < blocks.length := by omega
  have after := List.drop_eq_getElem_cons valid
  have decomposition :
      blocks.take k ++ blocks[k] :: blocks[k+1] :: blocks.drop (k+2) = blocks := by
    rw [← after,phase_split blocks earlier]
  have cut := chain
  rw [← decomposition] at cut
  obtain ⟨_,_,later⟩ := cut.split_prefix
  obtain ⟨_,present,canonical,remaining⟩ := chain_head later
  have same := (chain_head remaining).1
  rw [chain_marks_at origin chain earlier,chain_marks_at origin chain valid]
  have eqActive : (layoutOfActive blocks[k].active present).next = blocks[k+1].active :=
    (congrArg PhaseLayout.next canonical).symm.trans same
  have activeNext' : ∃ i, (layoutOfActive blocks[k].active present).next i ≠ none :=
    eqActive.symm ▸ phase_present chain valid
  have sameMarks {first second : Fin n → Option Nat} (equal : first = second)
      (a : ∃ i, first i ≠ none) (b : ∃ i, second i ≠ none) :
      physicalMarks origin first a = physicalMarks origin second b := by
    subst second
    rfl
  rw [← sameMarks eqActive activeNext' (phase_present chain valid)]
  exact physical_marks_separated origin present activeNext'

private theorem backwards_lift_succ (origin : Fin n) (x : Nat) :
    backwardsLift origin (x+1) = prev (backwardsLift origin x) :=
  Function.iterate_succ_apply' _ _ _

private def phaseWork (blocks : List (PhaseLayout n)) (i : Fin n) (k : Nat) : Nat :=
  (phaseControlHistory (blocks.take k) i).length

private theorem phase_work_succ {k : Nat} (valid : k < blocks.length) (i : Fin n) :
    phaseWork blocks i (k+1) =
      phaseWork blocks i k + (if blocks[k].active i = none then 2 else 3) := by
  unfold phaseWork phaseControlHistory
  rw [List.take_succ_eq_append_getElem valid]
  simp only [List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases activity : blocks[k].active i <;> simp [phaseCommands,activity]

private theorem phase_rank_table
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none))
    {k : Nat} (valid : k < blocks.length) (i : Fin n) :
    let work := phaseWork blocks i k
    let input := streamOf blocks (prev i)
    referenceInputsNeeded (uid i) input work = 2*k+1 ∧
      referenceInputsNeeded (uid i) input (work+1) = 2*k+2 ∧
      (referenceFrame (uid i) input work).outgoing.length = 2*k+(blocks[k].active i).toList.length ∧
      (referenceFrame (uid i) input (work+1)).outgoing.length =
        2*k+(blocks[k].active i).toList.length+1 ∧
      (referenceFrame (uid i) input (work+2)).outgoing.length = 2*k+2 ∧
      (blocks[k].active i ≠ none →
        referenceInputsNeeded (uid i) input (work+2) = 2*k+2) := by
  have cut := chain
  rw [← phase_split blocks valid] at cut
  have table := ranked_phase_prerequisites cut i
  rw [phase_split blocks valid] at table
  have len : (blocks.take k).length = k := by simp [Nat.min_eq_left valid.le]
  rw [len] at table
  exact ⟨table.1,table.2.1,table.2.2.1,table.2.2.2.1,table.2.2.2.2.1,table.2.2.2.2.2.1⟩

omit [NeZero n] in
private theorem rank_zero {r : Path (Config n) (Act n)} {time : Nat → ℝ≥0}
    (origin : time 0 = 0) {D : Type} (select : Act n → Option D) (t : ℝ≥0) :
    CountBy r time select 0 t :=
  ⟨0,by rw [origin]; exact zero_le,Nat.zero_le _⟩

private def timingReady (blocks : List (PhaseLayout n)) (origin : Fin n)
    (r : Path (Config n) (Act n)) (time : Nat → ℝ≥0) (a : TimingEvent) (t : ℝ≥0) : Prop :=
  let i := backwardsLift origin a.offset
  let k := a.phase
  let work := phaseWork blocks i k
  match a.kind with
  | .sendFirst => CountBy r time (sendOn i) (2*k+1) t
  | .sendSecond => CountBy r time (sendOn i) (2*k+2) t
  | .deliverFirst => CountBy r time (receiveOn i) (2*k+1) t
  | .deliverSecond => CountBy r time (receiveOn i) (2*k+2) t
  | .readFirst => CountBy r time (internalAt i) (work+1) t
  | .readSecond => CountBy r time (internalAt i) (work+2) t
  | .finish => CountBy r time (internalAt i) (phaseWork blocks i (k+1)) t

private theorem physical_timing_service
    (chain : PhaseChain (fun i => some (uid i)) blocks (fun _ => none)) (origin : Fin n)
    {r : Path (Config n) (Act n)} {bound : (tasks uid).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network uid)) (live : NoStops r) (clock : r.Admissible (tasks uid) bound time)
    {ell delay : Duration}
    (sends : ∀ i, bound (timedSendTask uid i) = some ell)
    (controls : ∀ i, bound (timedControlTask uid i) = some ell)
    (deliveries : ∀ i, bound (timedDeliveryTask uid i) = some delay)
    (a : TimingEvent) (valid : a.phase < blocks.length) (t : ℝ≥0)
    (needs : ∀ b, TimingDependency (chainMarks origin chain) a b → timingReady blocks origin r time b t) :
    timingReady blocks origin r time a (t+(ell.val+delay.val)) := by
  obtain ⟨k,x,kind⟩ := a
  let i := backwardsLift origin x
  let work := phaseWork blocks i k
  let cert := certificate_of_phase_chain uid chain
  have fits : k < blocks.length := valid
  obtain ⟨firstInput,secondInput,startOutput,firstOutput,secondOutput,compareInput⟩ :=
    phase_rank_table chain fits i
  have truncatedLocal : t+ell.val ≤ t+(ell.val+delay.val) :=
    add_le_add_right le_self_add t
  have truncatedChannel : t+delay.val ≤ t+(ell.val+delay.val) :=
    add_le_add_right le_add_self t
  have startProduces (active : (blocks[k].active i).toList.length = 1) :
      2*k+1 ≤ (referenceFrame (uid i) (cert.stream (prev i)) work).outgoing.length := by
    change _ ≤ (referenceFrame (uid i) (streamOf blocks (prev i)) (phaseWork blocks i k)).outgoing.length
    rw [startOutput,active]
  have liveMark : (chainMarks origin chain k).active x ↔ blocks[k].active i ≠ none := by
    rw [chain_marks_at origin chain fits]
    rfl
  have precedingControl (cut : ∀ j, k = j+1 →
      timingReady blocks origin r time ⟨j,x,.finish⟩ t) :
      CountBy r time (internalAt i) work t := by
    cases k with
    | zero => exact rank_zero clock.origin _ _
    | succ j => exact cut j rfl
  have precedingFIFO {D : Type} (select : Act n → Option D)
      (cut : ∀ j, k = j+1 → CountBy r time select (2*j+2) t) :
      CountBy r time select (2*k) t := by
    cases k with
    | zero => exact rank_zero clock.origin _ _
    | succ j => simpa [Nat.mul_succ] using cut j rfl
  cases kind with
  | sendFirst =>
    have prior := precedingFIFO (sendOn i) (fun j eq => by
      subst k
      exact needs _ (.firstSendFIFO j x))
    by_cases active : blocks[k].active i ≠ none
    · have earlier := precedingControl (fun j eq => by
        subst k
        exact needs _ (.activeStart j x (liveMark.mpr active)))
      have any : (blocks[k].active i).toList.length = 1 := by
        cases h : blocks[k].active i with
        | none => exact (active h).elim
        | some => simp
      change CountBy r time (sendOn i) (2*k+1) _
      exact (timed_send_from_control_rank (cert := cert) run live clock (sends i)
        prior earlier (startProduces any)).relax truncatedLocal
    · have earlier : CountBy r time (internalAt i) (work+1) t :=
        needs _ (.forwardFirst k x (fun mark => active (liveMark.mp mark)))
      change CountBy r time (sendOn i) (2*k+1) _
      exact (timed_send_from_control_rank (cert := cert) run live clock (sends i)
        prior earlier (by
          change _ ≤ (referenceFrame (uid i) (streamOf blocks (prev i)) (phaseWork blocks i k+1)).outgoing.length
          rw [firstOutput,not_ne_iff.mp active]
          rfl)).relax truncatedLocal
  | deliverFirst =>
    have prior := precedingFIFO (receiveOn i) (fun j eq => by
      subst k
      exact needs _ (.firstDeliveryFIFO j x))
    change CountBy r time (receiveOn i) (2*k+1) _
    exact (timed_next_delivery_rank run clock (deliveries i) prior
      (needs _ (.firstDeliverySend k x))).relax truncatedChannel
  | readFirst =>
    have earlier := precedingControl (fun j eq => by
      subst k
      exact needs _ (.firstReadControl j x))
    have arrivals : CountBy r time (receiveOn (prev i)) (2*k+1) t := by
      simpa [timingReady,backwards_lift_succ,i] using needs _ (.firstReadInput k x)
    change CountBy r time (internalAt i) (work+1) _
    apply CountBy.relax (timed_next_control_rank (cert := cert) run live clock (controls i) earlier ?_)
      truncatedLocal
    change CountBy r time (receiveOn (prev i))
      (referenceInputsNeeded (uid i) (streamOf blocks (prev i)) (phaseWork blocks i k)) t
    rw [firstInput]
    exact arrivals
  | sendSecond =>
    have prior : CountBy r time (sendOn i) (2*k+1) t := needs _ (.secondSendFIFO k x)
    change CountBy r time (sendOn i) ((2*k+1)+1) _
    by_cases active : blocks[k].active i ≠ none
    · have earlier : CountBy r time (internalAt i) (work+1) t :=
        needs _ (.activeSecond k x (liveMark.mpr active))
      have one : (blocks[k].active i).toList.length = 1 := by
        cases h : blocks[k].active i with
        | none => exact (active h).elim
        | some => simp
      exact (timed_send_from_control_rank (cert := cert) run live clock (sends i)
        prior earlier (by
          change _ ≤ (referenceFrame (uid i) (streamOf blocks (prev i)) (phaseWork blocks i k+1)).outgoing.length
          rw [firstOutput,one])).relax truncatedLocal
    · have earlier : CountBy r time (internalAt i) (work+2) t :=
        needs _ (.forwardSecond k x (fun mark => active (liveMark.mp mark)))
      exact (timed_send_from_control_rank (cert := cert) run live clock (sends i)
        prior earlier (by
          change _ ≤ (referenceFrame (uid i) (streamOf blocks (prev i)) (phaseWork blocks i k+2)).outgoing.length
          rw [secondOutput])).relax truncatedLocal
  | deliverSecond =>
    have prior : CountBy r time (receiveOn i) (2*k+1) t := needs _ (.secondDeliveryFIFO k x)
    change CountBy r time (receiveOn i) ((2*k+1)+1) _
    exact (timed_next_delivery_rank run clock (deliveries i) prior
      (needs _ (.secondDeliverySend k x))).relax truncatedChannel
  | readSecond =>
    have earlier : CountBy r time (internalAt i) (work+1) t := needs _ (.secondReadControl k x)
    have arrivals : CountBy r time (receiveOn (prev i)) (2*k+2) t := by
      simpa [timingReady,backwards_lift_succ,i] using needs _ (.secondReadInput k x)
    change CountBy r time (internalAt i) ((work+1)+1) _
    apply CountBy.relax (timed_next_control_rank (cert := cert) run live clock (controls i) earlier ?_)
      truncatedLocal
    change CountBy r time (receiveOn (prev i))
      (referenceInputsNeeded (uid i) (streamOf blocks (prev i)) (phaseWork blocks i k+1)) t
    rw [secondInput]
    exact arrivals
  | finish =>
    have earlier : CountBy r time (internalAt i) (work+2) t := needs _ (.finishControl k x)
    change CountBy r time (internalAt i) (phaseWork blocks i (k+1)) _
    rw [phase_work_succ fits]
    by_cases passive : blocks[k].active i = none
    · simp only [passive,ite_true]
      exact earlier.relax le_self_add
    · simp only [passive,ite_false]
      have delivered : CountBy r time (receiveOn (prev i)) (2*k+2) t := by
        simpa [timingReady,backwards_lift_succ,i] using
          needs _ (.finishInput k x)
      change CountBy r time (internalAt i) ((work+2)+1) _
      apply CountBy.relax (timed_next_control_rank (cert := cert) run live clock (controls i) earlier ?_)
        truncatedLocal
      change CountBy r time (receiveOn (prev i))
        (referenceInputsNeeded (uid i) (streamOf blocks (prev i)) (phaseWork blocks i k+2)) t
      rw [compareInput passive]
      exact delivered

/-- For the unidirectional FIFO Peterson network with distinct IDs and no
stops, the unique announcement occurs within a linear deadline. Each
local task has service bound ell and each link has delivery bound delay.
The selected candidate is the original maximum, possibly at another node. -/
theorem election_within_linear_time (uid : Fin n → Nat) (distinct : Function.Injective uid)
    {top : Fin n} (maximum : ∀ i, uid i ≤ uid top)
    {r : Path (Config n) (Act n)} {bound : (tasks uid).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network uid)) (live : NoStops r) (clock : r.Admissible (tasks uid) bound time)
    {ell delay : Duration}
    (sends : ∀ i, bound (timedSendTask uid i) = some ell)
    (controls : ∀ i, bound (timedControlTask uid i) = some ell)
    (deliveries : ∀ i, bound (timedDeliveryTask uid i) = some delay)
    (outputs : ∀ i, bound (timedOutputTask uid i) = some ell) :
    ∃ leader j t, r.events.get? j = some (.respond leader (),t) ∧
      time (j+1) ≤ (↑(29*n) : ℝ≥0)*(ell.val+delay.val) ∧
      (∀ i k s, r.events.get? k = some (.respond i (),s) → i = leader ∧ k = j) ∧
      ∃ blocks, PhaseChain (fun i => some (uid i)) blocks (fun _ => none) ∧
        ∃ phase ∈ blocks, phase.matchesAt leader ∧ phase.active leader = some (uid top) := by
  have nonempty : ∃ i, (some (uid i) : Option Nat) ≠ none := ⟨top,by simp⟩
  have unique : distinctCandidates (fun i => some (uid i)) := by
    intro i j _ _ same
    exact distinct same
  have count : (activePositions (fun i => some (uid i))).card = n := by simp [activePositions]
  obtain ⟨phases,chain,phaseBound⟩ := phase_chain_exists _ nonempty unique (Nat.clog 2 n)
    (by rw [count]; exact Nat.le_pow_clog (by decide) n)
  obtain ⟨leader,⟨phase,member,selected⟩,only⟩ := chain.unique_maximum_match rfl (uid top)
    ⟨top,rfl⟩ (fun i _ => maximum i)
  obtain ⟨k,valid,atPhase⟩ := List.mem_iff_getElem.mp member
  let root : TimingEvent := ⟨k,0,.readFirst⟩
  have first := timing_deadline_of_service (n := n)
    (marks := chainMarks leader chain) (valid := fun e => e.phase < phases.length)
    (ready := timingReady phases leader r time) (ell.val+delay.val)
    (fun edge h => Nat.lt_of_le_of_lt edge.phase_le h)
    (physical_timing_service chain leader run live clock sends controls deliveries)
    (event := root) valid (fun _ h => chain_marks_separated leader chain (Nat.lt_of_le_of_lt h valid))
  let cost := ell.val+delay.val
  have firstRead : CountBy r time (internalAt leader) (phaseWork phases leader k+1)
      ((↑(4*(4*n+2*k)+4) : ℝ≥0)*cost) := by
    exact first
  have split := phase_split phases valid
  have cut := chain
  rw [← split] at cut
  have matchAt : phases[k].matchesAt leader := atPhase ▸ selected
  obtain ⟨j,t,hit,onTime⟩ := timed_ranked_phase_announcement cut run live clock
    matchAt (outputs leader) firstRead
  have logarithm := Nat.clog_le_of_le_pow (b := 2) (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))
  have positive : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have countBound : 4*(4*n+2*k)+4+1 ≤ 29*n := by omega
  have castBound : (↑(4*(4*n+2*k)+4) : ℝ≥0)+1 ≤ ↑(29*n) := by exact_mod_cast countBound
  have timeBound : time (j+1) ≤ (↑(29*n) : ℝ≥0)*cost := by
    apply onTime.trans
    calc
      _ ≤ (↑(4*(4*n+2*k)+4) : ℝ≥0)*cost+cost := add_le_add_right le_self_add _
      _ = ((↑(4*(4*n+2*k)+4) : ℝ≥0)+1)*cost := by rw [add_mul,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right castBound zero_le
  refine ⟨leader,j,t,hit,timeBound,?_,phases,chain,phase,member,selected,(only _ _ member selected).2⟩
  intro i l s another
  obtain ⟨p,inChain,matched⟩ := announcement_matches_phase run live chain another
  have same := (only i p inChain matched).1
  subst i
  exact ⟨rfl,announce_once run another hit⟩

/-- The same unique occurrence satisfies the bound when time is measured
by the supremum over admissible clocks on the fixed fair execution. -/
theorem election_timeUntil_le (uid : Fin n → Nat) (distinct : Function.Injective uid)
    {top : Fin n} (maximum : ∀ i, uid i ≤ uid top)
    {r : Path (Config n) (Act n)} {bound : (tasks uid).Task → Option Duration}
    (run : r.IsFairExecution (tasks uid)) (live : NoStops r)
    (domain : Nonempty (r.Clock run bound))
    {ell delay : Duration}
    (sends : ∀ i, bound (timedSendTask uid i) = some ell)
    (controls : ∀ i, bound (timedControlTask uid i) = some ell)
    (deliveries : ∀ i, bound (timedDeliveryTask uid i) = some delay)
    (outputs : ∀ i, bound (timedOutputTask uid i) = some ell) :
    ∃ (leader : Fin n) (event : r.EventOccurrence) (t : Config n),
      r.events.get? event.val = some (.respond leader (),t) ∧
      r.timeUntil run bound domain event ≤
        (((↑(29*n) : ℝ≥0)*(ell.val+delay.val)) : ℝ≥0∞) := by
  obtain ⟨first⟩ := domain
  obtain ⟨leader,j,t,hit,_,only,_⟩ := election_within_linear_time uid distinct maximum
    run.1 live first.property sends controls deliveries outputs
  let event : r.EventOccurrence := ⟨j,by rw [hit]; rfl⟩
  refine ⟨leader,event,t,hit,?_⟩
  apply iSup_le
  intro clock
  obtain ⟨i,k,s,found,byTime,_,_⟩ := election_within_linear_time uid distinct maximum
    run.1 live clock.property sends controls deliveries outputs
  have pos := (only i k s found).2
  apply ENNReal.coe_le_coe.mpr
  change clock.val (j+1) ≤ _
  rwa [pos] at byTime

end DistributedAlgorithms.AsyncPeterson
