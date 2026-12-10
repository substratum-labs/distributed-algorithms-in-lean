import DistributedAlgorithms.IOA.AsyncGHSFairMinimumFrontier
import DistributedAlgorithms.IOA.AsyncGHSParentAcceptChronology

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem wake_with_port_not_halted {ports : List Port} {w : Port → Nat} {s : State Port}
    (hasPort : ports ≠ []) (active : s.phase ≠ .halted) :
    (wake ports w s).phase ≠ .halted := by
  cases ports with
  | nil => exact (hasPort rfl).elim
  | cons p rest =>
    unfold wake
    split
    · simp only [least]
      cases least w rest <;> simp [select,emit]
    · exact active

omit [DecidableEq Node] in
private theorem wake_input_with_port_not_halted
    {i : Node} {s : State Port} (hasPort : W.incident i ≠ [])
    (active : s.phase ≠ .halted) : (wakeInput W.toLinks i s).phase ≠ .halted := by
  unfold wakeInput
  split
  · exact active
  · exact wake_with_port_not_halted hasPort active

omit [DecidableEq Port] in
private theorem relay_report_not_halted {s : State Port} (active : s.phase ≠ .halted) :
    (relayReport s).phase ≠ .halted := by
  unfold relayReport
  split
  · split <;> simp [emit,active]
  · exact active

omit [DecidableEq Port] in
private theorem probe_not_halted {ports : List Port} {w : Port → Nat} {s : State Port}
    (active : s.phase ≠ .halted) : (probe ports w s).phase ≠ .halted := by
  unfold probe
  split
  · exact relay_report_not_halted active
  · simpa [emit] using active

private theorem follow_best_keeps_phase (s : State Port) :
    (followBest s).phase = s.phase := by
  unfold followBest
  split
  · rfl
  · split <;> rfl

omit [DecidableEq Port] in
private theorem update_best_keeps_phase (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).phase = s.phase := by
  unfold updateBest
  split <;> rfl

private theorem dispatch_new_halt_is_parent_report {ports : List Port} {w : Port → Nat}
    {s : State Port} {p : Port} {packet : Packet}
    (hasPort : ports ≠ []) (active : s.phase ≠ .halted)
    (halts : (dispatch ports w s p packet).phase = .halted) :
    packet = .report none ∧ s.parent = some p ∧ s.phase ≠ .searching ∧ s.bestWeight = none := by
  cases packet with
  | connect l =>
    have awake := wake_with_port_not_halted (w := w) (s := s) hasPort active
    simp only [dispatch,receiveConnect] at halts
    split at halts
    · split at halts
      · exact (awake halts).elim
      · split at halts <;> exact (awake halts).elim
    · split at halts <;> exact (awake halts).elim
  | initiate l f m =>
    cases m
    · exact (probe_not_halted (by simp) halts).elim
    · cases halts
  | test l f =>
    have awake := wake_with_port_not_halted (w := w) (s := s) hasPort active
    simp only [dispatch,receiveTest] at halts
    split at halts
    · exact (awake halts).elim
    · split at halts
      · exact (awake halts).elim
      · have marked : (rejectBasic (wake ports w s) p).phase ≠ .halted := by
          unfold rejectBasic
          split <;> exact awake
        split at halts
        · exact (probe_not_halted marked halts).elim
        · exact (marked halts).elim
  | accept =>
    exact (relay_report_not_halted (by rwa [update_best_keeps_phase]) halts).elim
  | reject =>
    have marked : (rejectBasic s p).phase ≠ .halted := by
      unfold rejectBasic
      split <;> exact active
    exact (probe_not_halted marked halts).elim
  | changeRoot =>
    exact (active ((follow_best_keeps_phase s).symm.trans halts)).elim
  | report w =>
    simp only [dispatch,receiveReport] at halts
    split at halts
    · exact (relay_report_not_halted (by rwa [update_best_keeps_phase]) halts).elim
    next parent =>
      split at halts
      · exact (active halts).elim
      next notSearching =>
        split at halts
        · exact (active ((follow_best_keeps_phase s).symm.trans halts)).elim
        · split at halts
          next endSearch => exact ⟨by rw [endSearch.1],not_not.mp parent,notSearching,endSearch.2⟩
          · exact (active halts).elim

/-- At a node with an incident edge, a new halt can only service its
parent's exact FIFO Report of no candidate. The receiving snapshot
has no candidate and is no longer searching. -/
theorem physical_halt_transition_has_parent_infinity_report
    (run : r.IsExecution (network W.toLinks))
    {n i}
    (hasPort : W.incident i ≠ [])
    (active : (r.stateAt n (.inl i)).phase ≠ .halted)
    (halts : (r.stateAt (n+1) (.inl i)).phase = .halted) :
    ∃ p d a after rx tx labels rest,
      a < d ∧ d < n ∧
      r.events.get? n = some (.internal i (),after) ∧
      (r.stateAt n (.inl i)).inbox = (p,.report none) :: rest ∧
      (r.stateAt n (.inl i)).parent = some p ∧
      (r.stateAt n (.inl i)).phase ≠ .searching ∧
      (r.stateAt n (.inl i)).bestWeight = none ∧
      inboxOccurrences W.toLinks r i n = (d,p,.report none) :: labels ∧
      r.events.get? d = some (.receive (W.reverse p) (.report none),rx) ∧
      r.events.get? a = some (.send (W.reverse p) (.report none),tx) ∧
      WireOccurrenceMatch r (W.reverse p) a d := by
  cases event : r.events.get? n with
  | none => exact (active (by simpa [Path.stateAt,event] using halts)).elim
  | some pair =>
    obtain ⟨action,after⟩ := pair
    have effect : r.stateAt (n+1) = after := by simp only [Path.stateAt,event]
    rw [effect] at halts
    have part := (run.2 n action after event).2 (.inl i)
    unfold Participates at part
    split at part
    · exact (active (part ▸ halts)).elim
    · have move : localStep W.toLinks i (r.stateAt n (.inl i)) action (after (.inl i)) := part
      cases action with
      | respond _ x => exact x.elim
      | invoke q x =>
        cases x
        obtain ⟨_,post⟩ := move
        change after (.inl i) = wakeInput W.toLinks i (r.stateAt n (.inl i)) at post
        rw [post] at halts
        exact (wake_input_with_port_not_halted (W := W) hasPort active halts).elim
      | stop | receive =>
        obtain ⟨_,post⟩ := move
        rw [post] at halts
        exact (active halts).elim
      | send =>
        obtain ⟨_,_,tail,_,post⟩ := move
        rw [post] at halts
        exact (active halts).elim
      | internal q x =>
        cases x
        obtain ⟨same,_,_,queued,_,post⟩ := move
        subst q
        cases head : (r.stateAt n (.inl i)).inbox with
        | nil => exact (queued head).elim
        | cons front rest =>
          obtain ⟨p,packet⟩ := front
          change after (.inl i) = handle (W.incident i) W.weight (r.stateAt n (.inl i)) at post
          rw [post] at halts
          unfold handle at halts
          rw [head] at halts
          let base : State Port := {r.stateAt n (.inl i) with inbox := rest}
          have haltDispatch : (dispatch (W.incident i) W.weight base p packet).phase = .halted := halts
          obtain ⟨rfl,parent,settled,empty⟩ := dispatch_new_halt_is_parent_report (s := base)
            hasPort active haltDispatch
          obtain ⟨d,dn,labels,rx,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
          obtain ⟨a,ad,tx,sent,ordinal⟩ := receive_has_wire_occurrence run received
          exact ⟨p,d,a,after,rx,tx,labels,rest,ad,dn,rfl,rfl,parent,settled,empty,labeled,
            received,sent,ordinal⟩


end DistributedAlgorithms.GHS.Protocol

