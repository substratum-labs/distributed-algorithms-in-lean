import DistributedAlgorithms.IOA.AsyncGHSReportDebitIdentity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A ready physical Test at its actual nondeferring handler, matched
to a delivery and send independently of payload equality. -/
structure ReadyTestOccurrence (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) where
  wire : Port
  level : Nat
  core : Option Nat
  sentAt : Nat
  receivedAt : Nat
  sendState : Config Node Port
  receiveState : Config Node Port
  serviceState : Config Node Port
  labels : List (Nat × (Port × Packet))
  sent : r.events.get? sentAt = some (.send wire (.test level core),sendState)
  received : r.events.get? receivedAt = some (.receive wire (.test level core),receiveState)
  handled : r.events.get? j = some (.internal (G.target wire) (),serviceState)
  head : inboxOccurrences G r (G.target wire) j =
    (receivedAt,G.reverse wire,.test level core) :: labels
  ready : level ≤ (wake (G.incident (G.target wire)) G.weight
    {r.stateAt j (.inl (G.target wire)) with inbox := labels.map Prod.snd}).level
  ordinal : WireOccurrenceMatch r wire sentAt receivedAt

private theorem ready_test_pops_head (run : r.IsExecution (network G))
    {j i p l f t tail} (service : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.test l f) :: tail)
    (ready : l ≤ (wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}).level) :
    (t (.inl i)).inbox = tail := by
  let s : State Port := {r.stateAt j (.inl i) with inbox := tail}
  let warmed := wake (G.incident i) G.weight s
  rw [service_head_effect run.2 service head]
  change (receiveTest (G.incident i) G.weight s p l f).inbox = tail
  change l ≤ warmed.level at ready
  unfold receiveTest
  change State.inbox (if l > warmed.level then _ else _) = _
  rw [ite_eq_right (Nat.not_lt_of_ge ready)]
  have same : warmed.inbox = tail := wake_inbox _ _ _
  have rejectKeep : (rejectBasic warmed p).inbox = tail := by
    unfold rejectBasic
    split <;> exact same
  split
  · exact same
  · split
    · rw [probe_inbox]
      exact rejectKeep
    · exact rejectKeep

/-- The checked service data define a ready occurrence on the
physical reverse of the handler's local inbox port. -/
theorem ready_test_has_physical_origin (run : r.IsExecution (network G))
    {j i p l f t tail} (service : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.test l f) :: tail)
    (ready : l ≤ (wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}).level) :
    ∃ test : ReadyTestOccurrence G r j, test.wire = G.reverse p := by
  obtain ⟨d,_,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨s,_,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
  obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery G (labeled ▸ List.mem_cons_self ..)
  have erased := inbox_occurrences_erase G run i j
  rw [labeled,List.map_cons,head] at erased
  have sigh : labels.map Prod.snd = tail := (List.cons.inj erased).2
  have serviceAtTarget : r.events.get? j = some (.internal (G.target (G.reverse p)) (),t) :=
    owner.symm ▸ service
  have atTarget : inboxOccurrences G r (G.target (G.reverse p)) j =
      (d,p,.test l f) :: labels := owner.symm ▸ labeled
  have readyAtTarget : l ≤ (wake (G.incident (G.target (G.reverse p))) G.weight
      {r.stateAt j (.inl (G.target (G.reverse p))) with inbox := labels.map Prod.snd}).level := by
    rw [sigh]
    exact owner.symm ▸ ready
  exact ⟨⟨G.reverse p,l,f,s,d,u,v,t,labels,sent,received,serviceAtTarget,
    by simpa only [G.reverse_reverse] using atTarget,readyAtTarget,ordinal⟩,rfl⟩

private theorem ready_test_label_cannot_recur (run : r.IsExecution (network G))
    {j k} (test : ReadyTestOccurrence G r j) (later : j < k) :
    test.receivedAt ∉ inboxDeliveryLabels G r (G.target test.wire) k := by
  have erased := inbox_occurrences_erase G run (G.target test.wire) j
  rw [test.head,List.map_cons] at erased
  exact consumed_head_label_cannot_recur test.handled test.head
    (ready_test_pops_head run test.handled erased.symm test.ready) later

/-- A physical Test send can back at most one nondeferring service,
even if the Test was deferred earlier or has duplicate payloads. -/
theorem ReadyTestOccurrence.same_send_same_service (run : r.IsExecution (network G))
    {j k} (first : ReadyTestOccurrence G r j) (second : ReadyTestOccurrence G r k)
    (same : first.sentAt = second.sentAt) : j = k := by
  have oneWire := (PointToPoint.Action.send.inj
    (Prod.mk.inj (Option.some.inj (first.sent.symm.trans (same ▸ second.sent)))).1).1
  have otherRecv := second.received
  have otherRank := second.ordinal
  rw [←oneWire] at otherRecv otherRank
  have oneDelivery : first.receivedAt = second.receivedAt := by
    rcases lt_trichotomy first.receivedAt second.receivedAt with earlier | equal | later
    · exact (wire_occurrence_send_ne_of_receive_lt earlier first.received first.ordinal otherRank same).elim
    · exact equal
    · exact (wire_occurrence_send_ne_of_receive_lt later otherRecv otherRank first.ordinal same.symm).elim
  rcases lt_trichotomy j k with earlier | equal | later
  · have gone := ready_test_label_cannot_recur run first earlier
    have listed : second.receivedAt ∈ inboxDeliveryLabels G r (G.target second.wire) k := by
      simp [inboxDeliveryLabels,second.head]
    have atWire : second.receivedAt ∈ inboxDeliveryLabels G r (G.target first.wire) k := by
      rwa [oneWire]
    exact (gone (oneDelivery.symm ▸ atWire)).elim
  · exact equal
  · have gone := ready_test_label_cannot_recur run second later
    have listed : first.receivedAt ∈ inboxDeliveryLabels G r (G.target first.wire) j := by
      simp [inboxDeliveryLabels,first.head]
    have atWire : first.receivedAt ∈ inboxDeliveryLabels G r (G.target second.wire) j := by
      rwa [←oneWire]
    exact (gone (oneDelivery ▸ atWire)).elim

/-- All ready services attributable to Tests physically sent before
a given boundary are also bounded in time. -/
theorem ready_tests_from_old_sends_have_bounded_service
    (run : r.IsExecution (network G)) (b : Nat) :
    ∃ cutoff, ∀ j (test : ReadyTestOccurrence G r j), test.sentAt < b → j < cutoff := by
  classical
  let stages := {n : Nat | ∃ origin : ReadyTestOccurrence G r n, origin.sentAt < b}
  let origin (j : stages) := j.property.choose
  let toSend (j : stages) : Fin b := ⟨(origin j).sentAt,j.property.choose_spec⟩
  have inj : Function.Injective toSend := by
    intro j k equal
    exact Subtype.ext ((origin j).same_send_same_service run (origin k) (congrArg Fin.val equal))
  let finite : Finite stages := Finite.of_injective toSend inj
  obtain ⟨last,upper⟩ := (Set.toFinite stages).bddAbove
  exact ⟨last+1,fun j actual old => Nat.lt_succ_of_le (upper ⟨actual,old⟩)⟩


end DistributedAlgorithms.GHS.Protocol

