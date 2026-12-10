import DistributedAlgorithms.IOA.AsyncGHSProtocolMessages

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

/-- Ending a service by re-appending its previous head changes the local
service order but preserves the multiset of protocol messages on every port. -/
theorem deferred_head_preserves_probe_messages
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i p m t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,m) :: tail)
    (after : (t (.inl i) : State Port) = {r.stateAt n (.inl i) with inbox := tail ++ [(p,m)]})
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  have step := run n _ t event
  have inbox (q : Port) (selects : Packet → Bool) :
      (portPayloads (G.reverse q) (t (.inl (G.target q))).inbox).countP selects =
      (portPayloads (G.reverse q) (r.stateAt n (.inl (G.target q))).inbox).countP selects := by
    by_cases here : i = G.target q
    · rw [← here, after]
      change (portPayloads _ (tail ++ [(p,m)])).countP selects = _
      rw [head]
      by_cases same : p = G.reverse q <;>
        simp [portPayloads, same, List.countP_cons, Nat.add_comm]
    · rw [internal_other_node G step here]
  have outbox (j : Node) : (t (.inl j)).outbox = (r.stateAt n (.inl j)).outbox := by
    by_cases here : i = j
    · rw [← here, after]
    · rw [internal_other_node G step here]
  have count (q : Port) (selects : Packet → Bool) :
      countOn G t q selects = countOn G (r.stateAt n) q selects := by
    simp only [countOn, pendingOn, List.countP_append, internal_preserves_wire G step, outbox, inbox]
  have statuses (j : Node) : (t (.inl j)).status = (r.stateAt n (.inl j)).status := by
    by_cases here : i = j
    · rw [← here, after]
    · rw [internal_other_node G step here]
  have slots (j : Node) : (t (.inl j)).testing = (r.stateAt n (.inl j)).testing := by
    by_cases here : i = j
    · rw [← here, after]
    · rw [internal_other_node G step here]
  intro q
  unfold probeMessages
  rw [statuses, statuses, count, count, count, slots]
  exact before q

/-- An already awake receiver defers a Test whose level is too high without
changing probe-message counts or its own slot. -/
theorem awake_deferred_test_preserves_probe_messages
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test level core) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (early : (r.stateAt n (.inl i)).level < level)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  refine deferred_head_preserves_probe_messages G run event head ?_ before
  have after := service_head_effect run event head
  simp only [dispatch, receiveTest, wake, ite_eq_right awake, ite_eq_left early, defer] at after
  exact after

/-- A Report from the parent port is deferred while the process is still
searching; it leaves probe-message accounting unchanged. -/
theorem deferred_parent_report_preserves_probe_messages
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i p t tail value}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.report value) :: tail)
    (parent : (r.stateAt n (.inl i)).parent = some p)
    (searching : (r.stateAt n (.inl i)).phase = .searching)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    ProbeMessageInvariant G t := by
  refine deferred_head_preserves_probe_messages G run event head ?_ before
  have after := service_head_effect run event head
  simp [dispatch, receiveReport, parent, searching, defer] at after
  simpa only [parent, searching] using after


end DistributedAlgorithms.GHS.Protocol

