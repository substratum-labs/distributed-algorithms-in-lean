import DistributedAlgorithms.IOA.AsyncGHSCoreOrigin
import DistributedAlgorithms.IOA.AsyncGHSAcceptOrigin
import DistributedAlgorithms.IOA.AsyncGHSReportMinimum

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem inbox_packet_was_sent (run : r.IsExecution (network G)) {n i p packet}
    (mem : (p,packet) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ ∃ j < n, ∃ t,
      r.events.get? j = some (.send (G.reverse p) packet,t) := by
  obtain ⟨owner, k, before, t, received⟩ := inbox_packet_has_receive run n mem
  obtain ⟨j, earlier, u, sent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
  exact ⟨owner, j, earlier.trans before, u, sent⟩

/-- A buffered Reject is caused by an earlier physical Test sent by the same
process that now has the Reject in its inbox. -/
theorem inbox_reject_has_earlier_test (run : r.IsExecution (network G)) {n i p}
    (mem : (p,.reject) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ ∃ j < n, ∃ l f t, r.events.get? j = some (.send p (.test l f),t) := by
  obtain ⟨owner, k, before, t, rejected⟩ := inbox_packet_was_sent run mem
  obtain ⟨h, earlier, u, l, f, rest, handled, head, _⟩ := sent_reject_has_test_service run rejected
  have test : (G.reverse p, Packet.test l f) ∈
      (r.stateAt h (.inl (G.source (G.reverse p)))).inbox := head ▸ List.mem_cons_self ..
  obtain ⟨_, j, old, v, sent⟩ := inbox_packet_was_sent run test
  exact ⟨owner, j, old.trans (earlier.trans before), l, f, v, by
    simpa only [G.reverse_reverse] using sent⟩

/-- A process sending a Test with a name has installed a core by that point,
even if it has advanced to another named core in the meantime. -/
theorem named_test_send_has_local_core (run : r.IsExecution (network G)) {n e l f t}
    (sent : r.events.get? n = some (.send e (.test l (some f)),t)) :
    (r.stateAt n (.inl (G.source e))).core ≠ none := by
  suffices all : ∀ tag u, r.events.get? n = some (.send e (.test l tag),u) →
      tag ≠ none → (r.stateAt n (.inl (G.source e))).core ≠ none from
    all _ _ sent (by simp)
  intro tag t' event named
  obtain ⟨j, before, u, p, packet, tail, service, head, origin⟩ :=
    sent_test_has_probe_origin run event
  cases origin with
  | initiate =>
    apply core_present_persists run (m := j+1) before
    have next : r.stateAt (j+1) = u := by simp only [Path.stateAt, service]
    rw [next, service_head_effect run.2 service head, dispatch_initiate_stores_core]
    simp
  | reject => exact core_present_persists run before.le named
  | crossed =>
    apply core_present_persists run before.le
    intro empty
    have sleeping : SleepingCore {r.stateAt j (.inl (G.source e)) with inbox := tail} :=
      sleeping_core_invariant.stateAt run j _
    have zero := coreless_level_invariant.stateAt run j _ empty
    exact named (wake_coreless_level (ports := G.incident (G.source e)) (w := G.weight)
      sleeping empty zero).1

private theorem queued_test_named_of_earlier_sends (run : r.IsExecution (network G)) (n : Nat)
    (earlier : ∀ k < n, ∀ e l f t, r.events.get? k = some (.send e (.test l f),t) → f ≠ none)
    {i e l f} (queued : (e,Packet.test l f) ∈ (r.stateAt n (.inl i)).outbox) :
    f ≠ none := by
  obtain ⟨j, prior, u, p, packet, tail, service, head, origin⟩ :=
    pending_test_has_probe_origin run n queued
  have atHead : (p,packet) ∈ (r.stateAt j (.inl i)).inbox := head ▸ List.mem_cons_self ..
  cases origin with
  | initiate => simp
  | reject =>
    obtain ⟨owner, k, before, level, name, v, test⟩ := inbox_reject_has_earlier_test run atHead
    cases name with
    | none => exact (earlier k (before.trans prior) _ _ _ _ test rfl).elim
    | some name =>
      have present := core_present_persists run before.le (named_test_send_has_local_core run test)
      rwa [owner] at present
  | crossed _ same _ _ =>
    obtain ⟨_, k, before, v, incoming⟩ := inbox_packet_was_sent run atHead
    exact same ▸ earlier k (before.trans prior) _ _ _ _ incoming

/-- No actual physical Test send can carry an absent fragment name. The proof
uses the causality of Reject and crossed-Test retries, independently of the
global probe-message count and graph fragment invariants. -/
theorem sent_test_has_name (run : r.IsExecution (network G)) (n : Nat) :
    ∀ e l f t, r.events.get? n = some (.send e (.test l f),t) → f ≠ none := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro e l f t sent
    exact queued_test_named_of_earlier_sends run n ih (sent_packet_in_outbox run sent)

theorem queued_test_has_name (run : r.IsExecution (network G)) {n i e l f}
    (queued : (e,Packet.test l f) ∈ (r.stateAt n (.inl i)).outbox) : f ≠ none :=
  queued_test_named_of_earlier_sends run n (fun k _ => sent_test_has_name run k) queued

theorem inbox_test_has_name (run : r.IsExecution (network G)) {n i p l f}
    (mem : (p, Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox) : f ≠ none := by
  obtain ⟨_, j, _, t, sent⟩ := inbox_packet_was_sent run mem
  exact sent_test_has_name run j _ _ _ _ sent

/-- A coreless process cannot have a buffered explicit Test reply.
The matching earlier Test was sent by the receiver of the reply. -/
theorem inbox_reply_receiver_has_core (run : r.IsExecution (network G)) {n i p m}
    (mem : (p,m) ∈ (r.stateAt n (.inl i)).inbox)
    (reply : m = .accept ∨ m = .reject) :
    (r.stateAt n (.inl i)).core ≠ none := by
  have fromTest {j l f t} (owner : G.source p = i) (before : j < n)
      (sent : r.events.get? j = some (.send p (.test l f),t)) :
      (r.stateAt n (.inl i)).core ≠ none := by
    cases f with
    | none => exact (sent_test_has_name run j _ _ _ _ sent rfl).elim
    | some f =>
      have present := core_present_persists run before.le (named_test_send_has_local_core run sent)
      rwa [owner] at present
  rcases reply with rfl | rfl
  · obtain ⟨x⟩ := buffered_accept_has_exchange run n mem
    exact fromTest x.sourcePort (x.timeTest.trans (x.timeReply.trans
      (x.timeSend.trans (x.timeDelivery.trans x.timeBuffered)))) x.testSendEvent
  · obtain ⟨owner, j, before, l, f, t, sent⟩ := inbox_reject_has_earlier_test run mem
    exact fromTest owner before sent

/-- At any coreless receiver, an actual Test must take the deferral branch
after wake, rather than counting as a same-core request or foreign reply. -/
theorem coreless_receiver_defers_test (run : r.IsExecution (network G))
    {n i p l f t tail} (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (empty : (r.stateAt n (.inl i)).core = none) :
    let s := wake (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail}
    t (.inl i) = defer s p (.test l f) := by
  have packed : (p,Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox :=
    head ▸ List.mem_cons_self ..
  cases f with
  | none => exact (inbox_test_has_name run packed rfl).elim
  | some name =>
    have seed := inbox_test_has_core_seed run packed
    have sleeping : SleepingCore {r.stateAt n (.inl i) with inbox := tail} :=
      sleeping_core_invariant.stateAt run n i
    have zero := coreless_level_invariant.stateAt run n i empty
    have awakeLevel := (wake_coreless_level (ports := G.incident i) (w := G.weight)
      sleeping empty zero).2
    have later : l > (wake (G.incident i) G.weight
        {r.stateAt n (.inl i) with inbox := tail}).level := by
      rw [awakeLevel]
      exact seed.positive_level_and_edge.1
    rw [service_head_effect run.2 event head]
    simp only [dispatch, receiveTest, ite_eq_left later]; rfl


end DistributedAlgorithms.GHS.Protocol

