import DistributedAlgorithms.IOA.AsyncGHSProbeOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

/-- A buffered Test is backed by a physical send on the paired link and by
an earlier handler that chose a least Basic port at its exact snapshot. -/
theorem inbox_test_has_probe_origin {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i p l f}
    (mem : (p, .test l f) ∈ (r.stateAt n (.inl i)).inbox) :
    G.source p = i ∧ ∃ j k d, j < k ∧ k < d ∧ d < n ∧
      ∃ sh ss sd q m rest,
        r.events.get? j = some (.internal (G.target p) (), sh) ∧
        r.events.get? k = some (.send (G.reverse p) (.test l f), ss) ∧
        r.events.get? d = some (.receive (G.reverse p) (.test l f), sd) ∧
        (r.stateAt j (.inl (G.target p))).inbox = (q,m) :: rest ∧
        ProbeOrigin (G.incident (G.target p)) G.weight
          {r.stateAt j (.inl (G.target p)) with inbox := rest} q m (G.reverse p) l f := by
  obtain ⟨localPort, d, beforeService, sd, delivered⟩ := inbox_packet_has_receive run n mem
  obtain ⟨k, beforeDelivery, ss, sent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run delivered
  obtain ⟨j, beforeSend, sh, q, m, rest, handled, front, picked⟩ :=
    sent_test_has_probe_origin run sent
  have sameState :
      (r.stateAt j (.inl (G.source (G.reverse p))) : State Port) =
        r.stateAt j (.inl (G.target p)) :=
    congrArg (fun v : Node => (r.stateAt j (.inl v) : State Port)) (G.source_reverse p)
  rw [sameState] at front picked
  refine ⟨localPort, j, k, d, beforeSend, beforeDelivery, beforeService, sh, ss, sd, q,
    m, rest, ?_, sent, delivered, ?_, ?_⟩
  · simpa only [G.source_reverse] using handled
  · exact front
  · simpa only [G.source_reverse] using picked

/-- The handler queues Accept when the serviced Test is ready and foreign.
The readiness and identity checks use the receiver's state after any wake
that this same service triggers. -/
theorem ready_foreign_test_queues_accept {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p l f t tail}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (ready : l ≤ (wake (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail}).level)
    (foreign : f ≠ (wake (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail}).core) :
    (p, .accept) ∈ (t (.inl i)).outbox := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 _ _ _ event).2 (.inl i)
  have localMove : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control] using part
  obtain ⟨_, _, _, _, _, processed⟩ := localMove
  rw [processed]
  unfold handle
  rw [head]
  change (p, .accept) ∈ (receiveTest (G.incident i) G.weight
    {r.stateAt n (.inl i) with inbox := tail} p l f).outbox
  simp [receiveTest, Nat.not_lt.mpr ready, foreign, emit]


end DistributedAlgorithms.GHS.Protocol

