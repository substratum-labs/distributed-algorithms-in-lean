import DistributedAlgorithms.IOA.AsyncGHSTestFragmentFacts

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

theorem network_keeps_nonbasic {s t : Config Node Port} {a : Action Node Port}
    (step : (network G).step s a t) {i : Node} {p : Port}
    (marked : (s (.inl i)).status p ≠ .basic) :
    (t (.inl i)).status p ≠ .basic := by
  have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · rwa [part]
  · exact (local_step_keeps_marks part).nonbasic p marked

/-- Once a port has left Basic, it remains outside Basic throughout the execution. -/
theorem nonbasic_persists (run : r.Legal (network G)) {i : Node} {p : Port} {j n : Nat}
    (before : j ≤ n) (marked : (r.stateAt j (.inl i)).status p ≠ .basic) :
    (r.stateAt n (.inl i)).status p ≠ .basic := by
  induction before with
  | refl => exact marked
  | @step k _ ih =>
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have retained := network_keeps_nonbasic (run k a t event) ih
      simpa only [Path.stateAt,event] using retained

private theorem reject_basic_marks (s : State Port) (p : Port) :
    (rejectBasic s p).status p ≠ .basic := by
  unfold rejectBasic
  split <;> simp_all

/-- The explicit Reject branch leaves the sender's port non-Basic at
generation, including the case in which it was already Branch. -/
theorem explicit_reject_marks_port (run : r.Legal (network G))
    {j i p l f rest t}
    (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.test l f) :: rest)
    (ready : l ≤ (wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := rest}).level)
    (same : f = (wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := rest}).core)
    (other : (wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := rest}).testing ≠ some p) :
    (t (.inl i)).status p ≠ .basic := by
  rw [service_head_effect run event head]
  simp only [dispatch, receiveTest, ite_eq_right (Nat.not_lt_of_ge ready), ite_eq_right (not_not_intro same),
    ite_eq_right other]
  exact reject_basic_marks _ p

/-- The sixth fragment-view fact follows from the actual protocol and legal
FIFO execution alone. It applies to staged, in-flight and buffered Rejects. -/
theorem pending_reject_uses_nonbasic_port (run : r.IsExecution (network G)) (n : Nat)
    {p : Port} (mem : Packet.reject ∈ pendingOn G (r.stateAt n) p) :
    portStatus G (r.stateAt n) p ≠ .basic := by
  obtain ⟨k, before, pending⟩ := pending_packet_was_staged G run n mem
  obtain ⟨j, earlier, t, l, f, rest, service, head, ready, same, other⟩ :=
    queued_reject_has_test_service run k pending
  have marked := explicit_reject_marks_port run.2 service head ready same other
  have next : r.stateAt (j+1) = t := by simp only [Path.stateAt,service]
  exact nonbasic_persists run.2 (earlier.trans_le before) (next.symm ▸ marked)


end DistributedAlgorithms.GHS.Protocol

