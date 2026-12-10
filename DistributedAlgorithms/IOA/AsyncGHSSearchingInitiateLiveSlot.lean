import DistributedAlgorithms.IOA.AsyncGHSProbeFailureBoundary
import DistributedAlgorithms.IOA.AsyncGHSInheritedSettledReport

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem counted_test_exists {s : Config Node Port} {q : Port}
    (positive : 0 < countOn G s q testPacket) :
    ∃ l f, Packet.test l f ∈ pendingOn G s q := by
  obtain ⟨m, mem, selected⟩ := List.countP_pos_iff.mp positive
  cases m <;> simp_all [testPacket]
  exact ⟨_, _, mem⟩

omit [DecidableEq Node] in
private theorem counted_reply_exists {s : Config Node Port} {q : Port}
    (positive : 0 < countOn G s q testReply) :
    Packet.accept ∈ pendingOn G s q ∨ Packet.reject ∈ pendingOn G s q := by
  obtain ⟨m, mem, selected⟩ := List.countP_pos_iff.mp positive
  cases m <;> simp_all [testReply]

/-- A searching installation leaves exactly one surplus on its old live port
and preserves the slot count on every other port. Just before service the old
unit is either a forward Test, a reverse explicit reply, or a reverse Test
on the rejected peer port. The three counts are mutually exclusive. -/
theorem searching_initiate_failure_identifies_old_probe
    (run : r.IsExecution (network G)) {n i p t tail level core}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .initiate level core .searching) :: tail)
    (before : ProbeMessageInvariant G (r.stateAt n))
    (failure : ¬ ProbeMessageInvariant G t) :
    ∃ q, G.source q = i ∧ (r.stateAt n (.inl i)).testing = some q ∧
      (∀ e, probeMessages G t e =
        (if (t (.inl (G.source e))).testing = some e then 1 else 0) + (if e = q then 1 else 0)) ∧
      let s := r.stateAt n
      let forward := countOn G s q testPacket
      let reply := countOn G s (G.reverse q) testReply
      let crossed := if (s (.inl (G.target q))).status (G.reverse q) = .rejected
        then countOn G s (G.reverse q) testPacket else 0
      (forward = 1 ∧ reply = 0 ∧ crossed = 0 ∧ ∃ l f, Packet.test l f ∈ pendingOn G s q) ∨
      (forward = 0 ∧ reply = 1 ∧ crossed = 0 ∧
        (Packet.accept ∈ pendingOn G s (G.reverse q) ∨ Packet.reject ∈ pendingOn G s (G.reverse q))) ∨
      (forward = 0 ∧ reply = 0 ∧ crossed = 1 ∧
        (s (.inl (G.target q))).status (G.reverse q) = .rejected ∧
        ∃ l f, Packet.test l f ∈ pendingOn G s (G.reverse q)) := by
  classical
  have live : ∃ q, (r.stateAt n (.inl i)).testing = some q := by
    cases slot : (r.stateAt n (.inl i)).testing with
    | none => exact (failure (searching_initiate_preserves_of_empty_slot G run event head slot before)).elim
    | some q => exact ⟨q, rfl⟩
  obtain ⟨q, slot⟩ := live
  have owner := (test_slot_owner_invariant (G := G)).stateAt run n i q slot
  have active := (active_port_unrejected_invariant (G := G)).stateAt run n i q slot
  refine ⟨q, owner, slot, ?_, ?_⟩
  · intro e
    rw [searching_initiate_probe_count_delta G run event head, before e]
    by_cases here : G.source e = i
    · rw [here, slot]
      simp only [true_and, Option.some.injEq]
      by_cases same : e = q
      · subst e
        simp
        omega
      · have other : q ≠ e := Ne.symm same
        simp [same, other]
    · have other : e ≠ q := fun same => here (same ▸ owner)
      simp only [here, false_and, ite_false, other, Nat.add_zero]
      rw [internal_other_node G (run.2 n _ t event) (Ne.symm here)]
  · have one := before q
    rw [probeMessages, owner, ite_eq_right active, slot, ite_eq_left rfl] at one
    dsimp only
    let s := r.stateAt n
    let fwd := countOn G s q testPacket
    let replies := countOn G s (G.reverse q) testReply
    let crossed := if (s (.inl (G.target q))).status (G.reverse q) = .rejected
      then countOn G s (G.reverse q) testPacket else 0
    change fwd + replies + crossed = 1 at one
    change (fwd = 1 ∧ replies = 0 ∧ crossed = 0 ∧ _) ∨
      (fwd = 0 ∧ replies = 1 ∧ crossed = 0 ∧ _) ∨
      (fwd = 0 ∧ replies = 0 ∧ crossed = 1 ∧ _)
    by_cases forward : fwd = 1
    · exact Or.inl ⟨forward, by omega, by omega, counted_test_exists (by change 0 < fwd; omega)⟩
    by_cases reply : replies = 1
    · exact Or.inr (Or.inl ⟨by omega, reply, by omega, counted_reply_exists (by change 0 < replies; omega)⟩)
    have cross : crossed = 1 := by omega
    have rejected : (s (.inl (G.target q))).status (G.reverse q) = .rejected := by
      by_contra off
      simp [crossed, off] at cross
    have pos : 0 < countOn G s (G.reverse q) testPacket := by
      change (if _ then _ else _) = 1 at cross
      rw [ite_eq_left rejected] at cross
      omega
    exact Or.inr (Or.inr ⟨by omega, by omega, cross, rejected, counted_test_exists pos⟩)


end DistributedAlgorithms.GHS.Protocol

