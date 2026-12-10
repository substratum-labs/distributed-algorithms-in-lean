import DistributedAlgorithms.IOA.AsyncHybridBFSEpochFairClose

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- Weak fairness prevents an actual stop-free run from ending at the
drained barrier. The very next event is its real continuation decision. -/
theorem fair_barrier_decides (fair : r.IsFairExecution (tasks G root width)) (live : NoStops r)
    (n : Nat) (cut : ClosedCut G root (r.stateAt n))
    (running : (node (r.stateAt n) root).core.stopped = false) :
    (∃ t, r.events.get? n = some (.internal root .advance,t)) ∨
    (∃ t, r.events.get? n = some (.internal root .finish,t)) := by
  cases actual : r.events.get? n with
  | some event =>
    obtain ⟨a,t⟩ := event
    rcases closed_barrier_next_event cut (fair.1.2 _ _ _ actual)
        (fun j same => live _ j _ (same ▸ actual)) with advance | finish
    · exact Or.inl ⟨t,by simp [advance]⟩
    · exact Or.inr ⟨t,by simp [finish]⟩
  | none =>
    obtain ⟨c,enabled⟩ := root_decision_enabled cut running
    have constant (k : Nat) (after : n ≤ k) : r.stateAt k = r.stateAt n := by
      induction k, after using Nat.le_induction with
      | base => rfl
      | succ k later ih => simpa [Path.stateAt,r.events.none_of_le actual later] using ih
    rcases fair.2 c with occurs | off
    · obtain ⟨k,after,a,t,hit,_⟩ := occurs n
      rw [r.events.none_of_le actual after] at hit
      contradiction
    · obtain ⟨k,after,disabled⟩ := off n
      exact (disabled ((constant k after).symm ▸ enabled)).elim


end DistributedAlgorithms.HybridBFS.Epochs

