import DistributedAlgorithms

open DistributedAlgorithms.HS

example {n : Nat} [NeZero n] (ids : Fin n → Nat) (distinct : Function.Injective ids)
    (t : Nat) (i : Fin n) (announced : ((execute ids t).nodes i).announced = true) :
    ∀ j, ids j ≤ ids i :=
  announcement_only_maximum ids distinct t i announced

#print axioms DistributedAlgorithms.HS.announcement_only_maximum

-- A real right-going maximum probe with one lap of budget returns to its origin.
example {n : Nat} [NeZero n] (ids : Fin n → Nat) (distinct : Function.Injective ids)
    (m : Fin n) (largest : ∀ i, ids i ≤ ids m) (t k budget : Nat)
    (enough : n - 1 ≤ budget)
    (launched : Transit.mk (DistributedAlgorithms.Ring.advance m 1)
      (.out (ids m) k .right budget) ∈ (execute ids t).flight) :
    Transit.mk m (.out (ids m) k .right (budget - (n - 1))) ∈
      (execute ids (t + (n - 1))).flight :=
  maximum_out_right_returns ids distinct m largest t k budget enough launched

#print axioms DistributedAlgorithms.HS.receiveAll_emits_of_mem
#print axioms DistributedAlgorithms.HS.step_contains_reaction
#print axioms DistributedAlgorithms.HS.maximum_out_right_path
#print axioms DistributedAlgorithms.HS.maximum_out_right_returns

-- Boundary instances of the general path theorem, with actual launch premises.
example (ids : Fin 1 → Nat) (distinct : Function.Injective ids)
    (m : Fin 1) (largest : ∀ i, ids i ≤ ids m) (t k : Nat)
    (launched : Transit.mk (DistributedAlgorithms.Ring.advance m 1)
      (.out (ids m) k .right 0) ∈ (execute ids t).flight) :
    Transit.mk m (.out (ids m) k .right 0) ∈ (execute ids t).flight := by
  simpa using maximum_out_right_returns ids distinct m largest t k 0 (by decide) launched

example (ids : Fin 2 → Nat) (distinct : Function.Injective ids)
    (m : Fin 2) (largest : ∀ i, ids i ≤ ids m) (t k : Nat)
    (launched : Transit.mk (DistributedAlgorithms.Ring.advance m 1)
      (.out (ids m) k .right 1) ∈ (execute ids t).flight) :
    Transit.mk m (.out (ids m) k .right 0) ∈ (execute ids (t + 1)).flight := by
  simpa using maximum_out_right_returns ids distinct m largest t k 1 (by decide) launched
