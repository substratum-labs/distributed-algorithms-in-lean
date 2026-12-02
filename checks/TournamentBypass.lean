import DistributedAlgorithms.MutualExclusion.TournamentBypass

open DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Tournament
open DistributedAlgorithms.IOA

example {h : Nat} (height : 2 ≤ h) (k : Nat) :
    ¬ BoundedBypass (machine h) (cyclicUsers h) k :=
  not_boundedBypass height k

example (k : Nat) :
    ∃ (r : Path (Config (cyclicUsers 2)) (Label (signature 2)))
      (xs : List (Label (signature 2) × Config (cyclicUsers 2))),
      r.IsExecution (closed (machine 2) (cyclicUsers 2)) ∧
      r.events = Word.ofList xs ∧
      TryingStep r 1 (0 : Leaf 2) ∧
      (k : ENat) < (bypasses r 1 (0 : Leaf 2) (3 : Leaf 2)).encard :=
  bypass_witness_four_leaves k

-- The four-leaf waiter is outside the peer's bottom match. At the root
-- the peer reads the same flag, now low relative to the level.
example : (0 : Leaf 2) ∉ opponents (3 : Leaf 2) 0 ∧
    (0 : Leaf 2) ∈ opponents (3 : Leaf 2) 1 ∧
    sample (0 : Leaf 2) 1 (1 : Fin 3) ∅ = {0} := by decide

-- With two leaves the waiter is an opponent immediately and its flag is high.
example : (0 : Leaf 1) ∈ opponents (1 : Leaf 1) 0 ∧
    sample (0 : Leaf 1) 0 (1 : Fin 2) ∅ = ∅ := by decide

#print axioms solo_cycle
#print axioms bypass_witness_finite
#print axioms not_boundedBypass
#print axioms bypass_witness_four_leaves
