import DistributedAlgorithms.HSElection

open DistributedAlgorithms.HS

-- The deadline is over observable announcements of the executable protocol.
example {n : Nat} [NeZero n] (ids : Fin n → Nat) (distinct : Function.Injective ids)
    (m : Fin n) (maximum : ∀ i, ids i ≤ ids m) :
    ∃ t ≤ 5 * n, ((execute ids t).nodes m).announced = true :=
  maximum_announces_by_linear_deadline ids distinct m maximum

private def orderedIds {n : Nat} (i : Fin n) : Nat := i.val

-- These exact boundary observations include coincident ports and a non-power of two.
example : ((execute (@orderedIds 1) 1).nodes 0).announced = true := by decide
example : ((execute (@orderedIds 2) 4).nodes 1).announced = true := by decide
example : ((execute (@orderedIds 3) 9).nodes 2).announced = true := by decide

#print axioms DistributedAlgorithms.HS.maximum_announces_by_covering_phase
#print axioms DistributedAlgorithms.HS.maximum_announces_by_linear_deadline
