import DistributedAlgorithms.ResourceAllocation.RightLeftDPTiming

open DistributedAlgorithms.ResourceAllocation
open DistributedAlgorithms.ResourceAllocation.RightLeftDP
open DistributedAlgorithms.MutualExclusion hiding Solves
open DistributedAlgorithms.IOA
open scoped NNReal

example : RestrictedAccess (dpNeeds 2) (machine 2) := restrictedAccess 2
example : firstFork (0 : Fin 2) = 0 ∧ firstFork (1 : Fin 2) = 0 := by decide
example : secondFork (0 : Fin 2) = 1 ∧ secondFork (1 : Fin 2) = 1 := by decide
example : firstFork (3 : Fin 4) = firstFork (0 : Fin 4) := by decide
example :
    let q := ForkQueue.two (0 : Fin 2) 1
    (q.enqueue 0).head = some 0 ∧ (q.dequeue.enqueue 0).head = some 1 := by decide
example (U : Collection (sig 2)) : Exclusion (needsExclusion (dpNeeds 2)) (machine 2) U :=
  exclusion (by decide) U

example {n : Nat} (hn : 2 ≤ n) (even : 2 ∣ n) :
    Solves (needsExclusion (dpNeeds n)) (machine n) ∧
    HasIndependentProgress (dpNeeds n) (machine n) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)),
      ProcessTasks P → LockoutFree P) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)) (ℓ c : Duration),
      TryingTimeBound P ℓ c (3 * c.val + 18 * ℓ.val)) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)) (ℓ : Duration),
      ExitTimeBound P ℓ (3 * ℓ.val)) :=
  theorem_11_4 hn even

#check same_category_at_fork
#check Invariant.queue_toList_spec
#check waiter_persists_or_promoted
#check lemma_11_3
#check theorem_11_4

#print axioms RightLeftDP.wellFormed
#print axioms RightLeftDP.exclusion
#print axioms RightLeftDP.independentProgress
#print axioms RightLeftDP.lemma_11_3
#print axioms RightLeftDP.theorem_11_4
