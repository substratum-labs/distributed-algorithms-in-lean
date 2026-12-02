import DistributedAlgorithms.MutualExclusion.QueueME

open DistributedAlgorithms.MutualExclusion QueueME

example {n : Nat} : Solves (machine n) ∧ ∀ U, BoundedBypass (machine n) U 1 :=
  theorem_10_39

example : Reachable (machine 2) (cyclicUsers 2) witness_s5 :=
  ⟨_, _, witness_execution⟩

#print axioms theorem_10_39
#print axioms queueME_fifo
#print axioms queueME_individualExitService
#print axioms witness_execution
#print axioms witness_summary
