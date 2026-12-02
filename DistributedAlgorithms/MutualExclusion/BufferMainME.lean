import DistributedAlgorithms.MutualExclusion.BufferMainME.Progress
import DistributedAlgorithms.MutualExclusion.BufferMainME.Bypass

/-! Lynch, *Distributed Algorithms*, §10.9.2, pp. 316–319, Theorem 10.42. -/

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

/-- BufferMainME solves mutual exclusion with cyclic users and weak
process-task fairness. After a waiting process takes a controlled trying
step, each distinct peer can pass it at most twice. The machine's only shared
variable is one atomic read-modify-write cell with exactly n + 10 values. -/
theorem theorem_10_42 (n : Nat) :
    Solves (machine n) ∧
    (∀ U, BoundedBypass (machine n) U 2) ∧
    @Fintype.card ((signature n).Value .cell) (instFintypeCellVal n) = n + 10 :=
  ⟨bufferMainME_solves, bufferMainME_boundedBypass, cellVal_card n⟩

#print axioms theorem_10_42

end DistributedAlgorithms.MutualExclusion.BufferMainME
