import DistributedAlgorithms.SharedMemory.BGSnapshotReduction
import DistributedAlgorithms.SharedMemory.ReadWriteSnapshotReplay

/-!
# The read/write set agreement lower bound

Lynch, *Distributed Algorithms*, §12.5, Theorem 12.13 and Exercise 12.12.
The population reduction uses the atomic-snapshot simulation of Borowsky,
Gafni, Lynch and Rajsbaum. At the minimal population the proof uses the
weakly synchronous schedules of Saks and Zaharoglou.
-/
namespace DistributedAlgorithms.SharedMemory.ReadWriteSetAgreementImpossibility

open ReadWriteWaitFree (Program)

/-- For positive `k`, more than `k` processes and at least `k+1` input values,
atomic multi-writer, multi-reader read/write registers cannot solve `k`-agreement
with `k` stopping failures. Safety is required on ordinary legal traces and
termination on fair traces under the stopping bound. -/
theorem theorem_12_13 {n k : Nat} {Addr Val Local V : Type} [DecidableEq Addr] [Inhabited V]
    (P : Program n Addr Val Local V) (positive : 0 < k) (population : k < n)
    (labels : Fin (k + 1) ↪ V) :
    ¬ ReadWriteSetAgreement.Solves P positive := by
  intro solution
  have hn : 0 < n := Nat.zero_lt_of_lt population
  have source := ReadWriteSetAgreement.schedule_contract P positive solution
  have snapshot := ReadWriteToSnapshot.compiled_snapshotSolution P hn source
  have reduced := BGSnapshotSimulation.bg_snapshot_reduction (ReadWriteToSnapshot.compileProgram P)
    hn population (ReadWriteToSnapshot.compileProgram_op_ne_noop P) snapshot
  exact SnapshotToWeaklySynchronous.snapshot_minimal_kAgreement_impossible _ labels reduced

end DistributedAlgorithms.SharedMemory.ReadWriteSetAgreementImpossibility
