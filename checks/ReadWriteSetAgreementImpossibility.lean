import DistributedAlgorithms.SharedMemory.ReadWriteSetAgreementImpossibility

open DistributedAlgorithms.SharedMemory
open ReadWriteSetAgreementImpossibility

#check theorem_12_13
#print axioms theorem_12_13

/-- For a binary palette, the obstruction already applies with one failure. -/
example {n : Nat} {Addr Val Local : Type} [DecidableEq Addr]
    (P : ReadWriteWaitFree.Program n Addr Val Local Bool) (population : 1 < n) :
    ¬ ReadWriteSetAgreement.Solves P (by decide : 0 < 1) := by
  let labels : Fin 2 ↪ Bool :=
    ⟨fun i => i.val = 1, by decide⟩
  exact theorem_12_13 P (by decide) population labels

/-- The minimal population holds for arbitrary positive fault bounds. -/
example {k : Nat} {Addr Val Local V : Type} [DecidableEq Addr] [Inhabited V]
    (P : ReadWriteWaitFree.Program (k + 1) Addr Val Local V) (positive : 0 < k)
    (labels : Fin (k + 1) ↪ V) : ¬ ReadWriteSetAgreement.Solves P positive :=
  theorem_12_13 P positive (Nat.lt_succ_self k) labels

/-- The general statement also applies above the minimal population. -/
example {k : Nat} {Addr Val Local V : Type} [DecidableEq Addr] [Inhabited V]
    (P : ReadWriteWaitFree.Program (k + 2) Addr Val Local V) (positive : 0 < k)
    (labels : Fin (k + 1) ↪ V) : ¬ ReadWriteSetAgreement.Solves P positive :=
  theorem_12_13 P positive (by omega) labels
