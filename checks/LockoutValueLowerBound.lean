import DistributedAlgorithms.MutualExclusion.LockoutValueLowerBound
import DistributedAlgorithms.MutualExclusion.TrivialME

open DistributedAlgorithms
open IOA MutualExclusion SharedMemory.LocalReplay

example {n k : Nat} {M : Signature n} {A : Machine M} {x : M.Var}
    (sol : Solves A) (one : ∀ y : M.Var, y = x)
    (lockout : ∀ U (P : TaskPartition (closed A U)), ProcessTasks P → LockoutFree P)
    (hk : 2 ≤ k) (hn : k * (k - 1) / 2 + 1 ≤ n) :
    (k : ENat) ≤ (globalReachableCellValues A x).encard :=
  theorem_10_44 sol one lockout hk hn

private theorem bool_value_bound (s : Set Bool) : s.encard ≤ 2 := by
  calc
    s.encard ≤ (Set.univ : Set Bool).encard := Set.encard_mono (Set.subset_univ s)
    _ = 2 := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool]; rfl

-- Four users meet the three-value threshold. TrivialME still solves basic mutual exclusion.
example : Solves (TrivialME.machine 4) := TrivialME.theorem_10_38

example :
    ¬ (∀ U (P : TaskPartition (closed (TrivialME.machine 4) U)),
      ProcessTasks P → LockoutFree P) := by
  intro lockout
  let x : (TrivialME.signature 4).Var := TrivialME.SharedVar.bit
  have one (y : (TrivialME.signature 4).Var) : y = x := by
    change TrivialME.SharedVar at y
    cases y
    rfl
  have lower := theorem_10_44 (k := 3) TrivialME.theorem_10_38 one lockout
    (by decide) (by decide)
  have upper : (globalReachableCellValues (TrivialME.machine 4) x).encard ≤ 2 :=
    bool_value_bound _
  exact (by decide : ¬ (3 : ENat) ≤ 2) (lower.trans upper)

#print axioms IOA.Path.concatBlocks_exists
#print axioms exists_waiter_value_recurrence
#print axioms OrderedValueCuts.exists_collision
#print axioms splice_round
#print axioms exists_fair_starvation_from_cuts
#print axioms reachableCellValues_encard_ge
#print axioms theorem_10_44
