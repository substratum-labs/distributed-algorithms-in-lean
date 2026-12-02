import DistributedAlgorithms.MutualExclusion.TrivialME
import DistributedAlgorithms.MutualExclusion.ValueLowerBound

open DistributedAlgorithms
open MutualExclusion MutualExclusion.RegisterCount SharedMemory.LocalReplay

example {n k : Nat} {M : Signature n} (x : M.Var)
    [Fintype (M.Value x)] (one : ∀ y : M.Var, y = x)
    (A : Machine M) (sol : Solves A) (bound : BoundedBypass A (cyclic M) k) :
    n ≤ Fintype.card (M.Value x) :=
  ValueLowerBound.theorem_10_41 x one sol bound

-- Test-and-set still solves basic mutual exclusion for three processes.
example : Solves (TrivialME.machine 3) := TrivialME.theorem_10_38

-- The same machine cannot have a uniform per-peer bypass bound.
example (k : Nat) :
    ¬ BoundedBypass (TrivialME.machine 3) (cyclic (TrivialME.signature 3)) k := by
  intro bound
  let x : (TrivialME.signature 3).Var := TrivialME.SharedVar.bit
  let _ : Fintype ((TrivialME.signature 3).Value x) :=
    inferInstanceAs (Fintype Bool)
  have one (y : (TrivialME.signature 3).Var) : y = x := by
    change TrivialME.SharedVar at y
    cases y
    rfl
  have cells := ValueLowerBound.theorem_10_41 x one
    TrivialME.theorem_10_38 bound
  change 3 ≤ Fintype.card Bool at cells
  simp at cells

#print axioms ValueLowerBound.theorem_10_41
