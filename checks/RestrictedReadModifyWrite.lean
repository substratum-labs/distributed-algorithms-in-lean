import DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite

namespace DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite.Checks

open ReadModifyWriteAgreement (rmw)

variable {V : Type} (v₀ old u : V)

-- Each invocation accepts the same complete result as its particular RMW function.
example [DecidableEq V] (e r : V) :
    (compareAndSwap v₀).apply (e, r) old =
      (rmw V v₀).apply (fun x => if x = e then r else x) old := rfl
example : (swap v₀).apply u old = (rmw V v₀).apply (fun _ => u) old := rfl
example (one : V) : (testAndSet v₀ one).apply () old = (rmw V v₀).apply (fun _ => one) old := rfl
example (add : V → V → V) :
    (fetchAndAdd v₀ add).apply u old = (rmw V v₀).apply (fun x => add x u) old := rfl

example [DecidableEq V] : (compareAndSwap v₀).initial = v₀ := rfl
example : (swap v₀).initial = v₀ := rfl
example (one : V) : (testAndSet v₀ one).initial = v₀ := rfl
example (add : V → V → V) : (fetchAndAdd v₀ add).initial = v₀ := rfl

-- Keep the invocation fixed. On a miss all three of old, expected and replacement differ.
private def cas49 (x : Nat) : Nat × Nat :=
  (compareAndSwap 0).apply ((4, 9) : Nat × Nat) x

example : cas49 4 = (4, 9) := rfl
example : cas49 7 = (7, 7) := rfl
example : (swap (0 : Nat)).apply (9 : Nat) (7 : Nat) = ((7, 9) : Nat × Nat) := rfl
example : (testAndSet false true).apply () false = (false, true) := rfl
example : (testAndSet false true).apply () true = (true, true) := rfl
example : (fetchAndAdd "" String.append).apply "b" "a" = ("a", "ab") := rfl
example : (fetchAndAdd "" String.append).apply "b" "a" ≠ ("a", "ba") := by
  change ("a", "ab") ≠ ("a", "ba")
  decide

#print axioms restrict_initial
#print axioms restrict_apply
#print axioms compareAndSwap_apply
#print axioms swap_apply
#print axioms testAndSet_apply
#print axioms fetchAndAdd_apply

end DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite.Checks
