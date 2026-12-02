import DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement

/-! Lynch, *Distributed Algorithms* (1996), §9.4, Example 9.4.3, pp. 248–249.
Each invocation selects an endofunction for one atomic read-modify-write access. -/
namespace DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite

open SplitRegisterAgreement (VariableType)
open ReadModifyWriteAgreement (rmw)

variable {V I : Type}

/-- Give the general cell a restricted invocation type. Both components of
the result come from applying the selected function through the RMW interface. -/
def restrict (v₀ : V) (update : I → V → V) : VariableType :=
  { rmw V v₀ with
    Invocation := I
    apply := fun i => (rmw V v₀).apply (update i) }

theorem restrict_initial (v₀ : V) (update : I → V → V) :
    (restrict v₀ update).initial = v₀ := rfl

theorem restrict_apply (v₀ : V) (update : I → V → V) (i : I) (old : V) :
    (restrict v₀ update).apply i old = (rmw V v₀).apply (update i) old := rfl

/-- Invoke CAS with an expected value and its proposed replacement. -/
def compareAndSwap [DecidableEq V] (v₀ : V) : VariableType :=
  restrict v₀ fun (args : V × V) old => if old = args.1 then args.2 else old

theorem compareAndSwap_apply [DecidableEq V] (v₀ old expected replacement : V) :
    (compareAndSwap v₀).apply (expected, replacement) old =
      (old, if old = expected then replacement else old) := rfl

/-- The argument selects a constant function on the cell. -/
def swap (v₀ : V) : VariableType :=
  restrict v₀ fun (u : V) _ => u

theorem swap_apply (v₀ old u : V) : (swap v₀).apply u old = (old, u) := rfl

/-- The sole invocation installs the distinguished value designated as one. -/
def testAndSet (v₀ one : V) : VariableType :=
  restrict v₀ fun (_ : Unit) _ => one

theorem testAndSet_apply (v₀ one old : V) :
    (testAndSet v₀ one).apply () old = (old, one) := rfl

/-- Fix the right operand when selecting the invocation. -/
def fetchAndAdd (v₀ : V) (add : V → V → V) : VariableType :=
  restrict v₀ fun u old => add old u

theorem fetchAndAdd_apply (v₀ : V) (add : V → V → V) (old u : V) :
    (fetchAndAdd v₀ add).apply u old = (old, add old u) := rfl

end DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite
