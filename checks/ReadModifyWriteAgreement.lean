import DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement

namespace DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement.Checks

open AtomicFirstAgreement (State receive)
open IOA

-- Arbitrary functions are legal, including ones with no fixed point.
example {X : Type} (x₀ x : X) (h : X → X) : (rmw X x₀).apply h x = (x, h x) := rfl
example : (rmw Bool true).initial = true ∧ (rmw Bool true).apply Bool.not false = (false, true) :=
  ⟨rfl, rfl⟩
example : ((rmw Bool true).apply Bool.not false).1 ≠ true := Bool.noConfusion

-- Even a proposal whose payload is none can occupy the cell.
example : ((rmw (Option (Option Nat)) none).apply (offer (some none)) none) =
    (none, some none) := rfl
example : (afterReturn ⟨.access, some (some 3), none⟩ (some none)).output =
    some (none : Option Nat) := rfl

private def pending : State 2 Nat := receive (receive (receive start 0 4) 1 7) 0 9
private def first : State 2 Nat :=
  ⟨some 9, Function.update pending.proc 0 ⟨.decide, some 9, some 9⟩⟩
private def second : State 2 Nat :=
  ⟨some 9, Function.update first.proc 1 ⟨.decide, some 7, some 9⟩⟩

-- Process 0 replaces 4 by 9 before either access. Process 1 keeps its own
-- proposal 7 and saves the occupied cell's 9 as its decision value.
theorem two_accesses : InitialExecution system start
    [.init 0 4, .init 1 7, .init 0 9, .access 0, .access 1] second := by
  have one : Access pending 0 first :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩
  have two : Access first 1 second :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩
  refine ⟨rfl, .cons (t := receive start 0 4) rfl ?_⟩
  exact .cons (t := receive (receive start 0 4) 1 7) rfl <| .cons (t := pending) rfl <|
    .cons one <| .cons two (.nil _)

example : ((rmw (Option Nat) none).apply (accessRule (pending.proc 0).input).invocation pending.x) =
    (none, some 9) := rfl
example : ¬ (accessRule (some 4)).ready (pending.proc 0) :=
  fun h => (by decide : some 9 ≠ some 4) h.2
example : ¬ (accessRule (some 7)).outcome (first.proc 1) first.x
    ⟨.decide, some 7, some 7⟩ (some 7) :=
  fun h => (by decide : some 7 ≠ some 9) h.2
example : ¬ (accessRule (some 7)).outcome (first.proc 1) first.x
    ⟨.decide, some 7, some 7⟩ (some 9) :=
  fun h => (by decide : some 7 ≠ some 9) (congrArg AtomicFirstAgreement.Local.output h.1)
example : ¬ Access pending 0 second :=
  fun h => (by decide : AtomicFirstAgreement.Phase.decide ≠ .access)
    (congrArg AtomicFirstAgreement.Local.phase (h.2.2 1 (by decide)))
example : system.step second (.decide 1 9) (AtomicFirstAgreement.finish second 1) := ⟨rfl, rfl, rfl⟩
example (t : State 2 Nat) : ¬ system.step second (.decide 1 7) t :=
  fun h => (by decide : some 9 ≠ some 7) h.2.1

#print axioms AtomicFirstAgreement.ready_input
#print axioms access_iff
#print axioms step_iff
#print axioms system_eq
#print axioms trace_iff
#print axioms fair_trace_iff
#print axioms trace_safety
#print axioms fair_satisfies
#print axioms two_accesses

end DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement.Checks
