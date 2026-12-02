import DistributedAlgorithms.SharedMemory.SplitRegisterAgreement

/-! Lynch, *Distributed Algorithms* (1996), §9.4, pp. 249–250.
Composition of compatible variable types and the two registers of Example 9.4.5. -/
namespace DistributedAlgorithms.SharedMemory.VariableTypeComposition

open SplitRegisterAgreement (VariableType register)

variable {I : Type} (T : I → VariableType)

/-- Tagging both alphabets realizes disjoint unions. An access only compares
indices for equality, so the construction applies in particular to countable I. -/
noncomputable def compose : VariableType := by
  classical
  exact {
    Value := (i : I) → (T i).Value
    initial := fun i => (T i).initial
    Invocation := (i : I) × (T i).Invocation
    Response := (i : I) × (T i).Response
    apply := fun ⟨i, a⟩ s =>
      let result := (T i).apply a (s i)
      (⟨i, result.1⟩, Function.update s i result.2) }

theorem compose_initial (i : I) : (compose T).initial i = (T i).initial := rfl

/-- Every tagged invocation belongs to exactly one component alphabet. -/
theorem unique_owner (op : (compose T).Invocation) :
    ∃! i, ∃ a : (T i).Invocation, op = ⟨i, a⟩ := by
  exact ⟨op.1, ⟨op.2, rfl⟩, fun _ ⟨_, h⟩ => (congrArg Sigma.fst h).symm⟩

/-- A proposed response and whole post-state are correct exactly when the
selected component supplies the local result and every other value is preserved. -/
theorem apply_eq_iff (op : (compose T).Invocation) (s : (compose T).Value)
    (r : (compose T).Response) (t : (compose T).Value) :
    (compose T).apply op s = (r, t) ↔
      r = ⟨op.1, ((T op.1).apply op.2 (s op.1)).1⟩ ∧
      t op.1 = ((T op.1).apply op.2 (s op.1)).2 ∧
      ∀ j, j ≠ op.1 → t j = s j := by
  classical
  cases op with
  | mk i a =>
    change (_, Function.update s i _) = (r, t) ↔ _
    constructor
    · intro h
      exact ⟨(congrArg Prod.fst h).symm, Function.eq_update_iff.mp (congrArg Prod.snd h).symm⟩
    · rintro ⟨hr, hi, hj⟩
      exact Prod.ext hr.symm (Function.eq_update_iff.mpr ⟨hi, hj⟩).symm

inductive Name where
  | x | y

variable {X Y : Type} (x₀ : X) (y₀ : Y)

def components : Name → VariableType
  | .x => register X x₀
  | .y => register Y y₀

noncomputable def twoRegisters : VariableType := compose (components x₀ y₀)

/-- Write a dependent two-coordinate state in the order (x, y). -/
def pairState (x : X) (y : Y) : (twoRegisters x₀ y₀).Value
  | .x => x
  | .y => y

theorem twoRegisters_initial : (twoRegisters x₀ y₀).initial = pairState x₀ y₀ x₀ y₀ := by
  funext i
  exact (compose_initial (components x₀ y₀) i).trans (by cases i <;> rfl)

variable (s : (twoRegisters x₀ y₀).Value)

theorem read_x : (twoRegisters x₀ y₀).apply ⟨.x, .read⟩ s = (⟨.x, .value (s .x)⟩, s) :=
  (apply_eq_iff (components x₀ y₀) _ _ _ _).2 ⟨rfl, rfl, fun _ _ => rfl⟩

theorem read_y : (twoRegisters x₀ y₀).apply ⟨.y, .read⟩ s = (⟨.y, .value (s .y)⟩, s) :=
  (apply_eq_iff (components x₀ y₀) _ _ _ _).2 ⟨rfl, rfl, fun _ _ => rfl⟩

theorem write_x (v : X) : (twoRegisters x₀ y₀).apply ⟨.x, .write v⟩ s =
    (⟨.x, .ack⟩, pairState x₀ y₀ v (s .y)) := by
  refine (apply_eq_iff (components x₀ y₀) _ _ _ _).2 ⟨rfl, rfl, ?_⟩
  intro j h
  cases j with
  | x => exact (h rfl).elim
  | y => rfl

theorem write_y (v : Y) : (twoRegisters x₀ y₀).apply ⟨.y, .write v⟩ s =
    (⟨.y, .ack⟩, pairState x₀ y₀ (s .x) v) := by
  refine (apply_eq_iff (components x₀ y₀) _ _ _ _).2 ⟨rfl, rfl, ?_⟩
  intro j h
  cases j with
  | x => rfl
  | y => exact (h rfl).elim

/-- Even when both writes carry the same value, their responses identify
different registers. -/
theorem write_responses_ne (u₀ v₀ v : X) (t : (twoRegisters u₀ v₀).Value) :
    ((twoRegisters u₀ v₀).apply ⟨.x, .write v⟩ t).1 ≠
      ((twoRegisters u₀ v₀).apply ⟨.y, .write v⟩ t).1 := by
  rw [write_x, write_y]
  intro h
  exact Name.noConfusion (congrArg Sigma.fst h)

end DistributedAlgorithms.SharedMemory.VariableTypeComposition
