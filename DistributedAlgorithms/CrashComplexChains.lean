import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finsupp.BigOperators

/-! Finite augmented simplicial chains over the two-element field. -/
namespace DistributedAlgorithms.CrashComplexFillings

abbrev Chain (U : Type*) := Finset U →₀ ZMod 2
variable {U : Type*} [DecidableEq U]

noncomputable def cell (D : Finset U) : Chain U := Finsupp.single D 1

/-- Includes the summand indexed by the empty face for each singleton. -/
noncomputable def boundary : Chain U →ₗ[ZMod 2] Chain U :=
  Finsupp.linearCombination _ fun D => ∑ u ∈ D, cell (D.erase u)

noncomputable def cone (v : U) : Chain U →ₗ[ZMod 2] Chain U :=
  Finsupp.linearCombination _ fun D => if v ∈ D then 0 else cell (insert v D)

@[simp] theorem boundary_cell (D : Finset U) :
    boundary (cell D) = ∑ u ∈ D, cell (D.erase u) := by
  simp [boundary, cell]

@[simp] theorem cone_cell (v : U) (D : Finset U) :
    cone v (cell D) = if v ∈ D then 0 else cell (insert v D) := by
  simp [cone, cell]

omit [DecidableEq U] in
@[simp] theorem chain_add_self (x : Chain U) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private theorem bd_insert (D : Finset U) (v : U) (h : v ∉ D) :
    boundary (cell (insert v D)) = cell D + cone v (boundary (cell D)) := by
  rw [boundary_cell, Finset.sum_insert h, Finset.erase_insert h, boundary_cell, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have ne : v ≠ u := fun eq => h (eq ▸ hu)
  simp [Finset.erase_insert_of_ne ne, h, ne]

private theorem cone_twice (v : U) (x : Chain U) : cone v (cone v x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single D a =>
    have eq : Finsupp.single D a = a • cell D := by simp [cell, Finsupp.smul_single]
    by_cases h : v ∈ D <;> simp [eq, h]

private theorem cone_identity_cell (v : U) (D : Finset U) :
    boundary (cone v (cell D)) + cone v (boundary (cell D)) = cell D := by
  by_cases h : v ∈ D
  · let E := D.erase v
    have he : v ∉ E := Finset.notMem_erase _ _
    have eq : insert v E = D := Finset.insert_erase h
    rw [cone_cell, ite_eq_left h, map_zero, zero_add, ← eq, bd_insert E v he, map_add, cone_twice]
    simp [he]
  · rw [cone_cell, ite_eq_right h, bd_insert D v h, add_assoc, chain_add_self, add_zero]

theorem cone_identity (v : U) (x : Chain U) :
    boundary (cone v x) + cone v (boundary x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
  | single D a =>
    have eq : Finsupp.single D a = a • cell D := by simp [cell, Finsupp.smul_single]
    rw [eq, map_smul, map_smul, map_smul, map_smul, ← smul_add, cone_identity_cell]

theorem boundary_boundary (x : Chain U) : boundary (boundary x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single D a =>
    suffices h : boundary (boundary (cell D)) = 0 by
      have eq : Finsupp.single D a = a • cell D := by simp [cell, Finsupp.smul_single]
      simp only [eq, map_smul, h, smul_zero]
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D hv ih =>
      rw [bd_insert D v hv, map_add]
      have id := cone_identity v (boundary (cell D))
      rw [ih, map_zero, add_zero] at id
      rw [id, chain_add_self]

/-- Every cell of nonzero coefficient satisfies the stated predicate. -/
def On (x : Chain U) (P : Finset U → Prop) := ∀ D ∈ x.support, P D

omit [DecidableEq U] in
theorem On.mono {x : Chain U} {P Q : Finset U → Prop} (h : On x P)
    (f : ∀ D, P D → Q D) : On x Q := fun D hD => f D (h D hD)

/-- Augmentation makes a finite vertex chain a cycle exactly when it has
evenly many vertices. Each nonzero coefficient in the support is one. -/
theorem vertex_cycle_iff_even (x : Chain U) (h : On x (fun D => D.card = 1)) :
    boundary x = 0 ↔ Even x.support.card := by
  have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have eq : boundary x = ∑ _ ∈ x.support, cell (∅ : Finset U) := by
    apply Finset.sum_congr rfl
    intro D hd
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (h D hd)
    simp [one _ (Finsupp.mem_support_iff.mp hd)]
  rw [eq, Finset.sum_const, cell, Finsupp.smul_single]
  simpa using (ZMod.natCast_eq_zero_iff_even (n := x.support.card))

theorem On.add {x y : Chain U} {P} (hx : On x P) (hy : On y P) : On (x+y) P :=
  fun D h => (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx D) (hy D)

private theorem on_sum {ι : Type*} (I : Finset ι) (f : ι → Chain U) {P}
    (h : ∀ i ∈ I, On (f i) P) : On (∑ i ∈ I, f i) P := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [On]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

private theorem on_linear (f : Finset U → Chain U) (x : Chain U) {P}
    (h : ∀ D ∈ x.support, On (f D) P) : On (Finsupp.linearCombination _ f x) P := by
  apply on_sum
  intro D hD E hE
  exact h D hD E (Finsupp.support_smul hE)

omit [DecidableEq U] in
theorem on_cell (D : Finset U) {P : Finset U → Prop} (h : P D) : On (cell D) P := by
  simpa [On, cell] using h

theorem on_boundary (x : Chain U) {P : Finset U → Prop}
    (h : ∀ D ∈ x.support, ∀ u ∈ D, P (D.erase u)) : On (boundary x) P :=
  on_linear _ _ fun D hD => on_sum _ _ fun u hu => on_cell _ (h D hD u hu)

theorem on_cone (v : U) (x : Chain U) {P : Finset U → Prop}
    (h : ∀ D ∈ x.support, v ∉ D → P (insert v D)) : On (cone v x) P := by
  apply on_linear
  intro D hD
  by_cases hv : v ∈ D
  · simp [hv, On]
  · simpa [hv] using on_cell _ (h D hD hv)

end DistributedAlgorithms.CrashComplexFillings
