import DistributedAlgorithms.InputCarrierFillings
import DistributedAlgorithms.SetAgreementDecisions
import Mathlib.Data.Finsupp.Multiset

/-! # Compatible augmented chains over the input simplex

The palette filling theorem supplies each next chain after its entire boundary
has been fixed. Extending the already chosen values linearly transports the
double-boundary identity, including the empty face in the boundary of a vertex.
-/

namespace DistributedAlgorithms.SetAgreementLowerBound

open CrashComplexFillings
open InputCarrierFillings IteratedCrashOverlap

variable {I U : Type*} [DecidableEq I] [DecidableEq U]

/-- The boundary equations hold on every face constructed so far. In
particular the empty palette face maps to the augmented empty cell. -/
private structure Skeleton (P : Finset I → Finset U → Prop) (d : Nat) where
  chain : Finset I → Chain U
  empty : chain ∅ = cell ∅
  supported : ∀ A, A.card ≤ d → On (chain A)
    (fun C => C.card = A.card ∧ (A.Nonempty → P A C))
  commutes : ∀ A, A.card ≤ d → boundary (chain A) = ∑ a ∈ A, chain (A.erase a)

private theorem facet_cycle {P : Finset I → Finset U → Prop} {d : Nat}
    (K : Skeleton P d) (A : Finset I) (size : A.card = d+1) :
    boundary (∑ a ∈ A, K.chain (A.erase a)) = 0 := by
  let F := Finsupp.linearCombination (ZMod 2) K.chain
  have basis (B : Finset I) : F (cell B) = K.chain B := by simp [F, cell]
  calc
    _ = ∑ a ∈ A, F (boundary (cell (A.erase a))) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [K.commutes _ (by simp [Finset.card_erase_of_mem ha, size]), boundary_cell, map_sum]
      simp only [basis]
    _ = F (boundary (boundary (cell A))) := by rw [boundary_cell A, map_sum, map_sum]
    _ = 0 := by rw [boundary_boundary, map_zero]

private theorem skeleton_exists (P : Finset I → Finset U → Prop)
    (emptyCell : ∀ A, A.Nonempty → P A ∅)
    (mono : ∀ {A B C}, A ⊆ B → P A C → P B C)
    (fill : ∀ A, A.Nonempty → Fills (P A) (A.card-1)) (d : Nat) :
    Nonempty (Skeleton P d) := by
  classical
  induction d with
  | zero =>
    refine ⟨⟨fun _ => cell ∅, rfl, ?_, ?_⟩⟩
    · intro A h
      obtain rfl := Finset.card_eq_zero.mp (by omega : A.card = 0)
      exact on_cell _ (by simp)
    · intro A h
      obtain rfl := Finset.card_eq_zero.mp (by omega : A.card = 0)
      simp
  | succ d ih =>
    obtain ⟨K⟩ := ih
    have next (A : Finset I) (size : A.card = d+1) : ∃ w : Chain U,
        On w (fun C => C.card = d+1 ∧ P A C) ∧ boundary w = ∑ a ∈ A, K.chain (A.erase a) := by
      have inhabited := Finset.card_pos.mp (show 0 < A.card by omega)
      have fills : Fills (P A) d := by simpa [size] using fill A inhabited
      apply fills _ _ (facet_cycle K A size)
      intro C hC
      obtain ⟨a, ha, mem⟩ := Finsupp.mem_support_finsetSum _ hC
      have facetSize : (A.erase a).card = d := by simp [Finset.card_erase_of_mem ha, size]
      obtain ⟨dim, old⟩ := K.supported _ facetSize.le C mem
      refine ⟨dim.trans facetSize, ?_⟩
      rcases (A.erase a).eq_empty_or_nonempty with empty | ne
      · have : C = ∅ := Finset.card_eq_zero.mp (by simpa [empty] using dim)
        exact this ▸ emptyCell A inhabited
      · exact mono (Finset.erase_subset ..) (old ne)
    let chains (A : Finset I) := if h : A.card = d+1 then (next A h).choose else K.chain A
    have old (A : Finset I) (small : A.card ≤ d) : chains A = K.chain A := by
      simp [chains, show A.card ≠ d+1 by omega]
    refine ⟨⟨chains, (old ∅ (by simp)).trans K.empty, ?_, ?_⟩⟩
    · intro A h
      by_cases size : A.card = d+1
      · simp only [chains, dite_eq_left size]
        exact (next A size).choose_spec.1.mono fun _ hc => ⟨hc.1.trans size.symm, fun _ => hc.2⟩
      · have small : A.card ≤ d := by omega
        rw [old _ small]
        exact K.supported _ small
    · intro A h
      have facets : (∑ a ∈ A, chains (A.erase a)) = ∑ a ∈ A, K.chain (A.erase a) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact old _ (by rw [Finset.card_erase_of_mem ha]; omega)
      rw [facets]
      by_cases size : A.card = d+1
      · simp only [chains, dite_eq_left size]
        exact (next A size).choose_spec.2
      · have small : A.card ≤ d := by omega
        rw [old _ small, K.commutes _ small]

section Multiplicities

variable {α : Type*} [DecidableEq α]

/-- Take the floor half of each multiplicity. -/
private noncomputable def halfCounts (m : Multiset α) : Multiset α :=
  Finsupp.toMultiset (m.toFinsupp.mapRange (· / 2) rfl)

/-- Add the opposite side's pairs to each multiset. Equal parity then
gives an equality of natural multiplicities at every face. -/
theorem incidence_of_parity (l r : Multiset α)
    (h : ∀ a, (l.count a : ZMod 2) = (r.count a : ZMod 2)) :
    ∃ L R : Multiset α, l + (L + L) = r + (R + R) := by
  refine ⟨halfCounts r, halfCounts l, Multiset.ext.mpr fun a => ?_⟩
  have parity := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp (h a)
  simp only [Multiset.count_add, halfCounts, Finsupp.count_toMultiset, Finsupp.mapRange_apply,
    Multiset.toFinsupp_apply]
  omega

private noncomputable def reduceCells : Multiset (Finset U) →+ Chain U where
  toFun m := (m.map cell).sum
  map_zero' := by simp
  map_add' _ _ := by simp

private theorem reduce_count (m : Multiset (Finset U)) (D : Finset U) :
    reduceCells m D = (m.count D : ZMod 2) := by
  induction m using Multiset.induction_on with
  | empty => simp [reduceCells]
  | cons C m ih =>
    rw [← Multiset.singleton_add, map_add, Finsupp.add_apply, ih, Multiset.count_add, Nat.cast_add]
    congr 1
    change (({C} : Multiset _).map cell).sum D = _
    by_cases h : C = D <;> simp [cell, h, Ne.symm]

private theorem reduce_support (x : Chain U) : reduceCells x.support.val = x := by
  ext D
  rw [reduce_count, Multiset.count_eq_of_nodup x.support.nodup]
  by_cases h : x D = 0
  · simp [Finsupp.mem_support_iff, h]
  · have one : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    simp [Finsupp.mem_support_iff, one _ h]

private theorem reduce_boundary (x : Chain U) :
    reduceCells (SetAgreementDecisions.boundary x.support) = boundary x := by
  have expand : x = ∑ C ∈ x.support, cell C := (reduce_support x).symm
  conv_rhs => rw [expand, map_sum]
  rw [SetAgreementDecisions.boundary, map_sum]
  apply Finset.sum_congr rfl
  intro C _
  rw [boundary_cell]
  change ((C.val.map C.erase).map cell).sum = _
  rw [Multiset.map_map]
  rfl

end Multiplicities

/-- At positive depth, the floor-budget carriers support a family with
integer incidence witnesses, odd augmentation, and one whole path and
complete palette assignment for each cell. -/
theorem palette_face_chains {n f k : Nat} {V : Type*} [DecidableEq V] (labels : Fin (k+1) ↪ V)
    (hk : 0 < k) (positive : 0 < f/k) (room : f+k+1 ≤ n) :
    let bs := List.replicate (f/k) k
    ∃ K : SetAgreementDecisions.FaceChains (Fin (k+1)) (Fin n × History n bs V),
      ∀ A, A.Nonempty → ∀ C ∈ K.cells A, paletteCarrier bs (A.map labels) C := by
  classical
  let bs := List.replicate (f/k) k
  let P (A : Finset (Fin (k+1))) := paletteCarrier (n := n) bs (A.map labels)
  have emptyCell (A) (ha : A.Nonempty) : P A ∅ := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨fun _ => labels i, fun _ => Finset.mem_map_of_mem _ hi, pathSupported_empty _ _⟩
  have fits (A : Finset (Fin (k+1))) : A.card ≤ k+1 := by simpa using A.card_le_univ
  obtain ⟨K⟩ := skeleton_exists P emptyCell
    (fun sub => paletteCarrier_mono (Finset.map_subset_map.mpr sub))
    (fun A ne => fills_palette_floor (A.map labels) ne.map hk positive (by have := fits A; omega) room)
    (k+1)
  refine ⟨{ cells := fun A => (K.chain A).support
            dimension := fun A _ C hC => (K.supported A (fits A) C hC).1
            augmentation := ?_
            incidence := ?_ }, fun A ne C hC => (K.supported A (fits A) C hC).2 ne⟩
  · intro a
    have eq : boundary (K.chain {a}) = cell ∅ := by simpa [K.empty] using K.commutes {a} (fits _)
    have nonzero : boundary (K.chain {a}) ≠ 0 := by simp [eq, cell]
    have odd := (vertex_cycle_iff_even _ ((K.supported {a} (fits _)).mono
      (fun C h => by simpa using h.1))).not.mp nonzero
    rw [Nat.even_iff] at odd
    omega
  · intro A _
    apply incidence_of_parity
    intro D
    rw [← reduce_count, ← reduce_count, reduce_boundary, map_sum, K.commutes A (fits A)]
    simp only [reduce_support]

end DistributedAlgorithms.SetAgreementLowerBound
