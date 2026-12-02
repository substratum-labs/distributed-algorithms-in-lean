import DistributedAlgorithms.CrashComplexChains

/-! Attach a simplex along covered ridges. The boundary of the part cut
from the incoming cycle lies on the overlap, even in augmented degree −1. -/
namespace DistributedAlgorithms.CrashComplexFillings
variable {U : Type*} [DecidableEq U]

/-- The new part can be coned away without leaving the old complex on its boundary. -/
private theorem overlap_apex (E : Finset U → Prop)
    (down : ∀ {D T}, D ⊆ T → E T → E D)
    (B : Finset U) {s : Nat} (room : s < B.card)
    (cover : ∀ D ⊆ B, E D → E B ∨ ∃ u ∈ B, u ∉ D ∧ E (B.erase u)) :
    ∃ v ∈ B, ∀ D ⊆ B, D.card < s → E D → E (insert v D) := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  by_cases full : E B
  · exact ⟨v, hv, fun _ sub _ _ => down (Finset.insert_subset hv sub) full⟩
  by_cases missing : ∃ w ∈ B, ¬ E (B.erase w)
  · obtain ⟨w, hw, absent⟩ := missing
    refine ⟨w, hw, fun D sub _ old => ?_⟩
    -- Every covered ridge contains the vertex opposite a missing ridge.
    obtain ⟨u, _, missed, ridge⟩ := (cover D sub old).resolve_left full
    have ne : w ≠ u := fun eq => absent (eq ▸ ridge)
    exact down (Finset.insert_subset (Finset.mem_erase.mpr ⟨ne, hw⟩)
      (Finset.subset_erase.mpr ⟨sub, missed⟩)) ridge
  · push Not at missing
    refine ⟨v, hv, fun D sub small _ => ?_⟩
    -- With every ridge available, the coned cell still omits a vertex of B.
    have size := Finset.card_insert_le v D
    have notSub : ¬ B ⊆ insert v D := fun h => by
      have := Finset.card_le_card h
      omega
    obtain ⟨u, hu, missed⟩ := Finset.not_subset.mp notSub
    exact down (Finset.subset_erase.mpr ⟨Finset.insert_subset hv sub, missed⟩) (missing u hu)

/-- All homogeneous cycles of s-vertex cells bound inside the same carrier. -/
def Fills (P : Finset U → Prop) (s : Nat) : Prop :=
  ∀ z : Chain U, On z (fun D => D.card = s ∧ P D) → boundary z = 0 →
    ∃ w : Chain U, On w (fun D => D.card = s+1 ∧ P D) ∧ boundary w = z

/-- Cone the new part y. The equation ∂cone y = y + cone ∂y
leaves a homologous cycle in the old complex. -/
theorem attach_simplex {E : Finset U → Prop} (down : ∀ {D T}, D ⊆ T → E T → E D)
    {B : Finset U} {s : Nat} (pos : 0 < s) (room : s < B.card)
    (cover : ∀ D ⊆ B, E D → E B ∨ ∃ u ∈ B, u ∉ D ∧ E (B.erase u))
    (earlier : Fills E s) : Fills (fun D => E D ∨ D ⊆ B) s := by
  classical
  obtain ⟨v, hv, apex⟩ := overlap_apex E down B room cover
  intro z hz cycle
  let x := z.filter E
  let y := z.filter (¬ E ·)
  have split : x + y = z := Finsupp.filter_add_filter_not z E
  have hx : On x (fun D => D.card = s ∧ E D) := by
    intro D hd
    obtain ⟨mem, old⟩ := Finset.mem_filter.mp hd
    exact ⟨(hz D mem).1, old⟩
  have hy : On y (fun D => D.card = s ∧ D ⊆ B) := by
    intro D hd
    obtain ⟨mem, new⟩ := Finset.mem_filter.mp hd
    exact ⟨(hz D mem).1, (hz D mem).2.resolve_left new⟩
  have same : boundary y = boundary x := by
    have h : boundary x + boundary y = 0 := by rw [← map_add, split, cycle]
    calc boundary y = (boundary x + boundary x) + boundary y := by simp
         _ = boundary x := by rw [add_assoc, h, add_zero]
  have oldBd : On (boundary y) E := by
    rw [same]
    exact on_boundary x fun D hD u _ => down (Finset.erase_subset u D) (hx D hD).2
  have newBd : On (boundary y) (fun D => D.card + 1 = s ∧ D ⊆ B) := by
    apply on_boundary
    intro D hd u hu
    obtain ⟨size, sub⟩ := hy D hd
    exact ⟨by rw [Finset.card_erase_of_mem hu, size]; omega, (Finset.erase_subset _ _).trans sub⟩
  have rim : On (cone v (boundary y)) (fun D => D.card = s ∧ E D) := by
    apply on_cone
    intro D hd absent
    obtain ⟨size, sub⟩ := newBd D hd
    exact ⟨by rwa [Finset.card_insert_of_notMem absent], apex D sub (by omega) (oldBd D hd)⟩
  let t := cone v y
  have ht : On t (fun D => D.card = s+1 ∧ D ⊆ B) := by
    apply on_cone
    intro D hd absent
    exact ⟨by rw [Finset.card_insert_of_notMem absent, (hy D hd).1],
      Finset.insert_subset hv (hy D hd).2⟩
  have remnant : x + cone v (boundary y) = z + boundary t := by
    have id : boundary t + cone v (boundary y) = y := cone_identity v y
    calc x + cone v (boundary y) = x + ((boundary t + boundary t) + cone v (boundary y)) := by simp
         _ = x + (boundary t + cone v (boundary y)) + boundary t := by ac_rfl
         _ = z + boundary t := by rw [id, split]
  have closed : boundary (x + cone v (boundary y)) = 0 := by
    rw [remnant, map_add, cycle, boundary_boundary, add_zero]
  obtain ⟨w, hw, eq⟩ := earlier _ (hx.add rim) closed
  refine ⟨w+t, (hw.mono fun _ h => ⟨h.1, Or.inl h.2⟩).add
    (ht.mono fun _ h => ⟨h.1, Or.inr h.2⟩), ?_⟩
  rw [map_add, eq, remnant, add_assoc, chain_add_self, add_zero]

end DistributedAlgorithms.CrashComplexFillings
