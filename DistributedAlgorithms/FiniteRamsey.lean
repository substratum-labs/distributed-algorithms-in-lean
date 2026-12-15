import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

namespace DistributedAlgorithms.FiniteRamsey

/-- Every `k`-element subset of the same pool receives the specified color. -/
def Homogeneous {C : Type*} (k : Nat) (color : Finset Nat → C)
    (pool : Finset Nat) (value : C) : Prop :=
  ∀ ⦃s⦄, s ⊆ pool → s.card = k → color s = value

/-- Among the selected points, the color of a subset depends only on its least point. -/
private def Favorable {C : Type*} (k : Nat) (color : Finset Nat → C)
    (pool : Finset Nat) (label : Nat → C) : Prop :=
  ∀ ⦃x⦄, x ∈ pool → Homogeneous k (fun s => color (insert x s))
    (pool.filter (x < ·)) (label x)

private theorem select {C : Type*} [Nonempty C] (k : Nat)
    (r : Nat → Nat)
    (hr : ∀ m (pool : Finset Nat), r m ≤ pool.card → ∀ color : Finset Nat → C,
      ∃ subset ⊆ pool, subset.card = m ∧ ∃ value, Homogeneous k color subset value)
    (color : Finset Nat → C) (m : Nat) (pool : Finset Nat)
    (hpool : (r · + 1)^[m] 0 ≤ pool.card) :
    ∃ chosen ⊆ pool, chosen.card = m ∧ ∃ label, Favorable k color chosen label := by
  induction m generalizing pool with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, rfl, fun _ => Classical.choice inferInstance,
      fun x hx => (Finset.notMem_empty x hx).elim⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hpool
    have hpos : 0 < pool.card := by omega
    let head := pool.min' (Finset.card_pos.mp hpos)
    have hhead : head ∈ pool := Finset.min'_mem _ _
    have htail : r ((r · + 1)^[m] 0) ≤ (pool.erase head).card := by
      rw [Finset.card_erase_of_mem hhead]
      omega
    obtain ⟨tail, hsub, hcard, value, hmono⟩ :=
      hr _ _ htail (fun s => color (insert head s))
    obtain ⟨chosen, hcsub, hccard, label, hgood⟩ := ih tail hcard.ge
    have hcTail := hcsub.trans hsub
    have hnot : head ∉ chosen := fun h => (Finset.mem_erase.mp (hcTail h)).1 rfl
    refine ⟨insert head chosen, Finset.insert_subset hhead (hcTail.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hnot, hccard],
      fun x => if x = head then value else label x, ?_⟩
    intro x hx s hs hscard
    rcases Finset.mem_insert.mp hx with rfl | hx
    · change color (insert head s) = (if head = head then value else label head)
      rw [ite_eq_left rfl]
      apply hmono _ hscard
      intro y hy
      have hy' := Finset.mem_filter.mp (hs hy)
      rcases Finset.mem_insert.mp hy'.1 with h | h
      · exact (Nat.lt_irrefl _ (h ▸ hy'.2)).elim
      · exact hcsub h
    · have hx' := Finset.mem_erase.mp (hcTail hx)
      change color (insert x s) = (if x = head then value else label x)
      rw [ite_eq_right hx'.1]
      apply hgood hx _ hscard
      intro y hy
      have hy' := Finset.mem_filter.mp (hs hy)
      rcases Finset.mem_insert.mp hy'.1 with rfl | h
      · exact (Nat.not_lt_of_ge (Finset.min'_le pool x hx'.2) hy'.2).elim
      · exact Finset.mem_filter.mpr ⟨h, hy'.2⟩

/-- Finite Ramsey for arbitrary arity, with a pool threshold uniform in the coloring. -/
theorem exists_threshold (C : Type*) [Fintype C] [Nonempty C] (k m : Nat) :
    ∃ bound, ∀ (pool : Finset Nat), bound ≤ pool.card → ∀ color : Finset Nat → C,
      ∃ subset ⊆ pool, subset.card = m ∧ ∃ value, Homogeneous k color subset value := by
  classical
  induction k generalizing m with
  | zero =>
    refine ⟨m, fun pool hpool color => ?_⟩
    obtain ⟨chosen, hchosen, hcard⟩ := Finset.exists_subset_card_eq hpool
    exact ⟨chosen, hchosen, hcard, color ∅, fun {_} _ h => congrArg color (Finset.card_eq_zero.mp h)⟩
  | succ k ih =>
    let r (m : Nat) := (ih m).choose
    have hr (m : Nat) := (ih m).choose_spec
    let count := Fintype.card C * m + 1
    refine ⟨(r · + 1)^[count] 0, fun pool hpool color => ?_⟩
    obtain ⟨chosen, hcsub, hccard, label, hgood⟩ := select k r hr color count pool hpool
    have hcount : (Finset.univ : Finset C).card * m < chosen.card := by
      change Fintype.card C * m < chosen.card
      rw [hccard]
      omega
    obtain ⟨value, -, hfiber⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (f := label) (fun _ _ => Finset.mem_univ _) hcount
    obtain ⟨result, hrsub, hrcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_lt hfiber)
    have hrChosen := hrsub.trans (Finset.filter_subset _ _)
    refine ⟨result, hrChosen.trans hcsub, hrcard, value, ?_⟩
    intro s hs hscard
    let head := s.min' (Finset.card_pos.mp (by omega))
    have hhead : head ∈ s := Finset.min'_mem _ _
    have hlabel := Finset.mem_filter.mp (hrsub (hs hhead))
    have htail : s.erase head ⊆ chosen.filter (head < ·) := by
      intro x hx
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_filter.mpr ⟨hrChosen (hs hmem),
        lt_of_le_of_ne (Finset.min'_le s x hmem) (Ne.symm hne)⟩
    have htcard : (s.erase head).card = k := by
      rw [Finset.card_erase_of_mem hhead, hscard]
      omega
    have h := hgood hlabel.1 htail htcard
    change color (insert head (s.erase head)) = label head at h
    rwa [Finset.insert_erase hhead, hlabel.2] at h

end DistributedAlgorithms.FiniteRamsey
