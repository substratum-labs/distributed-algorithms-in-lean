import DistributedAlgorithms.IOA.AsyncApproxAgreementRanks
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.AddSub
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # A single-round lower bound for asynchronous approximate agreement

The binary chain argument from Dolev, Lynch, Pinter, Stark and Weihl (1986),
§5.2. A cautious approximation rule stays inside any candidate correct
interval when at most the fault budget of observed occurrences lie outside
the candidate multiset of correct estimates. The rules in this lower
bound use only the multiset for the current round, although two receivers
may use different rules.
-/

namespace DistributedAlgorithms.IOA.AsyncApproxAgreementLowerBound

open Multiset

/-- Differences are multiset differences, so observations with equal
values from distinct senders still count separately. -/
noncomputable def Cautious (m f : ℕ) (update : Multiset ℝ → ℝ) : Prop := by
  classical
  exact ∀ (observed correct : Multiset ℝ) (lo hi : ℝ),
    observed.card = m → (observed - correct).card ≤ f →
    (∀ x ∈ correct, lo ≤ x ∧ x ≤ hi) →
    lo ≤ update observed ∧ update observed ≤ hi

open AsyncApproxAgreement

/-- Apply Algorithm A's anonymous update to a quorum-sized multiset. Sorting
makes the order of its enumeration irrelevant to the update. -/
noncomputable def multisetApproximate {m f : ℕ} (size : 4*f < m)
    (observed : Multiset ℝ) : ℝ :=
  if hc : observed.card = m then
    approximate size (fun i => observed.toList.get (Fin.cast (observed.length_toList.trans hc).symm i))
  else 0

/-- Algorithm A is an inhabitant of the cautious-rule class. An observed
occurrence outside the candidate correct range must be among the unmatched
occurrences, even when the same value appears repeatedly. -/
theorem multisetApproximate_cautious {m f : ℕ} (size : 4*f < m) :
    Cautious m f (multisetApproximate size) := by
  classical
  intro observed correct lo hi hc diff contained
  let len : observed.toList.length = m := observed.length_toList.trans hc
  let vals : Fin m → ℝ := fun i => observed.toList.get (Fin.cast len.symm i)
  let bad : Finset (Fin m) := Finset.univ.filter fun i => vals i ∉ correct
  let v : View m m := ⟨Function.Embedding.refl _, vals⟩
  have enum : (Finset.univ : Finset (Fin m)).val.map vals = observed := by
    rw [Fin.univ_val_map]
    have he := (List.ofFn_congr len observed.toList.get).symm
    change List.ofFn vals = List.ofFn observed.toList.get at he
    rw [he, List.ofFn_get, Multiset.coe_toList]
  have sub : observed.filter (fun x => x ∉ correct) ≤ observed - correct := by
    apply Multiset.le_iff_count.mpr
    intro x
    by_cases notin : x ∉ correct
    · simp only [Multiset.count_filter, ite_eq_left notin, Multiset.count_sub,
        Multiset.count_eq_zero_of_notMem notin, Nat.sub_zero, le_refl]
    · simp only [Multiset.count_filter, ite_eq_right notin, Nat.zero_le]
  have hcard : bad.card ≤ f := by
    have same : (observed.filter (fun x => x ∉ correct)).card = bad.card := by
      rw [← enum, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
      rfl
    rw [← same]
    exact (Multiset.card_le_card sub).trans diff
  have good : ∀ p ∉ bad, lo ≤ vals p ∧ vals p ≤ hi := by
    intro p hp
    apply contained
    simpa [bad] using hp
  change lo ≤ multisetApproximate size observed ∧ multisetApproximate size observed ≤ hi
  simpa only [multisetApproximate, dite_eq_left hc] using
    approximate_bounds v size (est := vals) (fun _ _ => rfl) hcard good

private noncomputable def binary (m k : ℕ) : Multiset ℝ :=
  replicate (m - k) 0 + replicate k 1

private theorem binary_card {m k : ℕ} (h : k ≤ m) : (binary m k).card = m := by
  simp [binary, Nat.sub_add_cancel h]

private theorem binary_distance {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    (binary m a - binary m b).card = b - a ∧
    (binary m b - binary m a).card = b - a := by
  classical
  have left : binary m a - binary m b = replicate (b-a) 0 := by
    apply Multiset.ext.mpr
    intro x
    by_cases h0 : x = 0
    · subst x
      simp [binary, count_replicate]
      omega
    · by_cases h1 : x = 1
      · subst x
        simp [binary, count_replicate, Nat.sub_eq_zero_of_le hab]
      · simp [binary, count_replicate, Ne.symm h0, Ne.symm h1]
  have right : binary m b - binary m a = replicate (b-a) 1 := by
    apply Multiset.ext.mpr
    intro x
    by_cases h0 : x = 0
    · subst x
      simp [binary, count_replicate, Nat.sub_le_sub_left hab]
    · by_cases h1 : x = 1
      · subst x
        simp [binary, count_replicate]
      · simp [binary, count_replicate, Ne.symm h0, Ne.symm h1]
  simp [left, right]

private noncomputable def middle (m z o : ℕ) : Multiset ℝ :=
  replicate z 0 + replicate o 1 + replicate (m - (z+o)) (1/2)

private theorem binary_sub_middle (m k z o : ℕ) :
    (binary m k - middle m z o).card = (m-k-z) + (k-o) := by
  classical
  suffices binary m k - middle m z o = replicate (m-k-z) 0 + replicate (k-o) 1 by
    simp [this]
  apply Multiset.ext.mpr
  intro x
  by_cases h0 : x = 0
  · subst x
    norm_num [binary, middle, count_replicate]
  · by_cases h1 : x = 1
    · subst x
      norm_num [binary, middle, count_replicate]
    · simp [binary, middle, count_replicate, Ne.symm h0, Ne.symm h1]

private theorem compatible_correct_values {m a b f : ℕ} (positive : 0 < f)
    (hab : a ≤ b) (hb : b ≤ m-f) (hbf : f < b) (gap : b ≤ a+2*f) :
    ∃ u : Multiset ℝ, u.card = m ∧
      (∀ x ∈ u, 0 ≤ x ∧ x ≤ 1) ∧ (0 : ℝ) ∈ u ∧ (1 : ℝ) ∈ u ∧
      (binary m a - u).card = f ∧ (binary m b - u).card = f := by
  let z := max (m-a-f) (m-b)
  let o := b-f
  have hz : 0 < z := by dsimp [z]; omega
  have ho : 0 < o := by dsimp [o]; omega
  have fits : z+o ≤ m := by dsimp [z, o]; omega
  refine ⟨middle m z o, by simp [middle]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_add.mp hx with h | h
    · rcases mem_add.mp h with h | h
      · rw [(mem_replicate.mp h).2]; norm_num
      · rw [(mem_replicate.mp h).2]; norm_num
    · rw [(mem_replicate.mp h).2]; norm_num
  · exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inl (mem_replicate.mpr ⟨hz.ne', rfl⟩))))
  · exact mem_add.mpr (Or.inl (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨ho.ne', rfl⟩))))
  · rw [binary_sub_middle]
    dsimp [z, o]
    omega
  · rw [binary_sub_middle]
    dsimp [z, o]
    omega

/-- The ceiling of `(n - 3*f) / (2*f)` for positive fault budget and
`5*f < n`. This is the paper's single-round contraction denominator. -/
def contractionCount (n f : ℕ) : ℕ := (n - 3 * f - 1) / (2 * f) + 1

theorem contractionCount_eq_samples (n f : ℕ) :
    contractionCount n f = samples (n-f) f := by
  unfold contractionCount samples
  rw [show n-3*f-1 = n-f-2*f-1 by omega]

private theorem chain_edge {c : ℕ} (hc : 0 < c) (v : ℕ → ℝ)
    (h0 : v 0 = 0) (hc' : v c = 1) :
    ∃ i < c, 1 / (c : ℝ) ≤ |v (i + 1) - v i| := by
  by_contra! small
  have scale : (0 : ℝ) < c := by exact_mod_cast hc
  let step : ℝ := 1 / c
  have sum_bound : ∀ k ≤ c, v k - v 0 ≤ (k : ℝ) * step := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have old := ih (Nat.le_of_succ_le hk)
      have next := (le_abs_self (v (k + 1) - v k)).trans_lt (small k (by omega))
      rw [Nat.cast_succ]
      dsimp [step] at old ⊢
      linarith
  have before := sum_bound (c-1) (by omega)
  have last := (le_abs_self (v ((c-1) + 1) - v (c-1))).trans_lt
    (small (c-1) (by omega))
  rw [show c - 1 + 1 = c by omega, hc'] at last
  rw [h0, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one, sub_zero] at before
  have cancel : (c : ℝ) * step = 1 := mul_div_cancel₀ 1 scale.ne'
  change v (c - 1) ≤ ((c : ℝ) - 1) * step at before
  change 1 - v (c - 1) < step at last
  linarith

/-- Even receiver-dependent cautious rules have an admissible pair of
size-`n-f` observations whose updates differ by at least `1/c`. The single
correct estimate multiset lies in [0,1], with both endpoints attained.
Exactly `f` of either view's occurrences are absent from it. -/
theorem cautious_single_round_lower_bound {n f : ℕ} (positive : 0 < f) (size : 3 * f < n)
    (update other : Multiset ℝ → ℝ) (cu : Cautious (n-f) f update) (co : Cautious (n-f) f other) :
    ∃ x y u : Multiset ℝ,
      x.card = n-f ∧ y.card = n-f ∧ u.card = n-f ∧
      (∀ z ∈ u, 0 ≤ z ∧ z ≤ 1) ∧ (0 : ℝ) ∈ u ∧ (1 : ℝ) ∈ u ∧
      (x - u).card = f ∧ (y - u).card = f ∧
      1 / (contractionCount n f : ℝ) ≤ |update x - other y| := by
  classical
  let m := n - f
  let c := contractionCount n f
  have hc : 0 < c := Nat.zero_lt_succ _
  let pos : ℕ → ℕ := fun i => min (m-f) (f + i * (2*f))
  have pos_zero : pos 0 = f := by simp [pos, m]; omega
  have pos_cap (i : ℕ) : pos i ≤ m-f := min_le_left ..
  have pos_mono (i : ℕ) : pos i ≤ pos (i + 1) :=
    min_le_min_left _ (by rw [Nat.add_mul]; omega)
  have pos_step (i : ℕ) : pos (i + 1) ≤ pos i + 2*f := by
    dsimp [pos]
    rw [Nat.add_mul, one_mul]
    omega
  have pos_last : pos c = m-f := by
    have upper := Nat.lt_mul_div_succ (n - 3*f - 1) (by omega : 0 < 2*f)
    have hmul : (n - 3*f - 1) < c * (2*f) := by simpa [c, contractionCount, Nat.mul_comm] using upper
    dsimp [pos]
    omega
  let v : ℕ → ℝ := fun i =>
    (if i % 2 = 0 then update else other) (binary m (pos i))
  have hf_le : f ≤ m := by dsimp [m]; omega
  have start : v 0 = 0 := by
    have h := (binary_distance (m := m) (a := 0) (b := f) (by omega) (by dsimp [m]; omega)).2
    have hh := cu (binary m f) (binary m 0) 0 0 (binary_card hf_le) h.le (by
      intro x hx
      have hz : x ∈ replicate m (0 : ℝ) := by simpa [binary] using hx
      have he := (mem_replicate.mp hz).2
      simp [he])
    simpa [v, pos_zero] using (le_antisymm hh.2 hh.1)
  have finish_for (g : Multiset ℝ → ℝ) (hg : Cautious (n-f) f g) : g (binary m (pos c)) = 1 := by
    have h := (binary_distance (m := m) (a := m-f) (b := m) (by omega) (by omega)).1
    have hh := hg (binary m (m-f)) (binary m m) 1 1 (binary_card (Nat.sub_le ..)) (by omega) (by
      intro x hx
      have hz : x ∈ replicate m (1 : ℝ) := by simpa [binary] using hx
      have he := (mem_replicate.mp hz).2
      simp [he])
    rw [pos_last]
    exact le_antisymm hh.2 hh.1
  have finish : v c = 1 := by
    dsimp [v]
    split
    · exact finish_for update cu
    · exact finish_for other co
  obtain ⟨i, _hi, edge⟩ := chain_edge hc v start finish
  let a := pos i
  let b := pos (i+1)
  have hab : a ≤ b := pos_mono i
  have hb : b ≤ m-f := pos_cap _
  have hgap : b ≤ a + 2*f := pos_step _
  have hbf : f < b := by
    have increase : 0 < (i+1) * (2*f) := Nat.mul_pos (by omega) (by omega)
    dsimp [b, pos, m]
    omega
  obtain ⟨u, ucard, ubounds, ulo, uhi, da, db⟩ :=
    compatible_correct_values positive hab hb hbf hgap
  have ca : (binary m a).card = m := binary_card (by omega)
  have cb : (binary m b).card = m := binary_card (by omega)
  by_cases parity : i % 2 = 0
  · have other_parity : (i+1) % 2 ≠ 0 := by omega
    rw [show v i = update (binary m a) by simp [v, parity, a],
      show v (i+1) = other (binary m b) by simp [v, other_parity, b], abs_sub_comm] at edge
    exact ⟨binary m a, binary m b, u, ca, cb, ucard,
      ubounds, ulo, uhi, da, db, edge⟩
  · have other_parity : (i+1) % 2 = 0 := by omega
    rw [show v i = other (binary m a) by simp [v, parity, a],
      show v (i+1) = update (binary m b) by simp [v, other_parity, b]] at edge
    exact ⟨binary m b, binary m a, u, cb, ca, ucard,
      ubounds, ulo, uhi, db, da, edge⟩

end DistributedAlgorithms.IOA.AsyncApproxAgreementLowerBound
