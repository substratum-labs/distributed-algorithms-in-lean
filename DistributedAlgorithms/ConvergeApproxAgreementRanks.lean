import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Named-slot ranks for iterative approximate agreement

Lynch, *Distributed Algorithms* (1996), §7.2, Lemmas 7.16–7.17.
Sorting permutes sender names, so equal messages still occupy distinct ranks.
All indices in this module are zero-based. -/

namespace DistributedAlgorithms.ConvergeApproxAgreement

variable {n f : ℕ} {V : Type*}

/-- Number of retained ranks for positive fault allowance. -/
def count (n f : ℕ) : ℕ := (n - 2 * f - 1) / f + 1

theorem two_le_count (size : 3 * f < n) (hf : 0 < f) : 2 ≤ count n f := by
  have : 1 ≤ (n - 2 * f - 1) / f := (Nat.le_div_iff_mul_le hf).2 (by omega)
  unfold count
  omega

/-- The stride starts at the first rank after the low trim. -/
def index (f k : ℕ) := f + k * f

theorem index_trimmed (size : 3 * f < n) (k : Fin (count n f)) :
    f ≤ index f k ∧ index f k + f < n := by
  have hk : k.val ≤ (n - 2 * f - 1) / f := Nat.le_of_lt_succ k.isLt
  have h := (Nat.mul_le_mul_right f hk).trans (Nat.div_mul_le_self (n - 2 * f - 1) f)
  unfold index
  omega

/-- The selected indices exhaust exactly this stride inside the two trims. -/
theorem index_fits_iff (size : 3 * f < n) (hf : 0 < f) (k : ℕ) :
    index f k + f < n ↔ k < count n f := by
  change f + k * f + f < n ↔ k < (n - 2 * f - 1) / f + 1
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hf]
  omega

section Ranks

variable [LinearOrder V]

def ranked (x : Fin n → V) (i : Fin n) := x (Tuple.sort x i)

private def names (x : Fin n → V) (s : Finset (Fin n)) :=
  s.map (Tuple.sort x).toEmbedding

private theorem some_outside (s bad : Finset (Fin n)) (h : bad.card < s.card) :
    ∃ p ∈ s, p ∉ bad := by
  by_contra! no
  exact (Nat.not_le_of_gt h) (Finset.card_le_card no)

/-- A trimmed rank is bracketed by entries at honest sender names. -/
theorem ranked_hull (x : Fin n → V) (bad : Finset (Fin n)) (budget : bad.card ≤ f)
    (i : Fin n) (low : f ≤ i.val) (high : i.val + f < n) :
    ∃ a ∉ bad, ∃ b ∉ bad, x a ≤ ranked x i ∧ ranked x i ≤ x b := by
  obtain ⟨a, ha, ga⟩ := some_outside (names x (Finset.Iic i)) bad (by simp [names]; omega)
  obtain ⟨b, hb, gb⟩ := some_outside (names x (Finset.Ici i)) bad (by simp [names]; omega)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hb
  exact ⟨_, ga, _, gb, Tuple.monotone_sort x (Finset.mem_Iic.mp hj),
    Tuple.monotone_sort x (Finset.mem_Ici.mp hk)⟩

/-- Losing at most the faulty names shifts an order statistic by at most f.
The larger prefix in y supplies more than i honest names; they cannot all
occupy the i positions strictly preceding i in x. -/
theorem rank_shift (x y : Fin n → V) (bad : Finset (Fin n)) (budget : bad.card ≤ f)
    (same : ∀ p ∉ bad, x p = y p) (i j : Fin n) (gap : i.val + f ≤ j.val) :
    ranked x i ≤ ranked y j := by
  by_contra! reversed
  let initialNames := names y (Finset.Iic j)
  have fits : initialNames \ bad ⊆ names x (Finset.Iio i) := by
    intro p hp
    obtain ⟨hs, good⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨l, hl, he⟩ := Finset.mem_map.mp hs
    let k := (Tuple.sort x).symm p
    have hx : Tuple.sort x k = p := Equiv.apply_symm_apply ..
    apply Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr ?_, hx⟩
    by_contra! hik
    have h₁ := Tuple.monotone_sort x hik
    have h₂ := Tuple.monotone_sort y (Finset.mem_Iic.mp hl)
    change ranked x i ≤ x (Tuple.sort x k) at h₁
    change y (Tuple.sort y l) ≤ ranked y j at h₂
    change Tuple.sort y l = p at he
    rw [hx, same p good, ← he] at h₁
    exact reversed.not_ge (h₁.trans h₂)
  have h₁ := Finset.card_le_card fits
  have h₂ := Finset.card_le_card_sdiff_add_card (s := initialNames) (t := bad)
  simp [initialNames, names] at h₁ h₂
  omega

def selected (x : Fin n → V) (size : 3 * f < n) (k : Fin (count n f)) : V :=
  ranked x ⟨index f k, by have := (index_trimmed size k).2; omega⟩

theorem selected_mem (x : Fin n → V) (size : 3 * f < n) (bad : Finset (Fin n))
    (budget : bad.card ≤ f) {a b : V} (bounds : ∀ p ∉ bad, a ≤ x p ∧ x p ≤ b)
    (k : Fin (count n f)) : a ≤ selected x size k ∧ selected x size k ≤ b := by
  obtain ⟨hl, hr⟩ := index_trimmed size k
  obtain ⟨l, gl, r, gr, below, above⟩ := ranked_hull x bad budget ⟨index f k, by omega⟩ hl hr
  exact ⟨((bounds l gl).1).trans below, above.trans (bounds r gr).2⟩

theorem interleaving (x y : Fin n → V) (bad : Finset (Fin n)) (budget : bad.card ≤ f)
    (same : ∀ p ∉ bad, x p = y p) (size : 3 * f < n) (i j : Fin (count n f))
    (step : j.val = i.val + 1) : selected x size i ≤ selected y size j := by
  apply rank_shift x y bad budget same
  simp [index, step, Nat.add_mul, Nat.add_assoc]

end Ranks

section Means

variable [Field V] [LinearOrder V] [IsStrictOrderedRing V]

def mean {m : ℕ} (x : Fin m → V) : V := (∑ i, x i) / m

theorem mean_mem {m : ℕ} (hm : 0 < m) (x : Fin m → V) {a b : V}
    (bounds : ∀ i, a ≤ x i ∧ x i ≤ b) : a ≤ mean x ∧ mean x ≤ b := by
  have pos : (0 : V) < m := by exact_mod_cast hm
  constructor
  · apply (le_div_iff₀ pos).2
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bounds i).1)
  · apply (div_le_iff₀ pos).2
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (bounds i).2)

def update (x : Fin n → V) (size : 3 * f < n) : V :=
  if f = 0 then mean x else mean (selected x size)

/-- All honest inputs in [a,b] suffice to keep the update there. -/
theorem update_mem (x : Fin n → V) (size : 3 * f < n) (bad : Finset (Fin n))
    (budget : bad.card ≤ f) {a b : V} (bounds : ∀ i ∉ bad, a ≤ x i ∧ x i ≤ b) :
    a ≤ update x size ∧ update x size ≤ b := by
  unfold update
  split
  next hz =>
    have he : bad = ∅ := Finset.card_eq_zero.mp (by omega)
    exact mean_mem (by omega) x (fun i => bounds i (by simp [he]))
  next =>
    exact mean_mem (Nat.zero_lt_succ _) _ (selected_mem x size bad budget bounds)

/-- Cancel the interior ranks, comparing all but the last x to all but the
first y. This is one-sided and can be used with either observer first. -/
theorem sum_sub_le_endpoints {m : ℕ} (x y : Fin (m+1) → V)
    (step : ∀ i : Fin m, x i.castSucc ≤ y i.succ) :
    (∑ i, x i) - (∑ i, y i) ≤ x (Fin.last m) - y 0 := by
  rw [Fin.sum_univ_castSucc (f := x), Fin.sum_univ_succ (f := y)]
  linarith [Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)]

/-- Lemma 7.17. With all honest slots in [a,b], the difference of two
updated estimates is at most (b-a)/c. -/
theorem update_sub_le (x y : Fin n → V) (size : 3 * f < n) (hf : 0 < f)
    (bad : Finset (Fin n)) (budget : bad.card ≤ f) (same : ∀ p ∉ bad, x p = y p)
    {a b : V} (bounds : ∀ p ∉ bad, a ≤ x p ∧ x p ≤ b) :
    update x size - update y size ≤ (b-a) / count n f := by
  have key := sum_sub_le_endpoints (selected x size) (selected y size)
    (fun i => interleaving x y bad budget same size i.castSucc i.succ rfl)
  have bound_y : ∀ p ∉ bad, a ≤ y p ∧ y p ≤ b := fun p hp => same p hp ▸ bounds p hp
  simp only [update, ite_eq_right hf.ne', mean, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact key.trans (sub_le_sub (selected_mem x size bad budget bounds _).2
    (selected_mem y size bad budget bound_y _).1)

end Means

end DistributedAlgorithms.ConvergeApproxAgreement
