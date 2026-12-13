import DistributedAlgorithms.IOA.AsyncApproxAgreementRanks

/-! # Order statistics for crash-only asynchronous approximate agreement (Lynch §21.6)

Without Byzantine faults (`bad = ∅`), all entries in a view come from a single
global sender valuation. Comparing two views of size `m` out of `n ≤ m + f`
processes loses at most `f` entries, so order statistics shift by at most `f`,
the lower median lies in every peer's view when `2 * f < m`, and sampling ranks
`0, f, 2 * f, ...` yields `c = (m - 1) / f + 1` interleaved samples with
contraction factor `1 / c`.
-/

namespace DistributedAlgorithms.IOA.CrashApproximation

open DistributedAlgorithms.ConvergeApproxAgreement
  (ranked mean mean_mem sum_sub_le_endpoints)
open DistributedAlgorithms.IOA.AsyncApproxAgreement (View)

noncomputable section

variable {n m : ℕ}

private def sortedNames (v : View n m) (s : Finset (Fin m)) : Finset (Fin n) :=
  s.map ((Tuple.sort v.value).toEmbedding.trans v.sender)

/-- Every entry of a globally consistent view inherits global bounds on the
underlying sender valuation. -/
theorem view_bounds (v : View n m) {est : Fin n → ℝ}
    (h : v.Consistent ∅ est) {lo hi : ℝ}
    (bounds : ∀ p, lo ≤ est p ∧ est p ≤ hi) (i : Fin m) :
    lo ≤ v.value i ∧ v.value i ≤ hi := by
  rw [h i (by simp)]
  exact bounds (v.sender i)

/-- Every order statistic stays within any bounds valid for all `m` entries. -/
theorem ranked_bounds (x : Fin m → ℝ) {lo hi : ℝ}
    (bounds : ∀ i, lo ≤ x i ∧ x i ≤ hi) (i : Fin m) :
    lo ≤ ranked x i ∧ ranked x i ≤ hi :=
  bounds (Tuple.sort x i)

/-- In a crash-only system with `n ≤ m + f` and globally consistent sender
values, an order statistic shifts by at most `f` across two views. -/
theorem rank_shift (x y : View n m) {f : ℕ} {est : Fin n → ℝ}
    (hx : x.Consistent ∅ est) (hy : y.Consistent ∅ est)
    (size : n ≤ m + f)
    (i j : Fin m) (gap : i.val + f ≤ j.val) :
    ranked x.value i ≤ ranked y.value j := by
  classical
  by_contra! reversed
  let initialNames := sortedNames y (Finset.Iic j)
  have lost : (initialNames \ x.names).card ≤ f := by
    have sub : initialNames \ x.names ⊆ x.namesᶜ := by
      intro p hp
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hp).2
    have bound := Finset.card_le_card sub
    have c : x.namesᶜ.card = n - m := by simp [Finset.card_compl]
    omega
  have fit : initialNames ∩ x.names ⊆ sortedNames x (Finset.Iio i) := by
    intro p hp
    obtain ⟨hy', inside⟩ := Finset.mem_inter.mp hp
    obtain ⟨sy, hsy, he⟩ := Finset.mem_map.mp hy'
    obtain ⟨sx, _, hsx⟩ := Finset.mem_map.mp inside
    let k := (Tuple.sort x.value).symm sx
    have hxs : Tuple.sort x.value k = sx := Equiv.apply_symm_apply ..
    have hys : y.sender (Tuple.sort y.value sy) = p := he
    apply Finset.mem_map.mpr ⟨k, Finset.mem_Iio.mpr ?_, ?_⟩
    · by_contra! hk
      have hxval := Tuple.monotone_sort x.value hk
      have hyval := Tuple.monotone_sort y.value (Finset.mem_Iic.mp hsy)
      change ranked x.value i ≤ x.value (Tuple.sort x.value k) at hxval
      change y.value (Tuple.sort y.value sy) ≤ ranked y.value j at hyval
      rw [hxs, hx sx (by simp), hsx] at hxval
      rw [hy (Tuple.sort y.value sy) (by simp), hys] at hyval
      exact (not_le_of_gt reversed) (hxval.trans hyval)
    · change x.sender (Tuple.sort x.value k) = p
      rw [hxs, hsx]
  have low := Finset.card_le_card fit
  have split := Finset.card_sdiff_add_card_inter initialNames x.names
  simp only [initialNames, sortedNames] at lost
  simp only [initialNames, sortedNames, Finset.card_map, Fin.card_Iic, Fin.card_Iio] at low split
  omega

/-- Lower median of a view of `m` values, at rank `(m - 1) / 2`. -/
def lowerMedian (positive : 0 < m) (x : Fin m → ℝ) : ℝ :=
  ranked x ⟨(m - 1) / 2, by omega⟩

theorem lowerMedian_bounds (positive : 0 < m) (x : Fin m → ℝ) {lo hi : ℝ}
    (bounds : ∀ i, lo ≤ x i ∧ x i ≤ hi) :
    lo ≤ lowerMedian positive x ∧ lowerMedian positive x ≤ hi :=
  ranked_bounds x bounds _

/-- When `2 * f < m` and `n ≤ m + f`, the lower median of any view lies within
every peer's full view `[y.lower, y.upper]`. -/
theorem lowerMedian_in_cross_view (x y : View n m) {f : ℕ} (size : 2 * f < m)
    {est : Fin n → ℝ} (hx : x.Consistent ∅ est) (hy : y.Consistent ∅ est)
    (population : n ≤ m + f) :
    y.lower (by omega) ≤ lowerMedian (by omega) x.value ∧
      lowerMedian (by omega) x.value ≤ y.upper (by omega) :=
  ⟨rank_shift y x hy hx population ⟨0, by omega⟩ ⟨(m - 1) / 2, by omega⟩ (by dsimp; omega),
   rank_shift x y hx hy population ⟨(m - 1) / 2, by omega⟩ ⟨m - 1, by omega⟩ (by dsimp; omega)⟩

/-- Number of sampled ranks `0, f, 2 * f, ...` in a view of size `m` for `f > 0`. -/
def samples (m f : ℕ) : ℕ := (m - 1) / f + 1

theorem two_le_samples {f : ℕ} (size : f < m) (positive : 0 < f) : 2 ≤ samples m f := by
  have h := (Nat.le_div_iff_mul_le positive).2 (show 1 * f ≤ m - 1 by omega)
  simp only [samples]
  omega

/-- Sampled ranks `0, f, 2 * f, ...` spaced by `f` with no endpoint trimming. -/
def sample (f : ℕ) (positive : 0 < m) (x : Fin m → ℝ) (k : Fin (samples m f)) : ℝ :=
  ranked x ⟨k.val * f, by
    have hk : k.val ≤ (m - 1) / f := by simpa [samples] using Nat.le_of_lt_succ k.isLt
    have mul := (Nat.mul_le_mul_right f hk).trans (Nat.div_mul_le_self (m - 1) f)
    omega⟩

theorem sample_bounds (f : ℕ) (positive : 0 < m) (x : Fin m → ℝ) {lo hi : ℝ}
    (bounds : ∀ i, lo ≤ x i ∧ x i ≤ hi) (k : Fin (samples m f)) :
    lo ≤ sample f positive x k ∧ sample f positive x k ≤ hi :=
  ranked_bounds x bounds _

/-- Consecutive samples of two globally consistent views interleave. -/
theorem sample_interleaving (x y : View n m) (f : ℕ) (positive : 0 < m)
    {est : Fin n → ℝ} (hx : x.Consistent ∅ est) (hy : y.Consistent ∅ est)
    (population : n ≤ m + f) (k : Fin ((m - 1) / f)) :
    sample f positive x.value k.castSucc ≤ sample f positive y.value k.succ := by
  unfold sample
  apply rank_shift x y hx hy population
  simp [Nat.add_mul]

/-- Crash-only approximation update: the ordinary mean for `f = 0`, and the
average of ranks `0, f, 2 * f, ...` for `f > 0`. -/
def approximate (f : ℕ) (positive : 0 < m) (x : Fin m → ℝ) : ℝ :=
  if f = 0 then mean x else mean (sample f positive x)

theorem approximate_bounds (f : ℕ) (positive : 0 < m) (x : Fin m → ℝ) {lo hi : ℝ}
    (bounds : ∀ i, lo ≤ x i ∧ x i ≤ hi) :
    lo ≤ approximate f positive x ∧ approximate f positive x ≤ hi := by
  unfold approximate
  split
  · exact mean_mem positive x bounds
  · exact mean_mem (Nat.zero_lt_succ _) _ (sample_bounds f positive x bounds)

/-- Telescoping contraction bound for `f > 0` from bounds on the two views. -/
theorem approximate_sub_le_of_bounds (x y : View n m) (f : ℕ) (positive : 0 < m)
    (hf : 0 < f) {est : Fin n → ℝ} (hx : x.Consistent ∅ est)
    (hy : y.Consistent ∅ est) (population : n ≤ m + f)
    {lo hi : ℝ} (hx_bounds : ∀ i, lo ≤ x.value i ∧ x.value i ≤ hi)
    (hy_bounds : ∀ i, lo ≤ y.value i ∧ y.value i ≤ hi) :
    approximate f positive x.value - approximate f positive y.value ≤
      (hi - lo) / samples m f := by
  have key := sum_sub_le_endpoints (sample f positive x.value) (sample f positive y.value)
    (sample_interleaving x y f positive hx hy population)
  simp only [approximate, ite_eq_right hf.ne', mean, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact key.trans (sub_le_sub (sample_bounds f positive x.value hx_bounds _).2
    (sample_bounds f positive y.value hy_bounds _).1)

/-- Telescoping contraction bound for `f > 0` from global sender valuation bounds. -/
theorem approximate_sub_le (x y : View n m) (f : ℕ) (positive : 0 < m)
    (hf : 0 < f) {est : Fin n → ℝ} (hx : x.Consistent ∅ est)
    (hy : y.Consistent ∅ est) (population : n ≤ m + f)
    {lo hi : ℝ} (bounds : ∀ p, lo ≤ est p ∧ est p ≤ hi) :
    approximate f positive x.value - approximate f positive y.value ≤
      (hi - lo) / samples m f :=
  approximate_sub_le_of_bounds x y f positive hf hx hy population
    (view_bounds x hx bounds) (view_bounds y hy bounds)

/-- For `f = 0`, any two globally consistent full views (`n ≤ m`) have equal averages. -/
theorem no_fault_approximate_eq (x y : View n m) (positive : 0 < m)
    {est : Fin n → ℝ} (hx : x.Consistent ∅ est) (hy : y.Consistent ∅ est)
    (population : n ≤ m) :
    approximate 0 positive x.value = approximate 0 positive y.value := by
  simp only [approximate, ite_true]
  have same : (fun i => ranked x.value i) = (fun i => ranked y.value i) := by
    funext i
    exact le_antisymm
      (rank_shift (f := 0) x y hx hy population i i le_rfl)
      (rank_shift (f := 0) y x hy hx population i i le_rfl)
  unfold mean
  apply congrArg (fun total : ℝ => total / m)
  calc
    (∑ i, x.value i) = ∑ i, ranked x.value i := (Equiv.sum_comp _ _).symm
    _ = ∑ i, ranked y.value i := congrArg _ same
    _ = ∑ i, y.value i := Equiv.sum_comp _ _

end

end DistributedAlgorithms.IOA.CrashApproximation
