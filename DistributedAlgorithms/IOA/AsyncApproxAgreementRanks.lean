import DistributedAlgorithms.ConvergeApproxAgreementRanks
import Mathlib.Basic.Real.Basic

/-! # Order statistics for asynchronous approximate agreement

A view retains sender identities. A local view loses at most `f` entries to
Byzantine behavior. Comparing two views can also lose `f` correct entries
because the receivers wait for different subsets.
-/

namespace DistributedAlgorithms.IOA.AsyncApproxAgreement

open ConvergeApproxAgreement

noncomputable section

/-- Sender names are injective even when values coincide. -/
structure View (n m : ℕ) where
  sender : Fin m ↪ Fin n
  value : Fin m → ℝ

variable {n m f : ℕ}

namespace View

def names (v : View n m) : Finset (Fin n) := Finset.univ.map v.sender

@[simp] theorem names_card (v : View n m) : v.names.card = m := by simp [names]

private def sortedNames (v : View n m) (s : Finset (Fin m)) : Finset (Fin n) :=
  s.map ((Tuple.sort v.value).toEmbedding.trans v.sender)

/-- The authenticated value of an honest sender is independent of its recipient. -/
def Consistent (v : View n m) (bad : Finset (Fin n)) (estimate : Fin n → ℝ) : Prop :=
  ∀ i, v.sender i ∉ bad → v.value i = estimate (v.sender i)

theorem rank_hull (v : View n m) {bad : Finset (Fin n)} {estimate : Fin n → ℝ}
    (h : v.Consistent bad estimate) (budget : bad.card ≤ f) (i : Fin m)
    (low : f ≤ i.val) (high : i.val + f < m) {lo hi : ℝ}
    (bounds : ∀ p ∉ bad, lo ≤ estimate p ∧ estimate p ≤ hi) :
    lo ≤ ranked v.value i ∧ ranked v.value i ≤ hi := by
  let badIdx := Finset.univ.filter (fun p : Fin m => v.sender p ∈ bad)
  have hcard : badIdx.card ≤ f := by
    have subset : badIdx.map v.sender ⊆ bad := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp
      exact (Finset.mem_filter.mp hj).2
    exact (by simpa only [Finset.card_map] using Finset.card_le_card subset :
      badIdx.card ≤ bad.card).trans budget
  obtain ⟨l, hl, r, hr, hle, hre⟩ := ranked_hull v.value badIdx hcard i low high
  have gl : v.sender l ∉ bad := by simpa [badIdx] using hl
  have gr : v.sender r ∉ bad := by simpa [badIdx] using hr
  exact ⟨((bounds _ gl).1.trans_eq (h l gl).symm).trans hle,
    hre.trans ((h r gr).trans_le (bounds _ gr).2)⟩

/-- An order statistic can move by at most the number of entries missing
or inconsistent across the two views. -/
theorem rank_shift (x y : View n m) {bad : Finset (Fin n)} {est : Fin n → ℝ}
    (hx : x.Consistent bad est) (hy : y.Consistent bad est)
    (budget : bad.card ≤ f) (size : n ≤ m + f)
    (i j : Fin m) (gap : i.val + 2 * f ≤ j.val) :
    ranked x.value i ≤ ranked y.value j := by
  classical
  by_contra! reversed
  let initialNames := y.sortedNames (Finset.Iic j)
  let good := x.names \ bad
  have lost : (initialNames \ good).card ≤ 2*f := by
    have sub : initialNames \ good ⊆ x.namesᶜ ∪ bad := by
      intro p hp
      simp only [Finset.mem_sdiff, good] at hp
      simpa only [Finset.mem_union, Finset.mem_compl, not_and_or, not_not] using hp.2
    have bound := Finset.card_le_card sub
    have union := Finset.card_union_le x.namesᶜ bad
    have c : x.namesᶜ.card = n - m := by simp [Finset.card_compl]
    omega
  have fit : initialNames ∩ good ⊆ x.sortedNames (Finset.Iio i) := by
    intro p hp
    obtain ⟨hy', hg⟩ := Finset.mem_inter.mp hp
    obtain ⟨sy, hsy, he⟩ := Finset.mem_map.mp hy'
    obtain ⟨inside, honest⟩ := Finset.mem_sdiff.mp hg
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
      have xg : x.sender sx ∉ bad := hsx ▸ honest
      have yg : y.sender (Tuple.sort y.value sy) ∉ bad := hys ▸ honest
      rw [hxs, hx sx xg, hsx] at hxval
      rw [hy _ yg, hys] at hyval
      exact (not_le_of_gt reversed) (hxval.trans hyval)
    · change x.sender (Tuple.sort x.value k) = p
      rw [hxs, hsx]
  have low := Finset.card_le_card fit
  have split := Finset.card_sdiff_add_card_inter initialNames good
  simp only [initialNames, sortedNames] at lost
  simp only [initialNames, sortedNames, Finset.card_map, Fin.card_Iic, Fin.card_Iio] at low split
  omega

end View

/-- Number of sampled ranks in the approximation update for positive `f`. -/
def samples (m f : ℕ) : ℕ := (m - 2*f - 1) / (2*f) + 1

theorem two_le_samples (size : 4*f < m) (positive : 0 < f) : 2 ≤ samples m f := by
  have h := (Nat.le_div_iff_mul_le (show 0 < 2*f by omega)).2
    (show 1 * (2*f) ≤ m - 2*f - 1 by omega)
  simp only [samples]
  omega

/-- The starting position trims `f`, while the `2*f` stride accounts for
both equivocation and differences in the waiting sets. -/
def sample {m f : ℕ} (size : 4*f < m) (x : Fin m → ℝ) (k : Fin (samples m f)) : ℝ :=
  ranked x ⟨f + k.val * (2*f), by
    have hk : k.val ≤ (m - 2*f - 1) / (2*f) := by simpa [samples] using Nat.le_of_lt_succ k.isLt
    have mul := (Nat.mul_le_mul_right (2*f) hk).trans (Nat.div_mul_le_self _ _)
    omega⟩

theorem sample_bounds (v : View n m) (size : 4*f < m) {bad : Finset (Fin n)}
    {estimate : Fin n → ℝ} (h : v.Consistent bad estimate) (budget : bad.card ≤ f)
    {lo hi : ℝ} (bounds : ∀ p ∉ bad, lo ≤ estimate p ∧ estimate p ≤ hi)
    (k : Fin (samples m f)) : lo ≤ sample size v.value k ∧ sample size v.value k ≤ hi := by
  have hk : k.val ≤ (m - 2*f - 1) / (2*f) := by simpa [samples] using Nat.le_of_lt_succ k.isLt
  have mul := (Nat.mul_le_mul_right (2*f) hk).trans (Nat.div_mul_le_self _ _)
  exact v.rank_hull h budget ⟨f + k.val * (2*f), by omega⟩ (by simp) (by dsimp; omega) bounds

/-- The positive-fault approximation update of Algorithm A. -/
def approximate (size : 4*f < m) (x : Fin m → ℝ) : ℝ :=
  if f = 0 then mean x else mean (sample size x)

theorem approximate_bounds (v : View n m) (size : 4*f < m) {bad : Finset (Fin n)}
    {est : Fin n → ℝ} (h : v.Consistent bad est) (budget : bad.card ≤ f)
    {lo hi : ℝ} (bounds : ∀ p ∉ bad, lo ≤ est p ∧ est p ≤ hi) :
    lo ≤ approximate size v.value ∧ approximate size v.value ≤ hi := by
  unfold approximate
  split
  next hz =>
    have he : bad = ∅ := Finset.card_eq_zero.mp (by omega)
    exact mean_mem (by omega) _ fun i => by
      have good : v.sender i ∉ bad := by simp [he]
      rw [h i good]
      exact bounds _ good
  next => exact mean_mem (Nat.zero_lt_succ _) _ (sample_bounds v size h budget bounds)

theorem approximate_sub_le (x y : View n m) (size : 4*f < m) (positive : 0 < f)
    {bad : Finset (Fin n)} {est : Fin n → ℝ} (hx : x.Consistent bad est)
    (hy : y.Consistent bad est) (budget : bad.card ≤ f) (population : n ≤ m+f)
    {lo hi : ℝ} (bounds : ∀ p ∉ bad, lo ≤ est p ∧ est p ≤ hi) :
    approximate size x.value - approximate size y.value ≤ (hi-lo) / samples m f := by
  have key := sum_sub_le_endpoints (sample size x.value) (sample size y.value)
    (fun i => by
      unfold sample
      apply x.rank_shift y hx hy budget population
      simp [Nat.add_mul, Nat.add_assoc])
  simp only [approximate, ite_eq_right positive.ne', mean, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact key.trans (sub_le_sub (sample_bounds x size hx budget bounds _).2
    (sample_bounds y size hy budget bounds _).1)


/-- Untrimmed initial views provide each receiver with a local width estimate. -/
def View.lower (v : View n m) (positive : 0 < m) : ℝ := ranked v.value ⟨0, positive⟩

def View.upper (v : View n m) (positive : 0 < m) : ℝ :=
  ranked v.value ⟨m-1, by omega⟩

def View.width (v : View n m) (positive : 0 < m) : ℝ := v.upper positive - v.lower positive

/-- Initialization removes `2*f` at each end to fit every correct view. -/
def initialEstimate (size : 4*f < m) (x : Fin m → ℝ) : ℝ :=
  mean fun k : Fin (m - 4*f) => ranked x ⟨2*f + k.val, by have := k.isLt; omega⟩

theorem initialEstimate_bounds (v : View n m) (size : 4*f < m)
    {bad : Finset (Fin n)} {est : Fin n → ℝ} (h : v.Consistent bad est)
    (budget : bad.card ≤ f) {lo hi : ℝ}
    (bounds : ∀ p ∉ bad, lo ≤ est p ∧ est p ≤ hi) :
    lo ≤ initialEstimate size v.value ∧ initialEstimate size v.value ≤ hi := by
  apply mean_mem (by omega)
  intro k
  have hk := k.isLt
  exact v.rank_hull h budget ⟨2*f + k.val, by omega⟩ (by simp; omega) (by simp; omega) bounds

theorem initialEstimate_in_cross_view (x y : View n m) (size : 4*f < m)
    {bad : Finset (Fin n)} {est : Fin n → ℝ} (hx : x.Consistent bad est)
    (hy : y.Consistent bad est) (budget : bad.card ≤ f) (population : n ≤ m+f) :
    y.lower (by omega) ≤ initialEstimate size x.value ∧
      initialEstimate size x.value ≤ y.upper (by omega) := by
  apply mean_mem (by omega)
  intro k
  have hk := k.isLt
  exact ⟨y.rank_shift x hy hx budget population ⟨0, by omega⟩ ⟨2*f+k.val, by omega⟩
      (by simp),
    x.rank_shift y hx hy budget population ⟨2*f+k.val, by omega⟩ ⟨m-1, by omega⟩
      (by simp; omega)⟩

theorem no_fault_approximate_eq (x y : View n m) (size : 0 < m)
    {bad : Finset (Fin n)} {est : Fin n → ℝ} (hx : x.Consistent bad est)
    (hy : y.Consistent bad est) (budget : bad.card ≤ 0) (population : n ≤ m) :
    approximate (f := 0) (by simpa using size) x.value =
      approximate (f := 0) (by simpa using size) y.value := by
  simp only [approximate, ite_true]
  have same : (fun i => ranked x.value i) = (fun i => ranked y.value i) := by
    funext i
    exact le_antisymm (x.rank_shift y hx hy budget (by simpa using population) i i (by simp))
      (y.rank_shift x hy hx budget (by simpa using population) i i (by simp))
  unfold mean
  congr 1
  calc
    (∑ i, x.value i) = ∑ i, ranked x.value i := (Equiv.sum_comp _ _).symm
    _ = ∑ i, ranked y.value i := congrArg _ same
    _ = ∑ i, y.value i := Equiv.sum_comp _ _

end

end DistributedAlgorithms.IOA.AsyncApproxAgreement
