import DistributedAlgorithms.IOA.AsyncCrashApproximationRanks

/-! # Midpoint contraction for overlapping crash quorums -/

namespace DistributedAlgorithms.IOA.CrashMajorityApproximation

open AsyncApproxAgreement ConvergeApproxAgreement

noncomputable section

variable {n m : ℕ}

private def first (positive : 0 < m) : Fin m := ⟨0, positive⟩

private def last (positive : 0 < m) : Fin m := ⟨m - 1, by omega⟩

/-- The midpoint of the smallest and largest entries in a nonempty view. -/
def midpoint (positive : 0 < m) (x : Fin m → ℝ) : ℝ :=
  (ranked x (first positive) + ranked x (last positive)) / 2

theorem midpoint_bounds (positive : 0 < m) (x : Fin m → ℝ) {lo hi : ℝ}
    (bounds : ∀ i, lo ≤ x i ∧ x i ≤ hi) :
    lo ≤ midpoint positive x ∧ midpoint positive x ≤ hi := by
  have low := CrashApproximation.ranked_bounds x bounds (first positive)
  have high := CrashApproximation.ranked_bounds x bounds (last positive)
  unfold midpoint
  constructor <;> linarith [low.1, low.2, high.1, high.2]

/-- A strict majority forces two views' ranges to overlap even if their
senders differ. Opposite extremes then bound the midpoint difference. -/
theorem midpoint_sub_le (x y : View n m) {f : ℕ} {est : Fin n → ℝ}
    (positive : 0 < m) (size : f < m) (population : n ≤ m + f)
    (hx : x.Consistent ∅ est) (hy : y.Consistent ∅ est)
    {lo hi : ℝ} (bx : ∀ i, lo ≤ x.value i ∧ x.value i ≤ hi)
    (by' : ∀ i, lo ≤ y.value i ∧ y.value i ≤ hi) :
    midpoint positive x.value - midpoint positive y.value ≤ (hi - lo) / 2 := by
  have cross := CrashApproximation.rank_shift x y hx hy population
    (first positive) (last positive) (by
      change 0 + f ≤ m - 1
      omega)
  have high := (CrashApproximation.ranked_bounds x.value bx (last positive)).2
  have low := (CrashApproximation.ranked_bounds y.value by' (first positive)).1
  unfold midpoint
  linarith

end

end DistributedAlgorithms.IOA.CrashMajorityApproximation
