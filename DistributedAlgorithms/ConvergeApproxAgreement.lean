import DistributedAlgorithms.ConvergeApproxAgreementIteration
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Iterative real approximate agreement

Lynch, *Distributed Algorithms* (1996), §7.2, pp. 178–182, Theorem 7.20
and its running-time qualification. Local deadlines use full first-round
widths; an outlier at a single recipient can delay the last decision. -/

namespace DistributedAlgorithms.ConvergeApproxAgreement

variable {n f : ℕ} {V : Type*}
variable [Field V] [LinearOrder V] [IsStrictOrderedRing V] [Archimedean V]

theorem deadline_one_iff (e : Execution n f V) (q : Fin n) (hf : 0 < f) :
    deadline e q = 1 ↔ fullWidth e q ≤ e.ε * count n f := by
  constructor
  · intro h
    simpa only [h, pow_one] using deadline_width e q hf
  · intro h
    exact Nat.le_antisymm (deadline_le e q hf (le_refl 1) (by simpa using h)) (deadline_pos e q)

/-- Change only the first-round wire from b to q. The input vector, faulty
names, tolerance, all defaults and every other delivery are fixed. -/
def withFirstOutlier (e : Execution n f V) (q b : Fin n) (v : V) : Execution n f V :=
  { e with faulty := fun r observer sender =>
      if r = 1 ∧ observer = q ∧ sender = b then .estimate v else e.faulty r observer sender }

theorem other_deadline_unchanged (e : Execution n f V) (q b p : Fin n) (hp : p ≠ q) (v : V) :
    deadline (withFirstOutlier e q b v) p = deadline e p := by
  let e' := withFirstOutlier e q b v
  have slots_eq : firstSlots e' p = firstSlots e p := by
    funext i
    simp [firstSlots, firstWire, e', withFirstOutlier, hp]
  have width_eq : fullWidth e' p = fullWidth e p := by simp only [fullWidth, slots_eq]
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp [deadline]
  · exact le_antisymm
      (deadline_le e' p hf (deadline_pos e p) (width_eq ▸ deadline_width e p hf))
      (deadline_le e p hf (deadline_pos e' p) (width_eq ▸ deadline_width e' p hf))

/-- For *any* fixed honest inputs, fixed positive fault allowance, ε, and a
designated faulty sender, the last honest deadline has no finite uniform
bound. Only one faulty wire to one honest receiver varies. -/
theorem lastDeadline_unbounded_fixed_honest_width (e : Execution n f V) (hf : 0 < f)
    (q b : Fin n) (hq : q ∉ e.bad) (hb : b ∈ e.bad) (K : ℕ) :
    ∃ v : V, let e' := withFirstOutlier e q b v
      diameter e' e'.input = diameter e e.input ∧ K < deadline e' q ∧
      K < lastDeadline e' ∧ ∀ p ≠ q, deadline e' p = deadline e p := by
  let v := e.input q + e.ε * (count n f : V)^K + 1
  let e' := withFirstOutlier e q b v
  have outlier : firstSlots e' q b = v := by
    simp [firstSlots, firstWire, e', withFirstOutlier, hb, effective]
  have own : firstSlots e' q q = e.input q := firstSlots_honest e' q q hq
  have width := firstSlots_sub_le e' q b q
  rw [outlier, own] at width
  have late : K < deadline e' q := by
    by_contra! small
    have hc : (1 : V) ≤ count n f := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have bound := (deadline_width e' q hf).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hc small) e.positive.le)
    change fullWidth e' q ≤ e.ε * (count n f : V)^K at bound
    dsimp [v] at width
    linarith
  exact ⟨v, rfl, late, late.trans_le (deadline_between e' hq).2,
    fun p hp => other_deadline_unchanged e q b p hp v⟩

/-- Theorem 7.20. Every honest observer decides at its finite positive local
deadline, keeps that value, and decides in the actual honest input hull.
Decisions from any two honest observers are within ε, even at unequal clocks. -/
theorem solves_approximate_agreement (e : Execution n f ℝ) :
    ∃ lo ∉ e.bad, ∃ hi ∉ e.bad,
      (∀ q ∉ e.bad, 0 < deadline e q ∧
        (e.input lo ≤ decision e q ∧ decision e q ≤ e.input hi) ∧
        (∀ t < deadline e q, observe e t q = none) ∧
        (∀ t ≥ deadline e q, observe e t q = some (decision e q))) ∧
      ∀ p ∉ e.bad, ∀ q ∉ e.bad, dist (decision e p) (decision e q) ≤ e.ε := by
  obtain ⟨lo, hlo, low⟩ := lower_attained e e.input
  obtain ⟨hi, hhi, high⟩ := upper_attained e e.input
  refine ⟨lo, hlo, hi, hhi, ?_, ?_⟩
  · intro q hq
    have bounds := decision_in_hull e q hq (Nat.zero_le _)
    change lower e e.input ≤ decision e q ∧ decision e q ≤ upper e e.input at bounds
    rw [low, high] at bounds
    exact ⟨deadline_pos e q, bounds, decision_at_deadline e q⟩
  · intro p hp q hq
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [decision_sub_le e q p hq hp], decision_sub_le e p q hp hq⟩

end DistributedAlgorithms.ConvergeApproxAgreement
