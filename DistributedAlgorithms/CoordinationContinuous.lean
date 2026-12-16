import DistributedAlgorithms.CoordinationThreshold
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal

namespace DistributedAlgorithms.CoordinationContinuous

open Omission CausalClipping CoordinationInformation CoordinationThreshold

/-- A positive real cutoff is encoded once at the root by its natural ceiling. -/
noncomputable def vote {n : ℕ} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (cutoff : ℝ) (p : Fin n) : Bool :=
  if 0 < cutoff then localVote (execState edge root ⌈cutoff⌉₊ input mask rounds p)
  else false

theorem vote_eq_true_iff {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ)
    (cutoff : ℝ) (p : Fin n) :
    vote edge root input mask rounds cutoff p = true ↔
      0 < cutoff ∧ cutoff ≤ (modLevel edge input mask root rounds p : ℝ) := by
  unfold vote
  by_cases h : 0 < cutoff
  · simp only [h, ite_true, true_and]
    unfold localVote
    rw [execState_key, execState_height_eq_modLevel hn]
    cases heard : inCone edge mask rounds p 0 root with
    | false =>
      rw [modLevel_eq_zero_of_no_root hn edge input mask root rounds p heard]
      simp [not_le.mpr h]
    | true =>
      simp
  · simp [h]

theorem vote_false_without_causal_signal {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (cutoff : ℝ)
    (p : Fin n)
    (hin : ∀ q, inCone edge mask rounds p 0 q = true → input q = false) :
    vote edge root input mask rounds cutoff p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hv := (vote_eq_true_iff hn edge root input mask rounds cutoff p).mp h
  rw [modLevel_eq_zero_of_no_signal hn edge input mask root rounds p hin,
    Nat.cast_zero] at hv
  exact (not_le_of_gt hv.1) hv.2

/-- The cutoffs that produce true votes at every process. -/
def successEvent {n : ℕ} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) : Set ℝ :=
  {x | ∀ p, vote edge root input mask rounds x p = true}

/-- The cutoffs for which at least one true and one false vote occur. -/
def disagreementEvent {n : ℕ} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) : Set ℝ :=
  {x | (∃ p, vote edge root input mask rounds x p = true) ∧
       (∃ p, vote edge root input mask rounds x p = false)}

theorem successEvent_eq {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) :
    successEvent edge root input mask rounds =
      Ioc 0 (minModLevel edge input mask root rounds (by omega) : ℝ) := by
  ext x
  change (∀ p, vote edge root input mask rounds x p = true) ↔ _
  simp only [vote_eq_true_iff hn, mem_Ioc]
  constructor
  · intro h
    exact h (minModNode edge input mask root rounds (by omega))
  · rintro ⟨hx, hmin⟩ p
    have hp := minModLevel_le edge input mask root rounds (by omega) p
    exact ⟨hx, hmin.trans (by exact_mod_cast hp)⟩

theorem disagreementEvent_eq {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) :
    disagreementEvent edge root input mask rounds =
      Ioc (minModLevel edge input mask root rounds (by omega) : ℝ)
          (maxModLevel edge input mask root rounds (by omega) : ℝ) := by
  ext x
  change ((∃ p, vote edge root input mask rounds x p = true) ∧
    (∃ p, vote edge root input mask rounds x p = false)) ↔ _
  simp only [vote_eq_true_iff hn, ← Bool.not_eq_true, mem_Ioc]
  constructor
  · rintro ⟨⟨p, hpos, hp⟩, q, hq⟩
    have hlo := minModLevel_le edge input mask root rounds (by omega) q
    have hhi := le_maxModLevel edge input mask root rounds (by omega) p
    exact ⟨(show _ ≤ (_ : ℝ) by exact_mod_cast hlo).trans_lt
      (lt_of_not_ge fun h => hq ⟨hpos, h⟩), hp.trans (by exact_mod_cast hhi)⟩
  · rintro ⟨hlo, hhi⟩
    have hpos : 0 < x := (Nat.cast_nonneg _).trans_lt hlo
    exact ⟨⟨maxModNode edge input mask root rounds (by omega), hpos, hhi⟩,
      minModNode edge input mask root rounds (by omega), fun h => (not_le_of_gt hlo) h.2⟩

/-- Normalized Lebesgue law on the interval of cutoffs `(0, B]`. -/
noncomputable def cutoffLaw (B : ℝ) : Measure ℝ :=
  (ENNReal.ofReal B)⁻¹ • volume.restrict (Ioc 0 B)

theorem cutoffLaw_probability {B : ℝ} (hB : 0 < B) : IsProbabilityMeasure (cutoffLaw B) := by
  rw [isProbabilityMeasure_iff, cutoffLaw, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hB) ENNReal.ofReal_lt_top.ne

private theorem cutoffLaw_Ioc (B lo hi : ℝ) (hlo : 0 ≤ lo) :
    cutoffLaw B (Ioc lo hi) = ENNReal.ofReal (min B hi - lo) / ENNReal.ofReal B := by
  rw [cutoffLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc,
    Ioc_inter_Ioc, max_eq_left hlo, min_comm hi B, Real.volume_Ioc, smul_eq_mul,
    ENNReal.div_eq_inv_mul]

theorem success_probability {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (B : ℝ) :
    cutoffLaw B (successEvent edge root input mask rounds) =
      ENNReal.ofReal (min B (minModLevel edge input mask root rounds (by omega) : ℝ)) /
        ENNReal.ofReal B := by
  rw [successEvent_eq hn, cutoffLaw_Ioc _ _ _ le_rfl, sub_zero]

theorem disagreement_probability {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (B : ℝ) :
    cutoffLaw B (disagreementEvent edge root input mask rounds) =
      ENNReal.ofReal (min B (maxModLevel edge input mask root rounds (by omega) : ℝ) -
        (minModLevel edge input mask root rounds (by omega) : ℝ)) / ENNReal.ofReal B := by
  rw [disagreementEvent_eq hn, cutoffLaw_Ioc _ _ _ (Nat.cast_nonneg _)]

theorem disagreement_probability_le {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (B : ℝ) :
    cutoffLaw B (disagreementEvent edge root input mask rounds) ≤ (ENNReal.ofReal B)⁻¹ := by
  rw [disagreement_probability hn, ENNReal.div_eq_inv_mul]
  have hcast : (maxModLevel edge input mask root rounds (by omega) : ℝ) ≤
      (minModLevel edge input mask root rounds (by omega) : ℝ) + 1 := by
    exact_mod_cast maxModLevel_le_minModLevel_succ hn edge input mask root rounds
  have hwidth : min B (maxModLevel edge input mask root rounds (by omega) : ℝ) -
      (minModLevel edge input mask root rounds (by omega) : ℝ) ≤ 1 := by
    linarith [min_le_right B (maxModLevel edge input mask root rounds (by omega) : ℝ)]
  have hmass := ENNReal.ofReal_le_ofReal hwidth
  rw [ENNReal.ofReal_one] at hmass
  calc
    _ ≤ (ENNReal.ofReal B)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _

theorem success_length_sandwich {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (B : ℝ) :
    let ordinary : ℝ := minInformationLevel edge input mask rounds (by omega)
    let modified : ℝ := minModLevel edge input mask root rounds (by omega)
    min B ordinary - 1 ≤ min B modified ∧ min B modified ≤ min B ordinary := by
  dsimp
  have hlo : (minModLevel edge input mask root rounds (by omega) : ℝ) ≤
      (minInformationLevel edge input mask rounds (by omega) : ℝ) := by
    exact_mod_cast minModLevel_le_minInformationLevel hn edge input mask root rounds
  have hhi : (minInformationLevel edge input mask rounds (by omega) : ℝ) ≤
      (minModLevel edge input mask root rounds (by omega) : ℝ) + 1 := by
    exact_mod_cast minInformationLevel_le_minModLevel_succ hn edge input mask root rounds
  exact ⟨le_min (by linarith [min_le_left B (minInformationLevel edge input mask rounds (by omega) : ℝ)])
    (by linarith [min_le_right B (minInformationLevel edge input mask rounds (by omega) : ℝ)]),
    min_le_min_left B hlo⟩

/-- Compared with the ordinary information level, the success mass loses at most
one unit of cutoff width before normalization. -/
theorem success_probability_sandwich {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (B : ℝ) :
    let cap := min B (minInformationLevel edge input mask rounds (by omega) : ℝ)
    let success := cutoffLaw B (successEvent edge root input mask rounds)
    ENNReal.ofReal (cap - 1) / ENNReal.ofReal B ≤ success ∧
      success ≤ ENNReal.ofReal cap / ENNReal.ofReal B := by
  dsimp
  rw [success_probability hn]
  obtain ⟨hlo, hhi⟩ := success_length_sandwich hn edge root input mask rounds B
  constructor
  · exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hlo) _
  · exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hhi) _

end DistributedAlgorithms.CoordinationContinuous
