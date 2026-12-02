import DistributedAlgorithms.ConvergeApproxAgreementWire

/-! # Iteration through the earliest honest decision

Lynch, *Distributed Algorithms* (1996), §7.2, Claims 7.18–7.19 and
Theorem 7.20. The honest hull nests at every boundary. The factor-c bound
uses only rounds in which every honest process still updates. -/

namespace DistributedAlgorithms.ConvergeApproxAgreement

variable {n f : ℕ} {V : Type*}
variable [Field V] [LinearOrder V] [IsStrictOrderedRing V] [Archimedean V]
variable (e : Execution n f V)

def firstDeadline := (honest e).inf' (honest_nonempty e) (deadline e)
def lastDeadline := (honest e).sup' (honest_nonempty e) (deadline e)

theorem deadline_between {q : Fin n} (hq : q ∉ e.bad) :
    firstDeadline e ≤ deadline e q ∧ deadline e q ≤ lastDeadline e :=
  ⟨Finset.inf'_le _ ((mem_honest e).2 hq), Finset.le_sup' _ ((mem_honest e).2 hq)⟩

theorem firstDeadline_attained : ∃ q ∉ e.bad, firstDeadline e = deadline e q := by
  simpa only [firstDeadline, mem_honest] using
    Finset.exists_mem_eq_inf' (honest_nonempty e) (deadline e)

theorem lastDeadline_attained : ∃ q ∉ e.bad, lastDeadline e = deadline e q := by
  simpa only [lastDeadline, mem_honest] using
    Finset.exists_mem_eq_sup' (honest_nonempty e) (deadline e)

/-- The maximum local deadline is exactly the first boundary by which every
honest decision is observable. -/
theorem all_decided_iff (t : ℕ) :
    (∀ q ∉ e.bad, (observe e t q).isSome) ↔ lastDeadline e ≤ t := by
  constructor
  · intro all
    obtain ⟨q, hq, last⟩ := lastDeadline_attained e
    rw [last]
    by_contra! early
    simpa [(decision_at_deadline e q).1 t early] using all q hq
  · intro ready q hq
    have h := (deadline_between e hq).2.trans ready
    simp [(decision_at_deadline e q).2 t h]

theorem boundary_mem_previous (t : ℕ) (q : Fin n) (hq : q ∉ e.bad) :
    lower e (run e t).value ≤ (run e (t+1)).value q ∧
      (run e (t+1)).value q ≤ upper e (run e t).value := by
  rw [value_succ]
  split
  · apply update_mem _ e.size e.bad e.budget
    intro p hp
    rw [honest_slot e t q p hp]
    exact honest_bounds e _ hp
  · exact honest_bounds e _ hq

theorem hull_nested {r t : ℕ} (h : r ≤ t) :
    lower e (run e r).value ≤ lower e (run e t).value ∧
      upper e (run e t).value ≤ upper e (run e r).value := by
  induction t, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ t _ ih =>
    obtain ⟨a, ha, low⟩ := lower_attained e (run e (t+1)).value
    obtain ⟨b, hb, high⟩ := upper_attained e (run e (t+1)).value
    rw [low, high]
    exact ⟨ih.1.trans (boundary_mem_previous e t a ha).1,
      (boundary_mem_previous e t b hb).2.trans ih.2⟩

theorem diameter_succ_le (hf : 0 < f) {t : ℕ} (active : t < firstDeadline e) :
    diameter e (run e (t+1)).value ≤ diameter e (run e t).value / count n f := by
  obtain ⟨a, ha, low⟩ := lower_attained e (run e (t+1)).value
  obtain ⟨b, hb, high⟩ := upper_attained e (run e (t+1)).value
  rw [diameter, low, high, value_succ, value_succ,
    ite_eq_left (active.trans_le (deadline_between e hb).1),
    ite_eq_left (active.trans_le (deadline_between e ha).1)]
  apply update_sub_le _ _ e.size hf e.bad e.budget
  · intro p hp
    rw [honest_slot e t b p hp, honest_slot e t a p hp]
  · intro p hp
    rw [honest_slot e t b p hp]
    exact honest_bounds e _ hp

theorem iterated_diameter (hf : 0 < f) {t : ℕ} (through : t ≤ firstDeadline e) :
    diameter e (run e t).value ≤ diameter e e.input / (count n f : V)^t := by
  induction t with
  | zero => simp [run, initial]
  | succ t ih =>
    rw [pow_succ, ← div_div]
    exact (diameter_succ_le e hf (by omega)).trans
      (div_le_div_of_nonneg_right (ih (by omega)) (Nat.cast_nonneg _))

/-- Without faults, every observer decides the same full-vector mean in
round one. This includes a one-process system. -/
theorem no_fault_round_one (e : Execution n 0 V) (q : Fin n) :
    deadline e q = 1 ∧ (run e 1).value q = mean e.input ∧
      (∀ t < 1, observe e t q = none) ∧ ∀ t ≥ 1, observe e t q = some (mean e.input) := by
  have clean : e.bad = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e.budget)
  have clock : deadline e q = 1 := by simp [deadline]
  have inputs : firstSlots e q = e.input := by
    funext p
    exact firstSlots_honest e q p (by simp [clean])
  have common : (run e 1).value q = mean e.input := by
    rw [value_succ, ite_eq_left (deadline_pos e q), slots_zero, inputs]
    simp [update]
  exact ⟨clock, common, by simpa only [clock, common] using decision_at_deadline e q⟩

/-- By this boundary the diameter meets the tolerance. It may have met it
earlier, including before any decision. -/
theorem diameter_at_firstDeadline : diameter e (run e (firstDeadline e)).value ≤ e.ε := by
  obtain ⟨q, _, first⟩ := firstDeadline_attained e
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · rw [first, (no_fault_round_one e q).1]
    obtain ⟨a, _, low⟩ := lower_attained e (run e 1).value
    obtain ⟨b, _, high⟩ := upper_attained e (run e 1).value
    rw [diameter, low, high, (no_fault_round_one e a).2.1, (no_fault_round_one e b).2.1, sub_self]
    exact e.positive.le
  · have hc : (0 : V) < count n f := by exact_mod_cast Nat.zero_lt_succ _
    refine (iterated_diameter e hf (le_refl _)).trans ((div_le_iff₀ (pow_pos hc _)).2 ?_)
    rw [first]
    exact (diameter_le_fullWidth e q).trans (deadline_width e q hf)

/-- An honest-input-width bound suffices for tolerance even if no observer
has stopped yet. After the first decision, use hull nesting. -/
theorem tolerance_of_input_width (hf : 0 < f) (t : ℕ)
    (fits : diameter e e.input ≤ e.ε * (count n f : V)^t) :
    diameter e (run e t).value ≤ e.ε := by
  rcases le_total t (firstDeadline e) with h | h
  · have hc : (0 : V) < count n f := by exact_mod_cast Nat.zero_lt_succ _
    exact (iterated_diameter e hf h).trans ((div_le_iff₀ (pow_pos hc _)).2 fits)
  · obtain ⟨lo, hi⟩ := hull_nested e h
    exact (sub_le_sub hi lo).trans (diameter_at_firstDeadline e)

def decision (q : Fin n) := (run e (deadline e q)).value q

theorem decision_in_hull (q : Fin n) (hq : q ∉ e.bad) {t : ℕ} (ht : t ≤ deadline e q) :
    lower e (run e t).value ≤ decision e q ∧ decision e q ≤ upper e (run e t).value := by
  obtain ⟨lo, hi⟩ := hull_nested e ht
  obtain ⟨h₁, h₂⟩ := honest_bounds e (run e (deadline e q)).value hq
  exact ⟨lo.trans h₁, h₂.trans hi⟩

theorem decision_sub_le (p q : Fin n) (hp : p ∉ e.bad) (hq : q ∉ e.bad) :
    decision e p - decision e q ≤ e.ε := by
  have h₁ := (decision_in_hull e p hp (deadline_between e hp).1).2
  have h₂ := (decision_in_hull e q hq (deadline_between e hq).1).1
  exact (sub_le_sub h₁ h₂).trans (diameter_at_firstDeadline e)

end DistributedAlgorithms.ConvergeApproxAgreement
