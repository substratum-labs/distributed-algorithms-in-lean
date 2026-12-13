import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Failure detector histories

A detector returns suspicions from the local observer's point of view. The
failure pattern is independent of these outputs. Time is discrete, and a
process that crashes remains crashed.
-/

namespace DistributedAlgorithms.IOA.AsyncFailureDetector

structure History (n : ℕ) where
  alive : ℕ → Fin n → Prop
  alive_mono : ∀ {s t p}, s ≤ t → alive t p → alive s p
  suspects : ℕ → Fin n → Fin n → Prop

variable {n : ℕ}

namespace History

def Correct (h : History n) (p : Fin n) : Prop :=
  ∀ t, h.alive t p

def StrongCompleteness (h : History n) : Prop :=
  ∀ p, ¬ h.Correct p → ∀ q, h.Correct q → ∃ T, ∀ t ≥ T, h.suspects t q p

def WeakCompleteness (h : History n) : Prop :=
  ∀ p, ¬ h.Correct p → ∃ q, h.Correct q ∧ ∃ T, ∀ t ≥ T, h.suspects t q p

def StrongAccuracy (h : History n) : Prop :=
  ∀ t p q, h.alive t p → h.alive t q → ¬ h.suspects t q p

def WeakAccuracy (h : History n) : Prop :=
  ∃ p, h.Correct p ∧ ∀ t q, h.alive t q → ¬ h.suspects t q p

def EventualStrongAccuracy (h : History n) : Prop :=
  ∃ T, ∀ t ≥ T, ∀ p, h.alive t p → ∀ q, h.alive t q → ¬ h.suspects t q p

def EventualWeakAccuracy (h : History n) : Prop :=
  ∃ p, h.Correct p ∧ ∃ T, ∀ t ≥ T, ∀ q, h.alive t q → ¬ h.suspects t q p

/-- Per-pair completeness yields a single deadline for a finite population. -/
theorem strongCompleteness_iff_common_cutoff (h : History n) :
    h.StrongCompleteness ↔
      ∃ T, ∀ p, ¬ h.Correct p → ∀ q, h.Correct q →
        ∀ t ≥ T, h.suspects t q p := by
  constructor
  · intro hc
    classical
    have bound (pq : Fin n × Fin n) :
        ∃ T, ∀ t ≥ T, ¬ h.Correct pq.1 → h.Correct pq.2 →
          h.suspects t pq.2 pq.1 := by
      by_cases hp : h.Correct pq.1
      · exact ⟨0, fun _ _ hn _ => (hn hp).elim⟩
      by_cases hq : h.Correct pq.2
      · obtain ⟨T, hT⟩ := hc pq.1 hp pq.2 hq
        exact ⟨T, fun t ht _ _ => hT t ht⟩
      · exact ⟨0, fun _ _ _ hy => (hq hy).elim⟩
    choose cutoff hcutoff using bound
    refine ⟨Finset.univ.sup cutoff, fun p hp q hq t ht => ?_⟩
    exact hcutoff (p, q) t
      ((Finset.le_sup (f := cutoff) (Finset.mem_univ (p, q))).trans ht) hp hq
  · rintro ⟨T, hT⟩ p hp q hq
    exact ⟨T, hT p hp q hq⟩

/-- A finite population has a time after which only correct actors are alive. -/
theorem eventually_alive_iff_correct (h : History n) :
    ∃ T, ∀ t ≥ T, ∀ p, h.alive t p ↔ h.Correct p := by
  classical
  have cutoff (p : Fin n) : ∃ t, h.alive t p → h.Correct p := by
    by_cases hp : h.Correct p
    · exact ⟨0, fun _ => hp⟩
    · obtain ⟨t, ht⟩ := not_forall.mp hp
      exact ⟨t, fun ha => (ht ha).elim⟩
  choose bound hbound using cutoff
  refine ⟨Finset.univ.sup bound, fun t ht p => ⟨?_, fun hc => hc t⟩⟩
  exact fun ha => hbound p
    (h.alive_mono ((Finset.le_sup (f := bound) (Finset.mem_univ p)).trans ht) ha)

/-- After the last crash, eventual strong accuracy need only be tested
between correct processes. -/
theorem eventualStrongAccuracy_iff_correct_processes (h : History n) :
    h.EventualStrongAccuracy ↔
      ∃ T, ∀ t ≥ T, ∀ p, h.Correct p → ∀ q, h.Correct q → ¬ h.suspects t q p := by
  constructor
  · rintro ⟨T, haccurate⟩
    exact ⟨T, fun t ht p hp q hq => haccurate t ht p (hp t) q (hq t)⟩
  · rintro ⟨T, haccurate⟩
    obtain ⟨U, hstable⟩ := h.eventually_alive_iff_correct
    refine ⟨max T U, fun t ht p hp q hq => ?_⟩
    exact haccurate t ((le_max_left _ _).trans ht)
      p ((hstable t ((le_max_right _ _).trans ht) p).mp hp)
      q ((hstable t ((le_max_right _ _).trans ht) q).mp hq)

/-- The eventual weak accuracy tests at surviving observers and at then-live
observers are equivalent for a finite crash-stop population. -/
theorem eventualWeakAccuracy_iff_correct_observers (h : History n) :
    h.EventualWeakAccuracy ↔
      ∃ p, h.Correct p ∧ ∃ T, ∀ t ≥ T, ∀ q, h.Correct q → ¬ h.suspects t q p := by
  constructor
  · rintro ⟨p, hp, T, haccurate⟩
    exact ⟨p, hp, T, fun t ht q hq => haccurate t ht q (hq t)⟩
  · rintro ⟨p, hp, T, haccurate⟩
    obtain ⟨U, hstable⟩ := h.eventually_alive_iff_correct
    refine ⟨p, hp, max T U, fun t ht q hq => ?_⟩
    exact haccurate t ((le_max_left _ _).trans ht) q
      ((hstable t ((le_max_right _ _).trans ht) q).mp hq)

end History

end DistributedAlgorithms.IOA.AsyncFailureDetector
