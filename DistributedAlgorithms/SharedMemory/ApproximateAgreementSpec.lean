import DistributedAlgorithms.SharedMemory.SetAgreement
import Mathlib.Basic.Real.Basic

/-! Interval validity and decision completion for Lynch §12.5.3. -/

namespace DistributedAlgorithms.SharedMemory.ApproximateAgreement

open IOA
open StoppingRMWAgreement (Action)
open SetAgreement (DecisionMapping DecisionsExtend TraceDecisionValidity)

variable {n : Nat}

/-- Every decision lies between two input values, and every pair of decisions
is at distance at most the common tolerance. -/
def approximateAgreementMapping (n : Nat) (ε : ℝ) (positive : 0 < ε) :
    DecisionMapping n ℝ where
  allowed x d :=
    (∀ i, ∃ lo hi, x lo ≤ d i ∧ d i ≤ x hi) ∧
    (∀ i j, |d i - d j| ≤ ε)
  nonempty x := by
    classical
    by_cases h : Nonempty (Fin n)
    · let i₀ := Classical.choice h
      exact ⟨fun _ => x i₀, fun _ => ⟨i₀, i₀, le_rfl, le_rfl⟩,
        fun _ _ => by simpa using positive.le⟩
    · exact ⟨x, fun i => (h ⟨i⟩).elim, fun i => (h ⟨i⟩).elim⟩

/-- Each decision lies in the interval of values input before that decision. -/
def TraceIntervalValidity (w : Word (Action n ℝ)) : Prop :=
  ∀ {k i v}, w.get? k = some (.decide i v) →
    ∃ l h p q a b, l < k ∧ h < k ∧
      w.get? l = some (.init p a) ∧ w.get? h = some (.init q b) ∧ a ≤ v ∧ v ≤ b

/-- Every pair of observable decisions counts, including decisions at ports
that later stop. -/
def TraceApproximation (ε : ℝ) (w : Word (Action n ℝ)) : Prop :=
  ∀ {k l i j u v}, w.get? k = some (.decide i u) →
    w.get? l = some (.decide j v) → |u - v| ≤ ε

theorem traceDecisionValidity_of_properties {ε : ℝ} (positive : 0 < ε)
    {w : Word (Action n ℝ)} (ports : SetAgreement.PortWellFormed w)
    (interval : TraceIntervalValidity w) (close : TraceApproximation ε w) :
    TraceDecisionValidity (approximateAgreementMapping n ε positive) w := by
  classical
  intro _ x matchInput
  by_cases h : ∃ k i v, w.get? k = some (.decide i v)
  · obtain ⟨k₀, i₀, v₀, root⟩ := h
    let observed (i : Fin n) := ∃ k v, w.get? k = some (.decide i v)
    let d (i : Fin n) :=
      if h : observed i then Classical.choose (Classical.choose_spec h) else v₀
    have witness (i : Fin n) : ∃ k j, w.get? k = some (.decide j (d i)) := by
      by_cases hi : observed i
      · exact ⟨Classical.choose hi, i, by
          rw [show d i = _ from dite_eq_left hi]
          exact Classical.choose_spec (Classical.choose_spec hi)⟩
      · exact ⟨k₀, i₀, by simpa only [d, dite_eq_right hi] using root⟩
    refine ⟨d, ⟨?_, ?_⟩, ?_⟩
    · intro i
      obtain ⟨k, j, dec⟩ := witness i
      obtain ⟨l, h, p, q, a, b, _, _, hp, hq, ha, hb⟩ := interval dec
      exact ⟨p, q, matchInput hp ▸ ha, matchInput hq ▸ hb⟩
    · intro i j
      obtain ⟨_, _, hi⟩ := witness i
      obtain ⟨_, _, hj⟩ := witness j
      exact close hi hj
    · intro k i v dec
      have hi : observed i := ⟨k, v, dec⟩
      have chosen := Classical.choose_spec (Classical.choose_spec hi)
      have same := ports.unique_decide chosen dec
      rw [show d i = _ from dite_eq_left hi]
      have atK : w.get? k = some (.decide i (Classical.choose (Classical.choose_spec hi))) := by
        rw [← same]
        exact chosen
      exact (Action.decide.inj (Option.some.inj (atK.symm.trans dec))).2
  · obtain ⟨d, hd⟩ := (approximateAgreementMapping n ε positive).nonempty x
    exact ⟨d, hd, fun {k i v} dec => (h ⟨k, i, v, dec⟩).elim⟩

end DistributedAlgorithms.SharedMemory.ApproximateAgreement
