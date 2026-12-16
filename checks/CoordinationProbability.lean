import DistributedAlgorithms.CoordinationProbability
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open DistributedAlgorithms.Synchronous DistributedAlgorithms.Omission
open DistributedAlgorithms.CoordinationProbability MeasureTheory
open scoped ENNReal

namespace CoordinationProbabilityChecks

def ownProtocol : Protocol 2 Bool Bool Unit where
  edge := fun _ _ => false
  init := fun _ bit => bit
  send := fun _ _ _ => none
  update := fun _ state _ => state

def ownExperiment : Experiment 2 PUnit Bool Unit where
  protocol := fun _ => ownProtocol
  output := fun _ _ state => state
  horizon := 0
  measurable_vote := by
    intro input _ v
    change MeasurableSet ({_tape | input v = true} : Set PUnit)
    by_cases hv : input v = true <;> simp [hv]

def mixedInput : Fin 2 → Bool := fun v => v == 0

noncomputable def law : Measure PUnit := Measure.dirac PUnit.unit

instance : IsProbabilityMeasure law := by
  unfold law
  infer_instance

theorem ownWeak : WeakValid ownExperiment := by
  intro mask tape v
  rfl

theorem ownSuccess : allTrueProb law ownExperiment (fun _ => true) allOpen = 1 := by
  unfold allTrueProb law
  apply Measure.dirac_apply_of_mem
  intro v
  rfl

theorem ownDisagreement : disagreementProb law ownExperiment mixedInput allBlocked = 1 := by
  unfold disagreementProb law
  apply Measure.dirac_apply_of_mem
  exact ⟨0, 1, by decide⟩

theorem ownNotVeto : ¬ Veto ownExperiment := by
  intro veto
  have h := veto mixedInput allBlocked PUnit.unit 0 1 (by decide)
  contradiction

-- At zero rounds weak validity still permits positive success and unit disagreement.
example : allTrueProb law ownExperiment (fun _ => true) allOpen ≤ 1 := by
  have h := weak_tradeoff law ownExperiment (by decide) ownWeak 1
    (fun _ _ => prob_le_one)
  simpa [ownExperiment] using h

-- With strong veto the same zero-round bound vanishes, regardless of the error budget.
example (e : Experiment 2 PUnit S M) (hr : e.horizon = 0) (veto : Veto e) :
    allTrueProb law e (fun _ => true) allOpen = 0 := by
  have h := veto_tradeoff law e (by decide) veto 1 (fun _ _ => prob_le_one)
  simpa [hr, nonpos_iff_eq_zero] using h

end CoordinationProbabilityChecks

#print axioms measurableSet_voteEvent
#print axioms measurableSet_allTrueEvent
#print axioms measurableSet_disagreementEvent
#print axioms marginal_le
#print axioms allTrueProb_le_voteProb
#print axioms weak_tradeoff_of_distinct
#print axioms veto_tradeoff_of_distinct
#print axioms weak_tradeoff
#print axioms veto_tradeoff
