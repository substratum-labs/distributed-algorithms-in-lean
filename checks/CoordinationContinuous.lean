import DistributedAlgorithms.CoordinationContinuous

open DistributedAlgorithms.CoordinationContinuous
open DistributedAlgorithms.CoordinationThreshold
open DistributedAlgorithms.Omission
open MeasureTheory Set
open scoped ENNReal

private def pairEdge (u v : Fin 2) : Bool := u != v
private def rootSignal (v : Fin 2) : Bool := v == 0

private theorem low :
    minModLevel pairEdge rootSignal allOpen 0 1 (by decide) = 1 := by decide

private theorem high :
    maxModLevel pairEdge rootSignal allOpen 0 1 (by decide) = 2 := by decide

example : IsProbabilityMeasure (cutoffLaw (3 / 2)) := cutoffLaw_probability (by norm_num)

example : (1 : ℝ) ∈ successEvent pairEdge 0 rootSignal allOpen 1 := by
  rw [successEvent_eq (by decide), low]
  norm_num [mem_Ioc]

example : (2 : ℝ) ∈ disagreementEvent pairEdge 0 rootSignal allOpen 1 := by
  rw [disagreementEvent_eq (by decide), low, high]
  norm_num [mem_Ioc]

example : (0 : ℝ) ∉ successEvent pairEdge 0 rootSignal allOpen 1 := by
  rw [successEvent_eq (by decide), low]
  norm_num [mem_Ioc]

example : cutoffLaw (3 / 2) (disagreementEvent pairEdge 0 rootSignal allOpen 1) =
    ENNReal.ofReal (1 / 2) / ENNReal.ofReal (3 / 2) := by
  rw [disagreement_probability (by decide), low, high]
  norm_num [min_def]

example (cutoff : ℝ) (p : Fin 2) :
    vote pairEdge 0 (fun _ => false) allOpen 1 cutoff p = false :=
  vote_false_without_causal_signal (by decide) _ _ _ _ _ _ p (fun _ _ => rfl)

#print axioms vote_eq_true_iff
#print axioms vote_false_without_causal_signal
#print axioms successEvent_eq
#print axioms disagreementEvent_eq
#print axioms cutoffLaw_probability
#print axioms success_probability
#print axioms disagreement_probability
#print axioms disagreement_probability_le
#print axioms success_length_sandwich
#print axioms success_probability_sandwich
