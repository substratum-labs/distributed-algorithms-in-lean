import DistributedAlgorithms.IOA.TimedTimeoutSimulation
import Mathlib.Tactic.NormNum

namespace DistributedAlgorithms.IOA.TimedTimeoutSimulation

open GeneralTimed

private def params : Params where
  k := 2
  lo := 1
  hi := 3
  grace := 1
  k_pos := by norm_num
  lo_nonneg := by norm_num
  lo_le_hi := by norm_num
  hi_pos := by norm_num
  grace_pos := by norm_num

-- Both closed endpoints are legal in the specification.
example : ∃ t₀ events t, FiniteRun (targetGTA params) t₀ events t ∧
    observe (targetGTA params).role 0 events = ([(.timeout, 2)], 2) := by
  apply target_timeout_window_achievable
  all_goals norm_num [params]

example : ∃ t₀ events t, FiniteRun (targetGTA params) t₀ events t ∧
    observe (targetGTA params).role 0 events = ([(.timeout, 7)], 7) := by
  apply target_timeout_window_achievable
  all_goals norm_num [params]

-- A countdown cannot time out too early, too late, or twice.
example {s₀ s events} (hr : FiniteRun (sourceGTA params) s₀ events s) :
    (.timeout, 1) ∉ (observe (sourceGTA params).role 0 events).1 ∧
    (.timeout, 8) ∉ (observe (sourceGTA params).role 0 events).1 ∧
    (observe (sourceGTA params).role 0 events).1.length ≤ 1 := by
  rcases source_finiteRun_classify params hr with hempty | ⟨τ, hobs, hlo, hhi⟩
  · simp [hempty]
  · norm_num [params] at hlo hhi
    have hnotEarly : (1 : Real) ≠ τ := by linarith
    have hnotLate : (8 : Real) ≠ τ := by linarith
    simp [hobs, hnotEarly, hnotLate]

-- A long finite run cannot avoid the timeout, even with hidden decrements.
example {s₀ s events} (hr : FiniteRun (sourceGTA params) s₀ events s)
    (helapsed : 7 < (observe (sourceGTA params).role 0 events).2) :
    ∃ τ, (observe (sourceGTA params).role 0 events).1 = [(.timeout, τ)] := by
  have hbound : (params.k : Real) * params.hi + params.grace <
      (observe (sourceGTA params).role 0 events).2 := by
    have hvalue : (params.k : Real) * params.hi + params.grace = 7 := by
      norm_num [params]
    rwa [hvalue]
  obtain ⟨τ, hout, _, _⟩ := source_timeout_of_elapsed_gt params hr hbound
  exact ⟨τ, hout⟩

end DistributedAlgorithms.IOA.TimedTimeoutSimulation

#print axioms DistributedAlgorithms.IOA.TimedTimeoutSimulation.sourcePosActive_of_reachable
#print axioms DistributedAlgorithms.IOA.TimedTimeoutSimulation.timeoutSimulation
#print axioms DistributedAlgorithms.IOA.TimedTimeoutSimulation.source_admissibleTrace_subset_target
#print axioms DistributedAlgorithms.IOA.TimedTimeoutSimulation.source_finiteRun_classify
#print axioms DistributedAlgorithms.IOA.TimedTimeoutSimulation.source_timeout_of_elapsed_gt
#print axioms DistributedAlgorithms.IOA.TimedTimeoutSimulation.target_timeout_window_achievable
#print axioms DistributedAlgorithms.IOA.TimedTimeoutSimulation.target_admissible_must_timeout
