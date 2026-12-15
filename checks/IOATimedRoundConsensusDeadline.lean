import DistributedAlgorithms.IOA.TimedRoundConsensusDeadline

open DistributedAlgorithms.IOA.TimedHeartbeatDetector
open DistributedAlgorithms.IOA.TimedRoundConsensus
open DistributedAlgorithms.IOA.TimedRoundConsensusDeadline

namespace TimedRoundConsensusDeadlineChecks

variable {n : ℕ} {P : TimingParams} {E : Execution n P}

/-- A send alone cannot be used as an observed final decision, even if the process
later completes the round. -/
private theorem no_decision_at_final_send
    (proto : Protocol E) (input : Fin n → Bool) {f s : ℕ} {q : Fin n}
    (hs : proto.send f q = some s) :
    observedDecision proto input f s q = none := by
  cases hc : proto.finish f q with
  | none => exact observedDecision_none_of_not_finished proto input hc
  | some c =>
    obtain ⟨s', hs', hlt⟩ := proto.finish_after_send hc
    rw [hs] at hs'
    cases hs'
    exact observedDecision_none_of_lt proto input hc hlt

/-- With no crashes, the round-zero deadline has no timeout surcharge. -/
private theorem failure_free_deadline
    (proto : Protocol E) (input : Fin n → Bool) {q : Fin n}
    (hcrash : crashedCount E = 0) (hq : Correct E q) :
    ∃ c bit, proto.finish 0 q = some c ∧ E.time c ≤ P.d + 5 * P.b ∧
      observedDecision proto input 0 c q = some bit := by
  obtain ⟨c, bit, hfin, htime, hdec⟩ :=
    correct_decides_by proto input 0 (Nat.le_of_eq hcrash) hq
  exact ⟨c, bit, hfin, by simpa using htime, hdec c le_rfl⟩

#print axioms failure_free_deadline
#print axioms crash_detection_finite_horizon
#print axioms crashedCountBy_lt_of_new_crash
#print axioms crashedCountBy_le_crashedCount
#print axioms round_step_bound
#print axioms round_invariant_deadline
#print axioms correct_round_finish_deadline_actual_crashes
#print axioms correct_finish_deadline
#print axioms correct_observedDecision_after_deadline
#print axioms no_decision_at_final_send
#print axioms exists_safe_threshold
#print axioms correct_decides_by

end TimedRoundConsensusDeadlineChecks
