import DistributedAlgorithms.SharedMemory.FischerSProgress

open DistributedAlgorithms.SharedMemory.FischerS
open DistributedAlgorithms.SharedMemory.FischerS.Timed

private def separated : TimingParams := ⟨1, 2, 3, 4⟩
private def equality : TimingParams := ⟨1, 2, 2, 4⟩

private theorem separated_valid : separated.ProgressValid := by
  norm_num [separated, TimingParams.ProgressValid, TimingParams.WellFormed]

private theorem equality_wellFormed : equality.WellFormed := by
  norm_num [equality, TimingParams.WellFormed]

example : ¬ equality.ProgressValid := by
  norm_num [equality, TimingParams.ProgressValid]

-- A strictly separated check gives collective progress with an explicit bound.
example (exec : TimedExec separated 2) {k : Nat}
    (htry : ((exec.state k).core.pc proc0).isTrying)
    (hempty : ∀ j, (exec.state k).core.pc j ≠ .crit) :
    ∃ m > k, (exec.state m).now ≤ (exec.state k).now + 28 ∧
      ∃ j, (exec.state m).core.pc j = .crit := by
  obtain ⟨m, hkm, htime, j, hj⟩ := trying_progress_bounded separated_valid exec htry hempty
  refine ⟨m, hkm, ?_, j, hj⟩
  norm_num [separated] at htime
  linarith

-- At equality the identical atomic protocol stays safe but can remain trying forever.
example :
    (∀ (exec : TimedExec equality 2) (k : Nat) (i j : Fin 2),
      (exec.state k).core.pc i = .crit → (exec.state k).core.pc j = .crit → i = j) ∧
    (∃ (exec : TimedExec equality 2) (k : Nat),
      exec.state 0 = TimedState.initWith 2 none ∧
      ((exec.state k).core.pc proc0).isTrying ∧
      (∀ j, (exec.state k).core.pc j ≠ .crit) ∧
      ¬ (∃ m, k < m ∧ ∃ j, (exec.state m).core.pc j = .crit)) :=
  twoProcess_sharp_boundary_counterexample equality_wellFormed rfl none

#print axioms inner_solo_trying_progress
#print axioms inner_one_concurrent_progress
#print axioms inner_exit_progress
#print axioms timed_mutual_exclusion
#print axioms timedExec_must_step
#print axioms timedInv_step
#print axioms outer_protected_ownership
#print axioms at_most_one_inner
#print axioms inner_trying_progress
#print axioms exit_progress_bounded
#print axioms exit_progress
#print axioms busy_turn_to_writeX_bounded
#print axioms trying_progress_bounded
#print axioms trying_progress
#print axioms timed_trapTrace_reachable
#print axioms timed_trap_infinite_exec
#print axioms twoProcess_sharp_boundary_counterexample
