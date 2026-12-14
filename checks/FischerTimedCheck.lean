import DistributedAlgorithms.SharedMemory.FischerTimedCheck

open DistributedAlgorithms.SharedMemory
open Fischer (Params State PC)

#print axioms FischerTimedCheck.reachable_project
#print axioms FischerTimedCheck.exec_project
#print axioms FischerTimedCheck.mutual_exclusion
#print axioms FischerTimedCheck.two_process_boundary_counterexample

private def equalityDelay : Params := ⟨1, 2, 2, by norm_num, by norm_num, by decide⟩
private def strictDelay : Params := ⟨1, 1, 2, by norm_num, by norm_num, by decide⟩

/-- The equality counterexample survives the erasure of a counted no-op. -/
theorem fischer_timed_check_equality :
    ∃ s : State 2, FischerTimedCheck.Reachable equalityDelay s ∧
      s.core.pc 0 = .crit ∧ s.core.pc 1 = .crit :=
  FischerTimedCheck.two_process_boundary_counterexample (by norm_num [equalityDelay])

/-- The identical observation is unreachable once the strict inequality holds. -/
theorem fischer_timed_check_strict :
    ¬ ∃ s : State 2, FischerTimedCheck.Reachable strictDelay s ∧
      s.core.pc 0 = .crit ∧ s.core.pc 1 = .crit := by
  rintro ⟨s, hr, h0, h1⟩
  have h : (0 : Fin 2) = 1 :=
    FischerTimedCheck.mutual_exclusion (by norm_num [strictDelay]) hr h0 h1
  exact (by decide : (0 : Fin 2) ≠ 1) h

#print axioms fischer_timed_check_equality
#print axioms fischer_timed_check_strict
