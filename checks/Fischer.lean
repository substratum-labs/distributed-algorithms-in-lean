import DistributedAlgorithms.SharedMemory.Fischer

open DistributedAlgorithms.SharedMemory.Fischer

#print axioms mutual_exclusion
#print axioms ownership_interval
#print axioms controlled_must_step
#print axioms releasing_return_bound
#print axioms trying_progress
#print axioms boundary_mutual_exclusion_violation

private def unitDelay : Params := ⟨1, 1, 1, by norm_num, by norm_num, by decide⟩
private def strictDelay : Params := ⟨1, 1, 2, by norm_num, by norm_num, by decide⟩

/-- At equality a legal same-time ordering reaches two critical occupants. -/
theorem equality_control :
    ∃ s : State 2, Reachable unitDelay s ∧ s.pc 0 = .crit ∧ s.pc 1 = .crit :=
  two_process_boundary_counterexample (by norm_num [unitDelay])

/-- Adding a local delay step rules out the same observation at every prefix. -/
theorem strict_control :
    ¬ ∃ s : State 2, Reachable strictDelay s ∧ s.pc 0 = .crit ∧ s.pc 1 = .crit := by
  rintro ⟨s, hr, h0, h1⟩
  have h : (0 : Fin 2) = 1 :=
    mutual_exclusion (P := strictDelay) (by norm_num [strictDelay]) hr h0 h1
  exact (by decide : (0 : Fin 2) ≠ 1) h

#print axioms equality_control
#print axioms strict_control
