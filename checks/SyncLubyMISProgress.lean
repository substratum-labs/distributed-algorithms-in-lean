import DistributedAlgorithms.SyncLubyMISProgress

open scoped ENNReal
open MeasureTheory
open DistributedAlgorithms DistributedAlgorithms.SyncLubyMIS

private def baselinePriority {n : Nat} : Priority n :=
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

private def pathThree (u v : Fin 3) : Bool :=
  decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)

private def descending (_ : Nat) (v : Fin 3) : Fin 81 :=
  if v = 0 then 3 else if v = 1 then 2 else 1

example : terminationRounds pathThree descending = 6 := by
  have hfinish : ∀ v, decision pathThree descending 6 v ≠ none := by decide
  have hfirst : ∀ j < 2, ∃ v, decision pathThree descending (3 * j) v = none := by
    intro j hj
    interval_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  rw [terminationRounds_eq_first_finish descending 2 hfinish hfirst]
  exact_mod_cast (show (3 * 2 : ℕ) = 6 by decide)

example : terminationRounds (fun (_ _ : Fin 0) => false) (fun _ _ => baselinePriority) = 0 := by
  simpa using terminationRounds_eq_first_finish
    (edge := fun (_ _ : Fin 0) => false) (fun _ _ => baselinePriority) 0 (by decide) (by simp)

#print axioms SyncLubyMIS.uniformPrioritySlice_eq_pi
#print axioms SyncLubyMIS.terminationRounds_eq_first_finish
#print axioms SyncLubyMIS.expected_remaining_edges_contract
#print axioms SyncLubyMIS.expected_remaining_edges_contract_measure
#print axioms SyncLubyMIS.terminationRounds_eq_top_of_no_finish
#print axioms SyncLubyMIS.undecided_probability_bound
#print axioms SyncLubyMIS.almost_sure_maximal_independent_set
#print axioms SyncLubyMIS.expected_rounds_log_bound
