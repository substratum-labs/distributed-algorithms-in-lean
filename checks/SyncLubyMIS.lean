import DistributedAlgorithms.SyncLubyMIS

open DistributedAlgorithms DistributedAlgorithms.SyncLubyMIS

private def leastPriority {n : Nat} : Priority n :=
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩

private def edgeTwo (u v : Fin 2) : Bool :=
  u != v

private def pathThree (u v : Fin 3) : Bool :=
  decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)

private def descending (_ : Nat) (v : Fin 3) : Fin 81 :=
  if v = 0 then 3 else if v = 1 then 2 else 1

-- A winner and its neighbor decide at the stage boundary. The remaining
-- endpoint participates in the next stage with its incident port removed.
example : decision pathThree descending 3 0 = some true := by decide
example : decision pathThree descending 3 1 = some false := by decide
example : decision pathThree descending 3 2 = none := by decide
example : decision pathThree descending 6 2 = some true := by decide

-- Equal samples can stall a stage even over a single edge.
example : decision edgeTwo (fun _ _ => leastPriority) 6 0 = none := by decide
example : decision edgeTwo (fun _ _ => leastPriority) 6 1 = none := by decide

-- An isolated vertex does not need a competing priority to join.
example :
    decision (fun (_ _ : Fin 1) => false) (fun _ _ => leastPriority) 3 0 = some true := by decide

private theorem edgeTwo_undirected : UndirectedLoopless edgeTwo where
  symm := by decide
  loopless := by decide

private theorem tiedPhase_stutters (k : Nat) :
    phaseSpec edgeTwo (fun _ _ => leastPriority) k = initSpec 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepSpec edgeTwo (fun _ => leastPriority) (phaseSpec edgeTwo (fun _ _ => leastPriority) k) =
      initSpec 2
    rw [ih]
    have active : ∀ v, (stepSpec edgeTwo (fun _ => leastPriority) (initSpec 2)).active v = true := by
      decide
    have undecided : ∀ v, (stepSpec edgeTwo (fun _ => leastPriority) (initSpec 2)).dec v = none := by
      decide
    unfold stepSpec initSpec
    congr 1
    · exact funext active
    · exact funext undecided

example (t : Nat) (v : Fin 2) : decision edgeTwo (fun _ _ => leastPriority) t v = none := by
  rw [decision_eq_phase_boundary edgeTwo_undirected,
    decision_boundary_eq_spec edgeTwo_undirected]
  simp [specDecisionAt, tiedPhase_stutters, initSpec]

#print axioms SyncLubyMIS.priorityValue_lt_iff
#print axioms SyncLubyMIS.decision_persistent
#print axioms SyncLubyMIS.decided_never_sends
#print axioms SyncLubyMIS.equal_adjacent_priorities_no_winner
#print axioms SyncLubyMIS.phaseStep_refines
#print axioms SyncLubyMIS.phase_boundary_summary
#print axioms SyncLubyMIS.remainingEdgeAt_congr_round1
#print axioms SyncLubyMIS.decision_independent
#print axioms SyncLubyMIS.decision_rejected_dominated
#print axioms SyncLubyMIS.decision_maximal_independent
#print axioms SyncLubyMIS.IsMaximalIndependentSet.no_strict_superset
#print axioms SyncLubyMIS.all_decided_of_remainingEdge_empty
