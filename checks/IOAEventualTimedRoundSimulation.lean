import DistributedAlgorithms.IOA.EventualTimedRoundSimulation

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.EventualTimedRoundSimulation

/-- A round returns sender 1's payload, if it has one. This makes misplaced
messages observable even when a process crosses several boundaries at once. -/
private def receivingRound : RoundAlgo 2 Nat Nat where
  init := fun _ => 0
  send := fun _ _ state => state
  finalize := fun _ _ state inbox => (inbox 1).getD state

private def started := (simServiceStep (fixedBoundaries 0 2) receivingRound 0 0
  (simInitState receivingRound 0) []).1

/-- Early arrivals are buffered, exact tags are used as each round closes,
and crossed rounds are visited in order. -/
example :
    (simServiceStep (fixedBoundaries 0 2) receivingRound 0 4 started
      [⟨1, 1, 22⟩, ⟨0, 1, 11⟩]).2 = [(1, 11), (2, 22)] := by decide

private def advanced := (simServiceStep (fixedBoundaries 0 2) receivingRound 0 4 started
  [⟨1, 1, 22⟩, ⟨0, 1, 11⟩]).1

/-- Replayed traffic from a completed round cannot change a later payload. -/
example :
    (simServiceStep (fixedBoundaries 0 2) receivingRound 0 6 advanced
      [⟨0, 1, 99⟩, ⟨1, 1, 77⟩]).2 = [(3, 22)] := by decide

/-- No new boundary means no second emission for the same round. -/
example :
    (simServiceStep (fixedBoundaries 0 2) receivingRound 0 1 started []).2 = [] := by decide

/-- A wire occurrence with no causal earlier send cannot create a delivery mask. -/
example {E : EventualDistributedClock.Execution 2 0}
    (X : TaggedExecution E (fixedBoundaries 0 2) receivingRound)
    (h : ∀ i j, X.taggedDelivered i j 0 1 0 → i = j) :
    inducedMask X 0 1 0 = false := by
  cases hm : inducedMask X 0 1 0
  · rfl
  · obtain ⟨i, j, _, _, _, hd, _⟩ := (inducedMask_eq_true X 0 1 0).mp hm
    exact (Nat.ne_of_lt (X.taggedDelivered_valid i j 0 1 0 hd).2 (h i j hd)).elim

example : growingBoundaries 0 7 - growingBoundaries 0 6 = 13 := by decide

#print axioms simState_equiv_abstractRun
#print axioms eventual_round_delivery
#print axioms algA_sim_decision_persistent
#print axioms algA_sim_uniform_agreement
#print axioms algA_sim_unanimous_validity
#print axioms algA_sim_termination
#print axioms real_consensus_fixed_width
#print axioms real_consensus_growing
