import DistributedAlgorithms.ResourceAllocation.ColoringTiming

open DistributedAlgorithms.ResourceAllocation
open DistributedAlgorithms.ResourceAllocation.Coloring

private def sharedPair : Needs 2 (Fin 2) := fun _ => {0, 1}

example : ProperColoring sharedPair id :=
  fun _ _ _ _ _ hne => hne

example : ¬ ProperColoring sharedPair (fun _ => (0 : Fin 2)) := by
  intro proper
  exact proper 0 0 (by decide) 1 (by decide) (by decide) rfl

-- A waiter remains in the same phase behind the head. An immediately
-- reentering predecessor goes behind the promoted waiter.
example :
    let idx : Fin 1 := 0
    let waiting := pollStep (1 : Fin 2) idx [0]
    let rejoined := pollStep (0 : Fin 2) idx (FIFOQueue.dequeue waiting.2)
    waiting = (.trying idx, [0, 1]) ∧
    rejoined = (.trying idx, [1, 0]) ∧
    pollStep (1 : Fin 2) idx rejoined.2 = (.leaveTry, [1, 0]) := by
  decide

#check properColoring_iff_resourceEdge
#check waiting_chain_length_le_colors
#print axioms Coloring.wellFormed
#print axioms Coloring.exclusion
#print axioms Coloring.waiting_chain_length_le_colors

#check lemma_11_5_sum
#check lemma_11_5_printed
#check tryingTimeBound_zero_colors
#check tryingTimeBound_of_le_one
#check theorem_11_6_of_properColoring
#print axioms Coloring.lemma_11_5_sum
#print axioms Coloring.lemma_11_5_printed
#print axioms Coloring.independentEntryProgress
#print axioms Coloring.theorem_11_6_of_properColoring
