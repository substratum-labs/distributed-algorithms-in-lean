import DistributedAlgorithms.TurpinCoanTiming
open DistributedAlgorithms.TurpinCoan

private def singleton : Execution 1 (Option Nat) where
  input := fun _ => none
  good := fun _ => true
  absent := some 19
  fallback := some 23
  valueWire := fun _ _ => none
  flagWire := fun _ _ => false

example : valueRow singleton 0 0 = none := by decide
example : perplexed singleton 0 0 = false := by decide
example : alert singleton 0 0 = false := by decide
example : decision singleton 0 (fun _ => false) 0 = none := by decide

private def four : Execution 4 Nat where
  input := fun p => if p.val < 2 then 0 else 1
  good := fun p => p.val != 3
  absent := 9
  fallback := 7
  valueWire := fun q _ => if q.val == 0 then some 0 else some 1
  flagWire := fun q _ => q.val == 0

-- Exact half of n-f rounds upward to perplexity; the faulty port equivocates.
example : (differences four 0, perplexed four 1 0) = (1, false) := by decide
example : (differences four 2, perplexed four 1 2) = (2, true) := by decide
example : (valueRow four 0 3, valueRow four 1 3) = (0, 1) := by decide
example : (flagRow four 1 0 3, flagRow four 1 1 3) = (true, false) := by decide
example : decision four 1 (fun _ => true) 2 = 7 := by decide

private def tie : Execution 2 Nat where
  input := fun p => p.val
  good := fun _ => true
  absent := 5
  fallback := 9
  valueWire := fun _ _ => none
  flagWire := fun _ _ => false

-- This tie need not be a reachable recovery ballot under n > 3f.
example : recovery tie 2 0 = 9 := by decide
example : eig_decision singleton 0 (fun _ _ _ _ => []) 0 = none := by decide

#print axioms local_content_support
#print axioms local_enough_content
#print axioms content_inputs_equal
#print axioms eig_contract
#print axioms eig_termination

private def five : Execution 5 Nat where
  input := fun p => if p.val < 3 then 0 else 1
  good := fun p => p.val != 4
  absent := 0
  fallback := 7
  valueWire := fun q _ => if q.val == 1 then some 1 else some 0
  flagWire := fun q _ => q.val == 0

-- With n=5,f=1, exactly two mismatches are at the threshold.
example : (differences five 0, perplexed five 1 0) = (1, false) := by decide
example : (differences five 1, perplexed five 1 1) = (2, true) := by decide
example : recovery five 1 1 = 0 := by decide
example : decision five 1 (fun _ => false) 1 = 0 := by decide
example : decision five 1 (fun _ => true) 1 = 7 := by decide
example : eig_decision singleton 0 (fun _ _ _ _ => []) 0 = none := by decide
#print axioms recovery_of_content
#print axioms agreement
#print axioms honest_unanimity
#print axioms eig_agreement
#print axioms eig_honest_unanimity

example : (alert five 1 0, alert five 1 1) = (true, false) := by decide
example : (decision five 1 (fun _ => false) 0,
           decision five 1 (fun _ => false) 1,
           decision five 1 (fun _ => false) 2,
           decision five 1 (fun _ => false) 3) = (0, 0, 0, 0) := by decide
example : (decision five 1 (fun _ => true) 0,
           decision five 1 (fun _ => true) 3) = (7, 7) := by decide

private def belowBudget : Execution 4 Nat :=
  { four with good := fun _ => true, input := fun _ => 7 }
example : (perplexed belowBudget 1 0, alert belowBudget 1 0,
           decision belowBudget 1 (fun _ => false) 0) = (false, false, 7) := by decide
#print axioms eig_observe_alignment

private def silentBits : Nat → Fin 5 → Fin 5 → List (Fin 5) → List (Option Bool) :=
  fun _ _ _ _ => []
example : (eig_decision five 1 silentBits 0, eig_decision five 1 silentBits 1,
           eig_decision five 1 silentBits 2, eig_decision five 1 silentBits 3) =
          (0, 0, 0, 0) := by decide

example : valueTraffic five = 16 ∧ flagTraffic five 1 = 8 := by decide
example : valuePacket singleton 0 0 = none ∧ flagPacket singleton 0 0 0 = none := by decide
example : timed_decision singleton 0
    (DistributedAlgorithms.ByzantineTree.observe (eigExecution singleton 0 (fun _ _ _ _ => [])) 0)
    2 0 = none := by decide
example : timed_decision singleton 0
    (DistributedAlgorithms.ByzantineTree.observe (eigExecution singleton 0 (fun _ _ _ _ => [])) 0)
    3 0 = some none := by decide
#print axioms timed_composition
#print axioms timed_eig
#print axioms valueRow_packets
#print axioms flagRow_packets
#print axioms valueTraffic_exact
#print axioms flagTraffic_exact
