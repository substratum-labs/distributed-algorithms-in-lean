import DistributedAlgorithms.QuorumReduction
open DistributedAlgorithms.QuorumReduction

example : mostAux (fun x : Nat => if x = 1 then 2 else 1) [1, 2, 1, 3] = some 1 := by decide
example : mostAux (fun _ : Nat => 1) [2, 1] = some 2 := by decide
example : mostAux (fun _ : Nat => 0) [] = none := by decide

private def mixed : Execution 7 Nat where
  input := fun p => if p.val < 3 then 0 else 1
  good := fun p => p.val < 5
  fallback := 99
  firstWire := fun q _ => if q.val < 3 then some (some 0) else none
  secondWire := fun q _ => if q.val == 0 then some (some 0) else none

-- Five reports meet the inclusive threshold at receiver 0; another honest
-- receiver votes false while still identifying the same plurality.
example : (candidate mixed 2 0, candidate mixed 2 3) = (some 0, none) := by decide
example : (vote mixed 2 0, vote mixed 2 3) = (true, false) := by decide
example : (plurality mixed 2 0, plurality mixed 2 3) = (some 0, some 0) := by decide
example : (decision mixed 2 (fun _ => true) 0, decision mixed 2 (fun _ => true) 3) = (0, 0) := by decide
example : decision mixed 2 (fun _ => false) 0 = 99 := by decide

private def optExecution : Execution 1 (Option Nat) where
  input := fun _ => none
  good := fun _ => true
  fallback := some 9
  firstWire := fun _ _ => none
  secondWire := fun _ _ => none

example : candidate optExecution 0 0 = some none := by decide
example : plurality optExecution 0 0 = some none := by decide
example : decision optExecution 0 (fun _ => true) 0 = none := by decide
example : timedDecision optExecution 0 (DistributedAlgorithms.ByzantineTree.observe
    (eigExecution optExecution 0 (fun _ _ _ _ => [])) 0) 2 0 = none := by decide
example : timedDecision optExecution 0 (DistributedAlgorithms.ByzantineTree.observe
    (eigExecution optExecution 0 (fun _ _ _ _ => [])) 0) 3 0 = some none := by decide

private def noReports : Execution 3 Nat where
  input := fun p => p.val
  good := fun _ => false
  fallback := 0
  firstWire := fun _ _ => none
  secondWire := fun _ _ => none
example : plurality noReports 0 0 = none := by decide
example : decision noReports 0 (fun _ => true) 0 = 0 := by decide

#print axioms unique_candidate
#print axioms agreement
#print axioms honest_unanimity
#print axioms eig_contract
#print axioms timed_eig

example : firstTraffic mixed = 30 ∧ secondTraffic mixed 2 = 30 := by decide
example : secondPacket mixed 2 3 0 = some none := by decide
example : (decision mixed 2 (DistributedAlgorithms.ByzantineTree.decision
    (eigExecution mixed 2 (fun _ _ _ _ => [])) 2) 0,
    decision mixed 2 (DistributedAlgorithms.ByzantineTree.decision
    (eigExecution mixed 2 (fun _ _ _ _ => [])) 2) 3) = (0, 0) ∨
    (decision mixed 2 (DistributedAlgorithms.ByzantineTree.decision
    (eigExecution mixed 2 (fun _ _ _ _ => [])) 2) 0,
    decision mixed 2 (DistributedAlgorithms.ByzantineTree.decision
    (eigExecution mixed 2 (fun _ _ _ _ => [])) 2) 3) = (99, 99) := by decide
#print axioms eig_agreement
#print axioms eig_honest_unanimity
#print axioms firstTraffic_bound
#print axioms secondTraffic_bound

private def pluralityFixture : Execution 6 Nat where
  input := fun _ => 4
  good := fun _ => false
  fallback := 0
  firstWire := fun _ _ => none
  secondWire := fun _ p => if p.val < 3 then some (some 0)
    else if p.val < 5 then some (some 1) else some (some 2)
-- Two reports win a 2–2–1 tie by port order; there is no strict majority.
example : (count (secondRow pluralityFixture 0 0) 0,
    count (secondRow pluralityFixture 0 0) 1,
    count (secondRow pluralityFixture 0 0) 2,
    plurality pluralityFixture 0 0) = (2, 2, 1, some 0) := by decide
example : decision pluralityFixture 0 (fun _ => true) 0 = 0 := by decide

private def wireKinds : Execution 3 (Option Nat) where
  input := fun _ => some 8
  good := fun _ => false
  fallback := none
  firstWire := fun _ p => if p.val == 1 then some none else none
  secondWire := fun _ p => if p.val == 1 then some (some none) else some none
example : (firstRow wireKinds 0 1, firstRow wireKinds 0 2) = (none, none) := by decide
example : (secondRow wireKinds 0 0 1, secondRow wireKinds 0 0 2) = (some none, none) := by decide
example : count (firstRow mixed 0) 0 = 7 - 2 := by decide
example : count (secondRow mixed 2 0) 0 = 7 - 2 := by decide
