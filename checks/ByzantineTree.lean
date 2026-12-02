import DistributedAlgorithms.ByzantineAgreement
open DistributedAlgorithms.ByzantineTree

example : normalizeSlot (V := Nat) [] = none := by decide
example : normalizeSlot [(some 0 : Option Nat)] = some 0 := by decide
example : normalizeSlot [(some 1 : Option Nat), some 1] = none := by decide
example : normalizeSlot [(none : Option Nat)] = none := by decide

private def splitExecution : Execution 3 Bool where
  input := fun p => p.val == 0
  good := fun p => p.val != 2
  fallback := false
  faultyWire := fun t q _ l =>
    if t == 0 then [some true]
    else [some (Bool.xor (q.val == 0) (l.head!.val % 2 == 1))]

private def splitDecision (q : Fin 3) : Bool :=
  resolve (history splitExecution 2 q) false 2 []

example : (splitDecision 0, splitDecision 1) = (true, false) := by decide
example : history splitExecution 1 0 [2] = true := by decide
example : history splitExecution 1 1 [2] = true := by decide
example : history splitExecution 2 0 [0, 2] = true := by decide
example : history splitExecution 2 1 [0, 2] = false := by decide

private def four : Execution 4 Bool where
  input := fun p => p.val == 0
  good := fun p => p.val != 3
  fallback := false
  faultyWire := fun t q _ _ => if t == 0 then [some (q.val == 0)] else []

private def fourDecision (q : Fin 4) : Bool := resolve (history four 2 q) false 2 []
example : history four 1 0 [3] = true := by decide
example : history four 1 1 [3] = false := by decide
example : history four 2 0 [3, 0] = true := by decide
example : history four 2 1 [3, 0] = true := by decide
example : (fourDecision 0, fourDecision 1, fourDecision 2) = (false, false, false) := by decide
example : history four 1 0 [0] = true := by decide
example : history four 2 0 [0, 3] = false := by decide
example : vote ([] : List (Fin 2)) (fun p => p.val == 0) false = false := by decide
example : resolve (n := 1) (fun _ => true) false 1 [] = true := by decide

#print axioms eligible_size
#print axioms eligible_honest_majority
#print axioms honestBundle_mem
#print axioms history_persist
#print axioms history_fresh
#print axioms honest_raw

-- One raw disagreement about sender 3 disappears when its child votes are resolved.
example : resolve (history four 2 0) false 1 [3] = false ∧
    resolve (history four 2 1) false 1 [3] = false := by decide
example : observe four 1 1 0 = none ∧ observe four 1 2 0 = some false ∧
    observe four 1 3 0 = some false := by decide
example : decision splitExecution 1 0 ≠ decision splitExecution 1 1 := by decide
private def one : Execution 1 (Option Nat) where
  input := fun _ => none
  good := fun _ => true
  fallback := some 19
  faultyWire := fun _ _ _ _ => []
example : observe one 0 0 0 = none ∧ observe one 0 1 0 = some none := by decide
example : parseHonest (1 : Fin 3) [] (honestWire 0 0 (fun _ => 7)) = [] := by decide
#print axioms honestWire_lookup
#print axioms history_stable
#print axioms honest_last
#print axioms honest_prefix_cover
#print axioms agreement
#print axioms honest_unanimity
#print axioms termination
