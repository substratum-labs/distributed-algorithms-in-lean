import DistributedAlgorithms.SynchronousIO

open DistributedAlgorithms.SynchronousIO

private def pathEdge (u v : Fin 3) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)

private def relay : Protocol 3 Bool Bool Bool Unit Bool where
  edge := pathEdge
  init := fun _ input => input
  prepare := fun _ old input => old || input
  send := fun _ ready _ => if ready then some () else none
  update := fun _ ready inbox => ready || (List.finRange 3).any (fun u => (inbox u).isSome)
  observe := fun _ state => if state then some true else none

private def quiet : Fin 3 → Bool := fun _ => false
private def pulse (t : Nat) (v : Fin 3) : Bool := t == 1 && v.val == 0

example : run relay quiet pulse 1 0 = false := by decide
example : run relay quiet pulse 2 1 = true := by decide
example : run relay quiet pulse 2 2 = false := by decide
example : run relay quiet pulse 3 2 = true := by decide

private def writer : Protocol 1 (Option Bool) (Option Bool) (Option Bool) Unit Bool where
  edge := fun _ _ => false
  init := fun _ input => input
  prepare := fun _ _ proposed => proposed
  send := fun _ _ _ => none
  update := fun _ prepared _ => prepared
  observe := fun _ state => state

private def proposals (t : Nat) (_ : Fin 1) : Option Bool :=
  if t == 0 then some false else if t == 1 then some true else none

example : (run (latchOutputs writer) (fun _ => none) proposals 0 0).2 = none := by decide
example : (run (latchOutputs writer) (fun _ => none) proposals 1 0).2 = some false := by decide
example : run writer (fun _ => none) proposals 2 0 = some true := by decide
example : (run (latchOutputs writer) (fun _ => none) proposals 2 0).2 = some false := by decide
example : (run (latchOutputs writer) (fun _ => none) proposals 3 0).2 = some false := by decide
example : (run (latchOutputs writer) (fun _ => some true) proposals 1 0).2 = some true := by decide

example : delivery relay (pulse 1) (run relay quiet pulse 1) 0 2 = none := by decide
example : delivery relay (pulse 1) (run relay quiet pulse 1) 0 1 = some () := by decide
example : delivery relay (pulse 1) (run relay quiet pulse 1) 1 2 = none := by decide
example : run relay quiet pulse 1 = run relay quiet (fun _ _ => false) 1 := by
  apply run_eq_of_schedule_prefix
  intro t ht
  have : t = 0 := by omega
  subst t
  rfl

example : outputPrefix relay quiet pulse 0 2 = [] := by decide
example : outputPrefix relay quiet pulse 3 2 = [none, none, none] := by decide
example : encodedOutputPrefix relay quiet pulse 4 2 = [none, none, none, some true] := by decide
example : ¬ IsLegalHistory relay quiet pulse (fun _ _ => false) := by
  intro legal
  have agreement := (isLegalHistory_iff_eq_run relay quiet pulse (fun _ _ => false)).mp legal
  have atSecondBoundary := congrFun (congrFun agreement 2) 1
  change false = true at atSecondBoundary
  contradiction

#print axioms DistributedAlgorithms.SynchronousIO.encode_run
#print axioms DistributedAlgorithms.SynchronousIO.encode_delivery
#print axioms DistributedAlgorithms.SynchronousIO.encode_outputPrefix
#print axioms DistributedAlgorithms.SynchronousIO.isLegalHistory_iff_eq_run
#print axioms DistributedAlgorithms.SynchronousIO.run_eq_of_schedule_prefix
#print axioms DistributedAlgorithms.SynchronousIO.initialOnly_run
#print axioms DistributedAlgorithms.SynchronousIO.latchOutputs_state
#print axioms DistributedAlgorithms.SynchronousIO.latchOutputs_step
#print axioms DistributedAlgorithms.SynchronousIO.latchOutputs_persists
