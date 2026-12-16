import DistributedAlgorithms.BFSDirectedCompletion

open DistributedAlgorithms Synchronous BFSDirectedCompletion

private def cycleEdge (u v : Fin 3) : Bool := v.val == (u.val + 1) % 3
private def cycleState (t : Nat) (v : Fin 3) : State 3 :=
  run (protocol cycleEdge 0) (fun _ => ()) t v

private def singletonEdge (_ _ : Fin 1) : Bool := false
private def singletonState (t : Nat) : State 1 :=
  run (protocol singletonEdge 0) (fun _ => ()) t 0

-- The root's child has no reverse link and finishes strictly before the root.
example : cycleEdge 0 1 = true ∧ cycleEdge 1 0 = false := by decide
example : (cycleState 4 0).done = false := by decide
example : (cycleState 13 0).done = true := by decide
example : ((cycleState 13 1).tags 0).isKnown = false := by decide
example : doneTagEdgeSends cycleEdge 0 1 1 2 13 = 1 := by decide
example : doneTagMessages cycleEdge 0 1 13 = 3 := by decide
example : (singletonState 0).done = false := by decide
example : (singletonState 1).done = true := by decide
example : messages (protocol singletonEdge 0) (fun _ => ()) 1 = 0 := by decide

#print axioms BFSDirectedCompletion.run_reg_eq
#print axioms BFSDirectedCompletion.tag_sound_origin_done
#print axioms BFSDirectedCompletion.done_children_done_strict
#print axioms BFSDirectedCompletion.root_done_implies_all_reachable_done
#print axioms BFSDirectedCompletion.completion_complete
#print axioms BFSDirectedCompletion.quiet_after_deadline
#print axioms BFSDirectedCompletion.messages_le_deadline
#print axioms BFSDirectedCompletion.doneTagEdgeSends_le_one
#print axioms BFSDirectedCompletion.doneTagMessages_le_edges
#print axioms BFSDirectedCompletion.doneTagRecords_le
#print axioms BFSDirectedCompletion.root_doneTagMessages_zero
