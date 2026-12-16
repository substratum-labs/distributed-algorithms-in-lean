import DistributedAlgorithms.BFSDirectedRegistration

open DistributedAlgorithms Synchronous BFSDirectedRegistration

private def cycleEdge (u v : Fin 3) : Bool := v.val == (u.val + 1) % 3

private def cycleState (t : Nat) (v : Fin 3) : State 3 :=
  run (protocol cycleEdge 0) (fun _ => ()) t v

example : cycleEdge 0 1 = true ∧ cycleEdge 1 0 = false := by decide
example : portReply cycleEdge 0 (cycleState 2 0) 1 = none := by decide
example : portReply cycleEdge 0 (cycleState 3 0) 1 = some .accept := by decide
example : portReply cycleEdge 1 (cycleState 4 1) 2 = some .accept := by decide
example : portReply cycleEdge 2 (cycleState 4 2) 0 = some .reject := by decide
example : (List.finRange 3).all (fun v => allPortsReplied cycleEdge v (cycleState 4 v)) = true := by
  decide
example : isAcceptedChild cycleEdge 0 (cycleState 4 0) 2 = false := by decide
example : messages (protocol cycleEdge 0) (fun _ => ()) 5 = 5 := by decide
example : messages (protocol cycleEdge 0) (fun _ => ()) 7 = 5 := by decide
example : tagEdgeSends cycleEdge 0 1 2 0 7 = 1 := by decide

private def singletonEdge (_ _ : Fin 1) : Bool := true

example :
    portReply singletonEdge 0 (run (protocol singletonEdge 0) (fun _ => ()) 0 0) 0 =
      some .reject := by decide
example : messages (protocol singletonEdge 0) (fun _ => ()) 2 = 1 := by decide

#print axioms DistributedAlgorithms.BFSDirectedRegistration.run_bfs_eq
#print axioms DistributedAlgorithms.BFSDirectedRegistration.notice_sound
#print axioms DistributedAlgorithms.BFSDirectedRegistration.reply_sound
#print axioms DistributedAlgorithms.BFSDirectedRegistration.children_exact_of_allPortsReplied
#print axioms DistributedAlgorithms.BFSDirectedRegistration.registration_complete
#print axioms DistributedAlgorithms.BFSDirectedRegistration.quiet_after_deadline
#print axioms DistributedAlgorithms.BFSDirectedRegistration.messages_le_deadline
#print axioms DistributedAlgorithms.BFSDirectedRegistration.tagEdgeSends_le_one
#print axioms DistributedAlgorithms.BFSDirectedRegistration.tagMessages_le_edges
