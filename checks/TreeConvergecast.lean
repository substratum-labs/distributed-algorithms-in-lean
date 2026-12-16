import DistributedAlgorithms.TreeConvergecast

open DistributedAlgorithms.Synchronous DistributedAlgorithms.TreeConvergecast

namespace TreeConvergecastChecks

-- Unequal branch depths, two possible parents of 3, and isolated node 4.
def diamond (u v : Fin 5) : Bool :=
  ((u.val == 0 && (v.val == 1 || v.val == 2)) ||
   (v.val == 0 && (u.val == 1 || u.val == 2)) ||
   (u.val == 3 && (v.val == 1 || v.val == 2)) ||
   (v.val == 3 && (u.val == 1 || u.val == 2)))

example : (config diamond 0 2 1 0).result.isNone = true ∧
    ((config diamond 0 2 1 0).received 2).isSome = true ∧
    ((config diamond 0 2 1 0).received 1).isNone = true := by decide

example : ((config diamond 0 2 2 0).result.map fun members =>
    (List.finRange 5).filter members) = some [0, 1, 2, 3] := by decide

example : (delivery (protocol diamond) (config diamond 0 2 0) 3 2).isNone = true ∧
    (delivery (protocol diamond) (config diamond 0 2 0) 3 1).isSome = true ∧
    (delivery (protocol diamond) (config diamond 0 2 1) 3 1).isNone = true := by decide

example : messages (protocol diamond) (setupInput diamond 0 2) 1 = 2 ∧
    messages (protocol diamond) (setupInput diamond 0 2) 2 = 3 ∧
    messages (protocol diamond) (setupInput diamond 0 2) 5 = 3 := by decide

def singleton (_ _ : Fin 1) : Bool := true

example : ((config singleton 0 0 0 0).result.map fun members => members 0) = some true ∧
    messages (protocol singleton) (setupInput singleton 0 0) 2 = 0 := by decide

end TreeConvergecastChecks

#print axioms DistributedAlgorithms.TreeConvergecast.ready_agg_iff_inSubtree
#print axioms DistributedAlgorithms.TreeConvergecast.root_result_iff_reachable
#print axioms DistributedAlgorithms.TreeConvergecast.root_convergecast_complete
#print axioms DistributedAlgorithms.TreeConvergecast.result_persistent
#print axioms DistributedAlgorithms.TreeConvergecast.send_once
#print axioms DistributedAlgorithms.TreeConvergecast.messages_le_total
#print axioms DistributedAlgorithms.TreeConvergecast.messages_from_D
#print axioms DistributedAlgorithms.TreeConvergecast.quiet_from_D
