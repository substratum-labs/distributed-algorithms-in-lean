import DistributedAlgorithms.BFSTermination

open DistributedAlgorithms
open BFSTermination

namespace BFSTerminationChecks

def path (u v : Fin 4) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
  (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1)

def diamond (u v : Fin 4) : Bool :=
  let flank (x : Fin 4) := x == 1 || x == 2
  flank u != flank v
def forward (u v : Fin 2) : Bool := u == 0 && v == 1
def singleton (_ _ : Fin 1) : Bool := true

-- The isolated fourth vertex cannot contribute to completion or traffic.
example : (runTerm path 0 14 0).done = false := by decide
example : (runTerm path 0 15 0).done = true := by decide
example : (runTerm path 0 24 0).done = true := by decide
example : (runTerm path 0 24 3).done = false := by decide
example : Synchronous.messages (protocol path 0) path 15 = 10 := by decide
example : Synchronous.messages (protocol path 0) path 24 = 10 := by decide

-- Two searches arrive together at vertex 3. Only vertex 1 gets a parent reply.
example : (macroRun diamond 0 2 1).reply 3 = some true := by decide
example : (macroRun diamond 0 2 2).reply 3 = some false := by decide
example : (runTerm diamond 0 15 0).done = true := by decide
example : Synchronous.messages (protocol diamond 0) diamond 15 = 19 := by decide

-- The reverse reply would have to use an absent edge.
example : (runTerm forward 0 18 0).done = false := by decide

-- A loop gets a reply but does not create a child.
example : (runTerm singleton 0 3 0).done = true := by decide
example : Synchronous.messages (protocol singleton 0) singleton 9 = 2 := by decide

end BFSTerminationChecks

#print axioms DistributedAlgorithms.BFSTermination.bfs_projection_runTerm
#print axioms DistributedAlgorithms.BFSTermination.reply_iff
#print axioms DistributedAlgorithms.BFSTermination.childDone_iff
#print axioms DistributedAlgorithms.BFSTermination.safety_all_reachable_done
#print axioms DistributedAlgorithms.BFSTermination.root_done_persistent
#print axioms DistributedAlgorithms.BFSTermination.liveness_bound
#print axioms DistributedAlgorithms.BFSTermination.liveness_exists
#print axioms DistributedAlgorithms.BFSTermination.edgeSends_boundary
#print axioms DistributedAlgorithms.BFSTermination.messages_eq_after_bound
#print axioms DistributedAlgorithms.BFSTermination.quiet_after_bound
