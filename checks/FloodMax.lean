import DistributedAlgorithms.FloodMax

open DistributedAlgorithms.FloodMax
open DistributedAlgorithms.Synchronous

namespace FloodMaxChecks

def cycle (u v : Fin 3) : Bool := (u.val + 1) % 3 == v.val
def input (v : Fin 3) : Nat := v.val + 1

example : (run (protocol cycle 2 false) input 1 0).status = .unknown := by decide
example : (run (protocol cycle 2 false) input 2 2).status = .leader := by decide
example : (run (protocol cycle 2 true) input 2 0).status = .nonleader := by decide
example : (run (protocol cycle 2 true) input 2 1).status = .nonleader := by decide
example : (run (protocol cycle 2 true) input 2 2).status = .leader := by decide
example : (run (protocol cycle 2 true) input 4 2).status = .leader := by decide
example : messages (protocol cycle 2 false) input 4 = 6 := by decide
example : messages (protocol cycle 2 true) input 4 = 4 := by decide
example : (run (protocol (fun _ _ : Fin 1 => false) 0 true) (fun _ => 0) 0 0).status =
    .leader := by decide

end FloodMaxChecks

#print axioms DistributedAlgorithms.FloodMax.election_correct
#print axioms DistributedAlgorithms.FloodMax.basic_messages
#print axioms DistributedAlgorithms.FloodMax.optimized_messages_bound
#print axioms DistributedAlgorithms.FloodMax.status_unknown_before_deadline
#print axioms DistributedAlgorithms.FloodMax.roundMessages_eq_zero_after_deadline
#print axioms DistributedAlgorithms.FloodMax.edge_propagate
