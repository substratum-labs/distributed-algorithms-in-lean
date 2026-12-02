import DistributedAlgorithms.BFSParents
import DistributedAlgorithms.BFSTraffic

open DistributedAlgorithms.Synchronous DistributedAlgorithms.BFS

def loopEdge (_ _ : Fin 1) : Bool := true
example : messages (protocol loopEdge 0) (fun _ => ()) 3 = 1 := by decide
example : (run (protocol loopEdge 0) (fun _ => ()) 3 0).parent = none := by decide

def diamond (u v : Fin 5) : Bool :=
  (u.val == 0 && (v.val == 1 || v.val == 2)) ||
  ((u.val == 1 || u.val == 2) && v.val == 3) ||
  (u.val == 3 && v.val == 4) || (u.val == 4 && v.val == 3)
example : (run (protocol diamond 0) (fun _ => ()) 2 3).parent = some 1 := by decide
example : (run (protocol diamond 0) (fun _ => ()) 5 3).parent = some 1 := by decide
example : messages (protocol diamond 0) (fun _ => ()) 6 = 6 := by decide
example : messages (flood diamond) (fun v => v == 0) 6 > 6 := by decide

def disconnected (u v : Fin 3) : Bool := u.val == 1 && v.val == 2
example : messages (protocol disconnected 0) (fun _ => ()) 5 = 0 := by decide
example : (run (protocol disconnected 0) (fun _ => ()) 5 2).marked = false := by decide
example : messages (protocol (fun (_ _ : Fin 1) => false) 0) (fun _ => ()) 3 = 0 := by decide

#print axioms DistributedAlgorithms.BFS.marked_iff_walk
#print axioms DistributedAlgorithms.BFS.marked_edge_next
#print axioms DistributedAlgorithms.BFS.parent_persistent
#print axioms DistributedAlgorithms.BFS.root_parent

-- Negative control: an unreachable node cannot satisfy the bounded walk predicate.
example (t : Nat) : ¬ Walk disconnected (fun v => v == 0) t 2 := by
  intro h
  have reach := (marked_iff_walk disconnected 0 t 2).mpr h
  have onlyRoot : ∀ (t : Nat) (v : Fin 3),
      (run (protocol disconnected 0) (fun _ => ()) t v).marked = true → v = 0 := by
    intro t v hv
    induction t generalizing v with
    | zero => simpa [run, protocol] using hv
    | succ t ih =>
      have step := (step_marked_iff disconnected 0 _ v).mp hv
      rcases step with old | ⟨u, edge, active⟩
      · exact ih v old
      · have ur := ih u (active_marked disconnected 0 u t active)
        subst u
        simp [disconnected] at edge
  have := onlyRoot t 2 reach
  contradiction

#print axioms DistributedAlgorithms.BFS.first_marked_iff

def competing (u v : Fin 4) : Bool :=
  (u.val == 0 && (v.val == 1 || v.val == 2)) ||
  (u.val == 1 && (v.val == 0 || v.val == 3)) ||
  (u.val == 2 && v.val == 1)
example : (run (protocol competing 0) (fun _ => ()) 1 1).parent = some 0 := by decide
example : (run (protocol competing 0) (fun _ => ()) 4 1).parent = some 0 := by decide
example : (run (protocol competing 0) (fun _ => ()) 4 0).parent = none := by decide
example : messages (protocol competing 0) (fun _ => ()) 5 = 5 := by decide
#print axioms DistributedAlgorithms.BFS.first_discovery_parent
#print axioms DistributedAlgorithms.BFS.parent_edge

#print axioms DistributedAlgorithms.BFS.parent_at_discovery
#print axioms DistributedAlgorithms.BFS.marked_parent_chain
#print axioms DistributedAlgorithms.BFS.edgeSends_succ
#print axioms DistributedAlgorithms.BFS.messages_le_edges
#print axioms DistributedAlgorithms.BFS.exists_cover
#print axioms DistributedAlgorithms.BFS.messages_eq_reachable_edges
#print axioms DistributedAlgorithms.BFS.quiet_after_cover

-- The terminal vertex broadcasts back along a real edge one round after discovery.
example : messages (protocol diamond 0) (fun _ => ()) 3 = 5 ∧
    messages (protocol diamond 0) (fun _ => ()) 4 = 6 ∧
    edgeSends diamond 0 4 3 4 = 1 := by decide

-- A reachable self-loop counts once, and an edge in a disconnected component counts zero.
def separated (u v : Fin 3) : Bool := (u == 0 && v == 0) || (u == 1 && v == 2)
example : edgesFrom separated (fun _ => true) = 2 ∧
    messages (protocol separated 0) (fun _ => ()) 5 = 1 ∧
    edgeSends separated 0 1 2 5 = 0 := by decide
