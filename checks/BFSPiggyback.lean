import DistributedAlgorithms.BFSPiggyback

open DistributedAlgorithms DistributedAlgorithms.Synchronous

namespace BFSPiggybackChecks

def edge (u v : Fin 5) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || ((u == 1 || u == 2) && v == 3)

def input (v : Fin 5) : Nat := 41 + v.val

def protocol := BFSPiggyback.protocol (Payload := Nat) edge 0

example : (run protocol input 0 0).payload = some 41 := by decide
example : (run protocol input 1 3).payload = none := by decide
example : (run protocol input 2 3).payload = some 41 := by decide
example : (run protocol input 2 3).bfs.parent = some 1 := by decide
example : (run protocol input 5 4).payload = none := by decide
example : (run protocol input 5 3).payload = some 41 := by decide
example : messages protocol input 0 = 0 := by decide
example : messages protocol input 1 = 2 := by decide
example : messages protocol input 2 = 4 := by decide
example : messages protocol input 5 = 4 := by decide

def singleton := BFSPiggyback.protocol (Payload := Nat) (n := 1) (fun _ _ => true) 0

example : (run singleton (fun _ => 7) 2 0).bfs.parent = none := by decide
example : messages singleton (fun _ => 7) 3 = 1 := by decide

#print axioms BFSPiggyback.run_projection
#print axioms BFSPiggyback.delivery_eq
#print axioms BFSPiggyback.payload_iff_walk
#print axioms BFSPiggyback.messages_eq_bfs
#print axioms BFSPiggyback.broadcast_by_cover
#print axioms BFSPiggyback.messages_eq_reachable_edges

end BFSPiggybackChecks
