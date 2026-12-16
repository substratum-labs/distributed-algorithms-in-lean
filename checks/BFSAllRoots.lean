import DistributedAlgorithms.BFSAllRoots
open DistributedAlgorithms
private def edges (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0) || (u == 0 && v == 2)
example : BFSAllRoots.distanceAt edges 0 0 0 = some 0 := by decide
example : BFSAllRoots.distanceAt edges 1 1 2 = none := by decide
example : BFSAllRoots.distanceAt edges 2 1 2 = some 2 := by decide
example : BFSAllRoots.distanceAt edges 1 2 0 = some 1 := by decide
example : BFSAllRoots.distanceAt edges 12 3 0 = none := by decide
example : BFSAllRoots.distanceAt edges 12 0 3 = none := by decide

example :
    Synchronous.messages (BFSAllRoots.protocol edges) (fun _ => ()) 2 = 8 := by decide
example :
    Synchronous.messages (BFSAllRoots.protocol edges) (fun _ => ()) 3 = 11 := by decide
example :
    Synchronous.messages (BFSAllRoots.protocol edges) (fun _ => ()) 6 = 11 := by decide

#print axioms BFSAllRoots.run_bfs_eq
#print axioms BFSAllRoots.distanceAt_eq_some_iff
#print axioms BFSAllRoots.distanceAt_persistent
#print axioms BFSAllRoots.distanceAt_unreachable
#print axioms BFSAllRoots.distanceAt_isSome_at_cover
#print axioms BFSAllRoots.run_delivery_isSome_iff
#print axioms BFSAllRoots.quiet_after_cover
#print axioms BFSAllRoots.messages_le_cover_mul_edges
#print axioms BFSAllRoots.exists_cover_all
