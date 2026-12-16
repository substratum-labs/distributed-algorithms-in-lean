import DistributedAlgorithms.BFSElection

open DistributedAlgorithms

private def edge (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)

private def uid (u : Fin 3) : Nat :=
  if u == 0 then 10 else if u == 1 then 40 else 20

example : BFSElection.decisionAt edge uid 1 1 = none := by decide
example : BFSElection.decisionAt edge uid 2 0 = some false := by decide
example : BFSElection.decisionAt edge uid 2 1 = some true := by decide
example : BFSElection.decisionAt edge uid 12 2 = some false := by decide

example :
    BFSElection.decisionAt (fun _ _ : Fin 1 => false) (fun _ => 0) 0 0 = some true := by
  decide

example :
    BFSElection.decisionAt (fun _ _ : Fin 3 => false) uid 12 1 = none := by decide

example : Synchronous.messages (BFSElection.protocol edge) uid 6 = 9 := by decide

private def tiedUid (u : Fin 3) : Nat :=
  if u == 2 then 1 else 2

example : BFSElection.decisionAt edge tiedUid 2 0 = some true := by decide
example : BFSElection.decisionAt edge tiedUid 2 1 = some true := by decide

#print axioms BFSElection.run_comp_eq
#print axioms BFSElection.payloadAt_eq_some_iff_walk
#print axioms BFSElection.decisionAt_isSome_iff_all_walks
#print axioms BFSElection.decision_persistent
#print axioms BFSElection.election_correct
#print axioms BFSElection.messages_eq_allRoots
#print axioms BFSElection.quiet_after_cover
#print axioms BFSElection.messages_le_cover_mul_edges
#print axioms BFSElection.eventual_election_strongly_connected
