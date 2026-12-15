import DistributedAlgorithms.VariableSpeedElection

namespace DistributedAlgorithms.VariableSpeedElection.Checks

private def singleton : Fin 1 → Nat := fun _ => 3
private def adjacent : Fin 2 → Nat := fun i => if i.val = 0 then 2 else 1
private def concurrent : Fin 3 → Nat := fun i => match i.val with
  | 0 => 1
  | 1 => 5
  | _ => 2
private def sparse : Fin 5 → Nat := fun i => match i.val with
  | 0 => 5
  | 1 => 2
  | 2 => 8
  | 3 => 3
  | _ => 4

example : (run singleton 7 0).elected = false := by decide
example : sentAt singleton 7 0 = some 3 := by decide
example : (run singleton 8 0).elected = true := by decide
example : prefixMessageCount singleton 11 = 1 := by decide

example : sentAt adjacent 3 0 = some 1 := by decide
example : sentAt adjacent 3 1 = none := by decide
example : (run adjacent 4 1).elected = true := by decide
example : (run adjacent 4 0).elected = false := by decide
example : prefixMessageCount adjacent 7 = 2 := by decide

-- A larger token is sent in the same round as a winning-token relay.
example : sentAt concurrent 3 1 = some 1 := by decide
example : sentAt concurrent 3 2 = some 2 := by decide
example : roundMessageCount concurrent 3 = 2 := by decide
example : (run concurrent 5 0).elected = false := by decide
example : (run concurrent 6 0).elected = true := by decide
example : sentAt concurrent 6 2 = none := by decide
example : prefixMessageCount concurrent 9 = 4 := by decide

example : (run sparse 19 1).elected = false := by decide
private theorem sparse_at_election : (run sparse 20 1).elected = true := by decide
example : (run sparse 23 1).elected = true :=
  run_elected_mono sparse (by decide : 20 ≤ 23) 1 sparse_at_election

#print axioms run
#print axioms sentAt_provenance
#print axioms min_token_sent_iff
#print axioms min_token_send_count
#print axioms elected_iff
#print axioms silent_from_election
#print axioms prefixMessageCount_lt_two_mul
#print axioms variable_speed_election_correct

end DistributedAlgorithms.VariableSpeedElection.Checks
