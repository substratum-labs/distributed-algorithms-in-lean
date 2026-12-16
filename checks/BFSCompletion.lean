import DistributedAlgorithms.BFSCompletion

open DistributedAlgorithms.Synchronous DistributedAlgorithms.BFSCompletion

namespace BFSCompletionChecks

-- Three-node path rooted at 0, with an isolated fourth vertex.
def path (u v : Fin 4) : Bool :=
  ((u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)) ||
  ((v.val == 0 && u.val == 1) || (v.val == 1 && u.val == 2))

def forward (u v : Fin 4) : Bool :=
  (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)

def members (edge : Fin 4 → Fin 4 → Bool) (bound t : Nat) : Option (List (Fin 4)) :=
  (report (config edge 0 bound t 0)).map fun tags => (List.finRange 4).filter tags

example : members path 2 5 = none := by decide
example : members path 2 6 = some [0, 1, 2] ∧ members path 2 9 = some [0, 1, 2] := by decide
example : members path 0 3 = some [0, 1] := by decide
example : members forward 2 6 = some [0] := by decide

example : messages (protocol path 0 2) (fun _ => ()) 3 = 4 ∧
    messages (protocol path 0 2) (fun _ => ()) 4 = 6 ∧
    messages (protocol path 0 2) (fun _ => ()) 5 = 7 ∧
    messages (protocol path 0 2) (fun _ => ()) 6 = 8 ∧
    messages (protocol path 0 2) (fun _ => ()) 9 = 8 := by decide

def singleton (_ _ : Fin 1) : Bool := true

example : (report (config singleton 0 0 2 0)).map (fun tags => tags 0) = some true ∧
    messages (protocol singleton 0 0) (fun _ => ()) 2 = 1 := by decide

end BFSCompletionChecks

#print axioms DistributedAlgorithms.BFSCompletion.clock_eq
#print axioms DistributedAlgorithms.BFSCompletion.bfs_proj_le
#print axioms DistributedAlgorithms.BFSCompletion.reg_proj_one
#print axioms DistributedAlgorithms.BFSCompletion.conv_proj_of_cover
#print axioms DistributedAlgorithms.BFSCompletion.root_report_iff_reachable
#print axioms DistributedAlgorithms.BFSCompletion.root_complete_persistent
#print axioms DistributedAlgorithms.BFSCompletion.messages_total
#print axioms DistributedAlgorithms.BFSCompletion.quiet_from_completion
