import DistributedAlgorithms.StoppingTreeAgreement
import DistributedAlgorithms.StoppingTreeTraffic
open DistributedAlgorithms.StoppingConsensus DistributedAlgorithms.StoppingTree

def crash0 (p : Fin 3) : Option Nat := if p = 0 then some 0 else none
def fragment (_ : Nat) (p q : Fin 3) : Bool := p == 0 && q == 1
def input (p : Fin 3) : Nat := p.val

example : lookup input crash0 fragment 1 0 1 [] = some 1 := by decide
example : lookup input crash0 fragment 1 1 1 [1] = some 1 := by decide
example : treePacket crash0 fragment 0 1 1 (treeRun input crash0 fragment 1 0 1) = none := by decide
example : lookup input crash0 fragment 1 1 2 [0] = none := by decide
example : lookup input crash0 fragment 1 2 2 [0,1] = some 0 := by decide
example : lookup input crash0 fragment 1 2 2 [1,1] = none := by decide
example : lookup input crash0 fragment 1 1 0 [0] = none := by decide
example : (bundle 1 (2 : Fin 3) (treeRun input crash0 fragment 1 1 1)).length = 2 := by decide
example : lookup (fun _ : Fin 1 => (none : Option Nat)) (fun _ => none)
    (fun _ _ _ => false) 0 1 0 [0] = some none := by decide

example : lookup (fun _ : Fin 3 => 7) crash0 fragment 1 1 1 [0] = some 7 ∧
    lookup (fun _ : Fin 3 => 7) crash0 fragment 1 1 1 [1] = some 7 := by decide
example : bundleMessages crash0 fragment 1 2 = 9 := by decide
example : ∃ path, Route input crash0 fragment 0 2 2 path ∧ path.length = 2 ∧
    path.Nodup ∧ (2 : Fin 3) ∉ path ∧
    ∀ p ∈ path, ∃ d < 2, FirstAt input crash0 fragment 0 d p := by
  apply first_route
  · decide
  · constructor
    · decide
    · intro d hd
      have cases : d = 0 ∨ d = 1 := by omega
      rcases cases with rfl | rfl <;> decide

#print axioms first_route
#print axioms treePacket_eq
#print axioms tree_frozen
#print axioms bundle_messages_bound

-- One physical message carries two labelled reports, including an explicit missing value.
example : treePacket crash0 fragment 1 2 1 (treeRun input crash0 fragment 1 1 2) =
    some [([0],none),([1],some 1)] := by decide
example : packetMessages input crash0 fragment 1 4 = 9 := by decide
example : treeDecision (fun _ : Fin 3 => 7) crash0 fragment 99 1 2 = some 7 := by decide
example : treeDecision input crash0 fragment 99 1 2 = some 99 := by decide
example : treeDecision input crash0 fragment 99 1 0 = none := by decide
example : treeDecision (fun _ : Fin 1 => (none : Option Nat)) (fun _ => none)
    (fun _ _ _ => false) (some 42) 0 0 = some none := by decide
example : packetMessages (fun _ : Fin 1 => 7) (fun _ => none)
    (fun _ _ _ => true) 0 3 = 0 := by decide

#print axioms lookup_received
#print axioms lookup_retained
#print axioms path_mem_iff
#print axioms level_nodup
#print axioms Report.origin
#print axioms report_history
#print axioms route_in_tree
#print axioms learned_values_match_full
#print axioms decision_matches_full
#print axioms DistributedAlgorithms.StoppingTree.agreement
#print axioms DistributedAlgorithms.StoppingTree.unanimous_validity
#print axioms DistributedAlgorithms.StoppingTree.termination
#print axioms packetMessages_bound
#print axioms bundle_length_le_pow
