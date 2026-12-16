import DistributedAlgorithms.SyncMSTReroot

open DistributedAlgorithms SyncMSTMinimum SyncMSTReroot
open scoped Sym2

namespace MSTRerootChecks

def network : SimpleGraph (Fin 5) := ⊤

instance : DecidableRel network.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def singletons : Forest 5 := ⟨fun _ => none, id, fun _ => 0⟩

def weight (e : Sym2 (Fin 5)) : Nat :=
  if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(3, 4) then 3
  else if e = s(0, 2) then 4 else if e = s(0, 3) then 5 else if e = s(0, 4) then 6
  else if e = s(1, 3) then 7 else if e = s(1, 4) then 8 else if e = s(2, 3) then 9 else 10

def oldPair : Forest 5 :=
  ⟨fun v => if v = 1 then some 2 else none,
   fun v => if v = 1 then 2 else v,
   fun v => if v = 1 then 1 else 0⟩

-- The two mutual choices seed different components; node 1 becomes node 2's new parent.
example : (runJoined network 1 oldPair weight 0 1).label = some 1 := by decide
example : (runJoined network 1 oldPair weight 0 2).label = none := by decide
example : (joinedForest network 1 oldPair weight).parent 2 = some 1 := by decide
example : (joinedForest network 1 oldPair weight).label 0 = 1 := by decide
example : (joinedForest network 1 oldPair weight).label 3 = 4 := by decide
example : (joinedForest network 1 oldPair weight).depth 2 = 1 := by decide

def rerootDelivery (t : Nat) (u v : Fin 5) : Option (Message 5) :=
  Synchronous.delivery (protocol (joinedMask network 1 oldPair weight))
    (runJoined network 1 oldPair weight t) u v

example : rerootDelivery 0 1 2 = some ⟨1, 0⟩ := by decide
example : rerootDelivery 1 2 1 = none := by decide
example : rerootDelivery 0 1 4 = none := by decide

-- Starting from singletons also joins the two fragments through a one-way selection.
example : (joinedForest network 0 singletons weight).parent 2 = some 1 := by decide
example : Synchronous.messages (protocol (joinedMask network 1 oldPair weight))
    (joinedInput network 1 oldPair weight) 4 = 3 := by decide

-- A path seeded at one end needs all n−1 rounds.
def line (u v : Fin 4) : Bool := decide (u.val + 1 = v.val ∨ v.val + 1 = u.val)

def lineInput : Fin 4 → Input 4 := rerootInput line (fun u => u == 0)

example : (runReroot line lineInput 2 3).label = none := by decide
example : (runReroot line lineInput 3 3).label = some 0 := by decide
example : (rerootForest line lineInput).depth 3 = 3 := by decide
example : Synchronous.messages (protocol line) lineInput 3 = 3 := by decide
example : Synchronous.messages (protocol line) lineInput 4 = 3 := by decide

end MSTRerootChecks

#print axioms SyncMSTReroot.joinedMask_iff_joinedGraph_adj
#print axioms SyncMSTReroot.joined_validForest
#print axioms SyncMSTReroot.joined_label_iff
#print axioms SyncMSTReroot.joined_label_eq_iff
#print axioms SyncMSTReroot.joined_parentGraph_eq
#print axioms SyncMSTReroot.joined_delivery_isSome_iff
#print axioms SyncMSTReroot.joined_no_send_ge
#print axioms SyncMSTReroot.joined_edge_unique_direction
#print axioms SyncMSTReroot.delivery_single_shot
#print axioms SyncMSTReroot.joined_messages_eq_nonrootCount
#print axioms SyncMSTReroot.joined_messages_le_n
#print axioms SyncMSTReroot.joined_rerooted_forest_and_minimum
