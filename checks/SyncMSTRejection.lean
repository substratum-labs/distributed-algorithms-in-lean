import DistributedAlgorithms.SyncMSTRejection

open DistributedAlgorithms SyncMSTMinimum SyncMSTIteration SyncMSTRejection
open scoped Sym2

namespace MSTRejectionChecks

def network : SimpleGraph (Fin 2) := ⊤

instance : DecidableRel network.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def weight (edge : Sym2 (Fin 2)) : Nat :=
  if edge = s(0, 1) then 1 else 2

def singletonNetwork : SimpleGraph (Fin 1) := ⊤

instance : DecidableRel singletonNetwork.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def splitForest : Forest 2 := singletonForest 2

def mergedForest : Forest 2 where
  parent := fun v => if v = 0 then none else some 0
  label := fun _ => 0
  depth := fun v => v.val

def fresh := emptyRejected 2

def remembered := searchRejected network mergedForest weight fresh

-- Both endpoints test in the same round and each hears the other's reply.
example : Synchronous.delivery (searchProtocol (edgeMask network))
    (runSearch network splitForest weight fresh 0) 0 1 =
      some (SearchMsg.test 0) := by decide
example : Synchronous.delivery (searchProtocol (edgeMask network))
    (runSearch network splitForest weight fresh 0) 1 0 =
      some (SearchMsg.test 1) := by decide
example : Synchronous.delivery (searchProtocol (edgeMask network))
    (runSearch network splitForest weight fresh 1) 0 1 =
      some (SearchMsg.reply Reply.accept) := by decide
example : Synchronous.delivery (searchProtocol (edgeMask network))
    (runSearch network splitForest weight fresh 1) 1 0 =
      some (SearchMsg.reply Reply.accept) := by decide

example : searchBest network splitForest weight fresh 0 =
    some (⟨0, 1, 1⟩ : Candidate 2 Nat) := by decide
example : searchBest network splitForest weight fresh 1 =
    some (⟨1, 0, 1⟩ : Candidate 2 Nat) := by decide
example : searchMessages network splitForest weight fresh = 4 := by decide

-- After the fragments join, both requests are rejected, then the stored
-- rejections suppress the two tests and their replies in the next search.
example : searchBest network mergedForest weight fresh 0 = none := by decide
example : searchMessages network mergedForest weight fresh = 4 := by decide
example : remembered 0 1 = true := by decide
example : remembered 1 0 = true := by decide
example : remembered 0 0 = false := by decide
example : searchMessages network mergedForest weight remembered = 0 := by decide

def singletonRun := probeRun singletonNetwork (fun _ => (0 : Nat))

example : (singletonRun 1).localConfig.done 0 = true := by decide
example : (singletonRun 1).messages = 0 := by decide
example : (singletonRun 2).rounds = 3 := by decide

end MSTRejectionChecks

#print axioms SyncMSTRejection.delivery_even
#print axioms SyncMSTRejection.delivery_odd
#print axioms SyncMSTRejection.phase_local_minimum
#print axioms SyncMSTRejection.searchMessages_identity
#print axioms SyncMSTRejection.phases_message_bound
#print axioms SyncMSTRejection.reportMessages_eq
#print axioms SyncMSTRejection.notifyAfterProbe_eq
#print axioms SyncMSTRejection.iterLocal_coarsens
#print axioms SyncMSTRejection.probeRun_boundary_eq
#print axioms SyncMSTRejection.syncMST_rejection_log2_succ
#print axioms SyncMSTRejection.probeRun_frozen
