import DistributedAlgorithms.SyncMSTTermination

open DistributedAlgorithms SyncMSTMinimum SyncMSTIteration SyncMSTTermination
open scoped Sym2

namespace MSTTerminationChecks

def network : SimpleGraph (Fin 4) := ⊤

instance : DecidableRel network.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def weight (e : Sym2 (Fin 4)) : Nat :=
  if e = s(0, 1) then 1 else if e = s(2, 3) then 2 else if e = s(1, 2) then 3
  else if e = s(0, 2) then 4 else if e = s(1, 3) then 5 else 6

def partialForest := iterForest network weight 1

def finalForest := iterForest network weight 2

-- Fragment roots and leaves must continue while the forest is split.
example : localStop (SyncMSTNotify.runNotify network 3 partialForest weight 4 1) = false := by decide
example : localStop (SyncMSTNotify.runNotify network 3 partialForest weight 4 0) = false := by decide

-- The root is ready immediately. The depth-two leaf waits for the empty envelope.
example : localStop (SyncMSTNotify.runNotify network 3 finalForest weight 0 2) = true := by decide
example : localStop (SyncMSTNotify.runNotify network 3 finalForest weight 1 0) = false := by decide
example : localStop (SyncMSTNotify.runNotify network 3 finalForest weight 2 0) = true := by decide
example : Synchronous.delivery (SyncMSTNotify.protocol (edgeMask network) 3)
    (SyncMSTNotify.runNotify network 3 finalForest weight 1) 1 0 =
    some (SyncMSTNotify.Msg.downcast none) := by decide
example : minimumStageMessages network weight finalForest = 15 := by decide
example : notifyStageMessages network weight finalForest = 3 := by decide

def singletonNetwork : SimpleGraph (Fin 1) := ⊤

instance : DecidableRel singletonNetwork.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

example : localStop (SyncMSTNotify.runNotify singletonNetwork 0 (singletonForest 1)
    (fun _ => (0 : Nat)) 0 0) = true := by decide
example : notifyStageMessages singletonNetwork (fun _ => (0 : Nat)) (singletonForest 1) = 0 := by decide

end MSTTerminationChecks

open MSTTerminationChecks

-- The locally gated phases merge twice, then stop without another reroot.
example : (iterLocal network weight 1).done 0 = false := by decide
example : (iterLocal network weight 2).done 0 = false := by decide
example : (iterLocal network weight 3).done 0 = true := by decide
example : (iterLocal network weight 4).forest.parent 0 = some 1 := by decide
example : localIterRounds network weight 3 = 30 := by decide
example : localIterRounds network weight 4 = 30 := by decide
example : localIterMessages network weight 3 = 57 := by decide
example : localIterMessages network weight 4 = 57 := by decide

#print axioms SyncMSTTermination.stopped_iff
#print axioms SyncMSTTermination.parent_delivery_downcast_none_iff
#print axioms SyncMSTTermination.stopped_boundary_agree
#print axioms SyncMSTTermination.terminalPhaseMessages_eq_of_terminal
#print axioms SyncMSTTermination.stepLocal_spec
#print axioms SyncMSTTermination.iterLocal_forest_and_coherent
#print axioms SyncMSTTermination.iterLocal_done_log2_succ
#print axioms SyncMSTTermination.localIter_accounting
#print axioms SyncMSTTermination.syncMST_local_log2_succ
#print axioms SyncMSTTermination.syncMST_local_after_log2_succ
