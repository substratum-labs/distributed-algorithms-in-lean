import DistributedAlgorithms.SyncMSTIteration

open DistributedAlgorithms SyncMSTMinimum SyncMSTIteration
open scoped Sym2

namespace MSTIterationChecks

def network : SimpleGraph (Fin 4) := ⊤

instance : DecidableRel network.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def weight (e : Sym2 (Fin 4)) : Nat :=
  if e = s(0, 1) then 1 else if e = s(2, 3) then 2 else if e = s(1, 2) then 3
  else if e = s(0, 2) then 4 else if e = s(1, 3) then 5 else 6

-- The first phase joins (0, 1) and (2, 3). The second joins them over (1, 2).
example : (iterForest network weight 1).label 0 = 1 := by decide
example : (iterForest network weight 1).label 2 = 3 := by decide
example : allLabelsEqual (iterForest network weight 1) = false := by decide
example : allLabelsEqual (iterForest network weight 2) = true := by decide
example : (iterForest network weight 2).parent 0 = some 1 := by decide
example : (iterForest network weight 2).parent 1 = some 2 := by decide
example : (iterForest network weight 2).parent 3 = some 2 := by decide
example : (iterForest network weight 2).parent 2 = none := by decide

-- The active occupied-slot counts are 18 and 21. A frozen phase adds no slots.
example : iterMessages network weight 1 = 18 := by decide
example : iterMessages network weight 2 = 39 := by decide
example : iterMessages network weight 3 = 39 := by decide
example : iterRounds network weight 2 = 22 := by decide
example : iterRounds network weight 3 = 22 := by decide
example : detectionMessages network weight 2 = 15 := by decide

def singletonNetwork : SimpleGraph (Fin 1) := ⊤

instance : DecidableRel singletonNetwork.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

example : allLabelsEqual (iterForest singletonNetwork (fun _ => (0 : Nat)) 0) = true := by decide
example : iterMessages singletonNetwork (fun _ => (0 : Nat)) 1 = 0 := by decide
example : iterRounds singletonNetwork (fun _ => (0 : Nat)) 1 = 0 := by decide

end MSTIterationChecks

#print axioms SyncMSTIteration.stageInvariant
#print axioms SyncMSTIteration.iterForest_valid
#print axioms SyncMSTIteration.iterForest_fragment_card_ge_min
#print axioms SyncMSTIteration.iterForest_terminal_log2
#print axioms SyncMSTIteration.iterRounds_le
#print axioms SyncMSTIteration.iterMessages_le
#print axioms SyncMSTIteration.syncMST_log2
#print axioms SyncMSTIteration.syncMST_after_log2
#print axioms SyncMSTIteration.syncMST_log2_with_detection
