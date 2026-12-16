import DistributedAlgorithms.SyncMSTNotify

open DistributedAlgorithms SyncMSTMinimum SyncMSTNotify
open scoped Sym2

namespace MSTNotificationChecks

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

example : ValidForest network 1 oldPair := by
  constructor
  · intro v
    fin_cases v <;> decide
  · intro v
    fin_cases v <;> decide
  · intro v p hp
    fin_cases v <;> fin_cases p <;> first | contradiction | decide
  · intro v p hp
    fin_cases v <;> fin_cases p <;> first | contradiction | decide
  · intro v p hp
    fin_cases v <;> fin_cases p <;> first | contradiction | decide

-- Old root 2 must send the report over the tree to its child 1.
example : (runNotify network 1 oldPair weight 0 1).report = none := by decide
example : (runNotify network 1 oldPair weight 1 1).report = some ⟨1, 0, 1⟩ := by decide
example : (runNotify network 1 oldPair weight 1 1).received 0 = none := by decide
example : (runNotify network 1 oldPair weight 2 1).received 0 = some ⟨0, 1, 1⟩ := by decide
example : (runNotify network 1 oldPair weight 2 0).received 1 = some ⟨1, 0, 1⟩ := by decide
example : (runNotify network 1 oldPair weight 2 1).received 3 = none := by decide
example : seed network 1 oldPair weight 1 = true := by decide
example : seed network 1 oldPair weight 0 = false := by decide
example : seed network 1 oldPair weight 2 = false := by decide

-- With depth bound zero there is no tree hop before the crossing.
example : (runNotify network 0 singletons weight 1 1).received 0 = some ⟨0, 1, 1⟩ := by decide

-- A one-way selection installs a port without creating a new seed.
example : (runNotify network 0 singletons weight 1 1).received 2 = some ⟨2, 1, 2⟩ := by decide
example : localPort 2 (runNotify network 0 singletons weight 1 2) 1 = true := by decide
example : localPort 1 (runNotify network 0 singletons weight 1 1) 2 = true := by decide
example : seed network 0 singletons weight 2 = false := by decide

-- An empty upward report still registers a child. No destination receives a selection.
def spanningStar : Forest 5 :=
  ⟨fun v => if v = 0 then none else some 0,
   fun _ => 0,
   fun v => if v = 0 then 0 else 1⟩

example : (notifyInput network 1 spanningStar weight 0).isChild 1 = true := by decide
example : (runNotify network 1 spanningStar weight 2 1).received 0 = none := by decide
example : Synchronous.messages (SyncMSTNotify.protocol (edgeMask network) 1)
    (notifyInput network 1 spanningStar weight) 2 = 4 := by decide
example : Synchronous.messages (SyncMSTNotify.protocol (edgeMask network) 1)
    (notifyInput network 1 oldPair weight) 2 = 5 := by decide

end MSTNotificationChecks

#print axioms SyncMSTNotify.notifyInput_isChild_iff
#print axioms SyncMSTNotify.report_timing
#print axioms SyncMSTNotify.delivery_classify
#print axioms SyncMSTNotify.received_eq_some_iff
#print axioms SyncMSTNotify.localPort_iff_joinedGraph_adj
#print axioms SyncMSTNotify.seed_eq_isSeedBool
#print axioms SyncMSTNotify.existsUnique_seed_local
#print axioms SyncMSTNotify.messages_notify
#print axioms SyncMSTNotify.messages_notify_le
#print axioms SyncMSTNotify.messages_after_final
