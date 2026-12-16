import DistributedAlgorithms.SyncMSTElection

open DistributedAlgorithms SyncMSTElection
open scoped Sym2

namespace MSTElectionChecks

def triangle : SimpleGraph (Fin 3) := ⊤

instance : DecidableRel triangle.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def singleton : SimpleGraph (Fin 1) := ⊤

instance : DecidableRel singleton.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v))

def tied (_ : Sym2 (Fin 3)) : Nat := 2

def heavyFirst (e : Sym2 (Fin 3)) : Nat :=
  if e = s(0, 1) then 9 else 2

def observe {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → Nat) (k : Nat) :=
  let cfg := (mstElectionRun G w Fin.val k).localConfig
  (List.finRange n).map fun v =>
    (cfg.forest.parent v |>.map Fin.val, localElectionOutput cfg v)

example : observe triangle tied 0 = [(none, none), (none, none), (none, none)] := by decide

-- When all weights tie, the final tree uses 0–1 and 0–2.
set_option maxHeartbeats 1000000 in
example : observe triangle tied 2 =
    [(some 1, some false), (none, some true), (some 0, some false)] := by decide

-- Making 0–1 heavier removes it from the tree even though its identifiers still
-- give it the smallest tie-break key. Both other edges have the same weight.
set_option maxHeartbeats 1000000 in
example : observe triangle heavyFirst 2 =
    [(some 2, some false), (some 2, some false), (none, some true)] := by decide

example : observe singleton (fun _ => 0) 1 = [(none, some true)] := by decide

example : unweightedElectionOutput singleton Fin.val 1 0 = some true := by decide

end MSTElectionChecks

#print axioms SyncMSTElection.localKey_swap
#print axioms SyncMSTElection.liftedWeight_mk
#print axioms SyncMSTElection.liftedWeight_injective
#print axioms SyncMSTElection.weightProj_weight
#print axioms SyncMSTElection.isMinimumTree_of_lifted
#print axioms SyncMSTElection.localElectionOutput_eq_none_iff
#print axioms SyncMSTElection.localElectionOutput_unique_of_valid_terminal
#print axioms SyncMSTElection.mstElectionRun_stable_of_done
#print axioms SyncMSTElection.syncMST_election_log2_succ
#print axioms SyncMSTElection.syncMST_election_unique_leader
#print axioms SyncMSTElection.unweighted_election_log2_succ
#print axioms SyncMSTElection.unweighted_election_unique_leader
