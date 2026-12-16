import DistributedAlgorithms.SyncShortestPaths
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open DistributedAlgorithms
open DistributedAlgorithms.SyncShortestPaths

#print axioms SyncShortestPaths.protocol
#print axioms SyncShortestPaths.bounded_walk_minimum
#print axioms SyncShortestPaths.wwalk_shorten
#print axioms SyncShortestPaths.parent_preserved_of_dist_eq
#print axioms SyncShortestPaths.final_shortest
#print axioms SyncShortestPaths.final_parent_chain
#print axioms SyncShortestPaths.final_isSome_iff_reachable
#print axioms SyncShortestPaths.root_state
#print axioms SyncShortestPaths.unreachable_state
#print axioms SyncShortestPaths.messages_exact
#print axioms SyncShortestPaths.delivery_infinity_isSome

namespace SyncShortestPathsChecks

-- Two zero-weight arcs form a cycle. A fractional two-hop route beats the
-- direct edge, and vertex 3 has no incoming edges.
def edge (u v : Fin 4) : Bool :=
  decide ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))

noncomputable def weight (u v : Fin 4) : ℝ :=
  if u = 0 ∧ v = 1 then 1 / 2 else if u = 0 ∧ v = 2 then 2 else 0

private theorem ports : List.finRange 4 = [(0 : Fin 4), 1, 2, 3] := by decide

private theorem improve : ltReal (1 / 2) 2 = true :=
  ltReal_of_lt (by norm_num)

private theorem tie : ltReal (1 / 2) (1 / 2) = false :=
  ltReal_of_le le_rfl

private theorem worse : ltReal 2 (1 / 2) = false :=
  ltReal_of_le (by norm_num)

private theorem step (t : Nat) (v : Fin 4) (ht : t < 3) :
    stateAt edge weight 0 (t + 1) v =
      { dist := (relax weight v (stateAt edge weight 0 t v).dist
          (stateAt edge weight 0 t v).parent (inboxAt edge weight 0 t v)).1
        parent := (relax weight v (stateAt edge weight 0 t v).dist
          (stateAt edge weight 0 t v).parent (inboxAt edge weight 0 t v)).2
        round := t + 1 } :=
  stateAt_succ_of_lt edge weight 0 ht v

private theorem inbox (t : Nat) (u v : Fin 4) (ht : t < 3) :
    inboxAt edge weight 0 t v u =
      if edge u v then some (stateAt edge weight 0 t u).dist else none :=
  inboxAt_before_deadline edge weight 0 ht u v

private noncomputable def first (v : Fin 4) : State 4 :=
  if v = 0 then ⟨some 0, none, 1⟩ else
  if v = 1 then ⟨some (1 / 2), some 0, 1⟩ else
  if v = 2 then ⟨some 2, some 0, 1⟩ else ⟨none, none, 1⟩

private noncomputable def second (v : Fin 4) : State 4 :=
  if v = 2 then ⟨some (1 / 2), some 1, 2⟩ else { first v with round := 2 }

private theorem first_run (v : Fin 4) : stateAt edge weight 0 1 v = first v := by
  rw [show (1 : Nat) = 0 + 1 by decide, step 0 v (by decide)]
  fin_cases v <;>
    norm_num [first, inbox, relax, ports, candidateDist, chooseBetter, stateAt_zero,
      edge, weight, Fin.isValue, Fin.reduceEq]

private theorem second_run (v : Fin 4) : stateAt edge weight 0 2 v = second v := by
  rw [show (2 : Nat) = 1 + 1 by decide, step 1 v (by decide)]
  fin_cases v <;>
    norm_num [first_run, first, second, inbox, relax, ports, candidateDist, chooseBetter,
      edge, weight, Fin.isValue, Fin.reduceEq, improve, tie, worse, ltReal_of_le le_rfl]

theorem direct_estimate :
    (stateAt edge weight 0 1 2).dist = some 2 := by rw [first_run]; rfl

theorem cheap_estimate :
    (stateAt edge weight 0 2 2).dist = some (1 / 2) := by rw [second_run]; rfl

theorem improved_parent :
    (stateAt edge weight 0 2 2).parent = some 1 := by rw [second_run]; rfl

theorem tie_parent :
    (stateAt edge weight 0 3 1).parent = some 0 := by
  rw [step 2 1 (by decide)]
  norm_num [second_run, first, second, inbox, relax, ports, candidateDist, chooseBetter,
    edge, weight, Fin.isValue, Fin.reduceEq, tie]

theorem unreachable_output :
    (stateAt edge weight 0 3 3).dist = none := by
  rw [step 2 3 (by decide)]
  norm_num [second_run, first, second, inbox, relax, ports, candidateDist, chooseBetter,
    edge, weight, Fin.isValue, Fin.reduceEq]

theorem messages_first :
    Synchronous.messages (protocol edge weight 0) (fun _ => ()) 1 = 4 := by
  rw [messages_exact]
  decide

example : Synchronous.messages (protocol edge weight 0) (fun _ => ()) 8 = 12 := by
  rw [messages_exact]
  decide

example : stateAt (fun _ _ => true) (fun _ _ => 0) (0 : Fin 1) 8 0 =
    { dist := some 0, parent := none, round := 0 } := singleton_state _ _ _ _ _

end SyncShortestPathsChecks
