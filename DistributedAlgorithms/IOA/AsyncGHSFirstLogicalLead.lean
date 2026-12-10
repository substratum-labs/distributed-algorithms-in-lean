import DistributedAlgorithms.IOA.AsyncGHSCompletedLevels

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The first logical level strictly above a process's installed
level is caused by an installed-level decrease or a fresh completed
join touching the process's old component and increasing its rank. -/
theorem first_logical_level_lead_requires_drop_or_fresh_join {n i}
    (lead : (r.stateAt n (.inl i)).level < completedLevels W r n i) :
    ∃ j < n, completedLevels W r j i ≤ (r.stateAt j (.inl i)).level ∧
      (r.stateAt (j+1) (.inl i)).level < completedLevels W r (j+1) i ∧
      ((r.stateAt (j+1) (.inl i)).level < (r.stateAt j (.inl i)).level ∨
        ∃ e, JoinCompletedAt W.toLinks r e j ∧
          ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
          completedLevels W r j i < completedLevels W r (j+1) i ∧
          ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
            (CompletedJoinGraph W r j).Reachable (W.target e) i)) := by
  classical
  let bad := fun j => (r.stateAt j (.inl i)).level < completedLevels W r j i
  have existsBad : ∃ j, bad j := ⟨n,lead⟩
  have first := Nat.find_spec existsBad
  have byN := Nat.find_min' existsBad (show bad n from lead)
  cases time : Nat.find existsBad with
  | zero =>
    have impossible : bad 0 := time ▸ first
    exact (Nat.not_lt_zero _ impossible).elim
  | succ j =>
    have prior : ¬ bad j :=
      Nat.find_min existsBad (by rw [time]; exact Nat.lt_succ_self j)
    rw [time] at first byN
    have earlier : completedLevels W r j i ≤ (r.stateAt j (.inl i)).level :=
      Nat.le_of_not_gt prior
    refine ⟨j,byN,earlier,first,?_⟩
    by_cases drop : (r.stateAt (j+1) (.inl i)).level < (r.stateAt j (.inl i)).level
    · exact Or.inl drop
    · have growth : completedLevels W r j i < completedLevels W r (j+1) i :=
        (earlier.trans (Nat.le_of_not_gt drop)).trans_lt first
      rcases completed_join_graph_step W (r := r) (n := j) with same | ⟨e,done,fresh,step⟩
      · rw [completedLevels_at_unchanged_graph W same] at growth
        exact (Nat.lt_irrefl _ growth).elim
      · refine Or.inr ⟨e,done,fresh,growth,?_⟩
        by_contra detached
        rw [completedLevels_at_fresh_join W done fresh,joinedLevels,ite_eq_right detached] at growth
        exact Nat.lt_irrefl _ growth


end DistributedAlgorithms.GHS.Protocol

