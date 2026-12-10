import DistributedAlgorithms.IOA.AsyncGHSSettledReciprocalParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- The first increase of a vertex's completed rank after a given
boundary is a fresh completed Connect touching its old component. -/
theorem first_completed_rank_rise_has_join {start finish x}
    (before : start ≤ finish)
    (increased : completedLevels W r start x < completedLevels W r finish x) :
    ∃ j, start ≤ j ∧ j < finish ∧
      (∀ k, start ≤ k → k ≤ j → completedLevels W r k x = completedLevels W r start x) ∧
      completedLevels W r start x < completedLevels W r (j+1) x ∧
      ∃ e, JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        ((CompletedJoinGraph W r j).Reachable (W.source e) x ∨
          (CompletedJoinGraph W r j).Reachable (W.target e) x) := by
  classical
  let rank := fun n => completedLevels W r n x
  let grows := fun n => start < n ∧ rank start < rank n
  have finishGrows : grows finish :=
    ⟨lt_of_le_of_ne before (fun equal => (Nat.lt_irrefl _) (equal ▸ increased)),increased⟩
  have found : ∃ n, grows n := ⟨finish,finishGrows⟩
  have nearest : grows (Nat.find found) := Nat.find_spec found
  have bounded : Nat.find found ≤ finish := Nat.find_min' found finishGrows
  obtain ⟨j,atNext⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le start).trans_lt nearest.1))
  rw [atNext] at nearest bounded
  have fromStart : start ≤ j := Nat.le_of_lt_succ nearest.1
  have stable (k) (begins : start ≤ k) (older : k ≤ j) : rank k = rank start := by
    have low : rank start ≤ rank k := completedLevels_mono W begins x
    apply le_antisymm ?_ low
    by_contra! higher
    have different : start ≠ k := fun eq => (Nat.lt_irrefl _) (eq ▸ higher)
    have early : k < Nat.find found := atNext.symm ▸ (older.trans_lt (Nat.lt_succ_self j))
    exact (Nat.find_min found early ⟨lt_of_le_of_ne begins different,higher⟩)
  refine ⟨j,fromStart,by omega,stable,nearest.2,?_⟩
  rcases completed_join_graph_step W (r := r) (n := j) with unchanged | ⟨e,completed,fresh,_⟩
  · have rankSame := congrFun (completedLevels_at_unchanged_graph W unchanged) x
    exact (nearest.2.ne (rankSame.trans (stable j fromStart le_rfl)).symm).elim
  · refine ⟨e,completed,fresh,?_⟩
    by_contra absent
    have unchanged : rank (j+1) = rank j := by
      unfold rank
      rw [completedLevels_at_fresh_join W completed fresh]
      exact ite_eq_right absent
    exact (nearest.2.ne (unchanged.trans (stable j fromStart le_rfl)).symm).elim

/-- The rank alternative for a previously completed off-core settled
root identifies a later physical Connect completion, rather than
only comparing two observed ranks. -/
theorem SettledAbsorption.off_core_reciprocal_has_later_join_or_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e stage a level f core birth}
    (root : SettledAbsorption W.toLinks r e stage level f)
    (present : (CompletedJoinGraph W r stage).Adj (W.source e) (W.target e))
    (before : stage < a)
    (logical : LogicalParticipationCore W r a (W.source e) core birth)
    (offCore : W.weight e ≠ W.weight core)
    (forest : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (earlier : ∀ k < a, BoundaryCertificate W r k) :
    ∃ h < stage, JoinCompletedAt W.toLinks r e h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) ∧
      ((∃ j, h < j ∧ j < a ∧
        (∀ k, h+1 ≤ k → k ≤ j → completedLevels W r k (W.source e) = completedLevels W r (h+1) (W.source e)) ∧
        completedLevels W r (h+1) (W.source e) < completedLevels W r (j+1) (W.source e) ∧
        ∃ q, JoinCompletedAt W.toLinks r q j ∧
          ¬ (CompletedJoinGraph W r j).Adj (W.source q) (W.target q) ∧
          ((CompletedJoinGraph W r j).Reachable (W.source q) (W.source e) ∨
            (CompletedJoinGraph W r j).Reachable (W.target q) (W.source e))) ∨
        ∃ cert : CertifiedOverlapConnect W r e h, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r e cert.tag j h) := by
  obtain ⟨h,older,first,fresh,rise | exception⟩ :=
    root.off_core_reciprocal_has_rank_rise_or_obstruction run distinct onePort
      present before logical offCore forest earlier
  · obtain ⟨j,fromFirst,toFinish,stable,raised,q,service,absent,meets⟩ :=
      first_completed_rank_rise_has_join ((Nat.succ_le_of_lt older).trans before.le) rise
    exact ⟨h,older,first,fresh,Or.inl ⟨j,fromFirst,toFinish,stable,raised,q,service,absent,meets⟩⟩
  · exact ⟨h,older,first,fresh,Or.inr exception⟩


end DistributedAlgorithms.GHS.Protocol

