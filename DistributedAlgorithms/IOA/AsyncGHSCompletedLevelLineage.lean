import DistributedAlgorithms.IOA.AsyncGHSCompletedLevels
import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapJoin
import DistributedAlgorithms.IOA.AsyncGHSCompletedLevelRefinement

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Port]

/-- Once two different completed fragments both attain the threshold,
joining them creates a strictly higher logical level. -/
theorem completed_level_separates_old_high_components
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    {a b threshold x y} (ordered : a ≤ b)
    (left : threshold ≤ completedLevels W r a x)
    (right : threshold ≤ completedLevels W r a y)
    (oldSeparate : ¬ (CompletedJoinGraph W r a).Reachable x y)
    (stillLow : completedLevels W r b x ≤ threshold) :
    ¬ (CompletedJoinGraph W r b).Reachable x y := by
  induction ordered with
  | refl => exact oldSeparate
  | @step k ak earlier =>
    intro now
    have oldLow := (completedLevels_mono W (Nat.le_succ k) x).trans stillLow
    have oldMissing := earlier oldLow
    rcases completed_join_graph_step W (r := r) (n := k) with same | ⟨e,done,fresh,step⟩
    · exact oldMissing (same ▸ now)
    · have path := across_single_edge (step ▸ now) oldMissing
      have leftHigh := left.trans (completedLevels_mono W ak x)
      have rightHigh := right.trans (completedLevels_mono W ak y)
      have edgePresent : (CompletedJoinGraph W r (k+1)).Adj (W.source e) (W.target e) :=
        Or.inl ⟨e,rfl,rfl,k,Nat.lt_succ_self k,done⟩
      have lowAtTarget :
          completedLevels W r (k+1) (W.target e) ≤ threshold := by
        have connected : (CompletedJoinGraph W r (k+1)).Reachable x (W.target e) :=
          path.elim
            (fun joined => (joined.1.mono (completed_join_graph_mono W (Nat.le_succ k))).trans
              edgePresent.reachable)
            (fun joined => joined.1.mono (completed_join_graph_mono W (Nat.le_succ k)))
        rw [← completedLevels_eq_of_reachable W connected]
        exact stillLow
      have higher : threshold+1 ≤ completedLevels W r (k+1) (W.target e) := by
        rcases path with ⟨hx,hy⟩ | ⟨hx,hy⟩
        · exact successor_le_completedLevel_at_fresh_join W done fresh
            (leftHigh.trans_eq (completedLevels_eq_of_reachable W hx))
            (rightHigh.trans_eq (completedLevels_eq_of_reachable W hy.symm))
        · exact successor_le_completedLevel_at_fresh_join W done fresh
            (rightHigh.trans_eq (completedLevels_eq_of_reachable W hy.symm))
            (leftHigh.trans_eq (completedLevels_eq_of_reachable W hx))
      exact (Nat.not_succ_le_self threshold) (higher.trans lowAtTarget)

/-- If a fresh completion leaves its receiving fragment at threshold
through a later boundary, every old component on the sending side of
the resulting forest cut had level strictly below that threshold. -/
theorem completed_level_below_on_old_sending_side (W : WeightedLinks Node Port)
    [DecidableEq Node] {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {k j e threshold}
    (before : k < j)
    (completed : JoinCompletedAt W.toLinks r e k)
    (fresh : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt j)).IsAcyclic)
    (absorberLevel : threshold ≤ completedLevels W r k (W.target e))
    (noGrowth : completedLevels W r j (W.target e) ≤ threshold)
    (v : Node) :
    let cut := (CompletedJoinGraph W r j).deleteEdges {s(W.source e,W.target e)}
    cut.Reachable v (W.source e) → completedLevels W r k v < threshold := by
  intro cut side
  have link : (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,k,before,completed⟩
  have acyclic := forest.anti (completed_join_graph_le_branch W run j)
  have separate := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp acyclic) link)
  have oldGraph : CompletedJoinGraph W r k ≤ cut := by
    intro u w adj
    refine deleteEdges_adj.mpr ⟨completed_join_graph_mono W before.le adj,?_⟩
    intro removed
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp removed) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fresh adj
    · exact fresh adj.symm
  have vSeparate : ¬ (CompletedJoinGraph W r k).Reachable (W.target e) v :=
    fun old => separate (side.symm.trans (old.mono oldGraph).symm)
  have laterConnected := link.reachable.symm.trans (side.mono (deleteEdges_le ..)).symm
  by_contra! high
  exact completed_level_separates_old_high_components W before.le absorberLevel high
    vSeparate noGrowth laterConnected

/-- A threshold seed on the eventually joined sending side cannot
already have completed a fresh link before the absorption. -/
theorem fresh_threshold_announcement_on_sending_side_is_later
    (W : WeightedLinks Node Port) [DecidableEq Node]
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {k j e threshold q s}
    (before : k < j)
    (completed : JoinCompletedAt W.toLinks r e k)
    (fresh : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt j)).IsAcyclic)
    (absorberLevel : threshold ≤ completedLevels W r k (W.target e))
    (noGrowth : completedLevels W r j (W.target e) ≤ threshold)
    (seed : CoreAnnouncementAt W.toLinks r q s threshold)
    (seedFresh : ¬ (CompletedJoinGraph W r s).Adj (W.source q) (W.target q))
    (side : ((CompletedJoinGraph W r j).deleteEdges {s(W.source e,W.target e)}).Reachable
      (W.source q) (W.source e))
    (bounded : ∀ h ≤ k, ∀ i, (r.stateAt h (.inl i)).level ≤ completedLevels W r h i) :
    k ≤ s := by
  by_contra! earlier
  have low := completed_level_below_on_old_sending_side W run before completed fresh forest
    absorberLevel noGrowth (W.source q) side
  have high := seed.level_le_at_fresh_completion run seedFresh
    (fun h hs => bounded h (hs.trans earlier.le))
  exact (Nat.not_lt_of_ge (high.trans (completedLevels_mono W earlier (W.source q)))) low



end DistributedAlgorithms.GHS.Protocol

