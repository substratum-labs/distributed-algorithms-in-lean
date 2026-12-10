import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryCertificate
import DistributedAlgorithms.IOA.AsyncGHSJoinObstructionReduction

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- Under `QuietSettledWaveAt r k` for all `k < stage`, the `.settled`-installation
arm of `JoinLevelObstruction` is unconditionally impossible (since `testing = some e`
contradicts `testing = none`), so EVERY `JoinLevelObstruction` reduces purely to
an earlier receiver installed-level drop strictly before `obs` (zero `SettledAbsorption`). -/
theorem JoinLevelObstruction.drop_of_quiet_settled_wave
    {e l stage obs}
    (obstruction : JoinLevelObstruction W.toLinks r e l stage obs)
    (quietBefore : ∀ k < stage, QuietSettledWaveAt r k) :
    ∃ z < obs, ∃ x, (r.stateAt (z + 1) (.inl x)).level < (r.stateAt z (.inl x)).level := by
  obtain ⟨j, jLt, x, drop | ⟨_, k, _, kj, u, p, tag, core, tail, ev, head, hTesting⟩⟩ := obstruction
  · obtain ⟨z, _, zLt, hDec⟩ := drop
    exact ⟨z, zLt, W.target e, hDec⟩
  · have hQuiet := quietBefore k (kj.trans jLt) (W.source e) p tag core u tail ev head
    rw [hQuiet.1] at hTesting
    cases hTesting

/-- Classifies Component 1 (`upper`: `completedLevels W r a i < level(a, i)`)
under `∀ m < a, ExtendedBoundaryCertificate W r m` with ZERO `SettledAbsorption`
bailouts: every Component 1 failure reduces purely to either an earlier
installed-level drop strictly before `a` or the bounded off-core reciprocal
completed-rank-rise join on one side of `root`'s bridge cut. -/
theorem extended_boundary_upper_failure_classified [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {k i T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (hEarlier : ∀ m < k + 1, ExtendedBoundaryCertificate W r m)
    (excess : completedLevels W r (k + 1) i < (r.stateAt (k + 1) (.inl i)).level) :
    (∃ z < k, ∃ x, (r.stateAt (z + 1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
    (∃ root h j b, h < j ∧ j < b ∧ b < k ∧
      JoinCompletedAt W.toLinks r root h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
      (∀ m, h + 1 ≤ m → m ≤ j → completedLevels W r m (W.source root) =
        completedLevels W r (h + 1) (W.source root)) ∧
      completedLevels W r (h + 1) (W.source root) < completedLevels W r (j + 1) (W.source root) ∧
      ∃ e, JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) ∧
        let cut := (CompletedJoinGraph W r (j + 1)).deleteEdges {s(W.source root, W.target root)}
        (cut.Reachable (W.source root) (W.source e) ∧ cut.Reachable (W.source root) (W.target e)) ∨
        (cut.Reachable (W.target root) (W.source e) ∧ cut.Reachable (W.target root) (W.target e))) := by
  have hBnd : ∀ m < k + 1, BoundaryCertificate W r m := fun m hm => (hEarlier m hm).boundary
  have staging m (mk : m < k) e tag action state atEvent absent queued missing :=
    ((hBnd m (mk.trans (Nat.lt_succ_self _))).staging e tag
      ⟨action, state, atEvent, absent, queued, missing⟩).1
  have included : BranchGraph W (r.stateAt k) ≤ T :=
    branch_graph_le_minimum_tree_of_certified_staging run minimum distinct staging
  have forest : (BranchGraph W (r.stateAt k)).IsAcyclic := minimum.1.2.isAcyclic.anti included
  rcases certified_prefix_rank_upper_failure_has_physical_history
      run distinct onePort minimum hBnd excess with
    drop | ⟨p, h, a, stage, tag, t, sa, ah, hk, _, obs⟩ |
    ⟨root, h, j, b, hj, jb, bk, first, fresh, stable, higher, e, done, missing, meets⟩
  · exact Or.inl drop
  · obtain ⟨z, zh, x, hDec⟩ := obs.drop_of_quiet_settled_wave
      (fun m hm => (hEarlier m (hm.trans ((sa.trans ah).trans (hk.trans (Nat.lt_succ_self k))))).quietWave)
    exact Or.inl ⟨z, zh.trans hk, x, hDec⟩
  · have jk : j < k := jb.trans bk
    by_cases highSrc : completedLevels W r j (W.target e) < completedLevels W r j (W.source e)
    · obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort jk done missing
        forest (fun m mk => hBnd m (mk.trans (Nat.lt_succ_self k)))
      have forestJ : (BranchGraph W (r.stateAt j)).IsAcyclic :=
        forest.anti (branch_graph_mono W run.2 jk.le)
      obtain ⟨_, stage, stageLt, _, _, _, _, obs⟩ :=
        cert.higher_rank_source_has_prior_obstruction run distinct onePort done missing forestJ
          (fun m mj => (hBnd m ((mj.trans jk).trans (Nat.lt_succ_self k))).completedInitiate)
          (fun m mj => (hBnd m ((mj.trans_lt jk).trans (Nat.lt_succ_self k))).counts)
          ((hBnd j (jk.trans (Nat.lt_succ_self k))).upper (W.target e)) highSrc
      have stageLtJ : stage < j := stageLt.trans (cert.beforeDelivery.trans cert.beforeService)
      obtain ⟨z, zj, x, hDec⟩ := obs.drop_of_quiet_settled_wave
        (fun m hm => (hEarlier m (hm.trans (stageLtJ.trans (jk.trans (Nat.lt_succ_self k))))).quietWave)
      exact Or.inl ⟨z, zj.trans jk, x, hDec⟩
    · have leSrc : completedLevels W r j (W.source e) ≤ completedLevels W r j (W.target e) :=
        Nat.le_of_not_gt highSrc
      have old : (CompletedJoinGraph W r j).Adj (W.source root) (W.target root) :=
        Or.inl ⟨root, rfl, rfl, h, hj, first⟩
      have tree : (CompletedJoinGraph W r (j + 1)).IsAcyclic :=
        (forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt jk))).anti
          (completed_join_graph_le_branch W run (j + 1))
      exact Or.inr ⟨root, h, j, b, hj, jb, bk, first, fresh, stable, higher, e, done, missing, leSrc,
        fresh_join_after_old_edge_stays_on_one_side old done missing meets tree⟩


end DistributedAlgorithms.GHS.Protocol

