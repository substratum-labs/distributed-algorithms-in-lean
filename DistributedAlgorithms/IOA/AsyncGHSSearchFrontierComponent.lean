import DistributedAlgorithms.IOA.AsyncGHSSearchFrontierRank
import DistributedAlgorithms.IOA.AsyncGHSDynamicSearchCoverage
import DistributedAlgorithms.IOA.AsyncGHSPendingCompletedExit
import DistributedAlgorithms.IOA.AsyncGHSSearchingAbsorbedSideCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem SearchReportFrontier.completed_edge_at_next_boundary {anchor leaf root m}
    (front : SearchReportFrontier W r anchor leaf root m) :
    (CompletedJoinGraph W r (front.completedAt+1)).Adj (W.source front.nextPort)
      (W.target front.nextPort) := by
  rcases front.complete with forward | reverse
  · exact Or.inl ⟨front.nextPort,rfl,rfl,front.completedAt,Nat.lt_succ_self _,forward⟩
  · exact Or.inr ⟨W.reverse front.nextPort,W.source_reverse _,W.target_reverse _,
      front.completedAt,Nat.lt_succ_self _,reverse⟩

/-- Just before a frontier link first completes, its endpoints are
in distinct completed components if the completed graph is a forest
at the next boundary. -/
theorem SearchReportFrontier.separates_before_first_completion {anchor leaf root m}
    (front : SearchReportFrontier W r anchor leaf root m)
    (forest : (CompletedJoinGraph W r (front.completedAt+1)).IsAcyclic) :
    ¬ (CompletedJoinGraph W r front.completedAt).Reachable (W.source front.nextPort)
      (W.target front.nextPort) := by
  have bridge := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest)
    front.completed_edge_at_next_boundary)
  have remains := completed_graph_le_delete_later_link (Nat.le_succ front.completedAt) front.fresh
  exact fun path => bridge (path.mono remains)

/-- The frontier link is still crossing at every boundary up to
its first completion event. -/
theorem SearchReportFrontier.separates_at_earlier_boundary {anchor leaf root m j}
    (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks))
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (earlier : j ≤ front.completedAt) :
    ¬ (CompletedJoinGraph W r j).Reachable (W.source front.nextPort) (W.target front.nextPort) := by
  have graphForest := (forest.anti (branch_graph_mono W run.2 front.beforeAnchor)).anti
    (completed_join_graph_le_branch W run (front.completedAt+1))
  exact fun path => front.separates_before_first_completion graphForest
    (path.mono (completed_join_graph_mono W earlier))

/-- The completed prefix of the report path connects the original
reporter to the source of the frontier link before first completion.
If the original component retains its rank through the link’s first
completion, the other endpoint belongs to a strictly lower fragment. -/
theorem SearchReportFrontier.retained_component_has_higher_rank {anchor leaf root m start}
    (front : SearchReportFrontier W r anchor leaf root m)
    (ancestry : (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
      start (W.source front.parent))
    (retained : completedLevels W r (front.completedAt+1) start =
      completedLevels W r front.completedAt start) :
    completedLevels W r front.completedAt (W.target front.nextPort) <
      completedLevels W r front.completedAt (W.source front.nextPort) := by
  have before := ancestry.mono (completed_join_graph_mono W front.notInInitialCut)
  rw [← front.owner] at before
  have sourceLevel := completedLevels_eq_of_reachable W before
  have after := (before.mono (completed_join_graph_mono W (Nat.le_succ _))).trans
    front.completed_edge_at_next_boundary.reachable
  have targetLevel := completedLevels_eq_of_reachable W after
  apply lt_of_not_ge
  intro higher
  have equal := targetLevel.symm.trans (retained.trans sourceLevel)
  have grow : completedLevels W r front.completedAt (W.source front.nextPort) + 1 ≤
      completedLevels W r (front.completedAt+1) (W.target front.nextPort) := by
    rcases front.complete with forward | backward
    · exact successor_le_completedLevel_at_fresh_join W forward front.fresh le_rfl higher
    · have freshReverse : ¬ (CompletedJoinGraph W r front.completedAt).Adj
          (W.source (W.reverse front.nextPort)) (W.target (W.reverse front.nextPort)) := by
        simpa only [W.source_reverse,W.target_reverse] using fun edge => front.fresh edge.symm
      have receiver := successor_le_completedLevel_at_fresh_join W backward freshReverse
        (show completedLevels W r front.completedAt (W.source front.nextPort) ≤
          completedLevels W r front.completedAt (W.source (W.reverse front.nextPort)) by
            rwa [W.source_reverse])
        (show completedLevels W r front.completedAt (W.source front.nextPort) ≤
          completedLevels W r front.completedAt (W.target (W.reverse front.nextPort)) by
            rw [W.target_reverse])
      rw [W.target_reverse] at receiver
      exact receiver.trans (completedLevels_eq_of_reachable W
        front.completed_edge_at_next_boundary.reachable).le
  rw [equal] at grow
  exact Nat.not_succ_le_self _ grow

/-- If the link completes after its frontier reporter has sent, it
was still crossing at that send. Its direction on the frontier side
was pending, or its accepted probe contributes to the same snapshot. -/
theorem SearchReportFrontier.late_link_was_pending_or_reported {anchor leaf root m}
    (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (late : front.reportAt < front.completedAt)
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt) :
    PendingJoin W.toLinks (r.stateAt front.reportAt) front.nextPort ∨
      ∃ a < front.reportAt, ∃ g,
        ∃ _accepted : AcceptExchange W.toLinks r a (W.source front.nextPort) g,
          W.weight g ≤ W.weight front.nextPort ∧
          ReportContribution W.toLinks r (W.weight g) root m := by
  have crossing := front.separates_at_earlier_boundary run forest late.le
  let atSend := ReportReturnPath.refl (G := W.toLinks) (r := r) (W.source front.parent) front.reportAt
  rcases atSend.searching_report_covers_completed_exit run distinct front.snapshot.sent
    front.snapshot.installed front.snapshot.searching front.owner le_rfl linked crossing with
    pending | ⟨a,earlier,g,probe,bound,contributes⟩
  · exact Or.inl pending
  · exact Or.inr ⟨a,earlier,g,probe,bound,front.snapshot.returned.contribution run contributes⟩

/-- A late link below the numerical bound of the destination
snapshot already has a concrete pending Connect at the physical
Report that precedes its completion. -/
theorem SearchReportFrontier.late_lighter_link_is_pending {anchor leaf root m limit}
    (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (late : front.reportAt < front.completedAt)
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (bound : candidateWeight (some limit) ≤
      candidateWeight (r.stateAt m (.inl root)).bestWeight)
    (lighter : W.weight front.nextPort < limit) :
    PendingJoin W.toLinks (r.stateAt front.reportAt) front.nextPort := by
  rcases front.late_link_was_pending_or_reported run distinct late forest linked with
    pending | ⟨_,_,_,_,weight,contribution⟩
  · exact pending
  · have lower := WithTop.coe_le_coe.mp (bound.trans (contribution.minimum_le run))
    exact (Nat.not_le_of_gt lighter (lower.trans weight)).elim

/-- At the physical Report, a strictly lighter late link has either
an unsent queued request or an earlier physical send whose supported
minimum and rank still hold at that Report boundary. -/
theorem SearchReportFrontier.late_lighter_link_is_queued_or_certified
    {anchor leaf root m limit} (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (late : front.reportAt < front.completedAt)
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (bound : candidateWeight (some limit) ≤
      candidateWeight (r.stateAt m (.inl root)).bestWeight)
    (lighter : W.weight front.nextPort < limit)
    (supported : ∀ a < front.reportAt, ∀ e tag t,
      r.events.get? a = some (.send e (.connect tag),t) →
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
        tag = completedLevels W r a (W.source e))
    (previous : ∀ a < front.reportAt, ∀ e, JoinCompletedAt W.toLinks r e a →
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r a e) :
    let e := front.nextPort
    let b := front.reportAt
    (∃ tag, (e,Packet.connect tag) ∈ (r.stateAt b (.inl (W.source e))).outbox) ∨
      ∃ a < b, ∃ tag t, r.events.get? a = some (.send e (.connect tag),t) ∧
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source e) (W.target e) ∧
        tag = completedLevels W r b (W.source e) := by
  exact pending_completed_exit_is_queued_or_certified run distinct
    (front.late_lighter_link_is_pending run distinct late forest linked bound lighter)
    (front.separates_at_earlier_boundary run forest late.le) supported previous


end DistributedAlgorithms.GHS.Protocol

