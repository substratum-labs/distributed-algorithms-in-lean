import DistributedAlgorithms.IOA.AsyncGHSHaltCoveredAttachment
import DistributedAlgorithms.IOA.AsyncGHSDynamicSearchCoverage
import DistributedAlgorithms.IOA.AsyncGHSSearchFrontierComponent
import DistributedAlgorithms.IOA.AsyncGHSSettledSearchFrontier
import DistributedAlgorithms.IOA.AsyncGHSReportEpochUniqueness

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- An empty destination snapshot rules out any finite candidate
returned along a completed search path. Every uncertified exit on
that path has a precise first uncovered link. -/
theorem SearchingReportSnapshot.empty_completed_path_exit_is_pending_or_frontier
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {anchor p q b x m j}
    (snapshot : SearchingReportSnapshot W r p b x m)
    (path : CompletedSearchPath W r anchor p (W.source q))
    (forest : (BranchGraph W (r.stateAt b)).IsAcyclic)
    (observed : m ≤ j) (linked : InitiatesUseCompletedLinks W r j)
    (earlier : ∀ k < b, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none)
    (crossing : ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt j) q ∨
      ∃ front : SearchReportFrontier W r anchor (W.source q) x m, front.reportAt ≤ b ∧
        snapshot.installed.installation ≤ front.snapshot.installed.installation ∧
        (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
          (W.source p) (W.source front.parent) ∧
        (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
          (r.stateAt b (.inl (W.source p))).level := by
  rcases snapshot.completed_path_exit_or_frontier run distinct onePort path forest observed linked
      (fun k kb => (earlier k kb).counts) (fun i k kb => (earlier k kb).origins i) crossing with
    pending | ⟨_,_,_,_,_,contribution⟩ | frontier
  · exact Or.inl pending
  · have bound := contribution.minimum_le run
    rw [empty] at bound
    simp [candidateWeight] at bound
  · exact Or.inr frontier

/-- A still-crossing exit owned anywhere in the later halted
component has a pending Connect or a concrete search frontier in
one of the two physical reports. The path may pass through members
that joined after the old comparison anchor. -/
theorem HaltReportTrace.later_exit_is_pending_or_search_frontier
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n q} (trace : HaltReportTrace W r i h)
    (leftSearching : trace.localInstall.mode = .searching)
    (rightSearching : trace.peerInstall.mode = .searching)
    (observed : h ≤ n) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (within : (CompletedJoinGraph W r n).Reachable i (W.source q))
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt n) q ∨
      (∃ front : SearchReportFrontier W r n (W.source q) (W.source trace.parent) h,
        front.reportAt < h ∧ trace.localInstall.installation ≤ front.snapshot.installed.installation ∧
        (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
          (W.source trace.parent) (W.source front.parent) ∧
        (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
          (r.stateAt h (.inl i)).level) ∨
      ∃ front : SearchReportFrontier W r n (W.source q)
        (W.source (W.reverse trace.parent)) trace.sendAt,
        front.reportAt ≤ trace.sendAt ∧
          trace.peerInstall.installation ≤ front.snapshot.installed.installation ∧
          (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
            (W.source (W.reverse trace.parent)) (W.source front.parent) ∧
          (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
            (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level := by
  have completeForest := forest.anti (completed_join_graph_le_branch W run n)
  have edge := completed_join_graph_mono W
    (trace.localInstall.installedBeforeObservation.le.trans observed)
    (trace.localInstall.completed_parent_link (fun k kh => linked k (kh.trans_le observed)))
  have ownSide : (CompletedJoinGraph W r n).Reachable (W.source trace.parent) (W.source q) := by
    rwa [trace.owner]
  rcases completed_parent_cut_sides completeForest edge ownSide with leftSide | rightSide
  · obtain ⟨b,bh,prior,t,sent,returnPath⟩ := trace.searching_epoch_sent_own_infinity_report run leftSearching
    let snapshot : SearchingReportSnapshot W r trace.parent b (W.source trace.parent) h :=
      ⟨none,t,sent,trace.localInstall.restrict run bh.le prior,leftSearching,returnPath⟩
    have path := CompletedSearchPath.of_reachable_without_parent completeForest edge leftSide
    have empty : (r.stateAt h (.inl (W.source trace.parent))).bestWeight = none := by
      rw [trace.owner]
      exact trace.noCandidate
    rcases snapshot.empty_completed_path_exit_is_pending_or_frontier run distinct onePort path
        (forest.anti (branch_graph_mono W run.2 (bh.le.trans observed))) observed linked
        (fun k kb => earlier k (kb.trans bh)) empty crossing with pending | ⟨front,fb,start,connected,rank⟩
    · exact Or.inl pending
    · have stable : NoInstallation r (W.source trace.parent) b h :=
        fun j bj jh => trace.localInstall.epoch j (prior.trans_le bj) jh
      have equal := rank.trans ((metadata_preserved_without_installation run bh.le stable).2.1.symm)
      exact Or.inr (Or.inl ⟨front,fb.trans_lt bh,start,connected,
        equal.trans (congrArg (fun node => (r.stateAt h (.inl node)).level) trace.owner)⟩)
  · have reverseEdge : (CompletedJoinGraph W r n).Adj (W.source (W.reverse trace.parent))
        (W.target (W.reverse trace.parent)) := by
      rwa [W.source_reverse,W.target_reverse,adj_comm]
    have reversed : ((CompletedJoinGraph W r n).deleteEdges
        {s(W.source (W.reverse trace.parent),W.target (W.reverse trace.parent))}).Reachable
        (W.source (W.reverse trace.parent)) (W.source q) := by
      rw [W.source_reverse,W.target_reverse,Sym2.eq_swap (a := W.target trace.parent)]
      exact rightSide
    let snapshot : SearchingReportSnapshot W r (W.reverse trace.parent) trace.sendAt
        (W.source (W.reverse trace.parent)) trace.sendAt :=
      ⟨none,trace.sendState,trace.sent,trace.peerInstall,rightSearching,.refl _ _⟩
    have path := CompletedSearchPath.of_reachable_without_parent completeForest reverseEdge reversed
    have bh := trace.sendBeforeDelivery.trans trace.beforeHalt
    rcases snapshot.empty_completed_path_exit_is_pending_or_frontier run distinct onePort path
        (forest.anti (branch_graph_mono W run.2 (bh.le.trans observed))) (bh.le.trans observed) linked
        (fun k kb => earlier k (kb.trans bh)) (sent_report_has_ready_minimum run trace.sent).1
        crossing with pending | ⟨front,fb,start,connected,rank⟩
    · exact Or.inl pending
    · exact Or.inr (Or.inr ⟨front,fb,start,connected,
        rank.trans (congrArg (fun node => (r.stateAt trace.sendAt (.inl node)).level)
          (W.source_reverse trace.parent))⟩)

/-- If a physical frontier link completes after its reporter sent
and the destination snapshot is empty, that link's outgoing Connect
was pending at the exact Report send. -/
theorem SearchReportFrontier.empty_late_link_has_pending_connect
    {anchor leaf x m} (front : SearchReportFrontier W r anchor leaf x m)
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (late : front.reportAt < front.completedAt)
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (empty : (r.stateAt m (.inl x)).bestWeight = none) :
    PendingJoin W.toLinks (r.stateAt front.reportAt) front.nextPort := by
  rcases front.late_link_was_pending_or_reported run distinct late forest linked with
    pending | ⟨_,_,_,_,_,contribution⟩
  · exact pending
  · have bound := contribution.minimum_le run
    rw [empty] at bound
    simp [candidateWeight] at bound

/-- The first uncovered link of an empty search either stays
pending through its reporter's send, or completes before that send
at the remote receiver or in a local successor announcement. A
settled local completion would need a second physical Report in the
same installation epoch, which counted accounting excludes. -/
theorem SearchReportFrontier.empty_snapshot_has_precise_completion_cases
    {anchor leaf x m} (front : SearchReportFrontier W r anchor leaf x m)
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (earlier : ∀ k < front.reportAt, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none) :
    (front.reportAt < front.completedAt ∧
      PendingJoin W.toLinks (r.stateAt front.reportAt) front.nextPort) ∨
    (front.completedAt < front.reportAt ∧
      (JoinCompletedAt W.toLinks r front.nextPort front.completedAt ∨
        ∃ level, CoreAnnouncementAt W.toLinks r front.nextPort front.completedAt level)) := by
  rcases lt_trichotomy front.reportAt front.completedAt with late | equal | before
  · exact Or.inl ⟨late,front.empty_late_link_has_pending_connect run distinct late forest linked empty⟩
  · have conflict {e} (joined : JoinCompletedAt W.toLinks r e front.completedAt) : False := by
      obtain ⟨_,_,_,event,_,_⟩ := joined
      rw [← equal] at event
      have sameAction := congrArg Prod.fst (Option.some.inj (front.snapshot.sent.symm.trans event))
      cases sameAction
    exact (front.complete.elim conflict conflict).elim
  · rcases front.completion_cases_with_report run with late | remote |
      ⟨_,a,after,installed,q,value,t,owner,sent⟩ | successor
    · exact (before.not_gt late).elim
    · exact Or.inr ⟨before,Or.inl remote⟩
    · have stable : NoInstallation r (W.source q) (a+1) front.reportAt := by
        rw [owner]
        exact fun k ka kb => front.snapshot.installed.epoch k ((Nat.succ_le_succ installed.le).trans ka) kb
      exact (no_second_report_without_installation run sent front.snapshot.sent owner.symm
        (after.trans before) stable (fun k kb => (earlier k kb).counts)
        (fun i k kb => (earlier k kb).origins i)).elim
    · exact Or.inr ⟨before,Or.inr successor⟩


end DistributedAlgorithms.GHS.Protocol

