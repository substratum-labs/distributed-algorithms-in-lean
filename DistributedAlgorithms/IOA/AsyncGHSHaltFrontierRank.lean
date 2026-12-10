import DistributedAlgorithms.IOA.AsyncGHSHaltSearchFrontier
import DistributedAlgorithms.IOA.AsyncGHSReciprocalSearchCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The actual uncovered path of an aligned empty Report retains
the original rank across the frontier join. A local successor
cannot account for that join. A remote completion before the
Report must either precede the donor's access to the exit owner,
leave a reciprocal request pending, or cover that exit. -/
theorem SearchReportFrontier.aligned_empty_snapshot_frontier_history
    {n q x m start} (front : SearchReportFrontier W r n (W.source q) x m)
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (ancestry : (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
      start (W.source front.parent))
    (rankAligned : (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
      completedLevels W r n start)
    (observed : m ≤ n) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none)
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    (front.reportAt < front.completedAt ∧
      PendingJoin W.toLinks (r.stateAt front.reportAt) front.nextPort) ∨
    (front.completedAt < front.reportAt ∧ JoinCompletedAt W.toLinks r front.nextPort front.completedAt ∧
      (¬ (CompletedJoinGraph W r front.completedAt).Reachable (W.target front.nextPort) (W.source q) ∨
        PendingConnectWithBound W (r.stateAt front.reportAt) (W.reverse front.nextPort)
          (completedLevels W r front.completedAt (W.target front.nextPort)) ∨
        PendingJoin W.toLinks (r.stateAt n) q)) := by
  have reportBefore := front.snapshot.returned.ordered.trans observed
  have installBefore :=
    (Nat.succ_le_of_lt front.snapshot.installed.installedBeforeObservation).trans reportBefore
  have linked : InitiatesUseCompletedLinks W r n :=
    fun k kn => (certified k kn.le).completedInitiate
  have linkedAtReport : InitiatesUseCompletedLinks W r front.reportAt :=
    fun k kb => linked k (kb.trans_le reportBefore)
  have earlier k (kb : k < front.reportAt) := certified k (kb.le.trans reportBefore)
  have reportForest := forest.anti (branch_graph_mono W run.2 reportBefore)
  rcases front.empty_snapshot_has_precise_completion_cases run distinct forest linkedAtReport earlier empty with
    pending | ⟨before,completion⟩
  · exact Or.inl pending
  have startRank := completedLevels_eq_of_reachable W ancestry
  have tag := front.snapshot.installed.tag_le_rank_at_handler run ((certified _ installBefore).upper _)
  have lowerRank : completedLevels W r n start ≤ completedLevels W r front.completedAt start := by
    rw [← rankAligned]
    exact (tag.trans_eq startRank.symm).trans (completedLevels_mono W front.notInInitialCut _)
  have rankBefore : completedLevels W r front.completedAt start = completedLevels W r n start :=
    le_antisymm (completedLevels_mono W front.beforeAnchor.le _) lowerRank
  have keptRank : completedLevels W r (front.completedAt+1) start =
      completedLevels W r front.completedAt start := by
    apply le_antisymm ?_ (completedLevels_mono W (Nat.le_succ _) _)
    exact (completedLevels_mono W (Nat.succ_le_of_lt front.beforeAnchor) _).trans_eq rankBefore.symm
  have correct := rankAligned.trans rankBefore.symm
  have staged (k : Nat) (kn : k < n) e tag action state event old new off :=
    (certified k kn.le).staging e tag ⟨action,state,event,old,new,off⟩
  have history := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun k kn => (certified k kn.le).upper) forest linked staged
  have supported a (ah : a < front.completedAt) p tag t
      (sent : r.events.get? a = some (.send p (.connect tag),t))
      (fresh : ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p)) :=
    physical_connect_certified_from_earlier_staging run distinct sent fresh
      (fun k ka => staged k (ka.trans (ah.trans front.beforeAnchor)) p)
      (fun k ka => history k (ka.trans (ah.trans front.beforeAnchor)))
  have previous k (kh : k < front.completedAt) := history k (kh.trans front.beforeAnchor)
  rcases completion with remote | ⟨level,successor⟩
  · refine Or.inr ⟨before,remote,?_⟩
    by_cases donor : (CompletedJoinGraph W r front.completedAt).Reachable
        (W.target front.nextPort) (W.source q)
    · rcases front.remote_completion_covers_old_donor_or_pending_return run distinct onePort
        ancestry keptRank remote before correct ((certified _ front.beforeAnchor.le).upper _)
        reportForest linked observed (fun k kb => (earlier k kb).counts)
        (fun i k kb => (earlier k kb).origins i) supported previous donor crossing with
      reciprocal | exit | ⟨_,_,_,_,_,contribution⟩
      · exact Or.inr (Or.inl reciprocal)
      · exact Or.inr (Or.inr exit)
      · have bound := contribution.minimum_le run
        rw [empty] at bound
        simp [candidateWeight] at bound
    · exact Or.inl donor
  · exact (front.local_successor_impossible_of_correct_report_level run distinct
      ancestry keptRank correct before.le successor
      (fun a ah tag t sent => by
        have fresh : ¬ (CompletedJoinGraph W r a).Adj (W.source (W.reverse front.nextPort))
            (W.target (W.reverse front.nextPort)) := by
          rw [W.source_reverse,W.target_reverse]
          exact fun edge => front.fresh ((completed_join_graph_mono W ah.le edge).symm)
        simpa only [W.source_reverse,W.target_reverse] using supported a ah _ tag t sent fresh)
      previous).elim

/-- The exact incomplete link of a search whose destination is empty
and whose rank retained alignment at the observation. -/
def SearchReportFrontier.HasUncoveredCompletion
    {n leaf x m} (front : SearchReportFrontier W r n leaf x m) : Prop :=
  (front.reportAt < front.completedAt ∧
    PendingJoin W.toLinks (r.stateAt front.reportAt) front.nextPort) ∨
  (front.completedAt < front.reportAt ∧ JoinCompletedAt W.toLinks r front.nextPort front.completedAt ∧
    (¬ (CompletedJoinGraph W r front.completedAt).Reachable (W.target front.nextPort) leaf ∨
      PendingConnectWithBound W (r.stateAt front.reportAt) (W.reverse front.nextPort)
        (completedLevels W r front.completedAt (W.target front.nextPort))))

private theorem SearchReportFrontier.unmarked_exit_has_uncovered_completion
    {n q x m start} (front : SearchReportFrontier W r n (W.source q) x m)
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (ancestry : (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
      start (W.source front.parent))
    (rankAligned : (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
      completedLevels W r n start)
    (observed : m ≤ n) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none)
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q))
    (unmarked : ¬ HasBranch (r.stateAt n) (W.source q) q) :
    front.HasUncoveredCompletion := by
  rcases front.aligned_empty_snapshot_frontier_history run distinct onePort ancestry rankAligned
      observed forest certified empty crossing with later | ⟨before,remote,missing | reply | exit⟩
  · exact Or.inl later
  · exact Or.inr ⟨before,remote,Or.inl missing⟩
  · exact Or.inr ⟨before,remote,Or.inr reply⟩
  · exact (unmarked (exit.sender_branch run)).elim

/-- If a still-crossing exit of the halted component is unmarked at a
later aligned observation, the two searching Reports locate an exact
incomplete link. A strictly later completion already had a pending
Connect at its reporter. A strictly earlier one is remote and has
an outstanding reciprocal request or a not-yet-attached exit owner. -/
theorem HaltReportTrace.aligned_unmarked_exit_has_uncovered_completion
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n q} (trace : HaltReportTrace W r i h)
    (leftSearching : trace.localInstall.mode = .searching)
    (rightSearching : trace.peerInstall.mode = .searching)
    (observed : h ≤ n) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (localAligned : (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (peerAligned : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level =
      completedLevels W r n (W.target trace.parent))
    (within : (CompletedJoinGraph W r n).Reachable i (W.source q))
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q))
    (unmarked : ¬ HasBranch (r.stateAt n) (W.source q) q) :
    (∃ front : SearchReportFrontier W r n (W.source q) (W.source trace.parent) h,
      front.reportAt < h ∧ front.HasUncoveredCompletion) ∨
    ∃ front : SearchReportFrontier W r n (W.source q)
      (W.source (W.reverse trace.parent)) trace.sendAt,
      front.reportAt ≤ trace.sendAt ∧ front.HasUncoveredCompletion := by
  rcases trace.later_exit_is_pending_or_search_frontier run distinct onePort leftSearching
      rightSearching observed forest (fun k kn => (certified k kn.le).completedInitiate)
      (fun k kh => certified k (kh.le.trans observed)) within crossing with
    pending | ⟨front,fb,_,ancestry,rank⟩ | ⟨front,fb,_,ancestry,rank⟩
  · exact (unmarked (pending.sender_branch run)).elim
  · have atEnd := rank.trans ((trace.installed_level_preserved_after_halt run observed).symm.trans localAligned)
    have aligned := atEnd.trans (congrArg (completedLevels W r n) trace.owner.symm)
    have empty : (r.stateAt h (.inl (W.source trace.parent))).bestWeight = none := by
      rw [trace.owner]
      exact trace.noCandidate
    exact Or.inl ⟨front,fb,front.unmarked_exit_has_uncovered_completion run distinct onePort
      ancestry aligned observed forest certified empty crossing unmarked⟩
  · have aligned := (rank.trans peerAligned).trans
      (congrArg (completedLevels W r n) (W.source_reverse trace.parent).symm)
    exact Or.inr ⟨front,fb,front.unmarked_exit_has_uncovered_completion run distinct onePort
      ancestry aligned ((trace.sendBeforeDelivery.trans trace.beforeHalt).le.trans observed) forest
      certified (sent_report_has_ready_minimum run trace.sent).1 crossing unmarked⟩


end DistributedAlgorithms.GHS.Protocol

