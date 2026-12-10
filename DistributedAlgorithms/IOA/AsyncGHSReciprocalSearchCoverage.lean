import DistributedAlgorithms.IOA.AsyncGHSFrontierReciprocalPending
import DistributedAlgorithms.IOA.AsyncGHSSearchingAbsorbedSideCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A first completion at the lower endpoint can still lead to a
counted child Report. If the reverse Connect completes before the
higher endpoint's Report, it completes there as a strict searching
absorption and covers the old incoming component. -/
theorem SearchReportFrontier.remote_completion_covers_old_donor_or_pending_return
    {anchor leaf root m start q j} (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (ancestry : (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
      start (W.source front.parent))
    (retained : completedLevels W r (front.completedAt+1) start =
      completedLevels W r front.completedAt start)
    (remote : JoinCompletedAt W.toLinks r front.nextPort front.completedAt)
    (early : front.completedAt < front.reportAt)
    (correct : (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
      completedLevels W r front.completedAt start)
    (bounded : (r.stateAt front.completedAt (.inl (W.target front.nextPort))).level ≤
      completedLevels W r front.completedAt (W.target front.nextPort))
    (forest : (BranchGraph W (r.stateAt front.reportAt)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r j) (observed : m ≤ j)
    (counts : ∀ k < front.reportAt, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (origins : ∀ actor k, k < front.reportAt → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k))
    (supported : ∀ a < front.completedAt, ∀ p tag t,
      r.events.get? a = some (.send p (.connect tag),t) →
      ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source p) (W.target p) ∧
        tag = completedLevels W r a (W.source p))
    (previous : ∀ k < front.completedAt, ∀ p, JoinCompletedAt W.toLinks r p k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r k p)
    (donor : (CompletedJoinGraph W r front.completedAt).Reachable
      (W.target front.nextPort) (W.source q))
    (crossing : ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q)) :
    PendingConnectWithBound W (r.stateAt front.reportAt) (W.reverse front.nextPort)
      (completedLevels W r front.completedAt (W.target front.nextPort)) ∨
      PendingJoin W.toLinks (r.stateAt j) q ∨
      ∃ a < front.reportAt, ∃ g, ∃ _accepted : AcceptExchange W.toLinks r a (W.source q) g,
        W.weight g ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight g) root m := by
  let e := front.nextPort
  let h := front.completedAt
  have higher := front.retained_component_has_higher_rank ancestry retained
  have highSend (a) (ah : a < h) (tag t)
      (sent : r.events.get? a = some (.send e (.connect tag),t)) :=
    supported a ah e tag t sent (fun link => front.fresh (completed_join_graph_mono W ah.le link))
  obtain ⟨_,level,_,announcement⟩ := remote.lower_receiver_announces_bounded_successor run distinct
    front.fresh higher bounded highSend previous
  have missing : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => front.fresh edge.symm
  have lowerSend (a) (ah : a < h) (tag t)
      (sent : r.events.get? a = some (.send (W.reverse e) (.connect tag),t)) :=
    supported a ah (W.reverse e) tag t sent (fun edge => missing (completed_join_graph_mono W ah.le edge))
  have first : JoinCompletedAt W.toLinks r (W.reverse (W.reverse e)) h := by
    simpa only [W.reverse_reverse] using remote
  have earlierForest := forest.anti (branch_graph_mono W run.2 early.le)
  have earlierLinks : InitiatesUseCompletedLinks W r h :=
    fun k kh => linked k (kh.trans (early.trans_le (front.snapshot.returned.ordered.trans observed)))
  rcases announcement.reciprocal_connect_pending_or_completes run first missing early distinct
      onePort earlierForest earlierLinks lowerSend previous with pending | ⟨k,hk,kn,tag,tagBound,done⟩
  · rw [W.source_reverse] at pending
    exact Or.inl pending
  · obtain ⟨state,tail,event,head,_⟩ := done
    rw [W.target_reverse,front.owner] at event
    rw [W.target_reverse,W.reverse_reverse,front.owner] at head
    have after := front.notInInitialCut.trans_lt hk
    obtain ⟨searching,named,levelAt⟩ :=
      front.snapshot.local_service_is_searching run after kn event counts origins
    have component := ancestry.mono (completed_join_graph_mono W front.notInInitialCut)
    have rank := completedLevels_eq_of_reachable W component
    have below : tag < (r.stateAt k (.inl (W.source front.parent))).level := by
      rw [W.source_reverse] at tagBound
      rw [levelAt,correct,rank,← front.owner]
      exact tagBound.trans_lt higher
    have steady : NoInstallation r (W.source front.parent) (k+1) front.reportAt :=
      fun a ka an => front.snapshot.installed.epoch a ((Nat.succ_le_succ after.le).trans ka) an
    have joined : (CompletedJoinGraph W r (h+1)).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
      rw [W.source_reverse,W.target_reverse]
      exact Or.inr ⟨e,rfl,rfl,h,Nat.lt_succ_self _,remote⟩
    rw [← W.source_reverse e] at donor
    have donorSide := donor.mono (completed_graph_le_delete_later_link (Nat.le_succ h) missing)
    exact Or.inr (front.snapshot.returned.absorbed_anchored_side_exit_has_contribution_or_pending
      run distinct onePort front.snapshot.sent front.owner event head searching named below kn steady
      (Nat.succ_le_succ hk.le) joined donorSide forest linked observed counts origins crossing)


end DistributedAlgorithms.GHS.Protocol

