import DistributedAlgorithms.IOA.AsyncGHSProbeSearchContinuity
import DistributedAlgorithms.IOA.AsyncGHSSearchFrontierComponent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- A completed search path follows the source side of its parent cut
in the anchor forest. Nonbacktracking of ports is nonbacktracking of
neighbor vertices by uniqueness of the local port. -/
theorem CompletedSearchPath.leaf_on_source_side
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {anchor p leaf} (searchPath : CompletedSearchPath W r anchor p leaf)
    (forest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (link : (CompletedJoinGraph W r anchor).Adj (W.source p) (W.target p)) :
    leaf ∈ relaySourceSide (CompletedJoinGraph W r anchor) (W.source p) (W.target p) := by
  let H := CompletedJoinGraph W r anchor
  induction searchPath with
  | here => exact Reachable.refl _
  | @child p e x owner other completed rest ih =>
    have reverseLink : H.Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
      rwa [W.source_reverse,W.target_reverse,adj_comm]
    have leafOnChild := ih reverseLink
    rw [W.source_reverse,W.target_reverse] at leafOnChild
    have noBacktrack : W.target e ≠ W.target p := fun same => other (onePort owner same)
    have parentLink : H.Adj (W.source e) (W.target p) := owner.symm ▸ link
    have subset := (relaySourceSide_ssubset H forest completed.symm parentLink noBacktrack).1
    have leafOnParent := subset leafOnChild
    rwa [owner] at leafOnParent

private theorem SearchReportFrontier.link_at_anchor
    {anchor leaf root m} (front : SearchReportFrontier W r anchor leaf root m) :
    (CompletedJoinGraph W r anchor).Adj (W.source front.nextPort) (W.target front.nextPort) := by
  rcases front.complete with forward | reverse
  · exact Or.inl ⟨front.nextPort,rfl,rfl,front.completedAt,front.beforeAnchor,forward⟩
  · exact Or.inr ⟨W.reverse front.nextPort,W.source_reverse _,W.target_reverse _,
      front.completedAt,front.beforeAnchor,reverse⟩

private theorem SearchReportFrontier.leaf_on_target_side
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {anchor leaf root m} (front : SearchReportFrontier W r anchor leaf root m)
    (forest : (CompletedJoinGraph W r anchor).IsAcyclic) :
    ((CompletedJoinGraph W r anchor).deleteEdges
      {s(W.source front.nextPort,W.target front.nextPort)}).Reachable (W.target front.nextPort) leaf := by
  have parent : (CompletedJoinGraph W r anchor).Adj
      (W.source (W.reverse front.nextPort)) (W.target (W.reverse front.nextPort)) := by
    simpa only [W.source_reverse,W.target_reverse] using front.link_at_anchor.symm
  have leafAway := front.rest.leaf_on_source_side onePort forest parent
  rw [W.source_reverse,W.target_reverse] at leafAway
  exact (show s(W.target front.nextPort,W.source front.nextPort) =
    s(W.source front.nextPort,W.target front.nextPort) from Sym2.eq_swap) ▸ leafAway

/-- On the anchor forest the first uncovered edge separates the
requester from the original reporter. The requester cannot already
have been connected to the reporter before that edge's completion. -/
theorem SearchReportFrontier.separates_leaf_from_reporter_before_completion
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {anchor leaf root m start j}
    (front : SearchReportFrontier W r anchor leaf root m)
    (forest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (reachesFront : (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
      start (W.source front.parent))
    (before : j ≤ front.completedAt) :
    ¬ (CompletedJoinGraph W r j).Reachable start leaf := by
  let p := front.nextPort
  let H := CompletedJoinGraph W r anchor
  have edge : H.Adj (W.source p) (W.target p) := front.link_at_anchor
  have leafAway := front.leaf_on_target_side onePort forest
  have bridge := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) edge)
  have beforeCut := completed_graph_le_delete_later_link front.beforeAnchor.le front.fresh
  have reachesRoot := reachesFront.mono ((completed_join_graph_mono W front.notInInitialCut).trans beforeCut)
  have fromStart : (H.deleteEdges {s(W.source p,W.target p)}).Reachable start (W.source p) := by
    exact (congrArg (fun v => (H.deleteEdges {s(W.source p,W.target p)}).Reachable start v)
      front.owner).mpr reachesRoot
  intro shortcut
  have intoCut := shortcut.mono ((completed_join_graph_mono W before).trans beforeCut)
  exact bridge (fromStart.symm.trans (intoCut.trans leafAway.symm))

/-- If the report search started at or after the probe's searching
installation, it cannot contain a returned report from the live
requester. Following an actual completed path to that requester
therefore exposes a first uncovered edge and its exact Connect event. -/
theorem LiveProbeBefore.later_search_report_exposes_frontier
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {port finish anchor p n root m}
    (probe : LiveProbeBefore W.toLinks r port finish)
    (searchPath : CompletedSearchPath W r anchor p (W.source port))
    (snapshot : SearchingReportSnapshot W r p n root m)
    (searchStarted : probe.origin.installation ≤ snapshot.installed.installation)
    (beforeFinish : n < finish)
    (reportForest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (anchorForest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < finish, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    ∃ front : SearchReportFrontier W r anchor (W.source port) root m,
      front.reportAt ≤ n ∧ snapshot.installed.installation ≤ front.snapshot.installed.installation ∧
      (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
        (W.source p) (W.source front.parent) ∧
      (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
        (r.stateAt n (.inl (W.source p))).level ∧
      ∀ j ≤ front.completedAt, ¬ (CompletedJoinGraph W r j).Reachable (W.source p) (W.source port) := by
  rcases snapshot.follow_completed_path_with_order_or_frontier run distinct onePort searchPath reportForest
    linked (fun h hn => counts h (hn.trans beforeFinish)) origins with
      ⟨b,bn,q,owner,report,later,_⟩ | ⟨front,earlier,ordered,reaches,level⟩
  · have early := probe.report_precedes_search run report.sent owner (bn.trans_lt beforeFinish)
      (fun j _ ja => counts j (ja.trans probe.before))
    exact ((searchStarted.trans later).trans_lt (report.installed.installedBeforeObservation.trans early)).false.elim
  · exact ⟨front,earlier,ordered,reaches,level,fun j before =>
      front.separates_leaf_from_reporter_before_completion onePort anchorForest reaches before⟩

/-- The first completed connection from the reporter to the requester
occurs at a certified physical Connect service at or after the frontier.
It occurs at the frontier itself exactly when the requester already
reaches the far endpoint before that service. -/
theorem SearchReportFrontier.certified_first_connection_to_leaf
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {anchor leaf root m start} (front : SearchReportFrontier W r anchor leaf root m)
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (earlier : ∀ j < anchor, BoundaryCertificate W r j)
    (reachesFront : (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
      start (W.source front.parent)) :
    ∃ h p, front.completedAt ≤ h ∧ h < anchor ∧
      (∀ j ≤ h, ¬ (CompletedJoinGraph W r j).Reachable start leaf) ∧
      (CompletedJoinGraph W r (h+1)).Reachable start leaf ∧
      JoinCompletedAt W.toLinks r p h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source p) (W.target p) ∧
      Nonempty (CertifiedOverlapConnect W r p h) ∧
      (h = front.completedAt → p = front.nextPort ∨ p = W.reverse front.nextPort) ∧
      (h = front.completedAt ↔
        (CompletedJoinGraph W r front.completedAt).Reachable (W.target front.nextPort) leaf) := by
  classical
  let cutoff := front.completedAt
  let atFront := CompletedJoinGraph W r cutoff
  let reporter := W.source front.nextPort
  let far := W.target front.nextPort
  have anchorForest := forest.anti (completed_join_graph_le_branch W run anchor)
  have source : atFront.Reachable start reporter := by
    have lifted := reachesFront.mono (completed_join_graph_mono W front.notInInitialCut)
    exact (congrArg (fun v => atFront.Reachable start v) front.owner).mpr lifted
  have atAnchor : (CompletedJoinGraph W r anchor).Reachable start leaf :=
    ((source.mono (completed_join_graph_mono W front.beforeAnchor.le)).trans
      front.link_at_anchor.reachable).trans ((front.leaf_on_target_side onePort anchorForest).mono
        (deleteEdges_le _))
  let joined (h : Nat) := (CompletedJoinGraph W r h).Reachable start leaf
  have existsJoin : ∃ h, joined h := ⟨anchor,atAnchor⟩
  have first := Nat.find_spec existsJoin
  have bound := Nat.find_min' existsJoin (show joined anchor from atAnchor)
  have after : cutoff < Nat.find existsJoin := by
    by_contra! before
    exact front.separates_leaf_from_reporter_before_completion onePort anchorForest reachesFront before first
  obtain ⟨h,next⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find existsJoin ≠ 0)
  have hn : h < anchor := by omega
  have old (j : Nat) (jh : j ≤ h) : ¬ joined j := Nat.find_min existsJoin (by omega)
  have together : joined (h+1) := by
    change joined h.succ
    exact next ▸ first
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨p,done,fresh,step⟩
  · change (CompletedJoinGraph W r (h+1)).Reachable start leaf at together
    rw [unchanged] at together
    exact (old h le_rfl together).elim
  have endAtFront : (CompletedJoinGraph W r (cutoff+1)).Adj reporter far := by
    rcases front.complete with forward | reverse
    · exact Or.inl ⟨_,rfl,rfl,cutoff,Nat.lt_succ_self _,forward⟩
    · exact Or.inr ⟨W.reverse front.nextPort,W.source_reverse _,W.target_reverse _,cutoff,
        Nat.lt_succ_self _,reverse⟩
  refine ⟨h,p,by omega,hn,old,together,done,fresh,certified_first_physical_connect run distinct onePort
    hn done fresh forest earlier,?_,?_⟩
  · intro eq
    subst h
    exact front.complete.elim (fun forward => Or.inl (completed_join_event_unique done forward))
      (fun reverse => Or.inr (completed_join_event_unique done reverse))
  constructor
  · intro eq
    subst h
    have nextGraph : CompletedJoinGraph W r (cutoff+1) = atFront ⊔ edge reporter far := by
      rcases front.complete with forward | reverse
      · have same := completed_join_event_unique done forward
        rw [same] at step
        exact step
      · have same := completed_join_event_unique done reverse
        rw [same,W.source_reverse,W.target_reverse,edge_comm] at step
        exact step
    have notConnected : ¬ atFront.Reachable start leaf := old cutoff le_rfl
    have afterFront : (CompletedJoinGraph W r (cutoff+1)).Reachable start leaf := together
    rw [nextGraph] at afterFront
    have across := across_single_edge afterFront notConnected
    rcases across with ⟨_,target⟩ | ⟨toFar,left⟩
    · exact target
    · exact (front.separates_at_earlier_boundary run forest le_rfl (source.symm.trans toFar)).elim
  · intro attached
    have early : joined (cutoff+1) :=
      ((source.mono (completed_join_graph_mono W (Nat.le_succ cutoff))).trans
        endAtFront.reachable).trans (attached.mono (completed_join_graph_mono W (Nat.le_succ cutoff)))
    have byCut := Nat.find_min' existsJoin early
    omega


end DistributedAlgorithms.GHS.Protocol

