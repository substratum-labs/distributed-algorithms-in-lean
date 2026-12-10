import DistributedAlgorithms.IOA.AsyncGHSActiveSearchWindow
import DistributedAlgorithms.IOA.AsyncGHSCompletedSearchPaths
import DistributedAlgorithms.IOA.AsyncGHSReciprocalSearchingReports

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A counted return along a completed search path yields a physical
Report from the requester. If the requester has a continuously live
Test through the observed Report, the completed search anchor must
strictly precede the Test's latest searching installation. -/
theorem LiveProbeBefore.completed_search_path_precedes_probe_search
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {probePort finish} (probe : LiveProbeBefore W.toLinks r probePort finish)
    {anchor p n root m value t} (searchPath : CompletedSearchPath W r anchor p (W.source probePort))
    (returned : ReportReturnPath W.toLinks r (W.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (installed : ParentInstallation W.toLinks r n p) (searching : installed.mode = .searching)
    (anchored : anchor ≤ installed.installation) (before : n < finish)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < finish, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    ∃ b ≤ n, ∃ q weight u, W.source q = W.source probePort ∧
      r.events.get? b = some (.send q (.report weight),u) ∧
      ReportReturnPath W.toLinks r (W.source probePort) b root m ∧
      ∃ leaf : ParentInstallation W.toLinks r b q,
        leaf.mode = .searching ∧ anchor ≤ leaf.installation ∧ leaf.installation < b ∧
          b < probe.origin.installation := by
  obtain ⟨b,bn,q,weight,u,owner,report,⟨leaf,searchMode,leafAnchor⟩,path⟩ :=
    returned.searching_report_covers_completed_search_path run distinct onePort searchPath sent
      installed searching anchored forest linked (fun h hn => counts h (hn.trans before)) origins
  have early := probe.report_precedes_search run report owner (bn.trans_lt before)
    (fun h _ hs => counts h (hs.trans probe.before))
  exact ⟨b,bn,q,weight,u,owner,report,path,leaf,searchMode,leafAnchor,leaf.installedBeforeObservation,early⟩

/-- The same ordering applies to a requester on either side of the
common cut of two physical reciprocal searching Reports. -/
theorem LiveProbeBefore.reciprocal_report_cut_precedes_probe_search
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {probePort finish} (probe : LiveProbeBefore W.toLinks r probePort finish)
    {p anchor a b va vb ta tb}
    (leftReport : r.events.get? a = some (.send p (.report va),ta))
    (rightReport : r.events.get? b = some (.send (W.reverse p) (.report vb),tb))
    (left : ParentInstallation W.toLinks r a p)
    (right : ParentInstallation W.toLinks r b (W.reverse p))
    (leftSearching : left.mode = .searching) (rightSearching : right.mode = .searching)
    (leftAnchor : anchor ≤ left.installation) (rightAnchor : anchor ≤ right.installation)
    (link : (CompletedJoinGraph W r anchor).Adj (W.source p) (W.target p))
    (side :
      ((CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}).Reachable
        (W.source p) (W.source probePort) ∨
      ((CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}).Reachable
        (W.target p) (W.source probePort))
    (aBefore : a < finish) (bBefore : b < finish)
    (forest : (BranchGraph W (r.stateAt finish)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r finish)
    (counts : ∀ h < finish, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < finish → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    anchor < probe.origin.installation := by
  have atAnchor := (forest.anti (branch_graph_mono W run.2
    (leftAnchor.trans (left.installedBeforeObservation.trans aBefore).le))).anti
    (completed_join_graph_le_branch W run anchor)
  rcases side with near | far
  · have searchPath := CompletedSearchPath.of_reachable_without_parent atAnchor link near
    obtain ⟨_,_,_,_,_,_,_,_,leaf,_,fromAnchor,reported,early⟩ :=
      probe.completed_search_path_precedes_probe_search run distinct onePort searchPath
        (.refl _ _) leftReport left leftSearching leftAnchor aBefore
        (forest.anti (branch_graph_mono W run.2 aBefore.le))
        (fun h ha => linked h (ha.trans aBefore)) counts (fun actor h ha => origins actor h (ha.trans aBefore))
    exact fromAnchor.trans_lt (reported.trans early)
  · have reverseLink : (CompletedJoinGraph W r anchor).Adj (W.source (W.reverse p)) (W.target (W.reverse p)) := by
      simpa only [W.source_reverse,W.target_reverse] using link.symm
    have reverseReach : ((CompletedJoinGraph W r anchor).deleteEdges
        {s(W.source (W.reverse p),W.target (W.reverse p))}).Reachable
        (W.source (W.reverse p)) (W.source probePort) := by
      rw [W.source_reverse,W.target_reverse,Sym2.eq_swap (a := W.target p)]
      exact far
    have searchPath := CompletedSearchPath.of_reachable_without_parent atAnchor reverseLink reverseReach
    obtain ⟨_,_,_,_,_,_,_,_,leaf,_,fromAnchor,reported,early⟩ :=
      probe.completed_search_path_precedes_probe_search run distinct onePort searchPath
        (.refl _ _) rightReport right rightSearching rightAnchor bBefore
        (forest.anti (branch_graph_mono W run.2 bBefore.le))
        (fun h hb => linked h (hb.trans bBefore)) counts (fun actor h hb => origins actor h (hb.trans bBefore))
    exact fromAnchor.trans_lt (reported.trans early)

/-- Behind a real winning comparison, a peer with a searching installation
gives an ordered common-cut exclusion for either live probe on that cut.
A settled peer is preserved as the other case. -/
theorem WinningParentReportAt.live_probe_search_after_covered_cut
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {probePort finish} (probe : LiveProbeBefore W.toLinks r probePort finish)
    {p k} (winner : WinningParentReportAt r (W.source p) k)
    (parent : (r.stateAt k (.inl (W.source p))).parent = some p)
    (left : ParentInstallation W.toLinks r k p) (searching : left.mode = .searching)
    (before : k ≤ finish)
    (forest : (BranchGraph W (r.stateAt finish)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r finish)
    (counts : ∀ h < finish, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < finish → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    ∃ a < k, ∃ value t, r.events.get? a = some (.send (W.reverse p) (.report value),t) ∧
      ∃ right : ParentInstallation W.toLinks r a (W.reverse p),
        right.mode = .settled ∨
        let anchor := min left.installation right.installation
        let cut := (CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}
        (cut.Reachable (W.source p) (W.source probePort) ∨
          cut.Reachable (W.target p) (W.source probePort)) →
          anchor < probe.origin.installation := by
  have selected := winner
  obtain ⟨q,value,_,tail,event,head,actualParent,_,_⟩ := selected
  have samePort : q = p := Option.some.inj (actualParent.symm.trans parent)
  subst q
  obtain ⟨d,dk,_,_,_,delivered⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨a,ad,u,peerReport,_⟩ := receive_has_wire_occurrence run delivered
  have ak := ad.trans dk
  obtain ⟨right⟩ := latest_parent_has_precise_initiate run (sent_report_uses_parent run peerReport)
  refine ⟨a,ak,value,u,peerReport,right,?_⟩
  cases mode : right.mode with
  | settled => exact Or.inl rfl
  | searching =>
    refine Or.inr ?_
    dsimp only
    intro side
    obtain ⟨b,bk,ib,q,leftValue,t,owner,localReport,_⟩ :=
      winner.searching_epoch_has_prior_report run left searching
    have earlierParent := sent_report_uses_parent run localReport
    rw [owner] at earlierParent
    have retained := (metadata_preserved_without_installation run bk.le
      (fun h bh hk => left.epoch h (ib.trans_le bh) hk)).2.2
    have qEq : q = p := Option.some.inj (earlierParent.symm.trans (retained.symm.trans parent))
    subst q
    let initial := min left.installation right.installation
    have linkAtStart : (CompletedJoinGraph W r initial).Adj (W.source p) (W.target p) := by
      change (CompletedJoinGraph W r (min left.installation right.installation)).Adj (W.source p) (W.target p)
      rcases le_total left.installation right.installation with lhs | rhs
      · rw [min_eq_left lhs]
        exact left.completed_parent_link (fun h hk => linked h (hk.trans_le before))
      · rw [min_eq_right rhs]
        have edge := right.completed_parent_link (fun h ha => linked h (ha.trans_le (ak.le.trans before)))
        rw [W.source_reverse,W.target_reverse] at edge
        exact edge.symm
    exact probe.reciprocal_report_cut_precedes_probe_search run distinct onePort localReport peerReport
      (left.restrict run bk.le ib) right searching mode (min_le_left ..) (min_le_right ..)
      linkAtStart side (bk.trans_le before) (ak.trans_le before) forest linked counts origins


end DistributedAlgorithms.GHS.Protocol

