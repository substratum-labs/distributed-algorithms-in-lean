import DistributedAlgorithms.IOA.AsyncGHSCrossedProbeWinningRoute

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The actual parent comparison and exact physical Report it consumed.
The two installations need not both have started a search. -/
structure WinningComparisonReportTrace (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (root : Node) (k : Nat) where
  parent : Port
  owner : W.source parent = root
  observedParent : (r.stateAt k (.inl (W.source parent))).parent = some parent
  rootState : Config Node Port
  tail : List (Port × Packet)
  comparison : r.events.get? k = some (.internal (W.source parent) (),rootState)
  value : Option Nat
  head : (r.stateAt k (.inl (W.source parent))).inbox = (parent,.report value) :: tail
  localInstall : ParentInstallation W.toLinks r k parent
  peerSend : Nat
  peerDelivery : Nat
  peerSendState : Config Node Port
  peerDeliveryState : Config Node Port
  peerSent : r.events.get? peerSend = some (.send (W.reverse parent) (.report value),peerSendState)
  peerDelivered : r.events.get? peerDelivery = some (.receive (W.reverse parent) (.report value),peerDeliveryState)
  sendBeforeDelivery : peerSend < peerDelivery
  deliveryBeforeComparison : peerDelivery < k
  labeled : ∃ rest, inboxOccurrences W.toLinks r (W.source parent) k =
    (peerDelivery,parent,.report value) :: rest
  ordinal : WireOccurrenceMatch r (W.reverse parent) peerSend peerDelivery
  peerInstall : ParentInstallation W.toLinks r peerSend (W.reverse parent)

/-- Recover both parent epochs and the received report's actual send
and delivery from the winning comparison, including the queue label. -/
theorem WinningParentReportAt.has_comparison_report_trace
    (run : r.IsExecution (network W.toLinks)) {root k}
    (winner : WinningParentReportAt r root k) :
    Nonempty (WinningComparisonReportTrace W r root k) := by
  obtain ⟨p,value,u,tail,event,head,parent,_,_⟩ := winner
  have owner : W.source p = root :=
    (inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)).1
  rw [← owner] at event head parent
  obtain ⟨left⟩ := latest_parent_has_precise_initiate run parent
  obtain ⟨d,dk,labels,t,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨a,ad,s,sent,ordinal⟩ := receive_has_wire_occurrence run received
  obtain ⟨right⟩ := latest_parent_has_precise_initiate run (sent_report_uses_parent run sent)
  exact ⟨⟨p,owner,parent,u,tail,event,value,head,left,a,d,s,t,sent,received,ad,dk,⟨labels,labeled⟩,
    ordinal,right⟩⟩

/-- The exact returned Report, or the first frontier on the
completed path from the reporting process to the requester. -/
def SearchingReportProbeCoverage
    {anchor : Nat} {probePort finish p n root k}
    (probe : LiveProbeBefore W.toLinks r probePort finish)
    (snapshot : SearchingReportSnapshot W r p n root k) : Prop :=
    (∃ b ≤ n, ∃ q, W.source q = W.source probePort ∧
      ∃ report : SearchingReportSnapshot W r q b root k,
        snapshot.installed.installation ≤ report.installed.installation ∧
        b < probe.origin.installation) ∨
    (∃ front : SearchReportFrontier W r anchor (W.source probePort) root k,
      front.reportAt ≤ n ∧ snapshot.installed.installation ≤ front.snapshot.installed.installation ∧
      (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
        (W.source p) (W.source front.parent) ∧
      ∀ j ≤ front.completedAt, ¬ (CompletedJoinGraph W r j).Reachable (W.source p) (W.source probePort))

/-- A requester reached in the report traversal actually sent a
searching Report before its current search. Otherwise there is
a first uncovered link on the completed path used by the traversal. -/
theorem LiveProbeBefore.searching_report_covers_requester_or_hits_frontier
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {probePort finish anchor p n root k} (probe : LiveProbeBefore W.toLinks r probePort finish)
    (searchPath : CompletedSearchPath W r anchor p (W.source probePort))
    (snapshot : SearchingReportSnapshot W r p n root k)
    (before : n < finish)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (anchorForest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < finish, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    SearchingReportProbeCoverage (anchor := anchor) probe snapshot := by
  rcases snapshot.follow_completed_path_with_order_or_frontier run distinct onePort searchPath forest
    linked (fun h hn => counts h (hn.trans before)) origins with
      ⟨b,bn,q,owner,report,installed,_⟩ | ⟨front,atMost,ordered,reaches,_⟩
  · have early := probe.report_precedes_search run report.sent owner (bn.trans_lt before)
      (fun h _ hs => counts h (hs.trans probe.before))
    exact Or.inl ⟨b,bn,q,owner,report,installed,early⟩
  · exact Or.inr ⟨front,atMost,ordered,reaches,fun j before =>
      front.separates_leaf_from_reporter_before_completion onePort anchorForest reaches before⟩

/-- The winner's own side supplies either a settled installation,
an actual covered Report from the live requester predating its
search, or the first uncovered link to the requester. -/
theorem WinningComparisonReportTrace.local_side_probe_coverage
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {probePort finish root k anchor} (probe : LiveProbeBefore W.toLinks r probePort finish)
    (winner : WinningParentReportAt r root k)
    (trace : WinningComparisonReportTrace W r root k)
    (before : k ≤ finish)
    (link : (CompletedJoinGraph W r anchor).Adj (W.source trace.parent) (W.target trace.parent))
    (side : ((CompletedJoinGraph W r anchor).deleteEdges {s(W.source trace.parent,W.target trace.parent)}).Reachable
      (W.source trace.parent) (W.source probePort))
    (forest : (BranchGraph W (r.stateAt finish)).IsAcyclic)
    (anchorForest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r finish)
    (counts : ∀ h < finish, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < finish → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    trace.localInstall.mode = .settled ∨
      ∃ n < k, ∃ snapshot : SearchingReportSnapshot W r trace.parent n (W.source trace.parent) k,
        SearchingReportProbeCoverage (anchor := anchor) probe snapshot := by
  cases mode : trace.localInstall.mode with
  | settled => exact Or.inl rfl
  | searching =>
    have selected : WinningParentReportAt r (W.source trace.parent) k := trace.owner.symm ▸ winner
    obtain ⟨n,nk,epochBefore,q,value,t,owner,sent,path⟩ :=
      selected.searching_epoch_has_prior_report run trace.localInstall mode
    have oldParent := sent_report_uses_parent run sent
    rw [owner] at oldParent
    have retained := (metadata_preserved_without_installation run nk.le
      (fun a early last => trace.localInstall.epoch a (epochBefore.trans_le early) last)).2.2
    have same : q = trace.parent := Option.some.inj (oldParent.symm.trans
      (retained.symm.trans trace.observedParent))
    subst q
    let snapshot : SearchingReportSnapshot W r trace.parent n (W.source trace.parent) k :=
      ⟨value,t,sent,trace.localInstall.restrict run nk.le epochBefore,mode,path⟩
    have nf := nk.trans_le before
    have path := CompletedSearchPath.of_reachable_without_parent anchorForest link side
    exact Or.inr ⟨n,nk,snapshot,
      probe.searching_report_covers_requester_or_hits_frontier run distinct onePort path snapshot nf
        (forest.anti (branch_graph_mono W run.2 nf.le)) anchorForest
        (fun h hn => linked h (hn.trans nf)) counts (fun actor h hn => origins actor h (hn.trans nf))⟩

/-- The peer side uses the actual physical Report in the winner's
inbox, so even when the comparison follows the end of the live probe
window its earlier peer send can still certify coverage. -/
theorem WinningComparisonReportTrace.peer_side_probe_coverage
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {probePort finish root k anchor} (probe : LiveProbeBefore W.toLinks r probePort finish)
    (trace : WinningComparisonReportTrace W r root k)
    (before : trace.peerSend < finish)
    (link : (CompletedJoinGraph W r anchor).Adj (W.source trace.parent) (W.target trace.parent))
    (side : ((CompletedJoinGraph W r anchor).deleteEdges {s(W.source trace.parent,W.target trace.parent)}).Reachable
      (W.target trace.parent) (W.source probePort))
    (forest : (BranchGraph W (r.stateAt finish)).IsAcyclic)
    (anchorForest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r finish)
    (counts : ∀ h < finish, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < finish → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    trace.peerInstall.mode = .settled ∨
      ∃ snapshot : SearchingReportSnapshot W r (W.reverse trace.parent) trace.peerSend
          (W.source (W.reverse trace.parent)) trace.peerSend,
        SearchingReportProbeCoverage (anchor := anchor) probe snapshot := by
  cases mode : trace.peerInstall.mode with
  | settled => exact Or.inl rfl
  | searching =>
    let snapshot : SearchingReportSnapshot W r (W.reverse trace.parent) trace.peerSend
        (W.source (W.reverse trace.parent)) trace.peerSend :=
      ⟨trace.value,trace.peerSendState,trace.peerSent,trace.peerInstall,mode,.refl _ _⟩
    have reverseLink : (CompletedJoinGraph W r anchor).Adj (W.source (W.reverse trace.parent))
        (W.target (W.reverse trace.parent)) := by
      simpa only [W.source_reverse,W.target_reverse] using link.symm
    have reverseSide : ((CompletedJoinGraph W r anchor).deleteEdges
        {s(W.source (W.reverse trace.parent),W.target (W.reverse trace.parent))}).Reachable
        (W.source (W.reverse trace.parent)) (W.source probePort) := by
      rw [W.source_reverse,W.target_reverse,Sym2.eq_swap (a := W.target trace.parent)]
      exact side
    have path := CompletedSearchPath.of_reachable_without_parent anchorForest reverseLink reverseSide
    exact Or.inr ⟨snapshot,
      probe.searching_report_covers_requester_or_hits_frontier run distinct onePort path snapshot before
        (forest.anti (branch_graph_mono W run.2 before.le)) anchorForest
        (fun h hn => linked h (hn.trans before)) counts (fun actor h hn => origins actor h (hn.trans before))⟩

/-- The appropriate side of the actual parent comparison at an
observation: the report was too late for the given live window, its
epoch was settled, or the searching report has exact path evidence. -/
def WinningComparisonProbeCoverage
    {anchor : Nat} {root k probePort finish}
    (trace : WinningComparisonReportTrace W r root k)
    (probe : LiveProbeBefore W.toLinks r probePort finish) : Prop :=
  let cut := (CompletedJoinGraph W r anchor).deleteEdges {s(W.source trace.parent,W.target trace.parent)}
  (cut.Reachable (W.source trace.parent) (W.source probePort) ∧
    (finish < k ∨ trace.localInstall.mode = .settled ∨
      ∃ n < k, ∃ snapshot : SearchingReportSnapshot W r trace.parent n (W.source trace.parent) k,
        SearchingReportProbeCoverage (anchor := anchor) probe snapshot)) ∨
  (cut.Reachable (W.target trace.parent) (W.source probePort) ∧
    (finish ≤ trace.peerSend ∨ trace.peerInstall.mode = .settled ∨
      ∃ snapshot : SearchingReportSnapshot W r (W.reverse trace.parent) trace.peerSend
          (W.source (W.reverse trace.parent)) trace.peerSend,
        SearchingReportProbeCoverage (anchor := anchor) probe snapshot))

/-- At any observation after the comparison, a requester connected to
the winner is on one of the two report sides. Each side retains its own
cutoff, even when only the peer Report precedes the end of the live window. -/
theorem WinningComparisonReportTrace.coverage_of_connected_requester
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {anchor root k probePort finish}
    (trace : WinningComparisonReportTrace W r root k)
    (winner : WinningParentReportAt r root k)
    (probe : LiveProbeBefore W.toLinks r probePort finish)
    (prior : k ≤ anchor)
    (reaches : (CompletedJoinGraph W r anchor).Reachable root (W.source probePort))
    (anchorForest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (oldLinked : InitiatesUseCompletedLinks W r anchor)
    (forest : (BranchGraph W (r.stateAt finish)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r finish)
    (counts : ∀ h < finish, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < finish → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    WinningComparisonProbeCoverage (anchor := anchor) trace probe := by
  have atComparison := trace.localInstall.completed_parent_link (fun j jk => oldLinked j (jk.trans_le prior))
  have edge := completed_join_graph_mono W (trace.localInstall.installedBeforeObservation.le.trans prior) atComparison
  rw [← trace.owner] at reaches
  rcases completed_parent_cut_sides anchorForest edge reaches with localSide | peerSide
  · refine Or.inl ⟨localSide,?_⟩
    rcases le_or_gt k finish with before | late
    · exact Or.inr (trace.local_side_probe_coverage run distinct onePort probe winner before edge localSide
        forest anchorForest linked counts origins)
    · exact Or.inl late
  · refine Or.inr ⟨peerSide,?_⟩
    rcases lt_or_ge trace.peerSend finish with before | late
    · exact Or.inr (trace.peer_side_probe_coverage run distinct onePort probe before edge peerSide
        forest anchorForest linked counts origins)
    · exact Or.inl late

/-- If the winning Report starts on the staging side of the first
connecting edge, that winner is attached to one of the crossed
requesters before connection. Recover the actual comparison and
report evidence for that requester at the connecting cut. -/
theorem CertifiedWinningConnectRoute.coverage_on_connecting_source_side
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h q p tag sendAt forwardEnd backwardEnd horizon}
    (route : CertifiedWinningConnectRoute W r q tag sendAt)
    (forward : LiveProbeBefore W.toLinks r (W.reverse p) forwardEnd)
    (backward : LiveProbeBefore W.toLinks r p backwardEnd)
    (sendBeforeJoin : sendAt < h)
    (stays : (CompletedJoinGraph W r route.stage).Reachable (W.source q) route.root)
    (separate : ¬ (CompletedJoinGraph W r h).Reachable (W.source p) (W.target p))
    (together : (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target p))
    (done : JoinCompletedAt W.toLinks r q h)
    (atHorizon : h ≤ horizon) (forwardBefore : forwardEnd ≤ horizon) (backwardBefore : backwardEnd ≤ horizon)
    (forest : (BranchGraph W (r.stateAt horizon)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r horizon)
    (counts : ∀ h < horizon, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < horizon → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    ∃ trace : WinningComparisonReportTrace W r route.root route.comparison,
      ((CompletedJoinGraph W r h).Reachable route.root (W.source p) ∧
        WinningComparisonProbeCoverage (anchor := h) trace backward) ∨
      ((CompletedJoinGraph W r h).Reachable route.root (W.source (W.reverse p)) ∧
        WinningComparisonProbeCoverage (anchor := h) trace forward) := by
  obtain ⟨trace⟩ := route.report.has_comparison_report_trace run
  have stageBefore := (route.stageBeforeSend.trans sendBeforeJoin).le
  have atCut := (stays.mono (completed_join_graph_mono W stageBefore)).symm
  have cutForest := (forest.anti (branch_graph_mono W run.2 atHorizon)).anti (completed_join_graph_le_branch W run h)
  have cover {wire finish} (probe : LiveProbeBefore W.toLinks r wire finish)
      (endBefore : finish ≤ horizon)
      (path : (CompletedJoinGraph W r h).Reachable route.root (W.source wire)) :
      WinningComparisonProbeCoverage (anchor := h) trace probe :=
    trace.coverage_of_connected_requester run distinct onePort route.report probe
      (route.comparisonBeforeStage.trans stageBefore) path cutForest (fun j jh => linked j (jh.trans_le atHorizon))
      (forest.anti (branch_graph_mono W run.2 endBefore)) (fun j jf => linked j (jf.trans_le endBefore))
      (fun j jf => counts j (jf.trans_le endBefore)) (fun actor j jf => origins actor j (jf.trans_le endBefore))
  rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨edge,actual,_,step⟩
  · exact (separate (unchanged ▸ together)).elim
  · rw [completed_join_event_unique actual done] at step
    rcases across_single_edge (step ▸ together) separate with side | side
    · have path := atCut.trans side.1.symm
      exact ⟨trace,Or.inl ⟨path,cover backward backwardBefore path⟩⟩
    · have path := atCut.trans side.2
      rw [← W.source_reverse p] at path
      exact ⟨trace,Or.inr ⟨path,cover forward forwardBefore path⟩⟩

/-- Apply the report-cut analysis to the first lighter connection in
the actual matching-ready failure. Keep the two actual probe windows
and the earlier foreign Test service, even if the first join or
comparison is outside one of those windows. -/
theorem matching_ready_probe_failure_locates_winning_report_coverage
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ h ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ h < n, BoundaryCertificate W r h)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ h < n, ∃ q, W.weight q < W.weight p ∧
      (∀ j ≤ h, ¬ (CompletedJoinGraph W r j).Reachable (W.source p) (W.target p)) ∧
      (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target p) ∧
      ∃ join : CertifiedOverlapConnect W r q h,
        ∃ cutoff < n, ∃ forward : LiveProbeBefore W.toLinks r (W.reverse p) cutoff,
          ∃ backward : LiveProbeBefore W.toLinks r p n,
            forward.level = l ∧ forward.core = f ∧ backward.sendAt < cutoff ∧
            (∃ u rest, r.events.get? cutoff = some (.internal (W.target p) (),u) ∧
              (r.stateAt cutoff (.inl (W.target p))).inbox =
                (W.reverse p,.test backward.level backward.core) :: rest ∧
              (let woken := wake (W.incident (W.target p)) W.weight
                {r.stateAt cutoff (.inl (W.target p)) with inbox := rest}
               backward.level ≤ woken.level ∧ backward.core ≠ woken.core)) ∧
            ((h ≤ forward.sendAt ∨ h ≤ backward.sendAt) ∨
              ∃ route : CertifiedWinningConnectRoute W r q join.tag join.sendAt,
                (∃ incoming, PendingJoin W.toLinks (r.stateAt route.stage) incoming ∧
                  MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r route.stage)
                    (W.source incoming) (W.target incoming) ∧
                  (CompletedJoinGraph W r route.stage).Reachable (W.source q) (W.target incoming) ∧
                  ¬ (CompletedJoinGraph W r route.stage).Reachable (W.source q) (W.source incoming)) ∨
                ∃ trace : WinningComparisonReportTrace W r route.root route.comparison,
                  ((CompletedJoinGraph W r h).Reachable route.root (W.source p) ∧
                    WinningComparisonProbeCoverage (anchor := h) trace backward) ∨
                  ((CompletedJoinGraph W r h).Reachable route.root (W.source (W.reverse p)) ∧
                    WinningComparisonProbeCoverage (anchor := h) trace forward)) := by
  obtain ⟨h,hn,q,lighter,separate,together,done,fresh,⟨join⟩⟩ :=
    matching_ready_probe_failure_has_lighter_first_connection run distinct onePort event head awake ready
      same counts linked forest earlier failure
  obtain ⟨cutoff,before,forward,backward,level,core,sentBefore,serviced⟩ :=
    matching_ready_probe_failure_has_both_search_windows run distinct event head awake ready same counts linked failure
  refine ⟨h,hn,q,lighter,separate,together,join,cutoff,before,forward,backward,level,core,sentBefore,serviced,?_⟩
  by_cases first : forward.sendAt < h
  · by_cases second : backward.sendAt < h
    · have old k (kh : k < h) := earlier k (kh.trans hn)
      have cut := first_connection_after_crossed_tests_has_positive_cut run backward.sent forward.sent
        second first (separate h le_rfl) together done old
      have positive := join.serviceRank.symm ▸ cut.1
      obtain ⟨route⟩ := join.positive_tag_has_winning_route run distinct onePort positive fresh
        (forest.anti (branch_graph_mono W run.2 hn.le)) (fun k kh => linked k (kh.trans hn)) old
      refine Or.inr ⟨route,?_⟩
      rcases route.route with stays | incoming
      · exact Or.inr (route.coverage_on_connecting_source_side run distinct onePort forward backward
          (join.beforeDelivery.trans join.beforeService) stays (separate h le_rfl) together done
          hn.le before.le le_rfl forest linked (fun j jn => counts j jn.le)
          (fun actor j jn => (earlier j jn).origins actor))
      · exact Or.inl incoming
    · exact Or.inl (Or.inr (Nat.le_of_not_gt second))
  · exact Or.inl (Or.inl (Nat.le_of_not_gt first))


end DistributedAlgorithms.GHS.Protocol

