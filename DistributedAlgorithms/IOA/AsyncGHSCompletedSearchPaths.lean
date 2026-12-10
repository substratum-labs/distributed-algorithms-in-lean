import DistributedAlgorithms.IOA.AsyncGHSCompletedSearchNeighbors

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A path along links already completed at an anchor boundary,
oriented away from the current parent port at each hop. -/
inductive CompletedSearchPath (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (anchor : Nat) : Port → Node → Prop
  | here (p : Port) : CompletedSearchPath W r anchor p (W.source p)
  | child {p e x} (owner : W.source e = W.source p) (other : e ≠ p)
      (completed : (CompletedJoinGraph W r anchor).Adj (W.source e) (W.target e))
      (rest : CompletedSearchPath W r anchor (W.reverse e) x) :
      CompletedSearchPath W r anchor p x

omit [DecidableEq Node] in
private theorem CompletedSearchPath.of_simple_walk
    {anchor} {H : SimpleGraph Node} (included : H ≤ CompletedJoinGraph W r anchor)
    {x y} (walk : H.Walk x y) (simple : walk.IsPath)
    {p} (owner : W.source p = x) (offParent : W.target p ∉ walk.support) :
    CompletedSearchPath W r anchor p y := by
  induction walk generalizing p with
  | nil => exact owner ▸ .here p
  | @cons x y z edge rest ih =>
    obtain ⟨restPath,noBack⟩ := (Walk.cons_isPath_iff edge rest).mp simple
    have directed : ∃ q, W.source q = x ∧ W.target q = y := by
      rcases included edge with ⟨q,source,target,_⟩ | ⟨q,source,target,_⟩
      · exact ⟨q,source,target⟩
      · exact ⟨W.reverse q,(W.source_reverse q).trans target,(W.target_reverse q).trans source⟩
    obtain ⟨q,qSrc,qDst⟩ := directed
    have different : q ≠ p := by
      intro same
      subst q
      exact offParent (by
        rw [qDst,Walk.support_cons]
        exact List.mem_cons_of_mem _ rest.start_mem_support)
    have actual : (CompletedJoinGraph W r anchor).Adj (W.source q) (W.target q) := by
      rw [qSrc,qDst]
      exact included edge
    refine .child (qSrc.trans owner.symm) different actual
      (ih restPath ((W.source_reverse q).trans qDst) ?_)
    rw [W.target_reverse,qSrc]
    exact noBack

/-- In the completed forest, reachability on the source side of a
deleted parent link supplies a finite search path away from that link. -/
theorem CompletedSearchPath.of_reachable_without_parent {anchor p leaf}
    (forest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (link : (CompletedJoinGraph W r anchor).Adj (W.source p) (W.target p))
    (reachable : ((CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}).Reachable
      (W.source p) leaf) :
    CompletedSearchPath W r anchor p leaf := by
  have separate := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) link)
  obtain ⟨walk⟩ := reachable
  let simple := walk.toPath
  have offParent : W.target p ∉ simple.val.support := fun found =>
    separate ⟨simple.val.takeUntil (W.target p) found⟩
  exact of_simple_walk (deleteEdges_le ..) simple.val simple.property rfl offParent

/-- An anchored path away from the parent gives an actual chain of
counted child Reports into the root's snapshot at any depth. Each
recursive step recovers the child's own searching installation
from the exact counted request supplying its physical Report. -/
theorem ReportReturnPath.searching_report_covers_completed_search_path
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {anchor p leaf} (searchPath : CompletedSearchPath W r anchor p leaf)
    {n root m value t} (path : ReportReturnPath W.toLinks r (W.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (installed : ParentInstallation W.toLinks r n p) (searching : installed.mode = .searching)
    (anchored : anchor ≤ installed.installation)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    ∃ b ≤ n, ∃ q weight u, W.source q = leaf ∧
      r.events.get? b = some (.send q (.report weight),u) ∧
      (∃ localInstall : ParentInstallation W.toLinks r b q,
        localInstall.mode = .searching ∧ anchor ≤ localInstall.installation) ∧
      ReportReturnPath W.toLinks r leaf b root m := by
  induction searchPath generalizing n root m value t with
  | here p => exact ⟨n,le_rfl,p,value,t,rfl,sent,⟨installed,searching,anchored⟩,path⟩
  | @child p e x owner other completed rest ih =>
    have atInstall := completed_join_graph_mono W anchored completed
    obtain ⟨a,installedBefore,an,d,dn,origin,originAt,port,mode,returnPath⟩ :=
      path.searching_report_completed_neighbor_returns run distinct onePort sent installed searching
        owner other atInstall forest linked counts origins
    subst e
    obtain ⟨child,childAt,childSearching⟩ := origin.searching_child_report_installation run
    have anchoredChild : anchor ≤ child.installation := by
      have requestBefore := origin.epoch.beforeDelivery.trans origin.epoch.beforeInstallation
      rw [originAt] at requestBefore
      rw [childAt]
      exact anchored.trans (installedBefore.trans requestBefore).le
    have prior := (origin.debit.sendBeforeDelivery.trans origin.debit.deliveryBeforeService).trans dn
    have childPath : ReportReturnPath W.toLinks r (W.source (W.reverse origin.debit.port))
        origin.debit.sentAt root m := by
      rw [W.source_reverse]
      exact returnPath
    obtain ⟨b,bc,q,weight,u,source,report,installation,result⟩ :=
      ih childPath origin.debit.sendEvent child childSearching anchoredChild
        (forest.anti (branch_graph_mono W run.2 prior.le))
        (fun j jc => linked j (jc.trans prior)) (fun j jc => counts j (jc.trans prior))
        (fun actor j jc => origins actor j (jc.trans prior))
    exact ⟨b,bc.trans prior.le,q,weight,u,source,report,installation,result⟩

/-- The completed component on the nonparent side at the actual
searching installation is covered by real searching child Reports.
The return path terminates at the same designated comparison snapshot. -/
theorem ReportReturnPath.searching_report_covers_initial_completed_side
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {p leaf n root m value t} (path : ReportReturnPath W.toLinks r (W.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (installed : ParentInstallation W.toLinks r n p) (searching : installed.mode = .searching)
    (reachable : ((CompletedJoinGraph W r installed.installation).deleteEdges
      {s(W.source p,W.target p)}).Reachable (W.source p) leaf)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ h < n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h)) :
    ∃ b ≤ n, ∃ q weight u, W.source q = leaf ∧
      r.events.get? b = some (.send q (.report weight),u) ∧
      (∃ localInstall : ParentInstallation W.toLinks r b q,
        localInstall.mode = .searching ∧ installed.installation ≤ localInstall.installation) ∧
      ReportReturnPath W.toLinks r leaf b root m := by
  have before := installed.installedBeforeObservation
  have anchorForest := (forest.anti (branch_graph_mono W run.2 before.le)).anti
    (completed_join_graph_le_branch W run installed.installation)
  have parentSent := installed.sendBeforeInstallation
  have marked := linked _ (parentSent.trans before) _ _ _ _ _ installed.sent
  have installedLink := completed_join_graph_mono W parentSent.le marked
  rw [W.source_reverse,W.target_reverse] at installedLink
  have searchPath := CompletedSearchPath.of_reachable_without_parent anchorForest
    installedLink.symm reachable
  exact path.searching_report_covers_completed_search_path run distinct onePort searchPath
    sent installed searching le_rfl forest linked counts origins


end DistributedAlgorithms.GHS.Protocol

