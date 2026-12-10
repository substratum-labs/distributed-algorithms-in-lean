import DistributedAlgorithms.IOA.AsyncGHSHaltInheritedReport

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Each debit hop lies on a link already completed at the child
installation, so the physical return route also follows completed
edges at its destination snapshot. -/
theorem ReportReturnPath.reachable_in_completed_join_graph
    (run : r.IsExecution (network W.toLinks)) {x a y b m}
    (path : ReportReturnPath W.toLinks r x a y b)
    (observed : b ≤ m) (linked : InitiatesUseCompletedLinks W r m) :
    (CompletedJoinGraph W r m).Reachable x y := by
  induction path with
  | refl => exact Reachable.refl _
  | hold _ ordered _ ih => exact ih (ordered.trans observed)
  | @debit i k n report _ earlier _ ih =>
    have childBefore := report.sendBeforeDelivery.trans (report.deliveryBeforeService.trans earlier)
    obtain ⟨installed⟩ := latest_parent_has_precise_initiate run
      (sent_report_uses_parent run report.sendEvent)
    have joined := installed.completed_parent_link
      (fun j jm => linked j (jm.trans_le (childBefore.le.trans observed)))
    have atObservation := completed_join_graph_mono W
      (installed.installedBeforeObservation.le.trans (childBefore.le.trans observed)) joined
    rw [W.toLinks.source_reverse,W.toLinks.target_reverse] at atObservation
    have raw := (inbox_occurrences_erase W.toLinks run i k).symm
    rw [report.head,List.map_cons] at raw
    have buffered : (report.port,Packet.report report.value) ∈ (r.stateAt k (.inl i)).inbox :=
      raw.symm ▸ List.mem_cons_self
    have owner := (buffered_report_has_sender_snapshot run buffered).1
    rw [owner] at atObservation
    exact (ih (childBefore.le.trans observed)).trans atObservation.reachable

/-- The ancestor found through the halt report is in the actual halted
component, even if it was outside the two endpoints' old common cut. -/
theorem HaltReportTrace.halted_component_contains_covered_report_sender
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {i h}
    (trace : HaltReportTrace W r i h)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ a p u, r.events.get? a = some (.send p (.report none),u) ∧
      (CompletedJoinGraph W r h).Reachable i (W.source p) ∧
      ∀ q, W.source q = W.source p →
        ¬ (CompletedJoinGraph W r h).Reachable (W.source q) (W.target q) →
        PendingJoin W.toLinks (r.stateAt h) q := by
  obtain ⟨a,p,u,sent,path,exits⟩ :=
    trace.peer_report_has_pending_exits_at_search_ancestor run distinct earlier linked
  have joined := trace.localInstall.completed_parent_link linked
  have parent := completed_join_graph_mono W trace.localInstall.installedBeforeObservation.le joined
  rw [trace.owner] at parent
  have returned := path.reachable_in_completed_join_graph run
    (trace.sendBeforeDelivery.trans trace.beforeHalt).le linked
  exact ⟨a,p,u,sent,parent.reachable.trans returned.symm,exits⟩


end DistributedAlgorithms.GHS.Protocol

