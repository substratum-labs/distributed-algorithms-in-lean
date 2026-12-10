import DistributedAlgorithms.IOA.AsyncGHSWinningReportFrontierBound
import DistributedAlgorithms.IOA.AsyncGHSReciprocalCoreBarrier

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- A core attached to the opposite component at first completion
still names an edge outside the source side of that bridge in any
later completed forest. -/
theorem CompletedCoreAttachment.later_cut_keeps_opposite_name_outside
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e h n core} (opposite : CompletedCoreAttachment W r h (W.target e) core)
    (earlier : h ≤ n)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (joined : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (CompletedJoinGraph W r n).IsAcyclic) :
    ∀ p, W.weight p = core →
      W.target p ∉ relaySourceSide (CompletedJoinGraph W r n) (W.source e) (W.target e) := by
  let cut := (CompletedJoinGraph W r n).deleteEdges {s(W.source e,W.target e)}
  have separates : ¬ cut.Reachable (W.source e) (W.target e) :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) joined)
  have beforeCut := completed_graph_le_delete_later_link earlier fresh
  have toSource := opposite.reaches.mono beforeCut
  have toTarget := toSource.trans (beforeCut opposite.edge).reachable
  intro p same inside
  apply separates
  have edge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨q,rfl,rfl⟩
  have sameEdge : s(W.source p,W.target p) = s(W.source opposite.port,W.target opposite.port) := by
    apply distinct (edge _) (edge _)
    simpa only [← W.correct_weight] using same.trans opposite.weight.symm
  rcases Sym2.eq_iff.mp sameEdge with ⟨_,target⟩ | ⟨_,target⟩
  · exact inside.trans (target.symm ▸ toTarget.symm)
  · exact inside.trans (target.symm ▸ toSource.symm)

/-- If the other side's named core later appears on this side,
its first entry is an actual Initiate sent strictly after the
connecting service. The earlier prefix forbids using the wire
while the bridge is still uncompleted. -/
theorem CompletedCoreAttachment.first_import_after_open_boundary
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e h n observed core} (opposite : CompletedCoreAttachment W r h (W.target e) core)
    (observedBefore : observed ≤ n)
    (joined : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (present : ∃ i ∈ relaySourceSide (CompletedJoinGraph W r n) (W.source e) (W.target e),
      (r.stateAt observed (.inl i)).core = some core) :
    ∃ entry : FirstCoreEntryAcrossCut W r e n observed core, h < entry.sendAt := by
  have acyclic := forest.anti (completed_join_graph_le_branch W run n)
  have outside := opposite.later_cut_keeps_opposite_name_outside distinct
    (by
      apply Nat.le_of_not_gt
      intro nh
      exact fresh (completed_join_graph_mono W nh.le joined)) fresh joined acyclic
  obtain ⟨entry⟩ := first_core_entry_has_cut_initiate run onePort observedBefore linked outside present
  have sendBefore := entry.sendBeforeDelivery.trans (entry.deliveryBeforeService.trans
    (entry.beforeObservation.trans_le observedBefore))
  refine ⟨entry,Nat.lt_of_not_ge ?_⟩
  intro tooEarly
  have sentOn := linked entry.sendAt sendBefore _ _ _ _ _ entry.sent
  rw [W.source_reverse,W.target_reverse] at sentOn
  exact fresh (completed_join_graph_mono W tooEarly sentOn.symm)

/-- If the other side's named core later appears on this side,
its first entry is an actual Initiate sent strictly after the
connecting service. The earlier prefix forbids using the wire
while the bridge is still uncompleted. -/
theorem CompletedCoreAttachment.first_import_follows_connecting_service
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e h n observed core} (opposite : CompletedCoreAttachment W r h (W.target e) core)
    (before : h < n) (observedBefore : observed ≤ n)
    (done : JoinCompletedAt W.toLinks r e h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (present : ∃ i ∈ relaySourceSide (CompletedJoinGraph W r n) (W.source e) (W.target e),
      (r.stateAt observed (.inl i)).core = some core) :
    ∃ entry : FirstCoreEntryAcrossCut W r e n observed core, h < entry.sendAt := by
  have joined : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,h,before,done⟩
  exact opposite.first_import_after_open_boundary run distinct onePort observedBefore joined fresh forest linked present

/-- When a live probe installs a core attached to the other side
before the first connection, either its settled wave's last send
crossed the bridge, or the first import had already happened before
that last send on the requester's own side. -/
theorem SettledProbeCoreEntry.crossing_input_or_earlier_import
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e h n k i core}
    (entry : SettledProbeCoreEntry W.toLinks r i k core)
    (opposite : CompletedCoreAttachment W r h (W.target e) core)
    (before : h < n) (afterInstall : k+1 ≤ n)
    (done : JoinCompletedAt W.toLinks r e h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (requester : i ∈ relaySourceSide (CompletedJoinGraph W r n) (W.source e) (W.target e)) :
    (entry.input = e ∧ h < entry.sendAt) ∨
      (entry.input ≠ e ∧ ∃ imported : FirstCoreEntryAcrossCut W r e n entry.sendAt core,
        h < imported.sendAt ∧ imported.service < entry.sendAt) := by
  have bound := (entry.beforeDelivery.trans entry.beforeInstallation).trans_le (Nat.le_of_succ_le afterInstall)
  have inputEdge := linked entry.sendAt bound _ _ _ _ _ entry.sent
  rw [W.source_reverse,W.target_reverse] at inputEdge
  by_cases same : entry.input = e
  · refine Or.inl ⟨same,Nat.lt_of_not_ge ?_⟩
    intro early
    rw [same] at inputEdge
    exact fresh (completed_join_graph_mono W early inputEdge.symm)
  · have edge : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,h,before,done⟩
    have acyclic := forest.anti (completed_join_graph_le_branch W run n)
    let cut := (CompletedJoinGraph W r n).deleteEdges {s(W.source e,W.target e)}
    have separates : ¬ cut.Reachable (W.source e) (W.target e) :=
      isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp acyclic) edge)
    have different : s(W.source entry.input,W.target entry.input) ≠ s(W.source e,W.target e) := by
      intro equal
      rcases Sym2.eq_iff.mp equal with ⟨src,dst⟩ | ⟨src,_⟩
      · exact same (onePort src dst)
      · exact separates ((entry.inputOwner.symm.trans src) ▸ requester)
    have insideEdge : cut.Adj (W.source entry.input) (W.target entry.input) :=
      deleteEdges_adj.mpr ⟨completed_join_graph_mono W bound.le inputEdge.symm,
        fun mem => different (Set.mem_singleton_iff.mp mem)⟩
    have receiver : cut.Reachable (W.source e) (W.source entry.input) := entry.inputOwner.symm ▸ requester
    have sender := receiver.trans insideEdge.reachable
    have named : (r.stateAt entry.sendAt (.inl (W.target entry.input))).core = some core := by
      rcases sent_initiate_advertises_current_tag_or_successor run entry.sent with ordinary | successor
      · have stored := ordinary.1
        change (r.stateAt entry.sendAt (.inl (W.source (W.reverse entry.input)))).core = some core at stored
        rwa [W.source_reverse] at stored
      · cases successor.2.2
    obtain ⟨first,afterCut⟩ := opposite.first_import_follows_connecting_service run distinct onePort
      before bound.le done fresh forest linked ⟨_,sender,named⟩
    exact Or.inr ⟨same,first,afterCut,first.beforeObservation⟩


end DistributedAlgorithms.GHS.Protocol

