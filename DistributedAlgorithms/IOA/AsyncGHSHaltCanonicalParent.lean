import DistributedAlgorithms.IOA.AsyncGHSHaltStaleReport
import DistributedAlgorithms.IOA.AsyncGHSRootOrientationCut
import DistributedAlgorithms.IOA.AsyncGHSLogicalParticipationCore

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
/-- Adding completed edges to a forest preserves child orientation for
the same core. The earlier root path still exists after removing the
candidate parent edge and the core edge. -/
theorem logicalCoreChild.mono_forest {H K : SimpleGraph Node} {u v p c : Node}
    (child : logicalCoreChild H u v p c) (included : H ≤ K) (forest : K.IsAcyclic) :
    logicalCoreChild K u v p c := by
  let cut := K.deleteEdges {s(u,v)}
  have order : H.deleteEdges {s(u,v)} ≤ cut := fun _ _ adjacent =>
    let ⟨edge,kept⟩ := deleteEdges_adj.mp adjacent
    deleteEdges_adj.mpr ⟨included edge,kept⟩
  have transport {root} (arc : rootedChild (H.deleteEdges {s(u,v)}) root p c) :
      rootedChild cut root p c := by
    apply (rootedChild_iff_source_reachable_without_edge (forest.anti (deleteEdges_le _)) (order arc.1)).mpr
    apply arc.source_reachable_without_edge.mono
    intro x y adjacent
    exact deleteEdges_adj.mpr ⟨order (deleteEdges_adj.mp adjacent).1,(deleteEdges_adj.mp adjacent).2⟩
  exact child.elim (fun l => Or.inl (transport l)) (fun r => Or.inr (transport r))

omit [DecidableEq Node] [DecidableEq Port] in
/-- With an actual core edge in a forest, the two rooted halves cannot
orient an ordinary edge in both directions. -/
theorem logicalCoreChild.not_reverse {H : SimpleGraph Node} {u v p c : Node}
    (child : logicalCoreChild H u v p c) (edge : H.Adj u v) (forest : H.IsAcyclic) :
    ¬ logicalCoreChild H u v c p := by
  have apart : ¬ (H.deleteEdges {s(u,v)}).Reachable u v :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) edge)
  intro backward
  rcases child with l | r <;> rcases backward with back | reverse
  · exact (Nat.lt_asymm l.2.2 back.2.2)
  · exact apart ((l.2.1.trans l.1.reachable).trans reverse.2.1.symm)
  · exact apart ((back.2.1.trans back.1.reachable).trans r.2.1.symm)
  · exact (Nat.lt_asymm r.2.2 reverse.2.2)

/-- If both endpoint histories give canonical parents for the same
core, the reciprocal parent pair at the halt uses that core edge.
The two orientation certificates may refer to different snapshots. -/
theorem HaltReportTrace.canonical_reciprocal_parents_use_core {i h}
    (trace : HaltReportTrace W r i h) {u v}
    (forest : (CompletedJoinGraph W r h).IsAcyclic)
    (edge : (CompletedJoinGraph W r h).Adj u v)
    (localParent : logicalCoreChild (CompletedJoinGraph W r trace.localInstall.installation)
        u v (W.target trace.parent) i ∨ s(i,W.target trace.parent) = s(u,v))
    (peerParent : logicalCoreChild (CompletedJoinGraph W r trace.peerInstall.installation)
        u v i (W.target trace.parent) ∨ s(i,W.target trace.parent) = s(u,v)) :
    s(i,W.target trace.parent) = s(u,v) := by
  rcases localParent with l | equal
  · rcases peerParent with p | equal
    · have left := l.mono_forest (completed_join_graph_mono W
        trace.localInstall.installedBeforeObservation.le) forest
      have afterPeer := trace.peerInstall.installedBeforeObservation.trans
        (trace.sendBeforeDelivery.trans trace.beforeHalt)
      have right := p.mono_forest (completed_join_graph_mono W afterPeer.le) forest
      exact (left.not_reverse edge forest right).elim
    · exact equal
  · exact equal

omit [DecidableEq Node] in
theorem LogicalParticipationCore.persist_of_rank_eq {a b x e born}
    (core : LogicalParticipationCore W r a x e born) (ordered : a ≤ b)
    (retained : completedLevels W r b x = completedLevels W r a x) :
    LogicalParticipationCore W r b x e born :=
  ⟨core.earlier.trans_le ordered,retained.symm ▸ core.origin,
    core.attached.mono (completed_join_graph_mono W ordered)⟩

/-- The two canonical parent certificates need not start with a
shared name. If each logical rank survives through the halt, their
distinct observation times identify one actual common core birth. -/
theorem HaltReportTrace.retained_canonical_parents_use_same_core
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h) {u v a b}
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (localCore : LogicalParticipationCore W r trace.localInstall.installation i u a)
    (peerCore : LogicalParticipationCore W r trace.peerInstall.installation (W.target trace.parent) v b)
    (localRetained : completedLevels W r h i =
      completedLevels W r trace.localInstall.installation i)
    (peerRetained : completedLevels W r h (W.target trace.parent) =
      completedLevels W r trace.peerInstall.installation (W.target trace.parent))
    (localParent : logicalCoreChild (CompletedJoinGraph W r trace.localInstall.installation)
        (W.source u) (W.target u) (W.target trace.parent) i ∨
      s(i,W.target trace.parent) = s(W.source u,W.target u))
    (peerParent : logicalCoreChild (CompletedJoinGraph W r trace.peerInstall.installation)
        (W.source v) (W.target v) i (W.target trace.parent) ∨
      s(i,W.target trace.parent) = s(W.source v,W.target v)) :
    a = b ∧ u = v ∧ s(i,W.target trace.parent) = s(W.source u,W.target u) := by
  have localBefore := trace.localInstall.installedBeforeObservation.le
  have peerBefore := (trace.peerInstall.installedBeforeObservation.trans
    (trace.sendBeforeDelivery.trans trace.beforeHalt)).le
  have localActive := localCore.persist_of_rank_eq localBefore localRetained
  have peerActive := peerCore.persist_of_rank_eq peerBefore peerRetained
  have connected := completed_join_graph_mono W localBefore
    (trace.localInstall.completed_parent_link linked)
  rw [trace.owner] at connected
  obtain ⟨sameBirth,samePort⟩ := localActive.unique run forest
    (peerActive.along_component connected.reachable)
  refine ⟨sameBirth,samePort,?_⟩
  subst v
  exact trace.canonical_reciprocal_parents_use_core
    (forest.anti (completed_join_graph_le_branch W run h))
    (localActive.origin.edge_after localActive.earlier) localParent peerParent


end DistributedAlgorithms.GHS.Protocol

