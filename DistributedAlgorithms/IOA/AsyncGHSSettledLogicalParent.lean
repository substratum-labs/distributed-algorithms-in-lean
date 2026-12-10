import DistributedAlgorithms.IOA.AsyncGHSSettledParentOrientation
import DistributedAlgorithms.IOA.AsyncGHSProbeBirthAbsorption
import DistributedAlgorithms.IOA.AsyncGHSSearchingAbsorbedSideCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem reachable_from_source_of_not_destination_side
    {H : SimpleGraph Node} (acyclic : H.IsAcyclic)
    {p v root : Node} (edge : H.Adj p v) (attached : H.Reachable p root)
    (outside : root ∉ relaySourceSide H v p) :
    (H.deleteEdges {s(p,v)}).Reachable p root := by
  classical
  let cut := H.deleteEdges {s(p,v)}
  have apart : ¬ cut.Reachable p v :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp acyclic) edge)
  have rejoin : H = cut ⊔ SimpleGraph.edge p v := by
    apply le_antisymm ?_ (sup_le (deleteEdges_le _) ((edge_le_iff (G := H)).2 (Or.inr edge)))
    intro x y adjacent
    by_cases same : s(x,y) = s(p,v)
    · exact Or.inr ((edge_adj ..).2 ⟨Sym2.eq_iff.mp same,adjacent.ne⟩)
    · exact Or.inl (deleteEdges_adj.mpr ⟨adjacent,by simpa using same⟩)
  rcases (component_after_one_edge cut (Reachable.refl _) apart).mp
      (show (cut ⊔ SimpleGraph.edge p v).Reachable p root from rejoin ▸ attached) with here | other
  · exact here
  · apply (outside ?_).elim
    change (H.deleteEdges {s(v,p)}).Reachable v root
    rw [show s(v,p) = s(p,v) from Sym2.eq_swap]
    exact other

omit [DecidableEq Node] [DecidableEq Port] in
private theorem rootedChild_restricts_to_subforest
    {H K : SimpleGraph Node} (incl : K ≤ H) (acyclic : H.IsAcyclic)
    {p v root : Node} (arc : rootedChild H root p v)
    (link : K.Adj p v) (attached : K.Reachable root p) :
    rootedChild K root p v := by
  rcases rootedChild_or_reverse (acyclic.anti incl) attached link with forward | backward
  · exact forward
  · have opposite := (rootedChild_iff_source_reachable_without_edge
      acyclic (incl link).symm).mpr
        (backward.source_reachable_without_edge.mono (deleteEdges_mono incl))
    exact ((Nat.ne_of_lt arc.2.2) (Nat.le_antisymm arc.2.2.le opposite.2.2.le)).elim

omit [DecidableEq Node] [DecidableEq Port] in
private theorem rooted_child_from_nested_cut
    {H : SimpleGraph Node} (forest : H.IsAcyclic) {p v host donor left right}
    (edge : H.Adj p v)
    (subset : relaySourceSide H v p ⊆ relaySourceSide H donor host)
    (kept : (H.deleteEdges {s(left,right)}).Adj p v)
    (rooted : (left ∉ relaySourceSide H donor host ∧
        (H.deleteEdges {s(left,right)}).Reachable left p) ∨
      (right ∉ relaySourceSide H donor host ∧
        (H.deleteEdges {s(left,right)}).Reachable right p)) :
    logicalCoreChild H left right p v := by
  let halves := H.deleteEdges {s(left,right)}
  have choose {u : Node} (outside : u ∉ relaySourceSide H donor host)
      (attached : halves.Reachable u p) : rootedChild halves u p v := by
    have far : u ∉ relaySourceSide H v p := fun reached => outside (subset reached)
    have near := reachable_from_source_of_not_destination_side forest edge
      (attached.mono (deleteEdges_le _)).symm far
    exact rootedChild_restricts_to_subforest (deleteEdges_le _) forest
      ((rootedChild_iff_source_reachable_without_edge forest edge).mpr near.symm) kept attached
  exact rooted.imp (fun h => choose h.1 h.2) (fun h => choose h.1 h.2)

/-- In a settled wave, every final receiver is on the far side of the
root absorption link. Any still-active logical core anchored on the
other side and reaching the final parent in its own half gives the
same child orientation as the exact locally installed parent. -/
theorem SettledInitiateChain.logical_parent_from_active_core
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a e l f n} (chain : SettledInitiateChain W.toLinks r l f e n) (before : n < a)
    (linked : InitiatesUseCompletedLinks W r a)
    (forest : (CompletedJoinGraph W r a).IsAcyclic) :
    let H := CompletedJoinGraph W r a
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
      relaySourceSide H (W.target e) (W.source e) ⊆ relaySourceSide H (W.target root) (W.source root) ∧
      ∀ core birth, LogicalParticipationCore W r a (W.source e) core birth →
        let halves := H.deleteEdges {s(W.source core,W.target core)}
        halves.Adj (W.source e) (W.target e) →
        ((W.source core ∉ relaySourceSide H (W.target root) (W.source root) ∧
            halves.Reachable (W.source core) (W.source e)) ∨
         (W.target core ∉ relaySourceSide H (W.target root) (W.source root) ∧
            halves.Reachable (W.target core) (W.source e))) →
        logicalCoreChild H (W.source core) (W.target core) (W.source e) (W.target e) := by
  let H := CompletedJoinGraph W r a
  obtain ⟨root,stage,earlier,absorption,subset⟩ :=
    chain.root_contains_final_destination_side run onePort before linked forest
  obtain ⟨t,sent⟩ := chain.final_send
  have edge : H.Adj (W.source e) (W.target e) :=
    completed_join_graph_mono W before.le (linked n before e l f .settled t sent)
  refine ⟨root,stage,earlier,absorption,subset,?_⟩
  intro _ _ _
  dsimp only
  exact rooted_child_from_nested_cut forest edge subset

omit [DecidableEq Node] in
private theorem SettledAbsorption.completed_connect {e stage l f}
    (root : SettledAbsorption W.toLinks r e stage l f) :
    JoinCompletedAt W.toLinks r (W.reverse e) stage := by
  unfold JoinCompletedAt
  rw [W.target_reverse,W.toLinks.reverse_reverse]
  refine ⟨root.incomingLevel,root.afterStage,root.tail,root.service,root.head,Or.inl ?_⟩
  rw [root.wokenLevel]
  exact root.lower

omit [DecidableEq Node] [DecidableEq Port] in
/-- When the absorption link is the active core, the final response
either crosses that same core or reaches a child oriented away from
the donor-side core endpoint. -/
theorem child_or_core_from_nested_destination_side
    {H : SimpleGraph Node} (forest : H.IsAcyclic)
    {p v host donor left right : Node} (finalEdge : H.Adj p v) (rootEdge : H.Adj host donor)
    (rootIsCore : s(host,donor) = s(left,right))
    (contained : relaySourceSide H v p ⊆ relaySourceSide H donor host) :
    logicalCoreChild H left right p v ∨ s(p,v) = s(left,right) := by
  classical
  by_cases same : s(p,v) = s(left,right)
  · exact Or.inr same
  left
  let coreCut := H.deleteEdges {s(left,right)}
  let finalCut := H.deleteEdges {s(v,p)}
  have rootSeparated : ¬ coreCut.Reachable host donor := by
    rw [show coreCut = H.deleteEdges {s(host,donor)} by rw [rootIsCore]]
    exact isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) rootEdge)
  have noHost : host ∉ relaySourceSide H v p := by
    intro reached
    have direct := contained reached
    change (H.deleteEdges {s(donor,host)}).Reachable donor host at direct
    rw [show s(donor,host) = s(left,right) from Sym2.eq_swap.trans rootIsCore] at direct
    exact rootSeparated direct.symm
  have noDonor : donor ∉ relaySourceSide H v p := by
    intro reached
    have retained : finalCut.Adj donor host := by
      refine deleteEdges_adj.mpr ⟨rootEdge.symm,?_⟩
      intro removed
      have eq : s(donor,host) = s(v,p) := Set.mem_singleton_iff.mp removed
      apply same
      calc
        s(p,v) = s(v,p) := Sym2.eq_swap
        _ = s(donor,host) := eq.symm
        _ = s(host,donor) := Sym2.eq_swap
        _ = s(left,right) := rootIsCore
    exact noHost (reached.trans retained.reachable)
  have childSide : coreCut.Reachable donor v := by
    have inside := contained (show v ∈ relaySourceSide H v p from Reachable.refl _)
    change (H.deleteEdges {s(donor,host)}).Reachable donor v at inside
    rwa [show s(donor,host) = s(left,right) from Sym2.eq_swap.trans rootIsCore] at inside
  have kept : coreCut.Adj p v :=
    deleteEdges_adj.mpr ⟨finalEdge,fun removed => same (Set.mem_singleton_iff.mp removed)⟩
  have attached : coreCut.Reachable donor p := childSide.trans kept.symm.reachable
  have near := reachable_from_source_of_not_destination_side forest finalEdge
    (attached.mono (deleteEdges_le _)).symm noDonor
  have reaches : rootedChild coreCut donor p v :=
    rootedChild_restricts_to_subforest (deleteEdges_le _) forest
      ((rootedChild_iff_source_reachable_without_edge forest finalEdge).mpr near.symm) kept attached
  rcases Sym2.eq_iff.mp rootIsCore with ⟨_,ends⟩ | ⟨_,ends⟩
  · exact Or.inr ((congrArg (fun u => rootedChild coreCut u p v) ends).mp reaches)
  · exact Or.inl ((congrArg (fun u => rootedChild coreCut u p v) ends).mp reaches)

/-- If a physical wave enters a newly joined component from a
node that already stored the matching core, its final link follows
that core's directed child relation. This depends on the transport
cut and stored name, and works in either search mode. -/
theorem logical_child_from_fresh_root_with_stored_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {a root stage e f core birth} (before : stage < a)
    (linked : InitiatesUseCompletedLinks W r a) (forest : (CompletedJoinGraph W r a).IsAcyclic)
    (fresh : ¬ (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root))
    (localCore : (r.stateAt stage (.inl (W.source root))).core = some f)
    (logicalCore : LogicalParticipationCore W r a (W.source e) core birth)
    (named : W.weight core = f)
    (rootEdge : (CompletedJoinGraph W r a).Adj (W.source root) (W.target root))
    (edge : (CompletedJoinGraph W r a).Adj (W.source e) (W.target e))
    (subset : relaySourceSide (CompletedJoinGraph W r a) (W.target e) (W.source e) ⊆
      relaySourceSide (CompletedJoinGraph W r a) (W.target root) (W.source root)) :
    logicalCoreChild (CompletedJoinGraph W r a) (W.source core) (W.target core) (W.source e) (W.target e) := by
  let H := CompletedJoinGraph W r a
  let cut := H.deleteEdges {s(W.source root,W.target root)}
  have bridge : ¬ cut.Reachable (W.source root) (W.target root) :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) rootEdge)
  have good : InitiatesUseCompletedLinks W r stage :=
    fun k older => linked k (older.trans before)
  obtain ⟨oldCore,oldName,_,nearSource,nearTarget⟩ :=
    stored_core_in_completed_component W run good localCore
  have graphEdge (p : Port) : s(W.source p,W.target p) ∈ W.graph.edgeSet :=
    (W.adjacent_iff _ _).mpr ⟨p,rfl,rfl⟩
  have sameEdge : s(W.source oldCore,W.target oldCore) = s(W.source core,W.target core) :=
    distinct (graphEdge _) (graphEdge _)
      (by simpa only [← W.correct_weight] using oldName.trans named.symm)
  have notDonor {u} (path : (CompletedJoinGraph W r stage).Reachable (W.source root) u) :
      u ∉ relaySourceSide H (W.target root) (W.source root) := by
    intro joined
    have onHost := path.mono (completed_graph_le_delete_later_link
      (e := root) before.le fresh)
    have onDonor : cut.Reachable (W.target root) u := by
      change (H.deleteEdges {s(W.target root,W.source root)}).Reachable (W.target root) u at joined
      rw [show s(W.target root,W.source root) = s(W.source root,W.target root) from Sym2.eq_swap] at joined
      exact joined
    exact bridge (onHost.trans onDonor.symm)
  have outside : W.source core ∉ relaySourceSide H (W.target root) (W.source root) ∧
      W.target core ∉ relaySourceSide H (W.target root) (W.source root) := by
    rcases Sym2.eq_iff.mp sameEdge with ⟨source,target⟩ | ⟨source,target⟩
    · exact ⟨notDonor (source ▸ nearSource),notDonor (target ▸ nearTarget)⟩
    · exact ⟨notDonor (target ▸ nearTarget),notDonor (source ▸ nearSource)⟩
  have far : W.target e ∈ relaySourceSide H (W.target root) (W.source root) :=
    subset (show _ from SimpleGraph.Reachable.refl _)
  have kept : (H.deleteEdges {s(W.source core,W.target core)}).Adj (W.source e) (W.target e) := by
    apply deleteEdges_adj.mpr
    refine ⟨edge,?_⟩
    intro removed
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp removed) with ⟨_,target⟩ | ⟨_,target⟩
    · exact outside.2 (target ▸ far)
    · exact outside.1 (target ▸ far)
  have halves := (logicalCore.split_at_core forest).1
  exact rooted_child_from_nested_cut forest edge subset kept (halves.imp (fun h => ⟨outside.1,h⟩) (fun h => ⟨outside.2,h⟩))

/-- If a settled wave begins at a fresh absorption and its advertised
name still identifies the logical core at observation, its last wire
is oriented from parent to child in that actual logical core's tree. -/
theorem SettledInitiateChain.logical_parent_of_fresh_absorption
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a e l f n} (chain : SettledInitiateChain W.toLinks r l f e n) (before : n < a)
    (linked : InitiatesUseCompletedLinks W r a)
    (forest : (CompletedJoinGraph W r a).IsAcyclic) :
    let H := CompletedJoinGraph W r a
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
      relaySourceSide H (W.target e) (W.source e) ⊆ relaySourceSide H (W.target root) (W.source root) ∧
      (¬ (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root) →
        ∀ core birth, LogicalParticipationCore W r a (W.source e) core birth →
          W.weight core = f → logicalCoreChild H (W.source core) (W.target core) (W.source e) (W.target e)) := by
  let H := CompletedJoinGraph W r a
  obtain ⟨root,stage,prior,⟨absorption⟩,subset⟩ :=
    chain.root_contains_final_destination_side run onePort before linked forest
  refine ⟨root,stage,prior,⟨absorption⟩,subset,?_⟩
  intro fresh core birth logicalCore named
  have rootCompleted := absorption.completed_connect
  have rootEdge : H.Adj (W.target root) (W.source root) :=
    Or.inl ⟨W.reverse root,W.source_reverse root,W.target_reverse root,stage,prior.trans before,rootCompleted⟩
  have localCore : (r.stateAt stage (.inl (W.source root))).core = some f := by
    have well := sleeping_core_invariant.stateAt run stage (W.source root)
    exact (wake_stored_core (ports := W.incident (W.source root))
      (w := W.weight) (s := {r.stateAt stage (.inl (W.source root)) with inbox := absorption.tail})
      well absorption.wokenCore).1
  obtain ⟨t,sent⟩ := chain.final_send
  have edge : H.Adj (W.source e) (W.target e) :=
    completed_join_graph_mono W before.le (linked n before e l f .settled t sent)
  exact logical_child_from_fresh_root_with_stored_core run distinct
    (prior.trans before) linked forest fresh localCore logicalCore named rootEdge.symm edge subset

/-- A matched settled installation follows the logical child direction
after a fresh absorption or an absorption on the logical core. A
core-link installation itself points at the other core endpoint.
The remaining case uses a previously completed off-core link. -/
theorem settled_installation_has_logical_parent_or_prior_join
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f t tail core birth}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (logicalCore : LogicalParticipationCore W r n i core birth) (named : W.weight core = f)
    (linked : InitiatesUseCompletedLinks W r n) (forest : (CompletedJoinGraph W r n).IsAcyclic) :
    (t (.inl i)).parent = some p ∧ (t (.inl i)).core = some f ∧
      ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
        (logicalCoreChild (CompletedJoinGraph W r n) (W.source core) (W.target core) (W.target p) i ∨
          s(W.target p,i) = s(W.source core,W.target core) ∨
          ((CompletedJoinGraph W r stage).Adj (W.source root) (W.target root) ∧ W.weight root ≠ f)) := by
  obtain ⟨parent,installed,k,d,_,_,_,kd,dn,sent,_,_,_,_⟩ :=
    settled_installation_parent_points_to_absorption_source run event head linked forest onePort
  have before := kd.trans dn
  have chain := sent_settled_initiate_has_chain run k sent rfl
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have edge := completed_join_graph_mono W before.le (linked k before _ _ _ _ _ sent)
  have attached : (CompletedJoinGraph W r n).Reachable (W.source (W.reverse p)) i := by
    rw [← owner,← W.target_reverse p]
    exact edge.reachable
  have atSender := logicalCore.along_component attached
  obtain ⟨root,stage,earlier,⟨absorption⟩,subset,cases⟩ :=
    chain.logical_parent_of_fresh_absorption run distinct onePort before linked forest
  refine ⟨parent,installed,root,stage,earlier.trans before,⟨absorption⟩,?_⟩
  by_cases already : (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root)
  · by_cases same : W.weight root = f
    · have rootCore : s(W.source root,W.target root) = s(W.source core,W.target core) := by
        have existsEdge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
          (W.adjacent_iff _ _).mpr ⟨q,rfl,rfl⟩
        exact distinct (existsEdge _) (existsEdge _)
          (by simpa only [← W.correct_weight] using same.trans named.symm)
      have rootEdge : (CompletedJoinGraph W r n).Adj (W.source root) (W.target root) :=
        completed_join_graph_mono W (earlier.trans before).le already
      rcases child_or_core_from_nested_destination_side forest edge rootEdge rootCore subset with directed | peer
      · exact Or.inl (by simpa only [W.source_reverse,W.target_reverse,owner] using directed)
      · exact Or.inr (Or.inl (by simpa only [W.source_reverse,W.target_reverse,owner] using peer))
    · exact Or.inr (Or.inr ⟨already,same⟩)
  · exact Or.inl (by simpa only [W.source_reverse,W.target_reverse,owner] using cases already core birth atSender named)


end DistributedAlgorithms.GHS.Protocol

