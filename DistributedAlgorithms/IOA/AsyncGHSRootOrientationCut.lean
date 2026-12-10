import DistributedAlgorithms.IOA.AsyncGHSParticipationOrientation
import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapJoin

namespace DistributedAlgorithms.GHS.Protocol

open SimpleGraph

variable {V : Type}

/-- A distance-oriented edge points away from the side containing
its root after that edge is deleted. -/
theorem rootedChild.source_reachable_without_edge {H : SimpleGraph V} {root p v : V}
    (arc : rootedChild H root p v) :
    (H.deleteEdges {s(p,v)}).Reachable root p := by
  classical
  obtain ⟨path,_,shortest⟩ := arc.2.1.exists_path_of_dist
  apply reachable_deleteEdges_iff_exists_walk.mpr
  refine ⟨path,?_⟩
  intro occurs
  have endpoint := path.snd_mem_support_of_mem_edges occurs
  have tooShort := (dist_le (path.takeUntil v endpoint)).trans (path.length_takeUntil_le_length endpoint)
  rw [shortest] at tooShort
  exact (Nat.not_le_of_gt arc.2.2) tooShort

/-- In a forest, the source of an oriented edge is exactly the
endpoint reachable from the root after deleting the edge. -/
theorem rootedChild_iff_source_reachable_without_edge
    {H : SimpleGraph V} (acyclic : H.IsAcyclic) {root p v : V} (adjacent : H.Adj p v) :
    rootedChild H root p v ↔ (H.deleteEdges {s(p,v)}).Reachable root p := by
  constructor
  · exact rootedChild.source_reachable_without_edge
  · intro onSource
    have original := onSource.mono (deleteEdges_le _)
    rcases rootedChild_or_reverse acyclic original adjacent with forward | reverse
    · exact forward
    · have onTarget := reverse.source_reachable_without_edge
      rw [Sym2.eq_swap] at onTarget
      have separates := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp acyclic) adjacent)
      exact (separates (onSource.symm.trans onTarget)).elim

private theorem old_edge_cut_after_fresh_join {H : SimpleGraph V} {donor host p v : V}
    (fresh : ¬ H.Adj donor host) (adjacent : H.Adj p v) :
    (H ⊔ edge donor host).deleteEdges {s(p,v)} =
      H.deleteEdges {s(p,v)} ⊔ edge donor host := by
  rw [deleteEdges_sup]
  congr 1
  apply deleteEdges_eq_self.mpr
  refine Set.disjoint_left.mpr ?_
  intro e member removed
  have edgeEq := Set.mem_singleton_iff.mp removed
  rw [edgeEq] at member
  change (edge donor host).Adj p v at member
  have ⟨same,_⟩ := (edge_adj ..).mp member
  rcases same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact fresh adjacent
  · exact fresh adjacent.symm

/-- Adding a donor to another component leaves the orientation on
the recipient side unchanged when its root is retained. -/
theorem rootedChild_join_preserves_recipient
    {H : SimpleGraph V} {root donor host p v : V}
    (oldTree : H.IsAcyclic) (newTree : (H ⊔ edge donor host).IsAcyclic)
    (apart : ¬ H.Reachable root donor) (outside : ¬ H.Reachable donor p)
    (fresh : ¬ H.Adj donor host) (adjacent : H.Adj p v) :
    rootedChild (H ⊔ edge donor host) root p v ↔ rootedChild H root p v := by
  let cut := H.deleteEdges {s(p,v)}
  rw [rootedChild_iff_source_reachable_without_edge newTree (Or.inl adjacent),
    old_edge_cut_after_fresh_join fresh adjacent,
    rootedChild_iff_source_reachable_without_edge oldTree adjacent]
  constructor
  · intro joined
    by_contra removed
    rcases across_single_edge joined removed with ⟨fromRoot,_⟩ | ⟨_,toP⟩
    · exact apart (fromRoot.mono (deleteEdges_le _))
    · exact outside (toP.mono (deleteEdges_le _))
  · exact fun oldPath => oldPath.mono le_sup_left

/-- Inside the donor, pointing away from the recipient's root after
a fresh join agrees with pointing away from the attachment vertex
in the old donor component. -/
theorem rootedChild_join_orients_donor
    {H : SimpleGraph V} {root donor host p v : V}
    (oldTree : H.IsAcyclic) (newTree : (H ⊔ edge donor host).IsAcyclic)
    (apart : ¬ H.Reachable root donor) (inside : H.Reachable donor p)
    (hostIn : H.Reachable root host) (adjacent : H.Adj p v) :
    rootedChild (H ⊔ edge donor host) root p v ↔ rootedChild H donor p v := by
  classical
  let cut := H.deleteEdges {s(p,v)}
  have fresh : ¬ H.Adj donor host := fun adj => apart (hostIn.trans adj.symm.reachable)
  have endpoints : donor ≠ host := fun same => apart (same.symm ▸ hostIn)
  rw [rootedChild_iff_source_reachable_without_edge newTree (Or.inl adjacent),
    old_edge_cut_after_fresh_join fresh adjacent,
    rootedChild_iff_source_reachable_without_edge oldTree adjacent]
  constructor
  · intro joined
    have independent : ¬ cut.Reachable root p := fun path =>
      apart ((path.mono (deleteEdges_le _)).trans inside.symm)
    rcases across_single_edge joined independent with ⟨fromRoot,_⟩ | ⟨_,toP⟩
    · exact (apart (fromRoot.mono (deleteEdges_le _))).elim
    · exact toP
  · intro toP
    have rootToHost : cut.Reachable root host := by
      obtain ⟨path⟩ := hostIn
      apply reachable_deleteEdges_iff_exists_walk.mpr
      refine ⟨path,?_⟩
      intro passes
      have toDonor := (path.takeUntil p (path.fst_mem_support_of_mem_edges passes)).reachable
      exact apart (toDonor.trans inside.symm)
    have bridge : (cut ⊔ edge donor host).Adj host donor :=
      Or.inr (edge_adj .. |>.2 ⟨Or.inr ⟨rfl,rfl⟩,endpoints.symm⟩)
    exact (rootToHost.mono le_sup_left).trans (bridge.reachable.trans (toP.mono le_sup_left))

/-- The new bridge points from the host to the donor when its
chosen root was on the host side before joining. -/
theorem rootedChild_join_bridge_points_into_donor
    {H : SimpleGraph V} {root donor host : V}
    (forest : (H ⊔ edge donor host).IsAcyclic)
    (apart : ¬ H.Reachable root donor) (hostIn : H.Reachable root host) :
    rootedChild (H ⊔ edge donor host) root host donor := by
  have endpoints : donor ≠ host := fun same => apart (same.symm ▸ hostIn)
  have link : (H ⊔ edge donor host).Adj host donor :=
    Or.inr ((edge_adj ..).2 ⟨Or.inr ⟨rfl,rfl⟩,endpoints.symm⟩)
  have survives : H ≤ (H ⊔ edge donor host).deleteEdges {s(host,donor)} := by
    intro x y adjacent
    refine deleteEdges_adj.mpr ⟨Or.inl adjacent,?_⟩
    intro removed
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp removed) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact apart (hostIn.trans adjacent.reachable)
    · exact apart (hostIn.trans adjacent.symm.reachable)
  exact (rootedChild_iff_source_reachable_without_edge forest link).mpr (hostIn.mono survives)


end DistributedAlgorithms.GHS.Protocol

