import DistributedAlgorithms.IOA.AsyncGHSBranchGraph

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node : Type}

/-- The source component after removing an oriented edge. -/
def relaySourceSide (H : SimpleGraph Node) (u v : Node) : Set Node :=
  {x | (H.deleteEdges {s(u,v)}).Reachable u x}

private theorem removed_forest_edge_disconnects (H : SimpleGraph Node) (forest : H.IsAcyclic)
    {u v : Node} (link : H.Adj u v) :
    ¬ (H.deleteEdges {s(u,v)}).Reachable u v := by
  let cut := H.deleteEdges {s(u,v)}
  have added : cut ⊔ edge u v ≤ H :=
    sup_le (by intro x y edge; exact (deleteEdges_adj.mp edge).1)
      ((edge_le_iff (G := H)).2 (.inr link))
  have noCycle := forest.anti added
  intro connected
  have obstruction := (isAcyclic_sup_fromEdgeSet_iff.mp noCycle).2 connected
  exact obstruction.elim link.ne (by
    intro crossing
    exact (deleteEdges_adj.mp crossing).2 (Set.mem_singleton _))

/-- In a forest the source side strictly grows at a relay that
continues to a different neighbor. This gives a finite rank on
non-backtracking directed relays. -/
theorem relaySourceSide_ssubset (H : SimpleGraph Node) (forest : H.IsAcyclic)
    {u v w : Node} (prev : H.Adj u v) (_next : H.Adj v w) (noBacktrack : u ≠ w) :
    relaySourceSide H u v ⊂ relaySourceSide H v w := by
  let old := H.deleteEdges {s(u,v)}
  let new := H.deleteEdges {s(v,w)}
  have separated : ¬ old.Reachable u v := removed_forest_edge_disconnects H forest prev
  have swapped : s(v,u) ≠ s(v,w) := by
    intro equal
    exact noBacktrack ((Sym2.eq_iff.mp equal).elim (fun pair => pair.2)
      (fun pair => pair.2.trans pair.1))
  have forward : new.Reachable v u :=
    (deleteEdges_adj.mpr ⟨prev.symm,fun inCut => swapped inCut⟩).reachable
  have liftWalk {x y} (path : old.Walk x y) (before : old.Reachable u x) :
      new.Reachable v x → new.Reachable v y := by
    induction path with
    | nil => exact id
    | @cons a b c h tail ih =>
      intro atA
      have atB := before.trans h.reachable
      apply ih atB
      have keep : new.Adj a b := by
        refine deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1,?_⟩
        intro removed
        rcases Sym2.eq_iff.mp (show s(a,b) = s(v,w) from removed) with
          ⟨same,_⟩ | ⟨_,same⟩
        · exact separated (same ▸ before)
        · exact separated (same ▸ atB)
      exact atA.trans keep.reachable
  refine ⟨?_,?_⟩
  · rintro x ⟨walk⟩
    exact liftWalk walk (Reachable.refl _) forward
  · intro reverse
    exact separated (reverse (a := v) (Reachable.refl v))

theorem relaySourceSide_card_lt [Finite Node] (H : SimpleGraph Node) (forest : H.IsAcyclic)
    {u v w : Node} (prev : H.Adj u v) (_next : H.Adj v w) (noBacktrack : u ≠ w) :
    (relaySourceSide H u v).ncard < (relaySourceSide H v w).ncard :=
  Set.ncard_lt_ncard (relaySourceSide_ssubset H forest prev _next noBacktrack)

/-- Distinct predecessor branches at the same vertex have disjoint
source sides. Otherwise the common vertex has two different simple
paths from the junction, distinguished by their first edge. -/
theorem relaySourceSide_disjoint (H : SimpleGraph Node) (forest : H.IsAcyclic)
    {u v w : Node} (first : H.Adj u v) (second : H.Adj w v) (distinct : u ≠ w) :
    Disjoint (relaySourceSide H u v) (relaySourceSide H w v) := by
  classical
  apply Set.disjoint_left.mpr
  intro x left right
  obtain ⟨p,pSimple⟩ := (show (H.deleteEdges {s(u,v)}).Reachable u x from left).exists_isPath
  obtain ⟨q,qSimple⟩ := (show (H.deleteEdges {s(w,v)}).Reachable w x from right).exists_isPath
  have withFirst {a : Node} (link : H.Adj a v) {path : (H.deleteEdges {s(a,v)}).Walk a x}
      (simple : path.IsPath) :
      (Walk.cons link.symm (path.mapLe (deleteEdges_le _))).IsPath := by
    refine (Walk.cons_isPath_iff ..).2 ⟨(Walk.isPath_mapLe _).mpr simple,?_⟩
    rw [Walk.support_mapLe_eq_support]
    exact fun pos => removed_forest_edge_disconnects H forest link
      (path.reachable_of_mem_support path.start_mem_support pos)
  let leftPath : H.Path v x := ⟨_,withFirst first pSimple⟩
  let rightPath : H.Path v x := ⟨_,withFirst second qSimple⟩
  have equal := (forest.subsingleton_path v x).elim leftPath rightPath
  have firstNeighbor := congrArg (fun path : H.Path v x => path.val.snd) equal
  exact distinct (by simpa only [leftPath,rightPath,Walk.snd_cons] using firstNeighbor)

/-- The finite relay rank pays for the junction itself and the entire
sum of predecessor ranks, not merely their maximum. -/
theorem relaySourceSide_rank_packs_predecessors [Finite Node] (H : SimpleGraph Node)
    (forest : H.IsAcyclic) {v w : Node} (next : H.Adj v w) (predecessors : Finset Node)
    (allowed : ∀ a ∈ predecessors, H.Adj a v ∧ a ≠ w) :
    1 + (∑ a ∈ predecessors, (relaySourceSide H a v).ncard) ≤
      (relaySourceSide H v w).ncard := by
  classical
  let pieces (a : Node) := (Set.toFinite (relaySourceSide H a v)).toFinset
  let target := (Set.toFinite (relaySourceSide H v w)).toFinset
  have disjoint : (predecessors : Set Node).PairwiseDisjoint pieces := by
    intro a first b second distinct
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have left : x ∈ relaySourceSide H a v := (Set.Finite.mem_toFinset _).mp hx
    have right : x ∈ relaySourceSide H b v := (Set.Finite.mem_toFinset _).mp hy
    exact (Set.disjoint_left.mp (relaySourceSide_disjoint H forest
      (allowed a first).1 (allowed b second).1 distinct)) left right
  have notIn : v ∉ predecessors.biUnion pieces := by
    intro member
    obtain ⟨a,ha,side⟩ := Finset.mem_biUnion.mp member
    have member : v ∈ relaySourceSide H a v := (Set.Finite.mem_toFinset _).mp side
    exact removed_forest_edge_disconnects H forest (allowed a ha).1 member
  have contained : insert v (predecessors.biUnion pieces) ⊆ target := by
    intro x member
    rcases Finset.mem_insert.mp member with same | other
    · subst x
      exact (Set.Finite.mem_toFinset _).mpr (Reachable.refl _)
    · obtain ⟨a,ha,side⟩ := Finset.mem_biUnion.mp other
      exact (Set.Finite.mem_toFinset _).mpr
        ((relaySourceSide_ssubset H forest (allowed a ha).1 next (allowed a ha).2).1
          ((Set.Finite.mem_toFinset _).mp side))
  have packed := Finset.card_le_card contained
  rw [Finset.card_insert_of_notMem notIn,Finset.card_biUnion disjoint] at packed
  have pieceCard (a : Node) : (pieces a).card = (relaySourceSide H a v).ncard :=
    (Set.ncard_eq_toFinset_card _ _).symm
  have targetCard : target.card = (relaySourceSide H v w).ncard :=
    (Set.ncard_eq_toFinset_card _ _).symm
  simp only [pieceCard,targetCard] at packed
  simpa only [Nat.add_comm] using packed


end DistributedAlgorithms.GHS.Protocol

