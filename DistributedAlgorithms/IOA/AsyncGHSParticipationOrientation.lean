import DistributedAlgorithms.IOA.AsyncGHSParticipationJoinCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Orient edges of the root's component outward by graph distance. -/
def rootedChild (H : SimpleGraph Node) (root p v : Node) : Prop :=
  H.Adj p v ∧ H.Reachable root p ∧ H.dist root p < H.dist root v

omit [DecidableEq Node] [DecidableEq Port] in
theorem rootedChild_or_reverse {H : SimpleGraph Node} (acyclic : H.IsAcyclic)
    {root p v : Node} (reaches : H.Reachable root p) (adjacent : H.Adj p v) :
    rootedChild H root p v ∨ rootedChild H root v p := by
  rcases lt_or_gt_of_ne (acyclic.dist_ne_of_adj adjacent reaches) with forward | backward
  · exact Or.inl ⟨adjacent,reaches,forward⟩
  · exact Or.inr ⟨adjacent.symm,reaches.trans adjacent.reachable,backward⟩

omit [DecidableEq Node] [DecidableEq Port] in
theorem rootedChild_no_incoming_at_root {H : SimpleGraph Node} {root p : Node} :
    ¬ rootedChild H root p root := by
  intro arc
  simpa [dist_self] using arc.2.2

omit [DecidableEq Node] [DecidableEq Port] in
/-- A vertex has at most one parent under distance orientation in
an acyclic graph. Each predecessor ends the same unique root path. -/
theorem rootedChild_parent_unique {H : SimpleGraph Node} (acyclic : H.IsAcyclic)
    {root p q v : Node} (first : rootedChild H root p v) (second : rootedChild H root q v) :
    p = q := by
  have reachable := first.2.1.trans first.1.reachable
  obtain ⟨vPath,vSimple,_⟩ := reachable.exists_path_of_dist
  have parentOnPath {p : Node} (arc : rootedChild H root p v) : p ∈ vPath.support := by
    obtain ⟨pPath,_,pLength⟩ := arc.2.1.exists_path_of_dist
    have adjacentDistance := acyclic.dist_eq_dist_add_one_of_adj_of_reachable root arc.1 arc.2.1
    have step : H.dist root v = H.dist root p + 1 := by
      rcases adjacentDistance with backward | forward
      · exact (Nat.not_lt_of_ge (by omega) arc.2.2).elim
      · exact forward
    have shortest : (pPath.concat arc.1).length = H.dist root v := by
      rw [SimpleGraph.Walk.length_concat,pLength,step]
    have pathEq := acyclic.subsingleton_path root v |>.elim
      ⟨_,(pPath.concat arc.1).isPath_of_length_eq_dist shortest⟩ ⟨_,vSimple⟩
    have walkEq : pPath.concat arc.1 = vPath := congrArg Subtype.val pathEq
    rw [← walkEq]
    exact pPath.support_subset_support_concat _ pPath.end_mem_support
  exact (acyclic.eq_penultimate_of_adj_end vSimple first.1.symm (parentOnPath first)).trans
    (acyclic.eq_penultimate_of_adj_end vSimple second.1.symm (parentOnPath second)).symm

/-- The directed child relation allows at most one predecessor. -/
def ParticipationForest.ParentUnique (s : ParticipationForest Node) : Prop :=
  ∀ p q v, s.child p v → s.child q v → p = q

/-- No nonempty directed child path returns to its starting vertex. -/
def ParticipationForest.CycleFree (s : ParticipationForest Node) : Prop :=
  ∀ v, ¬ Relation.TransGen s.child v v

omit [DecidableEq Node] [DecidableEq Port] in
theorem ParticipationForest.CycleFree.not_reverse {s : ParticipationForest Node}
    (acyclic : s.CycleFree) {p v} (arc : s.child p v) : ¬ s.child v p :=
  fun reverse => acyclic p ((Relation.TransGen.single arc).tail reverse)

omit [DecidableEq Node] [DecidableEq Port] in
private theorem cycle_free_of_closed_rank
    {before after : ParticipationForest Node} {inside : Node → Prop} (rank : Node → Nat)
    (closed : ∀ p v, after.child p v → inside p → inside v)
    (increasing : ∀ p v, after.child p v → inside p → rank p < rank v)
    (exterior : ∀ p v, after.child p v → ¬ inside v → before.child p v)
    (prior : before.CycleFree) : after.CycleFree := by
  have rises {p v} (walk : Relation.TransGen after.child p v) (here : inside p) :
      inside v ∧ rank p < rank v := by
    induction walk with
    | single edge => exact ⟨closed _ _ edge here,increasing _ _ edge here⟩
    | tail _ edge older =>
      exact ⟨closed _ _ edge older.1,older.2.trans (increasing _ _ edge older.1)⟩
  have oldWalk {p v} (walk : Relation.TransGen after.child p v) (away : ¬ inside v) :
      Relation.TransGen before.child p v := by
    induction walk with
    | single edge => exact .single (exterior _ _ edge away)
    | tail _ edge older =>
      exact (older fun mid => away (closed _ _ edge mid)).tail (exterior _ _ edge away)
  intro v loop
  by_cases here : inside v
  · exact (Nat.lt_irrefl _) (rises loop here).2
  · exact prior v (oldWalk loop here)

/-- At a fresh join, orient each old component from its core
endpoint. Their connecting edge becomes the core and is omitted
from the child relation. The exterior orientation stays fixed. -/
theorem fresh_completed_join_can_orient_merge
    (run : r.IsExecution (network W.toLinks)) {e n}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (before : ParticipationForest Node)
    (sound : ∀ p v, before.child p v → (CompletedJoinGraph W r n).Adj p v) :
    let old := CompletedJoinGraph W r n
    let region := fun v => old.Reachable (W.source e) v ∨ old.Reachable (W.target e) v
    ∃ after : ParticipationForest Node, ParticipationForest.RegionMove before after ∧
      (∀ p v, after.child p v → (CompletedJoinGraph W r (n+1)).Adj p v) ∧
      (∀ p, ¬ after.child p (W.source e) ∧ ¬ after.child p (W.target e)) ∧
      (∀ p v, region p → old.Adj p v → after.child p v ∨ after.child v p) ∧
      (∀ p v, ¬ region p → (after.child p v ↔ before.child p v)) ∧
      (∀ v, (region v → after.color v = .waiting) ∧ (¬ region v → after.color v = before.color v)) ∧
      (before.ParentUnique → after.ParentUnique) ∧ (before.CycleFree → after.CycleFree) := by
  classical
  let old := CompletedJoinGraph W r n
  let region := fun v => old.Reachable (W.source e) v ∨ old.Reachable (W.target e) v
  let child := fun p v => if region p then
    rootedChild old (W.source e) p v ∨ rootedChild old (W.target e) p v
    else before.child p v
  have monotone := completed_join_graph_mono (r := r) W (Nat.le_succ n)
  have existing {x y} (edge : child x y) : old.Adj x y := by
    unfold child at edge
    split at edge
    · exact edge.elim (·.1) (·.1)
    · exact sound x y edge
  have elsewhere (x y) (off : ¬ region x) : child x y ↔ before.child x y := by
    simp [child,off]
  obtain ⟨inside,recognized,step⟩ := fresh_completed_join_has_merge_shape run complete fresh forest before child
    (fun _ _ arc => monotone (existing arc))
    (fun x y off _ arc => (elsewhere x y off).1 arc)
  have distinctComponents := first_completed_join_connects_distinct_components W run complete fresh forest
  have leftArc {p v} (side : old.Reachable (W.source e) p) (arc : child p v) :
      rootedChild old (W.source e) p v := by
    have candidates : rootedChild old (W.source e) p v ∨ rootedChild old (W.target e) p v := by
      simpa [child,show region p from Or.inl side] using arc
    exact candidates.resolve_right fun right => distinctComponents (side.trans right.2.1.symm)
  have rightArc {p v} (side : old.Reachable (W.target e) p) (arc : child p v) :
      rootedChild old (W.target e) p v := by
    have candidates : rootedChild old (W.source e) p v ∨ rootedChild old (W.target e) p v := by
      simpa [child,show region p from Or.inr side] using arc
    exact candidates.resolve_left fun left => distinctComponents (left.2.1.trans side.symm)
  have closed {p v} (arc : child p v) (here : region p) : region v :=
    here.imp (·.trans (existing arc).reachable) (·.trans (existing arc).reachable)
  refine ⟨_,step,fun _ _ arc => monotone (existing arc),?_,?_,elsewhere,?_,?_,?_⟩
  ·
    intro p
    have incoming {root other : Node} (noCross : ¬ old.Reachable root other)
        (possible : rootedChild old root p other ∨ rootedChild old other p other) : False := by
      rcases possible with cross | atRoot
      · exact noCross (cross.2.1.trans cross.1.reachable)
      · exact rootedChild_no_incoming_at_root atRoot
    constructor
    · intro arc
      have here : region p := Or.inl (existing arc).symm.reachable
      have candidates : rootedChild old (W.source e) p (W.source e) ∨
          rootedChild old (W.target e) p (W.source e) := by
        simpa [child,here] using arc
      exact incoming (mt SimpleGraph.Reachable.symm distinctComponents) candidates.symm
    · intro arc
      have here : region p := Or.inr (existing arc).symm.reachable
      have candidates : rootedChild old (W.source e) p (W.target e) ∨
          rootedChild old (W.target e) p (W.target e) := by
        simpa [child,here] using arc
      exact incoming distinctComponents candidates
  · intro p v insideP adjacent
    have insideV : region v := insideP.imp (·.trans adjacent.reachable) (·.trans adjacent.reachable)
    have acyclic := forest.anti (completed_join_graph_le_branch W run n)
    have roots : rootedChild old (W.source e) p v ∨ rootedChild old (W.target e) p v ∨
        rootedChild old (W.source e) v p ∨ rootedChild old (W.target e) v p := by
      rcases insideP with reachable | reachable
      · rcases rootedChild_or_reverse acyclic reachable adjacent with forward | backward
        · exact Or.inl forward
        · exact Or.inr (Or.inr (Or.inl backward))
      · rcases rootedChild_or_reverse acyclic reachable adjacent with forward | backward
        · exact Or.inr (Or.inl forward)
        · exact Or.inr (Or.inr (Or.inr backward))
    change child p v ∨ child v p
    unfold child
    rw [ite_eq_left insideP,ite_eq_left insideV]
    tauto

  · intro v
    constructor
    · intro here
      change (if inside v then .waiting else before.color v) = _
      simp [(recognized v).2 here]
    · intro here
      change (if inside v then .waiting else before.color v) = _
      have no : inside v = false := Bool.eq_false_iff.mpr (fun yes => here ((recognized v).1 yes))
      simp [no]
  · intro prior p q v first second
    have acyclic := forest.anti (completed_join_graph_le_branch W run n)
    rcases em (region v) with here | away
    · rcases here with left | right
      · exact rootedChild_parent_unique acyclic
          (leftArc (left.trans (existing first).symm.reachable) first)
          (leftArc (left.trans (existing second).symm.reachable) second)
      · exact rootedChild_parent_unique acyclic
          (rightArc (right.trans (existing first).symm.reachable) first)
          (rightArc (right.trans (existing second).symm.reachable) second)
    · exact prior p q v ((elsewhere _ _ (fun hp => away (closed first hp))).1 first)
        ((elsewhere _ _ (fun hq => away (closed second hq))).1 second)
  · let rank := fun v => if old.Reachable (W.source e) v then old.dist (W.source e) v
      else old.dist (W.target e) v
    apply cycle_free_of_closed_rank (inside := region) rank (fun _ _ arc here => closed arc here)
    · intro p v arc here
      by_cases left : old.Reachable (W.source e) p
      · have vLeft := left.trans (existing arc).reachable
        simpa [rank,left,vLeft] using (leftArc left arc).2.2
      · have right := here.resolve_left left
        have vRight := right.trans (existing arc).reachable
        have vNotLeft : ¬ old.Reachable (W.source e) v :=
          fun bad => distinctComponents (bad.trans vRight.symm)
        simpa [rank,left,vNotLeft] using (rightArc right arc).2.2
    · exact fun p v arc off => (elsewhere p v (fun hp => off (closed arc hp))).1 arc

/-- For absorption, preserve the host orientation and orient the
donor component from the old sender. The new bridge is the only
incoming child edge at the donor root. -/
theorem fresh_completed_join_can_orient_absorption
    (run : r.IsExecution (network W.toLinks)) {e n}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (before : ParticipationForest Node)
    (sound : ∀ p v, before.child p v → (CompletedJoinGraph W r n).Adj p v)
    (hostLive : before.color (W.target e) ≠ .inactive) :
    let old := CompletedJoinGraph W r n
    let donor := fun v => old.Reachable (W.source e) v
    ∃ after : ParticipationForest Node, ParticipationForest.RegionMove before after ∧
      (∀ p v, after.child p v → (CompletedJoinGraph W r (n+1)).Adj p v) ∧
      after.child (W.target e) (W.source e) ∧
      (∀ p, after.child p (W.source e) → p = W.target e) ∧
      (∀ p v, donor p → old.Adj p v → after.child p v ∨ after.child v p) ∧
      (∀ p v, ¬ donor p → ¬ donor v → (after.child p v ↔ before.child p v)) ∧
      ¬ after.child (W.source e) (W.target e) ∧
      (∀ v, (donor v → after.color v = (before.color (W.target e)).donorColor) ∧
        (¬ donor v → after.color v = before.color v)) ∧
      (before.ParentUnique → after.ParentUnique) ∧ (before.CycleFree → after.CycleFree) := by
  classical
  let old := CompletedJoinGraph W r n
  let donor := fun v => old.Reachable (W.source e) v
  let child := fun p v =>
    rootedChild old (W.source e) p v ∨ (¬ donor p ∧ before.child p v) ∨
      (p = W.target e ∧ v = W.source e)
  have monotone := completed_join_graph_mono (r := r) W (Nat.le_succ n)
  have sourceIn : donor (W.source e) := SimpleGraph.Reachable.refl _
  have exterior (p v : Node) (offP : ¬ donor p) (offV : ¬ donor v) :
      child p v ↔ before.child p v := by
    constructor
    · intro arc
      rcases arc with forward | outside | ⟨_,rfl⟩
      · exact (offP forward.2.1).elim
      · exact outside.2
      · exact (offV sourceIn).elim
    · intro edge
      exact Or.inr (Or.inl ⟨offP,edge⟩)
  have link : (CompletedJoinGraph W r (n+1)).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,n,Nat.lt_succ_self n,complete⟩
  have childSound (p v) (arc : child p v) : (CompletedJoinGraph W r (n+1)).Adj p v := by
    rcases arc with inside | outside | ⟨rfl,rfl⟩
    · exact monotone inside.1
    · exact monotone (sound p v outside.2)
    · exact link.symm
  have uniqueIncoming (p) (arc : child p (W.source e)) : p = W.target e := by
    rcases arc with inside | outside | ⟨same,_⟩
    · exact (rootedChild_no_incoming_at_root inside).elim
    · exact (outside.1 (sound p _ outside.2).symm.reachable).elim
    · exact same
  have noReverse : ¬ child (W.source e) (W.target e) := by
    intro arc
    rcases arc with inside | outside | ⟨loop,_⟩
    · exact fresh inside.1
    · exact outside.1 sourceIn
    · exact link.ne loop
  obtain ⟨inside,recognized,step⟩ := fresh_completed_join_has_absorption_shape run complete fresh forest before child
    hostLive childSound (fun p v hp hv => (exterior p v hp hv).1) noReverse
  have insideArc {p v : Node} (here : donor p) (arc : child p v) :
      rootedChild old (W.source e) p v := by
    rcases arc with reoriented | outside | ⟨rfl,_⟩
    · exact reoriented
    · exact (outside.1 here).elim
    · exact (first_completed_join_connects_distinct_components W run complete fresh forest here).elim
  have fromInside {p v : Node} (here : donor p) (arc : child p v) : donor v :=
    here.trans (insideArc here arc).1.reachable
  have toInside {p v : Node} (here : donor v) (other : v ≠ W.source e) (arc : child p v) :
      rootedChild old (W.source e) p v := by
    rcases arc with reoriented | outside | ⟨_,same⟩
    · exact reoriented
    · exact (outside.1 (here.trans (sound p v outside.2).symm.reachable)).elim
    · exact (other same).elim
  have remains {p v : Node} (away : ¬ donor v) (arc : child p v) : before.child p v :=
    (exterior p v (fun hp => away (fromInside hp arc)) away).1 arc
  refine ⟨_,step,childSound,Or.inr (Or.inr ⟨rfl,rfl⟩),uniqueIncoming,?_,exterior,noReverse,?_,?_,?_⟩
  · intro p v region adjacent
    rcases rootedChild_or_reverse (forest.anti (completed_join_graph_le_branch W run n)) region adjacent
        with forward | backward
    · exact Or.inl (Or.inl forward)
    · exact Or.inr (Or.inl backward)
  · intro v
    constructor
    · intro here
      change (if inside v then (before.color (W.target e)).donorColor else before.color v) = _
      simp [(recognized v).2 here]
    · intro here
      change (if inside v then (before.color (W.target e)).donorColor else before.color v) = _
      have no : inside v = false := Bool.eq_false_iff.mpr (fun yes => here ((recognized v).1 yes))
      simp [no]
  · intro prior p q v first second
    by_cases here : donor v
    · by_cases root : v = W.source e
      · subst v
        exact (uniqueIncoming p first).trans (uniqueIncoming q second).symm
      · exact rootedChild_parent_unique (forest.anti (completed_join_graph_le_branch W run n))
          (toInside here root first) (toInside here root second)
    · exact prior p q v (remains here first) (remains here second)
  · exact cycle_free_of_closed_rank (inside := donor) (old.dist (W.source e))
      (fun _ _ arc here => fromInside here arc) (fun _ _ arc here => (insideArc here arc).2.2)
      (fun _ _ arc away => remains away arc)


end DistributedAlgorithms.GHS.Protocol

