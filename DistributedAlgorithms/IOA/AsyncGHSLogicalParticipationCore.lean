import DistributedAlgorithms.IOA.AsyncGHSCompletedRankOrigin
import DistributedAlgorithms.IOA.AsyncGHSParticipationOrientation

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The active logical core of a completed component is the actual
equal-rank completion that gave that component its current rank. -/
structure LogicalParticipationCore (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) (x : Node)
    (e : Port) (born : Nat) : Prop where
  earlier : born < n
  origin : CompletedRankOrigin W r e born (completedLevels W r n x)
  attached : (CompletedJoinGraph W r n).Reachable x (W.source e)

omit [DecidableEq Node] in
theorem positive_rank_has_logical_participation_core {n x}
    (positive : 0 < completedLevels W r n x) :
    ∃ e born, LogicalParticipationCore W r n x e born := by
  obtain ⟨e,born,earlier,origin,attached⟩ := positive_completed_rank_has_origin n x positive
  exact ⟨e,born,earlier,origin,attached⟩

omit [DecidableEq Node] in
theorem LogicalParticipationCore.along_component {n x y e born}
    (core : LogicalParticipationCore W r n x e born)
    (connected : (CompletedJoinGraph W r n).Reachable y x) :
    LogicalParticipationCore W r n y e born := by
  have rank := completedLevels_eq_of_reachable W connected
  exact ⟨core.earlier,rank.symm ▸ core.origin,connected.trans core.attached⟩

/-- Each completed tree has a unique core birth event and edge at its
current rank. Installed tags play no part in this definition. -/
theorem LogicalParticipationCore.unique {n x p q a b}
    (run : r.IsExecution (network W.toLinks))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (first : LogicalParticipationCore W r n x p a)
    (second : LogicalParticipationCore W r n x q b) :
    a = b ∧ p = q :=
  completed_rank_origin_unique run forest rfl first.origin first.earlier
    second.origin second.earlier first.attached second.attached

omit [DecidableEq Node] in
private theorem logical_core_at_new_boundary_from_host {n e q a x}
    (old : LogicalParticipationCore W r n (W.target e) q a)
    (sameRank : completedLevels W r (n+1) x = completedLevels W r n (W.target e))
    (connected : (CompletedJoinGraph W r (n+1)).Reachable x (W.target e)) :
    LogicalParticipationCore W r (n+1) x q a :=
  ⟨old.earlier.trans (Nat.lt_succ_self _),sameRank.symm ▸ old.origin,
    connected.trans (old.attached.mono (completed_join_graph_mono W (Nat.le_succ n)))⟩

omit [DecidableEq Node] in
private theorem affected_after_join_reaches_source_or_target {e n x}
    (complete : JoinCompletedAt W.toLinks r e n)
    (region : (CompletedJoinGraph W r n).Reachable (W.source e) x ∨
      (CompletedJoinGraph W r n).Reachable (W.target e) x) :
    (CompletedJoinGraph W r (n+1)).Reachable x (W.source e) ∧
      (CompletedJoinGraph W r (n+1)).Reachable x (W.target e) := by
  have edge : (CompletedJoinGraph W r (n+1)).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,n,Nat.lt_succ_self _,complete⟩
  have mono := completed_join_graph_mono (r := r) W (Nat.le_succ n)
  rcases region with source | target
  · have same := (source.mono mono).symm
    exact ⟨same,same.trans edge.reachable⟩
  · have same := (target.mono mono).symm
    exact ⟨same.trans edge.symm.reachable,same⟩

omit [DecidableEq Node] in
/-- Equal-rank completion gives both old components the newly
completed edge as their logical search core. -/
theorem equal_rank_completion_creates_logical_participation_core {e n x}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (equalRank : completedLevels W r n (W.source e) = completedLevels W r n (W.target e))
    (region : (CompletedJoinGraph W r n).Reachable (W.source e) x ∨
      (CompletedJoinGraph W r n).Reachable (W.target e) x) :
    LogicalParticipationCore W r (n+1) x e n := by
  classical
  have rank : completedLevels W r (n+1) x = completedLevels W r n (W.source e) + 1 := by
    rw [completedLevels_at_fresh_join W complete fresh]
    unfold joinedLevels joinedLevel
    rw [ite_eq_left region,ite_eq_left equalRank]
  exact ⟨Nat.lt_succ_self _,⟨complete,fresh,equalRank,rank⟩,
    (affected_after_join_reaches_source_or_target complete region).1⟩

omit [DecidableEq Node] in
/-- Joining a lower-ranked donor to a higher-ranked recipient
preserves the recipient's logical core throughout the union. -/
theorem strict_absorption_keeps_recipient_participation_core {e n x q a}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (lower : completedLevels W r n (W.source e) < completedLevels W r n (W.target e))
    (core : LogicalParticipationCore W r n (W.target e) q a)
    (region : (CompletedJoinGraph W r n).Reachable (W.source e) x ∨
      (CompletedJoinGraph W r n).Reachable (W.target e) x) :
    LogicalParticipationCore W r (n+1) x q a := by
  classical
  have rank : completedLevels W r (n+1) x = completedLevels W r n (W.target e) := by
    rw [completedLevels_at_fresh_join W complete fresh]
    unfold joinedLevels joinedLevel
    rw [ite_eq_left region,ite_eq_right lower.ne,max_eq_right lower.le]
  exact logical_core_at_new_boundary_from_host core rank
    (affected_after_join_reaches_source_or_target complete region).2

omit [DecidableEq Node] in
/-- Removing the logical core splits its completed component into
two disjoint search trees, one for each endpoint. -/
theorem LogicalParticipationCore.split_at_core {n x e born}
    (core : LogicalParticipationCore W r n x e born)
    (forest : (CompletedJoinGraph W r n).IsAcyclic) :
    let H := CompletedJoinGraph W r n
    let cut := H.deleteEdges {s(W.source e,W.target e)}
    (cut.Reachable (W.source e) x ∨ cut.Reachable (W.target e) x) ∧
      ¬ (cut.Reachable (W.source e) x ∧ cut.Reachable (W.target e) x) := by
  classical
  let H := CompletedJoinGraph W r n
  let cut := H.deleteEdges {s(W.source e,W.target e)}
  have coreEdge : H.Adj (W.source e) (W.target e) := core.origin.edge_after core.earlier
  have apart : ¬ cut.Reachable (W.source e) (W.target e) :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) coreEdge)
  have rejoin : H = cut ⊔ edge (W.source e) (W.target e) := by
    apply le_antisymm ?_ (sup_le (deleteEdges_le _) ((edge_le_iff (G := H)).2 (Or.inr coreEdge)))
    intro p v adjacent
    by_cases same : s(p,v) = s(W.source e,W.target e)
    · exact Or.inr ((edge_adj ..).2 ⟨Sym2.eq_iff.mp same,adjacent.ne⟩)
    · exact Or.inl (deleteEdges_adj.mpr ⟨adjacent,by simpa using same⟩)
  have reachable : (cut ⊔ edge (W.source e) (W.target e)).Reachable (W.source e) x :=
    rejoin ▸ core.attached.symm
  exact ⟨(component_after_one_edge cut (Reachable.refl _) apart).mp reachable,
    fun ⟨left,right⟩ => apart (left.trans right.symm)⟩

/-- Child relation inside a completed fragment with an identified logical
core. The core edge itself is absent and both endpoints are roots. -/
def logicalCoreChild (H : SimpleGraph Node) (u v p c : Node) : Prop :=
  let cut := H.deleteEdges {s(u,v)}
  rootedChild cut u p c ∨ rootedChild cut v p c

omit [DecidableEq Node] in
theorem LogicalParticipationCore.child_roots_and_unique_parent {n x e born}
    (core : LogicalParticipationCore W r n x e born)
    (forest : (CompletedJoinGraph W r n).IsAcyclic) :
    let child := logicalCoreChild (CompletedJoinGraph W r n) (W.source e) (W.target e)
    (∀ p, ¬ child p (W.source e) ∧ ¬ child p (W.target e)) ∧
      ∀ p q v, child p v → child q v → p = q := by
  let H := CompletedJoinGraph W r n
  let cut := H.deleteEdges {s(W.source e,W.target e)}
  have acyclic := forest.anti (deleteEdges_le (G := H) {s(W.source e,W.target e)})
  have apart : ¬ cut.Reachable (W.source e) (W.target e) := isBridge_iff.mp
    ((isAcyclic_iff_forall_adj_isBridge.mp forest) (core.origin.edge_after core.earlier))
  constructor
  · intro p
    constructor
    · intro into
      rcases into with fromSource | fromTarget
      · exact rootedChild_no_incoming_at_root fromSource
      · exact apart (fromTarget.2.1.trans fromTarget.1.reachable).symm
    · intro into
      rcases into with fromSource | fromTarget
      · exact apart (fromSource.2.1.trans fromSource.1.reachable)
      · exact rootedChild_no_incoming_at_root fromTarget
  · intro p q v first second
    have sameSide {u} (a : rootedChild cut u p v) (b : rootedChild cut u q v) : p = q :=
      rootedChild_parent_unique acyclic a b
    have differentSides {p q} (a : rootedChild cut (W.source e) p v)
        (b : rootedChild cut (W.target e) q v) : False :=
      apart ((a.2.1.trans a.1.reachable).trans (b.2.1.trans b.1.reachable).symm)
    rcases first with inSource | inTarget <;> rcases second with otherSource | otherTarget
    · exact sameSide inSource otherSource
    · exact (differentSides inSource otherTarget).elim
    · exact (differentSides otherSource inTarget).elim
    · exact sameSide inTarget otherTarget

omit [DecidableEq Node] in
/-- If a physical step does not change the completed graph, it
changes neither the logical rank nor which core birth is active. -/
theorem logical_participation_core_at_unchanged_graph {n x e born}
    (unchanged : CompletedJoinGraph W r (n+1) = CompletedJoinGraph W r n) :
    LogicalParticipationCore W r (n+1) x e born ↔ LogicalParticipationCore W r n x e born := by
  have rank : completedLevels W r (n+1) x = completedLevels W r n x :=
    congrFun (completedLevels_at_unchanged_graph W unchanged) x
  constructor
  · intro after
    have prior : born < n := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ after.earlier) with older | current
      · exact older
      · subst born
        exact (after.origin.fresh (unchanged ▸ after.origin.edge_after after.earlier)).elim
    exact ⟨prior,rank ▸ after.origin,unchanged ▸ after.attached⟩
  · intro before
    exact ⟨before.earlier.trans (Nat.lt_succ_self _),rank.symm ▸ before.origin,
      unchanged.symm ▸ before.attached⟩

omit [DecidableEq Node] in
/-- There is no completed search core before the first physical event. -/
theorem logical_participation_core_initial {x e born} :
    ¬ LogicalParticipationCore W r 0 x e born :=
  fun core => Nat.not_lt_zero _ core.earlier

omit [DecidableEq Node] in
/-- If the first completion is in the opposite direction to rank
growth, the higher-ranked sender keeps the logical core of the union. -/
theorem strict_join_keeps_higher_sender_participation_core {e n x q a}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (higher : completedLevels W r n (W.target e) < completedLevels W r n (W.source e))
    (core : LogicalParticipationCore W r n (W.source e) q a)
    (region : (CompletedJoinGraph W r n).Reachable (W.source e) x ∨
      (CompletedJoinGraph W r n).Reachable (W.target e) x) :
    LogicalParticipationCore W r (n+1) x q a := by
  classical
  have rank : completedLevels W r (n+1) x = completedLevels W r n (W.source e) := by
    rw [completedLevels_at_fresh_join W complete fresh]
    unfold joinedLevels joinedLevel
    rw [ite_eq_left region,ite_eq_right higher.ne.symm,max_eq_left higher.le]
  exact ⟨core.earlier.trans (Nat.lt_succ_self _),rank.symm ▸ core.origin,
    (affected_after_join_reaches_source_or_target complete region).1.trans
      (core.attached.mono (completed_join_graph_mono W (Nat.le_succ n)))⟩

omit [DecidableEq Node] in
/-- Joining two other components leaves this component's logical
core and birth event unchanged. -/
theorem logical_participation_core_outside_fresh_join {e n x core born}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (outside : ¬ ((CompletedJoinGraph W r n).Reachable (W.source e) x ∨
      (CompletedJoinGraph W r n).Reachable (W.target e) x)) :
    LogicalParticipationCore W r (n+1) x core born ↔ LogicalParticipationCore W r n x core born := by
  classical
  let H := CompletedJoinGraph W r n
  have rank : completedLevels W r (n+1) x = completedLevels W r n x := by
    rw [completedLevels_at_fresh_join W complete fresh]
    exact ite_eq_right outside
  have update : CompletedJoinGraph W r (n+1) = H ⊔ edge (W.source e) (W.target e) := by
    have added : (CompletedJoinGraph W r (n+1)).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,n,Nat.lt_succ_self n,complete⟩
    rcases completed_join_graph_step W (r := r) (n := n) with same | ⟨q,done,_,after⟩
    · exact (fresh (same ▸ added)).elim
    · simpa only [completed_join_event_unique done complete] using after
  have outSource : ¬ H.Reachable x (W.source e) := fun path => outside (Or.inl path.symm)
  have outTarget : ¬ H.Reachable x (W.target e) := fun path => outside (Or.inr path.symm)
  have untouched {y} (path : (CompletedJoinGraph W r (n+1)).Reachable x y) : H.Reachable x y :=
    (component_unchanged_by_internal_or_external_edge H
      (show H.Reachable x (W.source e) ↔ H.Reachable x (W.target e) from
        ⟨fun h => (outSource h).elim,fun h => (outTarget h).elim⟩)).mp (update ▸ path)
  constructor
  · intro after
    have reaches := untouched after.attached
    have prior : born < n := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ after.earlier) with earlier | current
      · exact earlier
      · subst born
        have same := completed_join_event_unique after.origin.completed complete
        exact (outSource (same ▸ reaches)).elim
    exact ⟨prior,rank ▸ after.origin,reaches⟩
  · intro prior
    exact ⟨prior.earlier.trans (Nat.lt_succ_self _),rank.symm ▸ prior.origin,
      prior.attached.mono (completed_join_graph_mono W (Nat.le_succ n))⟩


end DistributedAlgorithms.GHS.Protocol

