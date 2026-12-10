import DistributedAlgorithms.IOA.AsyncGHSSettledLogicalParent
import DistributedAlgorithms.IOA.AsyncGHSReciprocalAbsorptionTag

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If the link already completed, its first service was on the
opposite direction to this absorption. The same directed Connect
cannot be completed twice. -/
theorem SettledAbsorption.prior_completion_is_reciprocal
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e stage level core} (root : SettledAbsorption W.toLinks r e stage level core)
    (present : (CompletedJoinGraph W r stage).Adj (W.source e) (W.target e)) :
    ∃ h < stage, JoinCompletedAt W.toLinks r e h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) := by
  obtain ⟨h,older,fresh,opposite | same⟩ := completed_edge_has_first_service onePort present
  · exact ⟨h,older,opposite,fresh⟩
  · change ∃ tag, ConnectCompletedAt W.toLinks r (W.target (W.reverse e)) (W.reverse (W.reverse e)) tag h at same
    rw [W.target_reverse,W.toLinks.reverse_reverse] at same
    obtain ⟨tag,t,tail,event,head,done⟩ := same
    have lower : CompletedConnect (W.incident (W.source e)) W.weight
        {r.stateAt stage (.inl (W.source e)) with inbox := root.tail} e root.incomingLevel := by
      left
      rw [root.wokenLevel]
      exact root.lower
    exact (older.ne (completed_connect_index_unique run event head done root.service root.head lower)).elim

/-- An off-core settled absorption on an already completed link
requires either a strict rank increase at the absorbing endpoint
after the first completion, or a prior routing obstruction in that
reciprocal first completion. -/
theorem SettledAbsorption.off_core_reciprocal_has_rank_rise_or_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e stage a level f core birth}
    (root : SettledAbsorption W.toLinks r e stage level f)
    (present : (CompletedJoinGraph W r stage).Adj (W.source e) (W.target e))
    (before : stage < a)
    (logical : LogicalParticipationCore W r a (W.source e) core birth)
    (offCore : W.weight e ≠ W.weight core)
    (forest : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (earlier : ∀ k < a, BoundaryCertificate W r k) :
    ∃ h < stage, JoinCompletedAt W.toLinks r e h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) ∧
      (completedLevels W r (h+1) (W.source e) < completedLevels W r a (W.source e) ∨
        ∃ cert : CertifiedOverlapConnect W r e h, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r e cert.tag j h) := by
  classical
  obtain ⟨h,prior,first,fresh⟩ := root.prior_completion_is_reciprocal run onePort present
  have stageForest := forest.anti (branch_graph_mono W run.2 before.le)
  have certs : ∀ j < stage, BoundaryCertificate W r j :=
    fun j earlierStage => earlier j (earlierStage.trans before)
  obtain ⟨_,_,_,donorTag⟩ := root.reciprocal_tag_at_first_completion run distinct onePort
    first prior fresh stageForest certs
  refine ⟨h,prior,first,fresh,?_⟩
  rcases lt_trichotomy (completedLevels W r h (W.source e)) (completedLevels W r h (W.target e)) with
    lower | equal | higher
  · have firstRank : completedLevels W r (h+1) (W.source e) = root.incomingLevel := by
      rw [completedLevels_at_fresh_join W first fresh]
      unfold joinedLevels joinedLevel
      rw [ite_eq_left (Or.inl (SimpleGraph.Reachable.refl _)),
        ite_eq_right lower.ne,max_eq_right lower.le,donorTag]
    have actualHigher : root.incomingLevel < (r.stateAt stage (.inl (W.source e))).level := by
      rw [root.root_level run]
      exact root.lower
    left
    rw [firstRank]
    exact (actualHigher.trans_le ((earlier stage before).upper _)).trans_le
      (completedLevels_mono W before.le _)
  · have firstRank : completedLevels W r (h+1) (W.source e) =
        completedLevels W r h (W.source e) + 1 := by
      rw [completedLevels_at_fresh_join W first fresh]
      unfold joinedLevels joinedLevel
      rw [ite_eq_left (Or.inl (SimpleGraph.Reachable.refl _)),ite_eq_left equal]
    have below := completedLevels_mono W (r := r) ((Nat.succ_le_of_lt prior).trans before.le) (W.source e)
    apply Or.inl
    apply Nat.lt_of_le_of_ne below
    intro sameRank
    have origin : CompletedRankOrigin W r e h (completedLevels W r a (W.source e)) :=
      ⟨first,fresh,equal,sameRank.symm.trans firstRank⟩
    have oldCore : LogicalParticipationCore W r a (W.source e) e h :=
      ⟨prior.trans before,origin,SimpleGraph.Reachable.refl _⟩
    have eq := (oldCore.unique run forest logical).2
    exact offCore (congrArg W.weight eq)
  · right
    exact root.higher_reciprocal_first_completion_has_prior_obstruction run distinct onePort
      first prior fresh (donorTag ▸ higher) stageForest certs

/-- Under the previously certified boundary invariants, a settled
handler whose name matches the active logical core either installs
a canonical parent, points across that core, or exposes actual
reciprocal-completion history with rank growth or an obstruction. -/
theorem matched_settled_parent_or_reciprocal_rank_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f t tail core birth}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (logical : LogicalParticipationCore W r n i core birth) (named : W.weight core = f)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    (t (.inl i)).parent = some p ∧ (t (.inl i)).core = some f ∧
      (logicalCoreChild (CompletedJoinGraph W r n) (W.source core) (W.target core) (W.target p) i ∨
        s(W.target p,i) = s(W.source core,W.target core) ∨
        ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
          W.weight root ≠ f ∧
          ∃ h < stage, JoinCompletedAt W.toLinks r root h ∧
            ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
            (completedLevels W r (h+1) (W.source root) < completedLevels W r n (W.source root) ∨
              ∃ cert : CertifiedOverlapConnect W r root h, ∃ j < cert.sendAt,
                JoinLevelObstruction W.toLinks r root cert.tag j h)) := by
  have linked : InitiatesUseCompletedLinks W r n := fun k kn => (earlier k kn).completedInitiate
  obtain ⟨parent,installed,root,stage,prior,⟨absorption⟩,normal | corePeer | ⟨present,offCore⟩⟩ :=
    settled_installation_has_logical_parent_or_prior_join run distinct onePort
      event head logical named linked (forest.anti (completed_join_graph_le_branch W run n))
  all_goals refine ⟨parent,installed,?_⟩
  · exact Or.inl normal
  · exact Or.inr (Or.inl corePeer)
  · have valid : SleepingCore (r.stateAt stage (.inl (W.source root))) :=
      sleeping_core_invariant.stateAt run stage (W.source root)
    have rootName : (r.stateAt stage (.inl (W.source root))).core = some f :=
      (wake_stored_core (s := {r.stateAt stage (.inl (W.source root)) with inbox := absorption.tail})
        valid absorption.wokenCore).1
    obtain ⟨oldCore,oldName,_,toSource,toTarget⟩ := stored_core_in_completed_component W run
      (fun j earlierRoot => linked j (earlierRoot.trans prior)) rootName
    have inGraph (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
      (W.adjacent_iff _ _).mpr ⟨q,rfl,rfl⟩
    have sameEdge : s(W.source oldCore,W.target oldCore) = s(W.source core,W.target core) :=
      distinct (inGraph _) (inGraph _) (by simpa only [← W.correct_weight] using oldName.trans named.symm)
    have sameComponent : (CompletedJoinGraph W r stage).Reachable (W.source root) (W.source core) := by
      rcases Sym2.eq_iff.mp sameEdge with ⟨src,_⟩ | ⟨_,dst⟩
      · exact src ▸ toSource
      · exact dst ▸ toTarget
    have connected := (sameComponent.mono (completed_join_graph_mono W prior.le)).trans logical.attached.symm
    have atRoot := logical.along_component connected
    have different : W.weight root ≠ W.weight core := fun eq => offCore (eq.trans named)
    exact Or.inr (Or.inr ⟨root,stage,prior,⟨absorption⟩,offCore,
      absorption.off_core_reciprocal_has_rank_rise_or_obstruction run distinct onePort
        present prior atRoot different forest earlier⟩)


end DistributedAlgorithms.GHS.Protocol

