import DistributedAlgorithms.IOA.AsyncGHSSearchingReciprocalParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- In the searching case, a strictly absorbed reciprocal reply requires
rank growth after the first completion or an older routing obstruction. -/
theorem SearchingWaveRoot.off_core_reciprocal_has_rank_rise_or_obstruction
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e stage a level f core birth last}
    (root : SearchingWaveRoot W r e stage level f last)
    (different : W.weight e ≠ f)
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
  obtain ⟨h,prior,first,fresh,tag,k,d,u,_,_,_,_,kd,ds,_,_,connect,_,_,_,actualHigher⟩ :=
    root.old_off_core_has_reciprocal_first_completion run onePort different present
  have stageForest := forest.anti (branch_graph_mono W run.2 before.le)
  have certs : ∀ j < stage, BoundaryCertificate W r j :=
    fun j earlierStage => earlier j (earlierStage.trans before)
  obtain ⟨_,_,_,donorTag⟩ := reciprocal_send_tag_at_first_completion run distinct onePort
    connect (kd.trans ds) first prior fresh stageForest certs
  refine ⟨h,prior,first,fresh,?_⟩
  rcases lt_trichotomy (completedLevels W r h (W.source e)) (completedLevels W r h (W.target e)) with
    lower | equal | higher
  · have firstRank : completedLevels W r (h+1) (W.source e) = tag := by
      rw [completedLevels_at_fresh_join W first fresh]
      unfold joinedLevels joinedLevel
      rw [ite_eq_left (Or.inl (SimpleGraph.Reachable.refl _)),
        ite_eq_right lower.ne,max_eq_right lower.le,donorTag]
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
    obtain ⟨cert⟩ := certified_first_physical_connect run distinct onePort prior
      first fresh stageForest certs
    obtain ⟨_,j,obstructs,_,_,_,_,exception⟩ :=
      cert.higher_rank_source_has_prior_obstruction run distinct onePort first fresh
        (stageForest.anti (branch_graph_mono W run.2 prior.le))
        (fun index earlierFirst => (certs index (earlierFirst.trans prior)).completedInitiate)
        (fun index earlierFirst => (certs index (earlierFirst.trans_lt prior)).counts)
        ((certs h prior).upper (W.target e)) higher
    exact ⟨cert,j,obstructs,exception⟩


end DistributedAlgorithms.GHS.Protocol

