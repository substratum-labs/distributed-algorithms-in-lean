import DistributedAlgorithms.IOA.AsyncGHSReciprocalRankRiseEvent
import DistributedAlgorithms.IOA.AsyncGHSInitialCompletedSideCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A new completed link that touches an earlier bridge's component
lies entirely on one side of that bridge. This identifies the side
of a later rank-changing join even if it joins new vertices. -/
theorem fresh_join_after_old_edge_stays_on_one_side {oldPort joining j}
    (old : (CompletedJoinGraph W r j).Adj (W.source oldPort) (W.target oldPort))
    (complete : JoinCompletedAt W.toLinks r joining j)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source joining) (W.target joining))
    (meets : (CompletedJoinGraph W r j).Reachable (W.source joining) (W.source oldPort) ∨
      (CompletedJoinGraph W r j).Reachable (W.target joining) (W.source oldPort))
    (forest : (CompletedJoinGraph W r (j+1)).IsAcyclic) :
    let H := CompletedJoinGraph W r (j+1)
    let cut := H.deleteEdges {s(W.source oldPort,W.target oldPort)}
    (cut.Reachable (W.source oldPort) (W.source joining) ∧ cut.Reachable (W.source oldPort) (W.target joining)) ∨
      (cut.Reachable (W.target oldPort) (W.source joining) ∧ cut.Reachable (W.target oldPort) (W.target joining)) := by
  let H := CompletedJoinGraph W r (j+1)
  let cut := H.deleteEdges {s(W.source oldPort,W.target oldPort)}
  have mono := completed_join_graph_mono (r := r) W (Nat.le_succ j)
  have edge : H.Adj (W.source joining) (W.target joining) :=
    Or.inl ⟨joining,rfl,rfl,j,Nat.lt_succ_self _,complete⟩
  have kept : cut.Adj (W.source joining) (W.target joining) := by
    refine deleteEdges_adj.mpr ⟨edge,?_⟩
    intro removed
    have same := Set.mem_singleton_iff.mp removed
    exact fresh ((mem_edgeSet _).1 (same.symm ▸ (mem_edgeSet _).2 old))
  have attached : H.Reachable (W.source oldPort) (W.source joining) := by
    rcases meets with atSource | atTarget
    · exact (atSource.mono mono).symm
    · exact (atTarget.mono mono).symm.trans edge.symm.reachable
  rcases completed_parent_cut_sides forest (mono old) attached with left | right
  · exact Or.inl ⟨left,left.trans kept.reachable⟩
  · exact Or.inr ⟨right,right.trans kept.reachable⟩

/-- The later rank-changing completion for a previously completed
off-core absorption has a definite side relative to the original
reciprocal link. The older obstruction alternative is retained. -/
theorem SettledAbsorption.off_core_rank_rise_locates_completed_side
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
      ((∃ j, h < j ∧ j < a ∧
        (∀ k, h+1 ≤ k → k ≤ j → completedLevels W r k (W.source e) = completedLevels W r (h+1) (W.source e)) ∧
        completedLevels W r (h+1) (W.source e) < completedLevels W r (j+1) (W.source e) ∧
        ∃ q, JoinCompletedAt W.toLinks r q j ∧
          ¬ (CompletedJoinGraph W r j).Adj (W.source q) (W.target q) ∧
          let cut := (CompletedJoinGraph W r (j+1)).deleteEdges {s(W.source e,W.target e)}
          (cut.Reachable (W.source e) (W.source q) ∧ cut.Reachable (W.source e) (W.target q)) ∨
            (cut.Reachable (W.target e) (W.source q) ∧ cut.Reachable (W.target e) (W.target q))) ∨
        ∃ cert : CertifiedOverlapConnect W r e h, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r e cert.tag j h) := by
  obtain ⟨h,prior,completed,fresh,rise | obstruction⟩ :=
    root.off_core_reciprocal_has_later_join_or_obstruction run distinct onePort
      present before logical offCore forest earlier
  · obtain ⟨j,hj,ja,stable,raised,q,joined,notYet,meets⟩ := rise
    have old : (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,h,hj,completed⟩
    have tree := (forest.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt ja))).anti
      (completed_join_graph_le_branch W run (j+1))
    exact ⟨h,prior,completed,fresh,Or.inl ⟨j,hj,ja,stable,raised,q,joined,notYet,
      fresh_join_after_old_edge_stays_on_one_side old joined notYet meets tree⟩⟩
  · exact ⟨h,prior,completed,fresh,Or.inr obstruction⟩


end DistributedAlgorithms.GHS.Protocol

