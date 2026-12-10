import DistributedAlgorithms.IOA.AsyncGHSCoreExceptionObstruction
import DistributedAlgorithms.IOA.AsyncGHSUpperFailureInstallation
import DistributedAlgorithms.IOA.AsyncGHSReciprocalRankRiseCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A certified-prefix upper-bound failure reduces to an earlier
installed-level drop, an actual Connect with a prior routing
obstruction, or a first completed-rank increase on the older
off-core reciprocal wave. -/
theorem certified_prefix_rank_upper_failure_has_physical_history
    [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (earlier : ∀ k < n+1, BoundaryCertificate W r k)
    (excess : completedLevels W r (n+1) i < (r.stateAt (n+1) (.inl i)).level) :
    (∃ z < n, ∃ x, (r.stateAt (z+1) (.inl x)).level < (r.stateAt z (.inl x)).level) ∨
      (∃ p h a stage tag t, stage < a ∧ a < h ∧ h < n ∧
        r.events.get? a = some (.send p (.connect tag),t) ∧
        JoinLevelObstruction W.toLinks r p tag stage h) ∨
      ∃ root h j b, h < j ∧ j < b ∧ b < n ∧
        JoinCompletedAt W.toLinks r root h ∧
        ¬ (CompletedJoinGraph W r h).Adj (W.source root) (W.target root) ∧
        (∀ k, h+1 ≤ k → k ≤ j → completedLevels W r k (W.source root) =
          completedLevels W r (h+1) (W.source root)) ∧
        completedLevels W r (h+1) (W.source root) < completedLevels W r (j+1) (W.source root) ∧
        ∃ e, JoinCompletedAt W.toLinks r e j ∧
          ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
          ((CompletedJoinGraph W r j).Reachable (W.source e) (W.source root) ∨
            (CompletedJoinGraph W r j).Reachable (W.target e) (W.source root)) := by
  have staging k (kn : k < n) e tag action state atEvent absent queued missing :=
    ((earlier k (kn.trans (Nat.lt_succ_self _))).staging e tag
      ⟨action,state,atEvent,absent,queued,missing⟩).1
  have included : BranchGraph W (r.stateAt n) ≤ T :=
    branch_graph_le_minimum_tree_of_certified_staging run minimum distinct staging
  have forest := minimum.1.2.isAcyclic.anti included
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,drop | ⟨b,_,_,_,_,_,bn,_,_,_,core | reciprocal⟩⟩ :=
    certified_prefix_rank_upper_failure_has_prior_exception run distinct onePort minimum earlier excess
  · exact Or.inl drop
  · have prior := Nat.succ_le_of_lt bn
    have earlierForest := forest.anti (branch_graph_mono W run.2 prior)
    rcases core.prior_drop_or_connect_obstruction run distinct onePort earlierForest
      (fun k kb => earlier k (kb.trans_le (prior.trans (Nat.le_succ n)))) with drop |
      ⟨p,h,a,stage,tag,t,sa,ah,hb,_,sent,obstruction⟩
    · obtain ⟨z,zb,x,low⟩ := drop
      exact Or.inl ⟨z,zb.trans_le prior,x,low⟩
    · exact Or.inr (Or.inl ⟨p,h,a,stage,tag,t,sa,ah,hb.trans_le prior,sent,obstruction⟩)
  · obtain ⟨root,stage,h,hs,sb,_,first,fresh,_,rises | ⟨cert,k,before,obstruction⟩⟩ := reciprocal
    · obtain ⟨j,hj,jb,stable,higher,e,done,missing,meets⟩ :=
        first_completed_rank_rise_has_join (Nat.succ_le_of_lt (hs.trans sb)) rises
      exact Or.inr (Or.inr ⟨root,h,j,b,Nat.lt_of_succ_le hj,jb,bn,first,fresh,stable,higher,
        e,done,missing,meets⟩)
    · exact Or.inr (Or.inl ⟨root,h,cert.sendAt,k,cert.tag,cert.sendState,before,
        cert.beforeDelivery.trans cert.beforeService,(hs.trans sb).trans bn,cert.sent,obstruction⟩)


end DistributedAlgorithms.GHS.Protocol

