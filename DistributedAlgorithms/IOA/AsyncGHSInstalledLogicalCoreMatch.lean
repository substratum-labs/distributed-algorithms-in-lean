import DistributedAlgorithms.IOA.AsyncGHSLogicalParticipationCore
import DistributedAlgorithms.IOA.AsyncGHSCoreSeedRankReflection

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A local core at the active completed rank either identifies the
actual logical core or exposes an earlier named protocol exception. -/
theorem stored_core_at_current_rank_matches_logical_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i name core birth}
    (logical : LogicalParticipationCore W r n i core birth)
    (stored : (r.stateAt n (.inl i)).core = some name)
    (rank : (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    W.weight core = name ∨ CoreRankOriginException W r n name (completedLevels W r n i) := by
  have provenance := stored_core_completed_rank_origin_or_exception run distinct onePort
    (n := n) le_rfl stored forest earlier
  dsimp only at provenance
  rw [rank] at provenance
  rcases provenance with ⟨candidate,stage,named,before,origin,located⟩ | exceptional
  · have witness : LogicalParticipationCore W r n i candidate stage := ⟨before,origin,located⟩
    have same := (logical.unique run forest witness).2
    exact Or.inl ((congrArg W.weight same).trans named)
  · exact Or.inr exceptional

omit [DecidableEq Node] in
/-- An Initiate installation updates local metadata without adding a
completed graph edge. An edge completion would require the same
handler to be processing a Connect. -/
theorem completed_graph_unchanged_at_initiate_installation
    {n i p l f m t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail) :
    CompletedJoinGraph W r (n+1) = CompletedJoinGraph W r n := by
  rcases completed_join_graph_step W (r := r) (n := n) with unchanged | ⟨q,⟨tag,state,rest,service,front,_⟩,_,_⟩
  · exact unchanged
  · have actor : i = W.target q :=
      (PointToPoint.Action.internal.inj (congrArg Prod.fst (Option.some.inj (event.symm.trans service)))).1
    rw [← actor,head] at front
    have impossible := (Prod.mk.inj (List.cons.inj front).1).2
    cases impossible

/-- A handler installing the current logical rank also installs the
active core's name, unless a concrete earlier exception applies.
This is independent of the handler's searching or settled mode. -/
theorem current_rank_initiate_installs_logical_core_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f m t tail core birth}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail)
    (logical : LogicalParticipationCore W r n i core birth)
    (incoming : l = completedLevels W r n i)
    (forest : (BranchGraph W (r.stateAt (n+1))).IsAcyclic)
    (earlier : ∀ k < n+1, BoundaryCertificate W r k) :
    W.weight core = f ∨ CoreRankOriginException W r (n+1) f l := by
  have unchanged := completed_graph_unchanged_at_initiate_installation (W := W) event head
  have sameRank : completedLevels W r (n+1) i = completedLevels W r n i :=
    congrFun (completedLevels_at_unchanged_graph W unchanged) i
  have after : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
  have effect := service_head_effect run.2 event head
  have tag : (r.stateAt (n+1) (.inl i)).core = some f := by rw [after,effect,dispatch_initiate_stores_core]
  have level : (r.stateAt (n+1) (.inl i)).level = completedLevels W r (n+1) i := by
    rw [after,effect,dispatch_initiate_sets_level,sameRank,incoming]
  have answer := stored_core_at_current_rank_matches_logical_or_exception run distinct onePort
    ((logical_participation_core_at_unchanged_graph unchanged).mpr logical) tag level forest earlier
  rw [sameRank,← incoming] at answer
  exact answer


end DistributedAlgorithms.GHS.Protocol

