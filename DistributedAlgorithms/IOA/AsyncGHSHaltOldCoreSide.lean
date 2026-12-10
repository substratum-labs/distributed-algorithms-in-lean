import DistributedAlgorithms.IOA.AsyncGHSHaltPeerHistory

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If a relay uses a logical core before a new core birth, the old
core lies entirely on the relaying endpoint's side of the earlier
cut. Neither of its endpoints was then in the other component. -/
theorem CompletedRankOrigin.prebirth_core_stays_on_source_side
    (run : r.IsExecution (network W.toLinks))
    {p birth level j core oldBirth}
    (origin : CompletedRankOrigin W r p birth level)
    (old : LogicalParticipationCore W r j (W.source p) core oldBirth)
    (before : j < birth)
    (forest : (BranchGraph W (r.stateAt birth)).IsAcyclic) :
    (CompletedJoinGraph W r birth).Reachable (W.source p) (W.source core) ∧
    (CompletedJoinGraph W r birth).Reachable (W.source p) (W.target core) ∧
    ¬ (CompletedJoinGraph W r birth).Reachable (W.target p) (W.source core) ∧
    ¬ (CompletedJoinGraph W r birth).Reachable (W.target p) (W.target core) := by
  have separates := first_completed_join_connects_distinct_components W run
    origin.completed origin.fresh forest
  have mono := completed_join_graph_mono W (r := r) before.le
  have source := old.attached.mono mono
  have target := source.trans ((old.origin.edge_after old.earlier).reachable.mono mono)
  exact ⟨source,target,fun across => separates (source.trans across.symm),
    fun across => separates (target.trans across.symm)⟩


end DistributedAlgorithms.GHS.Protocol

