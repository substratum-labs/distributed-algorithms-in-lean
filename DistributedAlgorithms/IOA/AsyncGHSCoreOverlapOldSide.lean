import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapDescent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A fitted overlap in the recipient's old fragment cannot use
either endpoint in the donor's old fragment at a later fresh join.
The terminal overlap remains separated at every earlier boundary too. -/
theorem prior_fitting_overlap_before_join_stays_out_of_donor
    (run : r.IsExecution (network W.toLinks))
    {e h fitting t}
    (completion : JoinCompletedAt W.toLinks r e h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (left : (CompletedJoinGraph W r h).Reachable (W.target e) (W.source fitting))
    (right : (CompletedJoinGraph W r h).Reachable (W.target e) (W.target fitting))
    (before : t ≤ h) :
    ¬ (CompletedJoinGraph W r t).Reachable (W.source e) (W.source fitting) ∧
      ¬ (CompletedJoinGraph W r t).Reachable (W.source e) (W.target fitting) := by
  have separate := first_completed_join_connects_distinct_components W run completion fresh forest
  have mono := completed_join_graph_mono W before (r := r)
  exact ⟨fun path => separate ((path.mono mono).trans left.symm),
    fun path => separate ((path.mono mono).trans right.symm)⟩


end DistributedAlgorithms.GHS.Protocol

