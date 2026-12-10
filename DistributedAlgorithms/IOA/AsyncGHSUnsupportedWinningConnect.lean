import DistributedAlgorithms.IOA.AsyncGHSSuccessorJoinCertificate

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A physically sent Connect marks an actual Branch edge. If its
undirected link is not completed and the Branch graph is acyclic,
the endpoints are in different completed components. -/
theorem uncompleted_sent_connect_crosses_completed_cut
    (run : r.IsExecution (network W.toLinks)) {a e tag t}
    (sent : r.events.get? a = some (.send e (.connect tag),t))
    (uncompleted : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) := by
  have edge : (BranchGraph W (r.stateAt a)).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,sent_connect_has_branch run sent⟩
  have enlarged : (CompletedJoinGraph W r a) ⊔ SimpleGraph.edge (W.source e) (W.target e) ≤
      BranchGraph W (r.stateAt a) :=
    sup_le (completed_join_graph_le_branch W run a) ((edge_le_iff (G := BranchGraph W (r.stateAt a))).2
      (Or.inr edge))
  intro together
  have safe := isAcyclic_sup_fromEdgeSet_iff.mp (forest.anti enlarged)
  exact (safe.2 together).elim edge.ne uncompleted

/-- An uncertified completion requires an actual winning-report send
whose level is behind its logical component, or whose completed
component has a strictly lighter exit at the physical send. -/
theorem missing_join_certificate_exposes_lower_tag_or_lighter_exit
    (run : r.IsExecution (network W.toLinks)) {n : Nat}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ∃ j < n, ∃ e, JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      ¬ CompletedJoinCertificate W r j e) :
    ∃ a < n, ∃ e tag t i j, j < a ∧ WinningParentReportAt r i j ∧
      0 < tag ∧ r.events.get? a = some (.send e (.connect tag),t) ∧
      ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
      (tag < completedLevels W r a (W.source e) ∨
        ∃ q, (CompletedJoinGraph W r a).Reachable (W.source e) (W.source q) ∧
          ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target q) ∧
          W.weight q < W.weight e) := by
  obtain ⟨a,an,e,tag,t,positive,sent,uncompleted,unsupported,i,j,ja,report⟩ :=
    missing_join_certificate_requires_unsupported_winning_report_connect run distinct
      onePort bounded forest linked failure
  have priorForest := forest.anti (branch_graph_mono W run.2 an.le)
  have separated := uncompleted_sent_connect_crosses_completed_cut run sent uncompleted priorForest
  refine ⟨a,an,e,tag,t,i,j,ja,report,positive,sent,separated,?_⟩
  have atMost := (sent_connect_advertises_level run sent).trans_le (bounded a an (W.source e))
  rcases atMost.lt_or_eq with lower | same
  · exact Or.inl lower
  · apply Or.inr
    classical
    by_contra! noLighter
    have exit : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.source e) (W.target e) := by
      refine ⟨(W.adjacent_iff ..).2 ⟨e,rfl,rfl⟩,separated,?_⟩
      intro x y left right adj
      obtain ⟨q,source,target⟩ := (W.adjacent_iff ..).1 adj
      have balance := noLighter q (source ▸ left) (target ▸ right)
      rwa [W.correct_weight,W.correct_weight,source,target] at balance
    exact unsupported ⟨exit,same⟩


end DistributedAlgorithms.GHS.Protocol

