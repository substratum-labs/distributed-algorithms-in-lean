import DistributedAlgorithms.IOA.AsyncGHSChangeRootComponent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- A physical Report certifies connectivity across its parent edge
at its sending state, independently of its numerical payload. -/
theorem report_send_connects_branch_endpoints
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {a e value t}
    (sent : r.events.get? a = some (.send (W.reverse e) (.report value),t)) :
    (BranchGraph W (r.stateAt a)).Reachable (W.source e) (W.target e) := by
  have parent := sent_report_uses_parent run sent
  have path := parent_is_branch_reachable W run parent
  simpa only [W.target_reverse,W.source_reverse] using path

/-- A saved best hop leaving the currently marked Branch component
comes from an actual Accept exchange on that port. A saved Report
on the same port would already put both endpoints in the component. -/
theorem outgoing_best_hop_has_exact_accept
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e}
    (best : (r.stateAt n (.inl (W.source e))).bestHop = some e)
    (outside : ¬ (BranchGraph W (r.stateAt n)).Reachable (W.source e) (W.target e)) :
    ∃ j < n, Nonempty (AcceptExchange W.toLinks r j (W.source e) e) ∧
      (r.stateAt n (.inl (W.source e))).bestWeight = some (W.weight e) := by
  rcases best_hop_has_exact_probe_or_peer_snapshot run best with accepted |
    ⟨a,earlier,v,t,sent,_,_⟩
  · exact accepted
  · have atSend := report_send_connects_branch_endpoints W run sent
    exact (outside (atSend.mono (branch_graph_mono W run.2 earlier.le))).elim

/-- A selected non-wake port that is absent from the acyclic Branch
graph just before selection leaves that component, and its stored
weight comes from an actual Accept for the selected port. -/
theorem sent_connect_has_wake_opposite_mark_or_outgoing_accept
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {n e l t} (sent : r.events.get? n = some (.send e (.connect l),t))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ j < n,
      (WakeConnect (W.incident (W.source e)) W.weight (r.stateAt j (.inl (W.source e))) e l ∨
        (∃ root k, k ≤ j ∧ WinningParentReportAt r root k ∧
          (BranchGraph W (r.stateAt j)).Reachable root (W.source e) ∧
          (HasBranch (r.stateAt j) (W.target e) (W.reverse e) ∨
           (¬ (BranchGraph W (r.stateAt j)).Reachable root (W.target e) ∧
            ∃ a < j, Nonempty (AcceptExchange W.toLinks r a (W.source e) e) ∧
              (r.stateAt j (.inl (W.source e))).bestWeight = some (W.weight e))))) := by
  obtain ⟨j,before,woke | ⟨best,root,k,prior,winner,inside,opposite | outside⟩⟩ :=
    sent_connect_has_wake_opposite_mark_or_leaves_winning_component W run onePort sent forest
  · exact ⟨j,before,Or.inl woke⟩
  · exact ⟨j,before,Or.inr ⟨root,k,prior,winner,inside,Or.inl opposite⟩⟩
  · have leavesFromSource := fun path => outside (inside.trans path)
    exact ⟨j,before,Or.inr ⟨root,k,prior,winner,inside,Or.inr
      ⟨outside,outgoing_best_hop_has_exact_accept W run best leavesFromSource⟩⟩⟩


end DistributedAlgorithms.GHS.Protocol

