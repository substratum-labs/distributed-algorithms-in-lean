import DistributedAlgorithms.IOA.AsyncGHSCertifiedCompletedJoins

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Fintype Node]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- Every physical Connect sent before a certified boundary belongs
to the minimum tree. A send on an already completed link is covered
by the completed history; a pending send is covered by its old cut. -/
theorem earlier_certified_connect_in_minimum_tree {n a e tag u T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (history : MergeAbsorbHistory W.graph W.edgeWeight (CompletedJoinGraph W r n)
      (completedLevels W r n))
    (selected : ∀ b < n, ∀ p l t, r.events.get? b = some (.send p (.connect l),t) →
      ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p))
    (before : a < n) (sent : r.events.get? a = some (.send e (.connect tag),u)) :
    T.Adj (W.source e) (W.target e) := by
  classical
  by_cases done : (CompletedJoinGraph W r a).Adj (W.source e) (W.target e)
  · exact history.le_minimumTree minimum distinct (completed_join_graph_mono W before.le done)
  · obtain ⟨actual,outside,lightest⟩ := selected a before e tag u sent done
    exact lightest_cut_edge_mem minimum distinct
      {v | (CompletedJoinGraph W r a).Reachable (W.source e) v}
      (Reachable.refl _) outside actual lightest

/-- A Branch mark outside the minimum tree at a certified boundary
can only survive as a staged Connect still awaiting physical send.
Requests on the wire, in the receiving inbox, or already completed
are covered by the minimum tree. -/
theorem branch_outside_minimum_tree_is_unsent
    (run : r.IsExecution (network W.toLinks)) {n e T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (history : MergeAbsorbHistory W.graph W.edgeWeight (CompletedJoinGraph W r n)
      (completedLevels W r n))
    (selected : ∀ b < n, ∀ p l t, r.events.get? b = some (.send p (.connect l),t) →
      ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p))
    (marked : HasBranch (r.stateAt n) (W.source e) e)
    (outside : ¬ T.Adj (W.source e) (W.target e)) :
    ∃ tag, (e,Packet.connect tag) ∈ (r.stateAt n (.inl (W.source e))).outbox := by
  have includes := history.le_minimumTree minimum distinct
  rcases branch_has_pending_or_completed_join run marked with ⟨tag,pending⟩ |
      done | reverse
  · rcases pending with queued | wire | buffered
    · exact ⟨tag,queued⟩
    · obtain ⟨a,an,_,sent⟩ := wire_packet_has_prior_send run wire
      exact (outside (earlier_certified_connect_in_minimum_tree minimum distinct
        history selected an sent)).elim
    · obtain ⟨_,a,an,_,sent,_,_⟩ := inbox_connect_has_level_witness run buffered
      rw [W.reverse_reverse] at sent
      exact (outside (earlier_certified_connect_in_minimum_tree minimum distinct
        history selected an sent)).elim
  · exact (outside (includes (Or.inl ⟨e,rfl,rfl,done⟩))).elim
  · exact (outside (includes (Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,reverse⟩))).elim


end DistributedAlgorithms.GHS.Protocol

