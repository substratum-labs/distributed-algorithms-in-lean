import DistributedAlgorithms.IOA.AsyncGHSReportAggregation

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- In the winning branch of a parent Report service, the local
candidate beats the candidate at the peer's actual sending state.
This comparison does not add the peer's value to the local store. -/
theorem winning_parent_report_has_peer_snapshot {G : Links Node Port}
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {m root p value t tail}
    (event : r.events.get? m = some (.internal root (),t))
    (head : (r.stateAt m (.inl root)).inbox = (p,.report value) :: tail)
    (parent : (r.stateAt m (.inl root)).parent = some p)
    (ready : (r.stateAt m (.inl root)).phase ≠ .searching)
    (wins : improves (r.stateAt m (.inl root)).bestWeight value = true) :
    (t (.inl root)) = followBest {r.stateAt m (.inl root) with inbox := tail} ∧
      ∃ a d u v, a < d ∧ d < m ∧
        r.events.get? a = some (.send (G.reverse p) (.report value),u) ∧
        r.events.get? d = some (.receive (G.reverse p) (.report value),v) ∧
        candidateWeight (r.stateAt m (.inl root)).bestWeight <
          candidateWeight (r.stateAt a (.inl (G.target p))).bestWeight := by
  refine ⟨?_,?_⟩
  · rw [service_head_effect run.2 event head]
    simp [dispatch,receiveReport,parent,ready,wins]
    rfl
  · obtain ⟨_,a,d,u,v,sentBefore,deliveredBefore,sent,delivered,weights,_,_,_,_⟩ :=
      buffered_report_has_sender_snapshot run (head ▸ List.mem_cons_self ..)
    refine ⟨a,d,u,v,sentBefore,deliveredBefore,sent,delivered,?_⟩
    rw [weights]
    exact (improves_iff_lt ..).mp wins

/-- Once the winning local candidate has a cut-crossing physical
edge, contributions may be split between the winning endpoint and
the peer's Report send snapshot. The parent Report comparison
supplies the missing cross-core numerical inequality. -/
theorem winning_candidate_is_lightest_with_two_sided_coverage
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {m a root e p value u}
    (sent : r.events.get? a = some (.send (W.reverse p) (.report value),u))
    (wins : improves (r.stateAt m (.inl root)).bestWeight value = true)
    (stored : (r.stateAt m (.inl root)).bestWeight = some (W.weight e))
    (sourceInside : (BranchGraph W (r.stateAt m)).Reachable root (W.source e))
    (targetOutside : ¬ (BranchGraph W (r.stateAt m)).Reachable root (W.target e))
    (covered : ∀ x, (BranchGraph W (r.stateAt m)).Reachable root x →
      (∃ q, W.source q = x ∧ ¬ (BranchGraph W (r.stateAt m)).Reachable root (W.target q)) →
      ∃ n p', ∃ _exchange : AcceptExchange W.toLinks r n x p',
        n ≤ m ∧ (ReportContribution W.toLinks r (W.weight p') root m ∨
          ReportContribution W.toLinks r (W.weight p') (W.target p) a)) :
    ∃ cut : Set Node, W.source e ∈ cut ∧ W.target e ∉ cut ∧
      W.graph.Adj (W.source e) (W.target e) ∧
      ∀ x y, x ∈ cut → y ∉ cut → W.graph.Adj x y →
        W.edgeWeight s(W.source e,W.target e) ≤ W.edgeWeight s(x,y) := by
  refine candidate_is_lightest_with_boundary_reports W run distinct sourceInside targetOutside ?_
  intro x inside boundary
  obtain ⟨n,q,exchange,earlier,localBound | peerBound⟩ := covered x inside boundary
  · have bound := localBound.minimum_le run
    rw [stored] at bound
    exact ⟨n,q,exchange,earlier,WithTop.coe_le_coe.mp bound⟩
  · have bound := peerBound.minimum_le run
    have weights := (sent_report_has_ready_minimum run sent).1
    rw [W.source_reverse] at weights
    rw [weights] at bound
    have less := (improves_iff_lt ..).mp wins
    rw [stored] at less
    exact ⟨n,q,exchange,earlier,WithTop.coe_le_coe.mp (less.le.trans bound)⟩


end DistributedAlgorithms.GHS.Protocol

