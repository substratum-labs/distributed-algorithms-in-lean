import DistributedAlgorithms.IOA.AsyncGHSSettledQuietMasterV5

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If both endpoints of `core` physically send `Report (some wt)` (at `s` on
`core` and at `a_tgt` on `W.reverse core`), then under distinct undirected edge
weights (`distinct`) and unique directed ports (`onePort`), tracing each finite
`bestWeight` via `sent_report_has_ready_minimum` and
`finite_best_weight_traces_to_accepted_probe` yields two `AcceptExchange`
witnesses on the **same undirected edge**: either the exact same directed port
`p1 = p2` (`x1 = x2`) or opposite directions `p2 = W.reverse p1` of one
undirected edge. -/
theorem reciprocal_equal_finite_reports_share_accepted_edge
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {core s a_tgt wt z z_tgt}
    (sent1 : r.events.get? s = some (.send core (.report (some wt)), z))
    (sent2 : r.events.get? a_tgt = some (.send (W.reverse core) (.report (some wt)), z_tgt)) :
    ∃ j1 < s, ∃ j2 < a_tgt, ∃ p1 p2,
      W.weight p1 = wt ∧ W.weight p2 = wt ∧
      Nonempty (AcceptExchange W.toLinks r j1 (W.source p1) p1) ∧
      Nonempty (AcceptExchange W.toLinks r j2 (W.source p2) p2) ∧
      (BranchGraph W (r.stateAt s)).Reachable (W.source core) (W.source p1) ∧
      (BranchGraph W (r.stateAt a_tgt)).Reachable (W.target core) (W.source p2) ∧
      (p1 = p2 ∨ p2 = W.reverse p1) := by
  have bw1 : (r.stateAt s (.inl (W.source core))).bestWeight = some wt :=
    (sent_report_has_ready_minimum run sent1).1
  have bw2 : (r.stateAt a_tgt (.inl (W.target core))).bestWeight = some wt := by
    have h := (sent_report_has_ready_minimum run sent2).1
    have hsrc : W.toLinks.source (W.reverse core) = W.target core := W.source_reverse core
    rwa [hsrc] at h
  obtain ⟨j1, j1Lt, x1, p1, _, _, _, head1, wt1, acc1, reach1⟩ :=
    finite_best_weight_traces_to_accepted_probe W run bw1
  obtain ⟨j2, j2Lt, x2, p2, _, _, _, head2, wt2, acc2, reach2⟩ :=
    finite_best_weight_traces_to_accepted_probe W run bw2
  have src1 : W.source p1 = x1 := (inbox_packet_has_receive run j1 (head1 ▸ List.mem_cons_self ..)).1
  have src2 : W.source p2 = x2 := (inbox_packet_has_receive run j2 (head2 ▸ List.mem_cons_self ..)).1
  subst src1
  subst src2
  have adj1 : W.graph.Adj (W.source p1) (W.target p1) := (W.adjacent_iff ..).2 ⟨p1, rfl, rfl⟩
  have adj2 : W.graph.Adj (W.source p2) (W.target p2) := (W.adjacent_iff ..).2 ⟨p2, rfl, rfl⟩
  have edgeEq : s(W.source p1, W.target p1) = s(W.source p2, W.target p2) := by
    apply distinct adj1 adj2
    rw [← W.correct_weight p1, ← W.correct_weight p2, wt1, wt2]
  have portRel : p1 = p2 ∨ p2 = W.reverse p1 := by
    rcases Sym2.eq_iff.mp edgeEq with ⟨hS, hT⟩ | ⟨hS, hT⟩
    · exact Or.inl (onePort hS hT)
    · refine Or.inr (onePort ?_ ?_)
      · rw [W.source_reverse]; exact hT.symm
      · rw [W.target_reverse]; exact hS.symm
  exact ⟨j1, j1Lt, j2, j2Lt, p1, p2, wt1, wt2, acc1, acc2, reach1, reach2, portRel⟩


end DistributedAlgorithms.GHS.Protocol

