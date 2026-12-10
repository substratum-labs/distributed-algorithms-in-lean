import DistributedAlgorithms.IOA.AsyncGHSSettledQuietEarlyReportDebit
import DistributedAlgorithms.IOA.AsyncGHSRoutingProbeCount

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem buffered_report_port_is_branch
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n i p value} (buffered : (p, Packet.report value) ∈ (r.stateAt n (.inl i)).inbox)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) :
    (r.stateAt n (.inl i)).status p = .branch := by
  obtain ⟨owner, a, d, j, b, mode, core, s, t, u, v, bj, ja, ad, dn, _, _, _, _, sent, _, _⟩ :=
    buffered_report_traces_to_parent_initiate run buffered
  have prior := bj.trans (ja.trans (ad.trans dn))
  have completed := completed_join_graph_mono W prior.le (linked b prior _ _ _ _ _ sent)
  have marked := (completed_link_marks_both_ends run distinct onePort completed forest linked).1
  change (r.stateAt n (.inl (W.source p))).status p = .branch at marked
  have here : W.source p = i := owner
  rwa [here] at marked

/-- Whenever a process `x` holds `bestHop = some q ∧ status q = .rejected` at
step `n` under an acyclic branch forest, completed-link `Initiate` prefix, and
accurate probe-message counts, tracing back to the earliest transition into
that state rules out `RejectedBestCause.report` (since buffered reports arrive
on `.branch` ports) and isolates a same-core `Test` service at `k < n` on `q`
that rejected an idle `.basic` `bestHop = some q`, preceded by an actual
`AcceptExchange` on `q` at `a0 < k`. -/
theorem rejected_best_hop_has_accept_and_same_core_test
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (n : Nat) {x q}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (best : (r.stateAt n (.inl x)).bestHop = some q)
    (rejected : (r.stateAt n (.inl x)).status q = .rejected) :
    ∃ k < n, ∃ a0 < k, ∃ l f t tail,
      Nonempty (AcceptExchange W.toLinks r a0 x q) ∧
      r.events.get? k = some (.internal x (), t) ∧
      (r.stateAt k (.inl x)).inbox = (q, .test l f) :: tail ∧
      (r.stateAt k (.inl x)).bestHop = some q ∧
      (r.stateAt k (.inl x)).status q = .basic ∧
      (r.stateAt k (.inl x)).testing = none ∧
      l ≤ (wake (W.incident x) W.weight {r.stateAt k (.inl x) with inbox := tail}).level ∧
      f = (wake (W.incident x) W.weight {r.stateAt k (.inl x) with inbox := tail}).core := by
  induction n with
  | zero =>
    have initialized : r.start (.inl x) = initial := run.1 (.inl x)
    simp [Path.stateAt, initialized, initial] at best
  | succ m ih =>
    have earlierCounts k (km : k < m) := counts k (km.trans (Nat.lt_succ_self m))
    have earlierForest : (BranchGraph W (r.stateAt m)).IsAcyclic :=
      forest.anti (branch_graph_mono W run.2 (Nat.le_succ m))
    have earlierLinked : InitiatesUseCompletedLinks W r m :=
      fun k km => linked k (km.trans (Nat.lt_succ_self m))
    cases event : r.events.get? m with
    | none =>
      simp only [Path.stateAt, event] at best rejected
      obtain ⟨k, km, a0, a0k, l, f, t, tail, acc, evK, headK, bK, basK, qK, lLe, fEq⟩ :=
        ih earlierForest earlierLinked earlierCounts best rejected
      exact ⟨k, km.trans (Nat.lt_succ_self m), a0, a0k, l, f, t, tail, acc, evK, headK, bK, basK, qK, lLe, fEq⟩
    | some hit =>
      obtain ⟨a, t⟩ := hit
      have next : r.stateAt (m + 1) = t := by simp only [Path.stateAt, event]
      rw [next] at best rejected
      by_cases prior : (r.stateAt m (.inl x)).bestHop = some q ∧
          (r.stateAt m (.inl x)).status q = .rejected
      · obtain ⟨k, km, a0, a0k, l, f, t', tail, acc, evK, headK, bK, basK, qK, lLe, fEq⟩ :=
          ih earlierForest earlierLinked earlierCounts prior.1 prior.2
        exact ⟨k, km.trans (Nat.lt_succ_self m), a0, a0k, l, f, t', tail, acc, evK, headK, bK, basK, qK, lLe, fEq⟩
      · have safe hop bad := prior ⟨hop, bad⟩
        have quiet := best_basic_quiet_from_prefix_count run m earlierCounts x
        obtain ⟨p, packet, tail, actEq, head, same, cause⟩ := rejected_best_hop_has_trigger_on_port
          run event safe quiet (counts m (Nat.lt_succ_self m)) best rejected
        subst actEq
        subst same
        cases cause with
        | test bM basM qM lLe fEq =>
          obtain ⟨a0, a0LtM, _, _, _, _, _, acc, _⟩ :=
            basic_best_has_accept run m bM basM
          exact ⟨m, Nat.lt_succ_self m, a0, a0LtM, _, _, t, tail, acc, event, head,
            bM, basM, qM, lLe, fEq⟩
        | report bad _ _ =>
          have branch := buffered_report_port_is_branch run distinct onePort
            (head ▸ List.mem_cons_self ..) earlierForest earlierLinked
          have clash : Status.branch = Status.rejected := branch.symm.trans bad
          cases clash


end DistributedAlgorithms.GHS.Protocol

