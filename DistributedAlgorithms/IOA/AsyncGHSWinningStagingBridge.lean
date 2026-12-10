import DistributedAlgorithms.IOA.AsyncGHSWinningRoutePendingCertificate

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Bridges `earliest_unsupported_staging_has_certified_pending_exits` directly
to `WinningConnectAt.route_stays_or_has_certified_pending_exit`: at the
earliest unsupported staging boundary `a < n`, one of three cases holds:
(1) `tag < completedLevels W r a (W.source e)` (rank lag),
(2) `e` crosses the completed cut at `a` (`¬ Reachable (W.source e) (W.target e)`),
    there is a strictly lighter completed-cut exit `q`, and the winning route
    exposes `root, k ≤ a`, `WinningParentReportAt r root k`, the candidate-weight
    bound or `ChangeRootWeightObstruction`, and either same-component reachability
    `(CompletedJoinGraph W r a).Reachable (W.source e) root` or a certified
    `PendingJoin` completed-cut exit `p` from `W.source e`, or
(3) `e` is already connected in `CompletedJoinGraph W r a` and
    `¬ (BranchGraph W (r.stateAt (a+1))).IsAcyclic`. -/
theorem earliest_unsupported_staging_has_lag_winning_route_or_cycle [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n : Nat} {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (bounded : ∀ j < n, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v)
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ∃ a < n, ∃ e tag, FreshConnectStaging W r e tag a ∧
      ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))) :
    ∃ a < n, (∃ e tag, FreshConnectStaging W r e tag a ∧
      WinningConnectAt W r e a ∧ (r.stateAt a (.inl (W.source e))).level = tag ∧
      (tag < completedLevels W r a (W.source e) ∨
        (¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
          (∃ q, (CompletedJoinGraph W r a).Reachable (W.source e) (W.source q) ∧
            ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target q) ∧ W.weight q < W.weight e) ∧
          ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
            (candidateWeight (r.stateAt a (.inl (W.source e))).bestWeight ≤
              candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
              ChangeRootWeightObstruction W.toLinks r a a) ∧
            ((CompletedJoinGraph W r a).Reachable (W.source e) root ∨
              ∃ p, PendingJoin W.toLinks (r.stateAt a) p ∧
                MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source p) (W.target p) ∧
                (((CompletedJoinGraph W r a).Reachable (W.source e) (W.source p) ∧
                    ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target p) ∧ W.weight p < W.weight e) ∨
                 ((CompletedJoinGraph W r a).Reachable (W.source e) (W.target p) ∧
                    ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.source p))))) ∨
        ((CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) ∧
          ¬ (BranchGraph W (r.stateAt (a+1))).IsAcyclic))) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      (∀ k < a, ∀ e, JoinCompletedAt W.toLinks r e k →
        ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
        CompletedJoinCertificate W r k e) ∧
      (∀ b ≤ a, ∀ p, PendingJoin W.toLinks (r.stateAt b) p →
        ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p)) ∧
      (∀ b ≤ a, ∀ p tag t, r.events.get? b = some (.send p (.connect tag),t) →
        ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p) ∧
          tag = completedLevels W r b (W.source p)) := by
  obtain ⟨a,an,⟨e,tag,staging,winner,lev,cases⟩,
    inTree,certs,pendingCerts,sendCerts⟩ :=
    earliest_unsupported_staging_has_certified_pending_exits run minimum distinct onePort
      bounded linked failure
  refine ⟨a,an,⟨e,tag,staging,winner,lev,?_⟩,inTree,certs,pendingCerts,sendCerts⟩
  rcases cases with lag | lighter | cycle
  · exact Or.inl lag
  · by_cases crossing : ¬ (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e)
    · exact Or.inr (Or.inl ⟨crossing,lighter,
        winner.route_stays_or_has_certified_pending_exit run distinct onePort crossing
          (fun p pend fresh => pendingCerts a le_rfl p pend fresh)⟩)
    · have connected : (CompletedJoinGraph W r a).Reachable (W.source e) (W.target e) :=
        not_not.mp crossing
      exact Or.inr (Or.inr ⟨connected,fun forest => staging.crosses_completed_cut run forest connected⟩)
  · exact Or.inr (Or.inr cycle)


end DistributedAlgorithms.GHS.Protocol

