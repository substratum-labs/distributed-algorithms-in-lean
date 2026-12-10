import DistributedAlgorithms.IOA.AsyncGHSHaltFrontierRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If a halt remains incomplete at an aligned, unmarked observation,
the peer is behind or a parent exposes an older exception, or a
single lightest exit has both an exact late attachment and a physical
uncovered link of the Reports. No independent alignment in the
middle of either Report path is required. -/
theorem HaltReportTrace.aligned_incomplete_halt_has_exact_late_join_and_frontier
    (run : r.IsExecution (network W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n} (trace : HaltReportTrace W r i h)
    (observed : h ≤ n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (aligned : (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (unmarked : ∀ q, (CompletedJoinGraph W r n).Reachable i (W.source q) →
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) →
      ¬ HasBranch (r.stateAt n) (W.source q) q)
    (incomplete : ¬ (CompletedJoinGraph W r n).Preconnected) :
    trace.peerInstall.HasRankLag h ∨
      trace.localInstall.HasExceptionInHistory ∨ trace.peerInstall.HasExceptionInHistory ∨
      ∃ q j e, min trace.localInstall.installation trace.peerInstall.installation ≤ j ∧ j < n ∧
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source q) (W.target q) ∧
        (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
        JoinCompletedAt W.toLinks r e j ∧
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
        (∀ k ≤ j, ¬ (CompletedJoinGraph W r k).Reachable i (W.source q)) ∧
        (W.weight e < W.weight q ∨ j < trace.localInstall.installation) ∧
        ((∃ front : SearchReportFrontier W r n (W.source q) (W.source trace.parent) h,
          front.reportAt < h ∧ front.HasUncoveredCompletion) ∨
        ∃ front : SearchReportFrontier W r n (W.source q)
          (W.source (W.reverse trace.parent)) trace.sendAt,
          front.reportAt ≤ trace.sendAt ∧ front.HasUncoveredCompletion) := by
  have fixed := trace.installed_level_preserved_after_halt run observed
  have upper := (certified h observed).upper i
  have rankAtHalt : completedLevels W r h i = completedLevels W r n i := by
    apply le_antisymm (completedLevels_mono W observed _)
    rw [← aligned,fixed]
    exact upper
  have localAligned := fixed.symm.trans (aligned.trans rankAtHalt.symm)
  have peerSend := (trace.sendBeforeDelivery.trans trace.beforeHalt).le
  have peerUpper := ((certified trace.sendAt (peerSend.trans observed)).upper (W.target trace.parent)).trans
    (completedLevels_mono W peerSend _)
  rcases lt_or_eq_of_le peerUpper with lag | peerAligned
  · have before := (Nat.succ_le_of_lt trace.peerInstall.installedBeforeObservation).trans peerSend
    exact Or.inl (trace.peerInstall.rank_lag_has_physical_history run before
      ((certified _ (before.trans observed)).upper _) (by rwa [W.source_reverse]))
  have haltForest := forest.anti (branch_graph_mono W run.2 observed)
  have certAtHalt k (kh : k ≤ h) := certified k (kh.trans observed)
  rcases trace.aligned_halt_searches_on_both_sides_or_has_exception run distinct onePort
      haltForest certAtHalt localAligned peerAligned with ⟨left,right⟩ | localException | peerException
  swap
  · exact Or.inr (Or.inl localException)
  swap
  · exact Or.inr (Or.inr (Or.inl peerException))
  have late := trace.unmarked_incomplete_halt_with_two_searches_has_late_minimum_exit run
    networkConnected distinct onePort left right observed haltForest (fun k kh => certAtHalt k kh.le)
    unmarked incomplete
  obtain ⟨q,j,e,after,jn,exit,within,joined,fresh,notBefore,bound⟩ :=
    trace.late_minimum_exit_is_lighter_or_attached_before_local_installation run distinct onePort
      late forest certified observed aligned
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (certAtHalt k kh.le).completedInitiate
  have atHalt := completed_join_graph_mono W trace.localInstall.installedBeforeObservation.le
    (trace.localInstall.completed_parent_link linked)
  rw [trace.owner] at atHalt
  have now := (completed_join_graph_mono W observed atHalt).reachable
  have peerAtObservation := peerAligned.trans
    ((completedLevels_eq_of_reachable W atHalt.reachable).symm.trans
      (rankAtHalt.trans (completedLevels_eq_of_reachable W now)))
  have uncovered := trace.aligned_unmarked_exit_has_uncovered_completion run distinct onePort
    left right observed forest certified aligned peerAtObservation within exit.2.1
    (unmarked q within (fun reaches => exit.2.1 (within.symm.trans reaches)))
  exact Or.inr (Or.inr (Or.inr ⟨q,j,e,after,jn,exit,within,joined,fresh,notBefore,bound,uncovered⟩))


end DistributedAlgorithms.GHS.Protocol

