import DistributedAlgorithms.IOA.AsyncGHSHaltAlignedCompletePath

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Both aligned searching Reports account for the exits of every
member of the later completed component, even for a path that only
became completed after the comparison's initial anchor. -/
theorem HaltReportTrace.aligned_two_searches_cover_later_exits
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n q} (trace : HaltReportTrace W r i h)
    (leftSearching : trace.localInstall.mode = .searching)
    (rightSearching : trace.peerInstall.mode = .searching)
    (observed : h ≤ n) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (localAligned : (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (peerAligned : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level =
      completedLevels W r n (W.target trace.parent))
    (within : (CompletedJoinGraph W r n).Reachable i (W.source q))
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt n) q := by
  have completeForest := forest.anti (completed_join_graph_le_branch W run n)
  have edge := completed_join_graph_mono W
    (trace.localInstall.installedBeforeObservation.le.trans observed)
    (trace.localInstall.completed_parent_link
      (fun k kh => (certified k (kh.le.trans observed)).completedInitiate))
  have fromSource : (CompletedJoinGraph W r n).Reachable (W.source trace.parent) (W.source q) := by
    rwa [trace.owner]
  rcases completed_parent_cut_sides completeForest edge fromSource with leftSide | rightSide
  · obtain ⟨b,bh,prior,t,sent,returned⟩ :=
      trace.searching_epoch_sent_own_infinity_report run leftSearching
    let snapshot : SearchingReportSnapshot W r trace.parent b (W.source trace.parent) h :=
      ⟨none,t,sent,trace.localInstall.restrict run bh.le prior,leftSearching,returned⟩
    have path := CompletedSearchPath.of_reachable_without_parent completeForest edge leftSide
    have stable : NoInstallation r (W.source trace.parent) b h :=
      fun j bj jh => trace.localInstall.epoch j (prior.trans_le bj) jh
    have rank := (metadata_preserved_without_installation run bh.le stable).2.1
    rw [trace.owner] at rank
    have fixed := trace.installed_level_preserved_after_halt run observed
    have tag : (r.stateAt b (.inl (W.source trace.parent))).level =
        completedLevels W r n (W.source trace.parent) := by
      rw [trace.owner]
      exact rank.symm.trans (fixed.symm.trans localAligned)
    have empty : (r.stateAt h (.inl (W.source trace.parent))).bestWeight = none := by
      rw [trace.owner]
      exact trace.noCandidate
    exact snapshot.aligned_empty_completed_path_has_pending_exit run distinct onePort
      path tag observed forest certified empty rfl crossing
  · have reverseEdge : (CompletedJoinGraph W r n).Adj (W.source (W.reverse trace.parent))
        (W.target (W.reverse trace.parent)) := by
      rwa [W.source_reverse,W.target_reverse,adj_comm]
    have reversed :
        ((CompletedJoinGraph W r n).deleteEdges
          {s(W.source (W.reverse trace.parent),W.target (W.reverse trace.parent))}).Reachable
          (W.source (W.reverse trace.parent)) (W.source q) := by
      rw [W.source_reverse,W.target_reverse,Sym2.eq_swap (a := W.target trace.parent)]
      exact rightSide
    let snapshot : SearchingReportSnapshot W r (W.reverse trace.parent) trace.sendAt
        (W.source (W.reverse trace.parent)) trace.sendAt :=
      ⟨none,trace.sendState,trace.sent,trace.peerInstall,rightSearching,.refl _ _⟩
    have path := CompletedSearchPath.of_reachable_without_parent completeForest reverseEdge reversed
    have tag : (r.stateAt trace.sendAt (.inl (W.source (W.reverse trace.parent)))).level =
        completedLevels W r n (W.source (W.reverse trace.parent)) := by
      rwa [W.source_reverse]
    exact snapshot.aligned_empty_completed_path_has_pending_exit run distinct onePort
      path tag ((trace.sendBeforeDelivery.trans trace.beforeHalt).le.trans observed)
      forest certified (sent_report_has_ready_minimum run trace.sent).1 rfl crossing

/-- A certified incomplete halt at an aligned, unmarked observation
now requires peer rank lag or an actual parent exception. The proof
covers later attachments through their actual counted Report paths. -/
theorem HaltReportTrace.aligned_unmarked_halt_spans_or_has_peer_lag_or_parent_exception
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
      ¬ HasBranch (r.stateAt n) (W.source q) q) :
    (CompletedJoinGraph W r n).Preconnected ∨ trace.peerInstall.HasRankLag h ∨
      trace.localInstall.HasExceptionInHistory ∨ trace.peerInstall.HasExceptionInHistory := by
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
    exact Or.inr (Or.inl (trace.peerInstall.rank_lag_has_physical_history run before
      ((certified _ (before.trans observed)).upper _) (by rwa [W.source_reverse])))
  have haltForest := forest.anti (branch_graph_mono W run.2 observed)
  have certAtHalt k (kh : k ≤ h) := certified k (kh.trans observed)
  rcases trace.aligned_halt_searches_on_both_sides_or_has_exception run distinct onePort
      haltForest certAtHalt localAligned peerAligned with ⟨left,right⟩ | localException | peerException
  swap
  · exact Or.inr (Or.inr (Or.inl localException))
  swap
  · exact Or.inr (Or.inr (Or.inr peerException))
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (certAtHalt k kh.le).completedInitiate
  have atHalt := completed_join_graph_mono W trace.localInstall.installedBeforeObservation.le
    (trace.localInstall.completed_parent_link linked)
  rw [trace.owner] at atHalt
  have now := (completed_join_graph_mono W observed atHalt).reachable
  have peerAtObservation := peerAligned.trans
    ((completedLevels_eq_of_reachable W atHalt.reachable).symm.trans
      (rankAtHalt.trans (completedLevels_eq_of_reachable W now)))
  left
  have allReached v : (CompletedJoinGraph W r n).Reachable i v := by
    by_contra missing
    let cut := {x | (CompletedJoinGraph W r n).Reachable i x}
    obtain ⟨a,b,inside,outside,edge,_⟩ := GHS.exists_lightest_outgoing networkConnected W.edgeWeight cut
      (show i ∈ cut from Reachable.refl _) (show v ∉ cut from missing)
    obtain ⟨q,source,target⟩ := (W.adjacent_iff a b).mp edge
    have within : (CompletedJoinGraph W r n).Reachable i (W.source q) := by rwa [source]
    have without : ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) := by rwa [target]
    have crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q) :=
      fun reaches => without (within.trans reaches)
    have pending := trace.aligned_two_searches_cover_later_exits run distinct onePort left right
      observed forest certified aligned peerAtObservation within crossing
    exact (unmarked q within without) (pending.sender_branch run)
  exact fun a b => (allReached a).symm.trans (allReached b)


end DistributedAlgorithms.GHS.Protocol

