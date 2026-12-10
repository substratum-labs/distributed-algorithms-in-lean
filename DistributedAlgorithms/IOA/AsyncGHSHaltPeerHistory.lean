import DistributedAlgorithms.IOA.AsyncGHSHaltLaggedPeerFreshBirth
import DistributedAlgorithms.IOA.AsyncGHSCoreSeedRankReflection

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- For an aligned halted endpoint, a certified lag of the peer's
physical Report is exactly a smaller installed tag in the
comparison. -/
theorem HaltReportTrace.aligned_peer_rank_lag_has_tag_history
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    (linked : InitiatesUseCompletedLinks W r h)
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (lag : trace.peerInstall.HasRankLag h) :
    trace.HasPeerTagHistory := by
  have edge := completed_join_graph_mono W trace.localInstall.installedBeforeObservation.le
    (trace.localInstall.completed_parent_link linked)
  rw [trace.owner] at edge
  have same := completedLevels_eq_of_reachable W edge.reachable
  have below :
      (r.stateAt trace.sendAt (.inl (W.source (W.reverse trace.parent)))).level <
        completedLevels W r h (W.source (W.reverse trace.parent)) := by
    rcases lag with old | ⟨j,_,jh,_,rise,_⟩
    · exact old.trans_le (completedLevels_mono W
        (trace.peerInstall.installedBeforeObservation.trans
          (trace.sendBeforeDelivery.trans trace.beforeHalt)).le _)
    · exact rise.trans_le (completedLevels_mono W jh _)
  rw [W.source_reverse,← same,← aligned] at below
  exact trace.lagged_peer_has_stale_report_drop_or_successor run below

/-- The remaining rank alternative at an aligned unmarked
observation now names the two physical packets and their chronology,
including the exact successor handler when one exists. -/
theorem HaltReportTrace.aligned_unmarked_halt_spans_or_has_exact_peer_history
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
    (CompletedJoinGraph W r n).Preconnected ∨ trace.HasPeerTagHistory ∨
      trace.localInstall.HasExceptionInHistory ∨ trace.peerInstall.HasExceptionInHistory := by
  have frozen := trace.installed_level_preserved_after_halt run observed
  have haltAligned : (r.stateAt h (.inl i)).level = completedLevels W r h i := by
    apply le_antisymm ((certified h observed).upper i)
    rw [← frozen,aligned]
    exact completedLevels_mono W observed i
  rcases trace.aligned_unmarked_halt_spans_or_has_peer_lag_or_parent_exception
      run networkConnected distinct onePort observed forest certified aligned unmarked with
    connected | lag | left | right
  · exact Or.inl connected
  · exact Or.inr (Or.inl (trace.aligned_peer_rank_lag_has_tag_history run
      (fun k kh => (certified k (kh.le.trans observed)).completedInitiate) haltAligned lag))
  · exact Or.inr (Or.inr (Or.inl left))
  · exact Or.inr (Or.inr (Or.inr right))

/-- Before a genuine fresh core birth, the relay of the peer's
lower tag uses the then-current rank. Its name identifies the old
logical core on the local side, or exposes a prior name exception. -/
theorem HaltReportTrace.prebirth_peer_relay_names_older_core_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h birth j q u tail} (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r trace.parent birth (r.stateAt h (.inl i)).level)
    (bornBefore : birth < h)
    (successor : (r.stateAt h (.inl i)).level =
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level + 1)
    (relayBefore : j < birth)
    (event : r.events.get? j = some (.internal i (),u))
    (head : (r.stateAt j (.inl i)).inbox = (q,.initiate
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
      trace.peerInstall.core trace.peerInstall.mode) :: tail)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ core oldBirth, LogicalParticipationCore W r j i core oldBirth ∧
      W.weight core = trace.peerInstall.core ∧ W.weight core ≠ W.weight trace.parent) ∨
    CoreRankOriginException W r (j+1) trace.peerInstall.core
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level := by
  let tag := (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
  have jh : j+1 < h := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt relayBefore) bornBefore
  have installRank : (u (.inl i)).level = tag := by
    rw [service_head_effect run.2 event head]
    exact dispatch_initiate_sets_level ..
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have unchanged := completedLevels_at_unchanged_graph W
    (completed_graph_unchanged_at_initiate_installation event head)
  have upper := (earlier (j+1) jh).upper i
  rw [post,installRank,unchanged] at upper
  have sourceRank : completedLevels W r birth i = tag := by
    have last := Nat.succ.inj (origin.successor.symm.trans successor)
    rw [trace.owner] at last
    exact last
  have exactRank : tag = completedLevels W r j i :=
    le_antisymm upper ((completedLevels_mono W relayBefore.le _).trans_eq sourceRank)
  have positive := (sent_initiate_has_seed run trace.peerInstall.sent).positive_level_and_edge.1
  rw [W.source_reverse] at positive
  change 0 < tag at positive
  obtain ⟨core,oldBirth,logical⟩ :=
    positive_rank_has_logical_participation_core (exactRank ▸ positive)
  rcases current_rank_initiate_installs_logical_core_or_exception run distinct onePort
    event head logical exactRank (forest.anti (branch_graph_mono W run.2 jh.le))
    (fun k kj => earlier k (kj.trans jh)) with named | exception
  · refine Or.inl ⟨core,oldBirth,logical,named,?_⟩
    intro sameWeight
    have edge (p : Port) : s(W.source p,W.target p) ∈ W.graph.edgeSet :=
      (W.adjacent_iff _ _).mpr ⟨p,rfl,rfl⟩
    have same := distinct (edge core) (edge trace.parent)
      (by simpa only [← W.correct_weight] using sameWeight)
    exact origin.fresh ((adj_congr_of_sym2 _ same).mp (completed_join_graph_mono W relayBefore.le
      (logical.origin.edge_after logical.earlier)))
  · exact Or.inr exception


end DistributedAlgorithms.GHS.Protocol

