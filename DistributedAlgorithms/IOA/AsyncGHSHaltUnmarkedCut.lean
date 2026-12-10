import DistributedAlgorithms.IOA.AsyncGHSHaltSettledCoreException
import DistributedAlgorithms.IOA.AsyncGHSHaltQuietCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- The first connection between two vertices absent from their old
common component is witnessed by a fresh physical completion. -/
private theorem first_attachment_after_anchor {anchor n i x}
    (absent : ¬ (CompletedJoinGraph W r anchor).Reachable i x)
    (connected : (CompletedJoinGraph W r n).Reachable i x) :
    ∃ j e, anchor ≤ j ∧ j < n ∧ JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      (∀ k ≤ j, ¬ (CompletedJoinGraph W r k).Reachable i x) ∧
      ((CompletedJoinGraph W r j).Reachable i (W.source e) ∧
        (CompletedJoinGraph W r j).Reachable (W.target e) x ∨
       (CompletedJoinGraph W r j).Reachable i (W.target e) ∧
        (CompletedJoinGraph W r j).Reachable (W.source e) x) := by
  classical
  let reached (k : Nat) := (CompletedJoinGraph W r k).Reachable i x
  have existsReach : ∃ k, reached k := ⟨n,connected⟩
  have earliest := Nat.find_spec existsReach
  have byEnd := Nat.find_min' existsReach (show reached n from connected)
  have afterAnchor : anchor < Nat.find existsReach := by
    by_contra! earlier
    exact absent (earliest.mono (completed_join_graph_mono W earlier))
  obtain ⟨j,succ⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt ((Nat.zero_le anchor).trans_lt afterAnchor))
  rw [succ] at earliest byEnd afterAnchor
  have disconnected k (kj : k ≤ j) : ¬ reached k :=
    Nat.find_min existsReach (succ.symm ▸ (kj.trans_lt (Nat.lt_succ_self j)))
  change (CompletedJoinGraph W r (j+1)).Reachable i x at earliest
  rcases completed_join_graph_step W (r := r) (n := j) with unchanged | ⟨e,completed,fresh,step⟩
  · rw [unchanged] at earliest
    exact (disconnected j le_rfl earliest).elim
  · rw [step] at earliest
    exact ⟨j,e,Nat.le_of_lt_succ afterAnchor,Nat.lt_of_succ_le byEnd,completed,fresh,disconnected,
      across_single_edge earliest (disconnected j le_rfl)⟩

/-- At an unmarked observation of the halted component, the source
of a lightest remaining exit entered the component in a specific
physical join after the common Report anchor. -/
def HaltReportTrace.HasLateMinimumExit {h i}
    (trace : HaltReportTrace W r i h) (n : Nat) : Prop :=
  let anchor := min trace.localInstall.installation trace.peerInstall.installation
  ∃ q, MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r n) (W.source q) (W.target q) ∧
    (CompletedJoinGraph W r n).Reachable i (W.source q) ∧
    ∃ j e, anchor ≤ j ∧ j < n ∧ JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      (∀ k ≤ j, ¬ (CompletedJoinGraph W r k).Reachable i (W.source q)) ∧
      ((CompletedJoinGraph W r j).Reachable i (W.source e) ∧
        (CompletedJoinGraph W r j).Reachable (W.target e) (W.source q) ∨
       (CompletedJoinGraph W r j).Reachable i (W.target e) ∧
        (CompletedJoinGraph W r j).Reachable (W.source e) (W.source q))

theorem HaltReportTrace.unmarked_incomplete_halt_with_two_searches_has_late_minimum_exit
    (run : r.IsExecution (network W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h n i} (trace : HaltReportTrace W r i h)
    (leftSearching : trace.localInstall.mode = .searching)
    (rightSearching : trace.peerInstall.mode = .searching)
    (observed : h ≤ n) (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (unmarked : ∀ q, (CompletedJoinGraph W r n).Reachable i (W.source q) →
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) →
      ¬ HasBranch (r.stateAt n) (W.source q) q)
    (incomplete : ¬ (CompletedJoinGraph W r n).Preconnected) :
    trace.HasLateMinimumExit n := by
  let H := CompletedJoinGraph W r n
  let cut := {x | H.Reachable i x}
  have outside : ∃ x, ¬ H.Reachable i x := by
    by_contra! every
    exact incomplete (fun a b => (every a).symm.trans (every b))
  obtain ⟨x,notReached⟩ := outside
  obtain ⟨u,v,inside,absent,edge,minimum⟩ := GHS.exists_lightest_outgoing networkConnected W.edgeWeight cut
    (show i ∈ cut from Reachable.refl _) (show x ∉ cut from notReached)
  obtain ⟨q,source,target⟩ := (W.adjacent_iff u v).mp edge
  have within : H.Reachable i (W.source q) := by rwa [source]
  have without : ¬ H.Reachable i (W.target q) := by rwa [target]
  have crossing : ¬ H.Reachable (W.source q) (W.target q) :=
    fun path => without (within.trans path)
  have minExit : MinimumFragmentExit W.graph W.edgeWeight H (W.source q) (W.target q) := by
    refine ⟨by rwa [source,target],crossing,?_⟩
    intro a b aInside bOutside adj
    rw [source,target]
    exact minimum a b (within.trans aInside) (fun reaches => bOutside (within.symm.trans reaches)) adj
  refine ⟨q,minExit,within,first_attachment_after_anchor ?_ within⟩
  intro old
  have crossingAtHalt : ¬ (CompletedJoinGraph W r h).Reachable (W.source q) (W.target q) :=
    fun path => crossing (path.mono (completed_join_graph_mono W observed))
  have pending := trace.crossing_old_component_exit_is_pending run distinct onePort
    leftSearching rightSearching forest earlier q old crossingAtHalt
  exact (unmarked q within without) (branch_persists run.2 observed (pending.sender_branch run))

/-- With the certified prefix at the halt and an unmarked later
cut, incomplete connectivity forces a physical rank lag, an older
parent exception, or actual late attachment of a lightest exit. -/
theorem HaltReportTrace.unmarked_incomplete_halt_has_precise_obstruction
    (run : r.IsExecution (network W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h n i} (trace : HaltReportTrace W r i h)
    (observed : h ≤ n) (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (certified : ∀ k ≤ h, BoundaryCertificate W r k)
    (unmarked : ∀ q, (CompletedJoinGraph W r n).Reachable i (W.source q) →
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) →
      ¬ HasBranch (r.stateAt n) (W.source q) q)
    (incomplete : ¬ (CompletedJoinGraph W r n).Preconnected) :
    trace.localInstall.HasRankLag h ∨ trace.peerInstall.HasRankLag h ∨
      trace.localInstall.HasExceptionInHistory ∨ trace.peerInstall.HasExceptionInHistory ∨
      trace.HasLateMinimumExit n := by
  have peerSend := (trace.sendBeforeDelivery.trans trace.beforeHalt).le
  rcases lt_or_eq_of_le ((certified h le_rfl).upper i) with lag | localAligned
  · have localBefore : trace.localInstall.installation + 1 ≤ h :=
      trace.localInstall.installedBeforeObservation
    exact Or.inl (trace.localInstall.rank_lag_has_physical_history run localBefore
      ((certified _ localBefore).upper _) (by rwa [trace.owner]))
  have peerUpper := ((certified trace.sendAt peerSend).upper (W.target trace.parent)).trans
    (completedLevels_mono W peerSend _)
  rcases lt_or_eq_of_le peerUpper with lag | peerAligned
  · have peerBefore := (Nat.succ_le_of_lt trace.peerInstall.installedBeforeObservation).trans peerSend
    exact Or.inr (Or.inl (trace.peerInstall.rank_lag_has_physical_history run peerBefore
      ((certified _ peerBefore).upper _) (by rwa [W.toLinks.source_reverse])))
  rcases trace.aligned_halt_searches_on_both_sides_or_has_exception run distinct onePort forest certified
      localAligned peerAligned with ⟨left,right⟩ | localException | peerException
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (trace.unmarked_incomplete_halt_with_two_searches_has_late_minimum_exit run networkConnected
        distinct onePort left right observed forest (fun k kh => certified k kh.le) unmarked incomplete))))
  · exact Or.inr (Or.inr (Or.inl localException))
  · exact Or.inr (Or.inr (Or.inr (Or.inl peerException)))


end DistributedAlgorithms.GHS.Protocol

