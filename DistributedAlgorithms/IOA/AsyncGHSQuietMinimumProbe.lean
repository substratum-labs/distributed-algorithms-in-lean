import DistributedAlgorithms.IOA.AsyncGHSQuiescentInbox
import DistributedAlgorithms.IOA.AsyncGHSFirstSafetyViolation

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

theorem rejected_port_endpoints_completed_connected
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n p} (linked : InitiatesUseCompletedLinks W r n)
    (rejected : (r.stateAt n (.inl (W.source p))).status p = .rejected) :
    (CompletedJoinGraph W r n).Reachable (W.source p) (W.target p) := by
  obtain ⟨j,jn,t,msg,tail,event,_,head,cause⟩ := rejected_mark_has_basic_origin run rejected
  have trace := rejection_service_already_connects_endpoints W run distinct ⟨t,event⟩ head cause
  exact (linked.reachable jn.le trace).mono (completed_join_graph_mono W jn.le)

section Fair

variable [Countable Node] [Countable Port]

/-- In a quiet, deferred-only state with aligned installed levels, an
outstanding probe must be directed to a strictly lower installed level.
The crossed-Test accounting alternative involves a rejected peer port;
both of its endpoints already belong to the same completed component. -/
theorem quiet_outstanding_probe_points_to_lower_level
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n p}
    (noReceive : ∀ j ≥ n, ∀ e m t, r.events.get? j ≠ some (.receive e m,t))
    (noSend : ∀ j ≥ n, ∀ e m t, r.events.get? j ≠ some (.send e m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (noDrop : ∀ i, ¬ LevelDropsBetween r i 0 n)
    (aligned : ∀ i, (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (testing : (r.stateAt n (.inl (W.source p))).testing = some p)
    (deferred : ∀ i q m, (q,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (W.incident i) W.weight (r.stateAt n (.inl i)) q m) :
    (r.stateAt n (.inl (W.target p))).level < (r.stateAt n (.inl (W.source p))).level := by
  rcases outstanding_probe_has_quiet_inbox_test fair noReceive noSend live
    (certified n le_rfl).counts testing (deferred (W.source p)) (deferred (W.target p)) with
    ⟨l,f,queued,waits⟩ | ⟨rejected,l,f,queued,waits⟩
  · obtain ⟨a,_,_,_,_,higher | drop⟩ :=
      deferred_test_has_higher_sender_or_level_drop fair.1 queued waits
    · exact higher.trans_eq (congrArg (fun x => (r.stateAt n (.inl x)).level) (W.target_reverse p))
    · rw [W.target_reverse] at drop
      obtain ⟨j,_,jn,below⟩ := drop
      exact (noDrop (W.source p) ⟨j,Nat.zero_le j,jn,below⟩).elim
  · obtain ⟨a,_,_,_,_,higher | drop⟩ :=
      deferred_test_has_higher_sender_or_level_drop fair.1 queued waits
    · have reverseRejected : (r.stateAt n (.inl (W.source (W.reverse p)))).status (W.reverse p) =
          .rejected := by rwa [W.source_reverse]
      have linked : InitiatesUseCompletedLinks W r n := fun j jn => (certified j jn.le).completedInitiate
      have same := completedLevels_eq_of_reachable W
        (rejected_port_endpoints_completed_connected fair.1 distinct linked reverseRejected)
      rw [W.source_reverse,W.target_reverse] at same
      rw [aligned,aligned,← same] at higher
      exact (Nat.lt_irrefl _ higher).elim
    · obtain ⟨j,_,jn,below⟩ := drop
      exact (noDrop (W.target p) ⟨j,Nat.zero_le j,jn,below⟩).elim

/-- A searching node at the minimum installed level of a quiet state
cannot be waiting on a Test, even when its neighbors are at higher
levels. It still owes a specific counted request with no matching debit. -/
theorem quiet_minimum_searcher_has_undebited_request
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i}
    (noReceive : ∀ j ≥ n, ∀ e m t, r.events.get? j ≠ some (.receive e m,t))
    (noSend : ∀ j ≥ n, ∀ e m t, r.events.get? j ≠ some (.send e m,t))
    (live : ∀ j ≥ n, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (noDrop : ∀ i, ¬ LevelDropsBetween r i 0 n)
    (aligned : ∀ i, (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (deferred : ∀ i q m, (q,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (W.incident i) W.weight (r.stateAt n (.inl i)) q m)
    (minimum : ∀ x, (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level)
    (searching : (r.stateAt n (.inl i)).phase = .searching) :
    ∃ a < n, CountedSearchSend (G := W.toLinks) r i a ∧
      ∀ j < n, ∀ (debit : ReportDebitOccurrence W.toLinks r i j) (epoch : DebitRequestEpoch debit),
        epoch.requestSend ≠ a := by
  have noProbe : (r.stateAt n (.inl i)).testing = none := by
    cases slot : (r.stateAt n (.inl i)).testing with
    | none => rfl
    | some p =>
      have owner := test_slot_owner_invariant.stateAt fair.1 n i p slot
      have ownSlot : (r.stateAt n (.inl (W.source p))).testing = some p := by rwa [owner]
      have lower := quiet_outstanding_probe_points_to_lower_level fair distinct noReceive noSend
        live certified noDrop aligned ownSlot deferred
      rw [owner] at lower
      exact (lower.not_ge (minimum (W.target p))).elim
  obtain ⟨p,parent,credit | test⟩ := searching_work_invariant.stateAt fair.1 n i searching
  · obtain ⟨_,outbox⟩ := fair_physically_quiet_wire_and_outbox_empty fair noReceive noSend live
    have positive j (jn : j < n) (actual : ChildReportDebit r i j) :=
      counted_origins_exclude_zero_debit fair.1
        (fun k kj => (certified k (kj.trans jn).le).counts)
        (fun x k kj => (certified k (kj.trans jn.le)).origins x) actual
    exact positive_drained_report_counter_has_unanswered_request fair.1 positive (outbox i) credit
  · exact (test noProbe).elim

end Fair


end DistributedAlgorithms.GHS.Protocol

