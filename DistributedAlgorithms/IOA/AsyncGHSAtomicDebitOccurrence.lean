import DistributedAlgorithms.IOA.AsyncGHSAtomicSearchAccounting
import DistributedAlgorithms.IOA.AsyncGHSInheritedSettledReport

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Each atomic nonparent Report debit reflects an actual labeled
physical service and the peer's matching request epoch. -/
theorem atomic_debit_reflects_physical_request_epoch
    (run : r.IsExecution (network G)) {i j}
    (debit : atomicReportDebit (projectAtomic G r) i j = 1) :
    ∃ n, r.localCount (atomicHandlerNetwork G) n = j ∧
      ∃ physical : ReportDebitOccurrence G r i n,
        Nonempty (DebitRequestEpoch physical) := by
  let q := projectAtomic G r
  change atomicReportDebit q i j = 1 at debit
  cases event : q.events.get? j with
  | none => simp [atomicReportDebit,event] at debit
  | some hit =>
    obtain ⟨a,t⟩ := hit
    cases a with
    | send | receive | invoke | respond | stop =>
      simp [atomicReportDebit,event] at debit
    | internal node input =>
      cases input
      by_cases owner : node = i
      · subst node
        obtain ⟨n,u,physical,_,index,_⟩ :=
          (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).1 event
        have state := (atomic_handler_execution run).2 n
        rw [index] at state
        change Path.stateAt q j = _ at state
        simp only [atomicReportDebit,event,state,ite_true] at debit
        cases head : (r.stateAt n (.inl i)).inbox with
        | nil => simp [atomicHandlerView,atomicHandlerLocal,head] at debit
        | cons hit tail =>
          obtain ⟨p,m⟩ := hit
          cases m with
          | connect | initiate | test | accept | reject | changeRoot =>
            simp [atomicHandlerView,atomicHandlerLocal,head,reportDebit] at debit
          | report value =>
            by_cases parent : (r.stateAt n (.inl i)).parent = some p
            · simp [atomicHandlerView,atomicHandlerLocal,head,reportDebit,parent] at debit
            · obtain ⟨occurrence⟩ := nonparent_report_has_debit_occurrence run physical head parent
              exact ⟨n,index,occurrence,occurrence.has_request_epoch run⟩
      · simp [atomicReportDebit,event,owner] at debit

/-- The saturation term reflects an actual zero-counter service in
the original run, with the same report count before that service. -/
theorem atomic_unmatched_debit_reflects_zero_counter
    (run : r.IsExecution (network G)) {i j}
    (unmatched : atomicUnmatchedDebit (projectAtomic G r) i j = 1) :
    ∃ n, r.localCount (atomicHandlerNetwork G) n = j ∧
      (r.stateAt n (.inl i)).reportsDue = 0 ∧
      ∃ physical : ReportDebitOccurrence G r i n,
        Nonempty (DebitRequestEpoch physical) := by
  unfold atomicUnmatchedDebit at unmatched
  split at unmatched
  next zero =>
    obtain ⟨n,index,physical,epoch⟩ := atomic_debit_reflects_physical_request_epoch run unmatched
    have state := (atomic_handler_execution run).2 n
    rw [index] at state
    rw [show (projectAtomic G r).stateAt j = _ from state] at zero
    exact ⟨n,index,zero,physical,epoch⟩
  next => exact (Nat.zero_ne_one unmatched).elim

/-- Physical service of a nonparent Report gives a debit at its
retained index, including at a zero counter. -/
theorem physical_child_report_is_atomic_debit
    (run : r.IsExecution (network G)) {i n} (debit : ChildReportDebit r i n) :
    atomicReportDebit (projectAtomic G r) i (r.localCount (atomicHandlerNetwork G) n) = 1 := by
  obtain ⟨p,v,t,tail,event,head,nonparent⟩ := debit
  have reflected := (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).2
    ⟨n,t,event,rfl,rfl,rfl⟩
  simp [atomicReportDebit,projectAtomic,reflected,(atomic_handler_execution run).2 n,
    atomicHandlerView,atomicHandlerLocal,head,reportDebit,nonparent]

private theorem atomic_index_strict_after_handler {k n i t}
    (event : r.events.get? k = some (.internal i (),t)) (earlier : k < n) :
    r.localCount (atomicHandlerNetwork G) k < r.localCount (atomicHandlerNetwork G) n := by
  have retained : r.localCount (atomicHandlerNetwork G) (k+1) =
      r.localCount (atomicHandlerNetwork G) k + 1 := by
    have flag : signature (atomicHandlerNetwork G) (.internal i ()) = true := rfl
    simp [Path.localCount,Word.rank,event,flag]
  have later : r.localCount (atomicHandlerNetwork G) (k+1) ≤
      r.localCount (atomicHandlerNetwork G) n := Word.rank_mono _ earlier
  omega

/-- An exact physical same-level search send has an earlier atomic
posting by that same process, and the posted request is counted
against the level at the end of its producing handler. -/
theorem counted_physical_search_has_atomic_credit
    (run : r.IsExecution (network G)) {i a} (sent : CountedSearchSend (G := G) r i a) :
    let q := projectAtomic G r
    ∃ k < a, ∃ p l f t u,
      r.events.get? a = some (.send p (.initiate l f .searching),u) ∧
      r.events.get? k = some (.internal i (),t) ∧
      let h := r.localCount (atomicHandlerNetwork G) k
      h < r.localCount (atomicHandlerNetwork G) a ∧
      (p,.initiate l f .searching) ∈ atomicHandlerBatch G q i h ∧
      childSearchAt ((q.stateAt (h+1)).localState i).level (p,.initiate l f .searching) = true ∧
      0 < atomicSearchCredits G q i h := by
  obtain ⟨p,l,f,u,actual,owner,level⟩ := sent
  have sourceLevel := level
  rw [← owner] at sourceLevel
  obtain ⟨k,early,t,_,_,_,handler,_,queued,counted,positive⟩ :=
    sent_same_level_search_was_counted run actual sourceLevel
  rw [owner] at handler queued counted positive
  let h := r.localCount (atomicHandlerNetwork G) k
  have projected := (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).2
    ⟨k,t,handler,rfl,rfl,rfl⟩
  have after : (projectAtomic G r).stateAt (h+1) = atomicHandlerView G t := by
    simp only [projectAtomic,Path.stateAt,show (r.project (atomicHandlerNetwork G)
      (atomicHandlerView G)).events.get? h = some (.internal i (),atomicHandlerView G t)
      from projected]
  have batch := atomic_batch_matches_handler_outbox run handler
  refine ⟨k,early,p,l,f,t,u,actual,handler,atomic_index_strict_after_handler handler early,?_,?_,?_⟩
  · rwa [batch]
  · rw [after]
    exact counted
  · unfold atomicSearchCredits
    rw [batch,after]
    exact positive

/-- A first attempted atomic debit at zero forces a physical
uncounted epoch: either an inherited settled obligation, or a
successor announcement with a rejected port or later parent change. -/
theorem first_atomic_zero_debit_has_physical_epoch_exception
    (run : r.IsExecution (network G)) {i j}
    (unmatched : atomicUnmatchedDebit (projectAtomic G r) i j = 1)
    (first : ∀ k < j, ∀ x, atomicUnmatchedDebit (projectAtomic G r) x k = 0)
    (counts : ∀ n, r.localCount (atomicHandlerNetwork G) n ≤ j →
      ProbeMessageInvariant G (r.stateAt n)) :
    ∃ n, r.localCount (atomicHandlerNetwork G) n = j ∧
      ∃ k ≤ n, ∃ actor, ∃ debit : ReportDebitOccurrence G r actor k,
        ∃ epoch : DebitRequestEpoch debit,
          (epoch.mode = .settled ∧ InheritedPhysicalObligation epoch) ∨
          (∃ a < epoch.requestSend, CoreAnnouncementAt G r debit.port a epoch.level ∧
            ((r.stateAt a (.inl (G.source debit.port))).status debit.port = .rejected ∨
              DifferentParentInstallation debit)) := by
  obtain ⟨n,index,zero,actual,_⟩ := atomic_unmatched_debit_reflects_zero_counter run unmatched
  have prior {k x} (earlier : k < n) (debit : ChildReportDebit r x k) :
      0 < (r.stateAt k (.inl x)).reportsDue := by
    obtain ⟨p,v,t,tail,event,head,parent⟩ := debit
    have older := atomic_index_strict_after_handler (G := G) event earlier
    rw [index] at older
    by_contra! noCredit
    have isZero : (r.stateAt k (.inl x)).reportsDue = 0 := by omega
    have indicator := physical_child_report_is_atomic_debit (G := G) run
      (show ChildReportDebit r x k from ⟨p,v,t,tail,event,head,parent⟩)
    have allZero := first _ older x
    unfold atomicUnmatchedDebit at allZero
    rw [(atomic_handler_execution run).2 k] at allZero
    change (if (r.stateAt k (.inl x)).reportsDue = 0 then _ else _) = 0 at allZero
    simp [isZero,indicator] at allZero
  have real : ChildReportDebit r i n := by
    have erased := inbox_occurrences_erase G run i n
    rw [actual.head,List.map_cons] at erased
    exact ⟨actual.port,actual.value,actual.serviceState,_,actual.serviceEvent,erased.symm,actual.nonparent⟩
  have earlierCounts (k : Nat) (before : k < n) : ProbeMessageInvariant G (r.stateAt k) :=
    counts k ((Word.rank_mono _ before.le).trans (Nat.le_of_eq index))
  exact ⟨n,index,first_zero_debit_requires_physical_epoch_case run earlierCounts
    (fun k before x debit => prior (x := x) before debit) real zero⟩

/-- If the exact answering request is counted, its own posting
belongs to an earlier credit batch of the receiver of the Report. -/
theorem CountedDebitOrigin.atomic_credit_precedes_debit
    (run : r.IsExecution (network G)) {i n}
    (origin : CountedDebitOrigin G r i n) :
    let q := projectAtomic G r
    ∃ h < r.localCount (atomicHandlerNetwork G) n,
      (origin.debit.port,.initiate origin.epoch.level origin.epoch.core .searching) ∈
        atomicHandlerBatch G q i h ∧ 0 < atomicSearchCredits G q i h := by
  obtain ⟨k,_,p,l,f,_,_,sent,_,before,posted,_,positive⟩ :=
    counted_physical_search_has_atomic_credit run origin.counted
  have action := congrArg Prod.fst (Option.some.inj (sent.symm.trans origin.epoch.sendEvent))
  obtain ⟨port,packet⟩ := PointToPoint.Action.send.inj action
  obtain ⟨level,core,_⟩ := Packet.initiate.inj packet
  rw [port,level,core] at posted
  exact ⟨r.localCount (atomicHandlerNetwork G) k,
    before.trans_le (Word.rank_mono _ origin.before.le),posted,positive⟩


end DistributedAlgorithms.GHS.Protocol

