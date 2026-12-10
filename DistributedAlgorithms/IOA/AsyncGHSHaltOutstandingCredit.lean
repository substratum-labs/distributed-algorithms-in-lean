import DistributedAlgorithms.IOA.AsyncGHSHaltReturnConnectivity

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If a settled node reaches the parent-Report halt handler with
child credit outstanding, a concrete undebited search was sent
before its settled installation. -/
theorem HaltReportTrace.settled_halt_with_credit_has_old_unanswered_request
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    (settled : trace.localInstall.mode = .settled)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (credit : 0 < (r.stateAt h (.inl i)).reportsDue) :
    ∃ a < trace.localInstall.installation, CountedSearchSend (G := W.toLinks) r i a ∧
      ∀ j < h, ∀ (debit : ReportDebitOccurrence W.toLinks r i j) (epoch : DebitRequestEpoch debit),
        epoch.requestSend ≠ a := by
  have part : Participates (process W.toLinks i) (r.stateAt h (.inl i))
      (.internal i ()) (trace.state (.inl i)) :=
    (run.2 h _ trace.state trace.handler).2 (.inl i)
  have step : localStep W.toLinks i (r.stateAt h (.inl i)) (.internal i ()) (trace.state (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have positive (j : Nat) (jh : j < h) (debit : ChildReportDebit r i j) :=
    counted_origins_exclude_zero_debit run (fun k kj => (earlier k (kj.trans jh)).counts)
      (fun x k kj => (earlier k (kj.trans_lt jh)).origins x) debit
  obtain ⟨a,ah,request,unanswered⟩ := positive_drained_report_counter_has_unanswered_request
    run positive step.2.2.2.2.1 credit
  refine ⟨a,?_ ,request,unanswered⟩
  by_contra! late
  obtain ⟨_,_,_,_,_,event,_⟩ := trace.localInstall.actual
  have head := (inbox_occurrences_erase W.toLinks run (W.source trace.parent)
    trace.localInstall.installation).symm
  rw [trace.localInstall.installedHead,List.map_cons,settled] at head
  have blocked := settled_epoch_has_no_counted_send run event head trace.localInstall.epoch late ah
  rw [trace.owner] at blocked
  exact blocked request

/-- The outstanding child belongs to the completed component
already at the local settled installation. The credited request
itself certifies this adjacency at its physical send. -/
theorem HaltReportTrace.settled_halt_with_credit_has_old_completed_child
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    (settled : trace.localInstall.mode = .settled)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (credit : 0 < (r.stateAt h (.inl i)).reportsDue) :
    ∃ a < trace.localInstall.installation, ∃ e l f t,
      r.events.get? a = some (.send e (.initiate l f .searching),t) ∧
      W.source e = i ∧ l = (r.stateAt a (.inl i)).level ∧
      (CompletedJoinGraph W r trace.localInstall.installation).Adj i (W.target e) ∧
      ∀ j < h, ∀ (debit : ReportDebitOccurrence W.toLinks r i j) (epoch : DebitRequestEpoch debit),
        epoch.requestSend ≠ a := by
  obtain ⟨a,before,⟨e,l,f,t,sent,owner,level⟩,unanswered⟩ :=
    trace.settled_halt_with_credit_has_old_unanswered_request run settled earlier credit
  have linked := (earlier a (before.trans trace.localInstall.installedBeforeObservation)).completedInitiate
    e l f .searching t sent
  have attached := completed_join_graph_mono W before.le linked
  rw [owner] at attached
  exact ⟨a,before,e,l,f,t,sent,owner,level,attached,unanswered⟩

/-- The same unsettled credit rules out a physical Report from
the halted process after its last settled installation. Such a send
would have had a zero counter and already debited the old request. -/
theorem HaltReportTrace.settled_halt_with_credit_has_no_epoch_report
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    (settled : trace.localInstall.mode = .settled)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (credit : 0 < (r.stateAt h (.inl i)).reportsDue)
    {b p v t} (after : trace.localInstall.installation < b) (before : b < h)
    (owner : W.source p = i) :
    r.events.get? b ≠ some (.send p (.report v),t) := by
  intro sent
  obtain ⟨a,old,request,unanswered⟩ :=
    trace.settled_halt_with_credit_has_old_unanswered_request run settled earlier credit
  have zero := (sent_report_has_ready_minimum run sent).2.1
  rw [owner] at zero
  obtain ⟨j,jb,debit,same⟩ := counted_request_has_debit_at_zero run
    (fun k kb => (earlier k (kb.trans before)).counts)
    (fun x k kb => (earlier k (kb.trans before)).origins x)
    zero request (old.trans after)
  exact unanswered j (jb.trans before) debit.debit debit.epoch same

/-- The exact parent Report in the trace makes the process halted at
the next boundary, which forbids all later handlers at that process. -/
theorem HaltReportTrace.no_later_handler
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h) {j} (after : h < j) (t : Config Node Port) :
    r.events.get? j ≠ some (.internal i (),t) := by
  obtain ⟨labels,head⟩ := trace.labeledHead
  have raw := (inbox_occurrences_erase W.toLinks run i h).symm
  rw [head,List.map_cons] at raw
  have halted : (r.stateAt (h+1) (.inl i)).phase = .halted := by
    rw [show r.stateAt (h+1) = trace.state by simp only [Path.stateAt,trace.handler],
      service_head_effect run.2 trace.handler raw]
    simp [dispatch, receiveReport, trace.parentAtHalt, trace.notSearching, trace.noCandidate, improves]
  intro event
  have part : Participates (process W.toLinks i) (r.stateAt j (.inl i))
      (.internal i ()) (t (.inl i)) := (run.2 j _ t event).2 (.inl i)
  have step : localStep W.toLinks i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact step.2.2.1 (halted_phase_persists run after halted)

/-- The unanswered child request remains unanswered for the entire
execution once its owner halts. A receipt alone cannot debit it. -/
theorem HaltReportTrace.settled_halt_with_credit_has_permanently_unanswered_request
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    (settled : trace.localInstall.mode = .settled)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (credit : 0 < (r.stateAt h (.inl i)).reportsDue) :
    ∃ a < trace.localInstall.installation, CountedSearchSend (G := W.toLinks) r i a ∧
      ∀ j, ∀ (debit : ReportDebitOccurrence W.toLinks r i j) (epoch : DebitRequestEpoch debit),
        epoch.requestSend ≠ a := by
  obtain ⟨a,before,request,unanswered⟩ :=
    trace.settled_halt_with_credit_has_old_unanswered_request run settled earlier credit
  refine ⟨a,before,request,?_⟩
  intro j debit epoch
  rcases lt_trichotomy j h with prior | rfl | later
  · exact unanswered j prior debit epoch
  · obtain ⟨labels,head⟩ := trace.labeledHead
    have same := (List.cons.inj (debit.head.symm.trans head)).1
    have port : debit.port = trace.parent := congrArg (fun entry : Nat × (Port × Packet) => entry.2.1) same
    exact (debit.nonparent (port ▸ trace.parentAtHalt)).elim
  · exact (trace.no_later_handler run later _ debit.serviceEvent).elim

/-- A packet actually delivered after this halt remains at the
receiver with its physical delivery label. -/
theorem HaltReportTrace.later_delivery_stays_buffered
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    {d p packet u} (after : h < d) (owner : W.target p = i)
    (delivered : r.events.get? d = some (.receive p packet,u))
    {n} (observed : d < n) :
    d ∈ inboxDeliveryLabels W.toLinks r i n := by
  have entered : d ∈ inboxDeliveryLabels W.toLinks r i (d+1) := by
    simp [inboxDeliveryLabels,inboxOccurrences,delivered,owner]
  rcases label_waits_or_serviced W.toLinks observed entered with present | ⟨j,dj,_,t,_,event,_⟩
  · exact present
  · exact (trace.no_later_handler run (after.trans (Nat.lt_of_succ_le dj)) t event).elim

/-- Fair delivery does not make a later child reply into a debit:
its exact FIFO occurrence reaches the halted endpoint and stays
there at every subsequent boundary. -/
theorem HaltReportTrace.fair_late_child_reply_stays_buffered
    [Countable Node] [Countable Port]
    (fair : r.IsFairExecution (tasks W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    {a p value state} (after : h ≤ a) (owner : W.source p = i)
    (sent : r.events.get? a = some (.send (W.reverse p) (.report value),state)) :
    ∃ d > a, ∃ t, r.events.get? d = some (.receive (W.reverse p) (.report value),t) ∧
      WireOccurrenceMatch r (W.reverse p) a d ∧
      ∀ n > d, d ∈ inboxDeliveryLabels W.toLinks r i n := by
  obtain ⟨d,ad,t,delivery,ordinal⟩ :=
    PointToPoint.network_send_eventually_received (endpoints W.toLinks) (processTasks W.toLinks)
      r (W.reverse p) fair sent
  have target : W.target (W.reverse p) = i := (W.toLinks.target_reverse p).trans owner
  exact ⟨d,ad,t,delivery,wire_match_of_link_ordinals fair.1 ordinal,
    fun n dn => trace.later_delivery_stays_buffered fair.1 (after.trans_lt ad) target delivery dn⟩


end DistributedAlgorithms.GHS.Protocol

