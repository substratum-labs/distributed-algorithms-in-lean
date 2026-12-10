import DistributedAlgorithms.IOA.AsyncGHSSettledProbeDischarge
import DistributedAlgorithms.IOA.AsyncGHSTestRetryBudget
import DistributedAlgorithms.IOA.AsyncGHSSearchCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem DebitRequestEpoch.outbox_empty_at_installation
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) :
    (r.stateAt epoch.installation (.inl (G.target debit.port))).outbox = [] := by
  let peer := G.target debit.port
  have part : Participates (process G peer) (r.stateAt epoch.installation (.inl peer))
      (.internal peer ()) (epoch.installedState (.inl peer)) :=
    (run.2 epoch.installation _ _ epoch.installationEvent).2 (.inl peer)
  have move : localStep G peer (r.stateAt epoch.installation (.inl peer))
      (.internal peer ()) (epoch.installedState (.inl peer)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,peer] using part
  exact move.2.2.2.2.1

/-- Before the first change of a probe inherited by a settled installation,
its owner cannot physically send another Test on any port. The prefix
accounts for explicit Rejects so a retry really retires a previous slot. -/
theorem DebitRequestEpoch.no_test_send_while_inherited_slot_persists
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    {k p} (beforeReport : k ≤ debit.sentAt)
    (kept : ∀ h, epoch.installation ≤ h → h ≤ k →
      (r.stateAt h (.inl (G.target debit.port))).testing = some p)
    (counts : ∀ j < k, ProbeMessageInvariant G (r.stateAt j))
    {a e l f t} (after : epoch.installation ≤ a) (before : a ≤ k)
    (owner : G.source e = G.target debit.port)
    (sent : r.events.get? a = some (.send e (.test l f),t)) : False := by
  obtain ⟨j,ja,_,queued,cause⟩ :=
    physical_test_has_searching_installation_or_retired_port run sent
      (fun j past => counts j (past.trans_le before))
  have jk : j < k := ja.trans_le before
  have later : epoch.installation < j := by
    rcases lt_trichotomy j epoch.installation with earlier | equal | later
    · have held := queued epoch.installation earlier after
      rw [owner,epoch.outbox_empty_at_installation run] at held
      exact (List.not_mem_nil held).elim
    · have post : r.stateAt (epoch.installation+1) = epoch.installedState := by
        simp only [Path.stateAt,epoch.installationEvent]
      have head := (inbox_occurrences_erase G run (G.target debit.port) epoch.installation).symm
      rw [epoch.installationHead,List.map_cons,settled] at head
      have staged := queued (j+1) (Nat.lt_succ_self j) ja
      rw [owner,equal,post,service_head_effect run.2 epoch.installationEvent head] at staged
      simp [dispatch,receiveInitiate,epoch.outbox_empty_at_installation run] at staged
    · exact later
  rcases cause with installation | ⟨q,_,retired⟩
  · obtain ⟨q,u,level,name,mode,tail,event,head⟩ := installation
    rw [owner] at event head
    exact epoch.stable j later (jk.trans_le beforeReport) u q level name mode tail event head
  · have old := retired.1
    have new := retired.2.1
    rw [owner] at old new
    have equal := Option.some.inj (old.symm.trans (kept j later.le jk.le))
    exact new (equal.symm ▸ kept (j+1) (later.le.trans (Nat.le_succ j)) jk)

private theorem explicit_reply_has_ready_test
    (run : r.IsExecution (network G)) {a e msg t}
    (reply : testReply msg = true)
    (sent : r.events.get? a = some (.send (G.reverse e) msg,t)) :
    ∃ j < a, ∃ test : ReadyTestOccurrence G r j,
      test.wire = e ∧ test.sentAt < j := by
  have ofReady {j : Nat} (jBefore : j < a) {u l f tail}
      (service : r.events.get? j = some (.internal (G.source (G.reverse e)) (),u))
      (head : (r.stateAt j (.inl (G.source (G.reverse e)))).inbox =
        (G.reverse e,.test l f) :: tail)
      (ready : l ≤ (wake (G.incident (G.source (G.reverse e))) G.weight
        {r.stateAt j (.inl (G.source (G.reverse e))) with inbox := tail}).level) :
      ∃ j < a, ∃ test : ReadyTestOccurrence G r j, test.wire = e ∧ test.sentAt < j := by
    obtain ⟨test,wire⟩ := ready_test_has_physical_origin run service head ready
    rw [G.reverse_reverse] at wire
    have mem : (test.receivedAt,G.reverse test.wire,.test test.level test.core) ∈
        inboxOccurrences G r (G.target test.wire) j := by simp [test.head]
    have before := (inbox_occurrence_label_is_delivery G mem).1
    obtain ⟨b,earlier,v,physical,rank⟩ := receive_has_wire_occurrence run test.received
    have same := wire_occurrence_send_unique test.sent physical test.ordinal rank
    exact ⟨j,jBefore,test,wire,same.trans_lt (earlier.trans before)⟩
  cases msg with
  | accept =>
    obtain ⟨j,earlier,u,l,f,tail,event,head,ready,_⟩ := sent_accept_has_test_service run sent
    exact ofReady earlier event head ready
  | reject =>
    obtain ⟨j,earlier,u,l,f,tail,event,head,ready,_,_⟩ := sent_reject_has_test_service run sent
    exact ofReady earlier event head ready
  | connect | initiate | test | report | changeRoot => cases reply

/-- An explicit reply that first changes a settled installation's
inherited probe answers a physical Test sent before that installation.
The other discharge case is a ready matching-core Test in the reverse
direction, which is not treated as an explicit reply. -/
theorem DebitRequestEpoch.inherited_probe_discharge_cases_by_request_age
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled) {p : Port}
    (inherited : (r.stateAt epoch.installation (.inl (G.target debit.port))).testing = some p)
    (counts : ∀ k < debit.sentAt, ProbeMessageInvariant G (r.stateAt k)) :
    let peer := G.target debit.port
    ∃ k, epoch.installation < k ∧ k < debit.sentAt ∧
      ∃ t msg tail, r.events.get? k = some (.internal peer (),t) ∧
        (r.stateAt k (.inl peer)).inbox = (p,msg) :: tail ∧
        (t (.inl peer)).testing ≠ some p ∧
        (∀ h, epoch.installation ≤ h → h ≤ k → (r.stateAt h (.inl peer)).testing = some p) ∧
        ((testReply msg = true ∧ ∃ a d u v j,
          j < a ∧ a < d ∧ d < k ∧
          r.events.get? a = some (.send (G.reverse p) msg,u) ∧
          r.events.get? d = some (.receive (G.reverse p) msg,v) ∧
          WireOccurrenceMatch r (G.reverse p) a d ∧
          ∃ test : ReadyTestOccurrence G r j, test.wire = p ∧ test.sentAt < epoch.installation) ∨
        (∃ l f, msg = .test l f ∧
          let woken := wake (G.incident peer) G.weight {r.stateAt k (.inl peer) with inbox := tail}
          l ≤ woken.level ∧ f = woken.core)) := by
  obtain ⟨k,after,before,t,msg,tail,service,head,changed,kept,⟨a,d,u,v,ad,dk,sent,received,ordinal⟩,cause⟩ :=
    epoch.inherited_probe_discharge run settled inherited (fun k _ past => counts k past)
  refine ⟨k,after,before,t,msg,tail,service,head,changed,kept,?_⟩
  rcases cause with reply | matched
  · obtain ⟨j,ja,test,wire,aj⟩ := explicit_reply_has_ready_test run reply sent
    have owner := (inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)).1
    have physical := test.sent
    rw [wire] at physical
    have older : test.sentAt < epoch.installation := by
      by_contra! late
      exact epoch.no_test_send_while_inherited_slot_persists run settled before.le kept
        (fun h past => counts h (past.trans before)) late
        (aj.trans (ja.trans (ad.trans dk))).le owner physical
    exact Or.inl ⟨reply,a,d,u,v,j,ja,ad,dk,sent,received,ordinal,test,wire,older⟩
  · exact Or.inr matched

/-- A genuine Accept that discharges an inherited probe still bounds a
remaining Basic port in the settled Report. The probe was sent before the
installation, but its contribution enters after the reset. -/
theorem DebitRequestEpoch.inherited_accept_covers_basic_port
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled)
    {k p q t tail} (after : epoch.installation < k) (before : k < debit.sentAt)
    (service : r.events.get? k = some (.internal (G.target debit.port) (),t))
    (head : (r.stateAt k (.inl (G.target debit.port))).inbox = (p,.accept) :: tail)
    (kept : ∀ h, epoch.installation ≤ h → h ≤ k →
      (r.stateAt h (.inl (G.target debit.port))).testing = some p)
    (counts : ∀ h < k, ProbeMessageInvariant G (r.stateAt h))
    (owner : G.source q = G.target debit.port)
    (basic : (r.stateAt debit.sentAt (.inl (G.target debit.port))).status q = .basic) :
    ∃ exchange : AcceptExchange G r k (G.target debit.port) p,
      exchange.testSend < epoch.installation ∧ G.weight p ≤ G.weight q ∧
      ReportContribution G r (G.weight p) (G.target debit.port) debit.sentAt := by
  obtain ⟨exchange⟩ := buffered_accept_has_exchange run k (head ▸ List.mem_cons_self ..)
  have testBefore := exchange.timeTest.trans (exchange.timeReply.trans
    (exchange.timeSend.trans (exchange.timeDelivery.trans exchange.timeBuffered)))
  have older : exchange.testSend < epoch.installation := by
    by_contra! late
    exact epoch.no_test_send_while_inherited_slot_persists run settled before.le kept counts
      late testBefore.le exchange.sourcePort exchange.testSendEvent
  have probeBasic : (r.stateAt (exchange.probeService+1) (.inl (G.target debit.port))).status q = .basic := by
    by_contra nonbasic
    exact nonbasic_persists run.2
      (exchange.timeProbe.trans_le (testBefore.trans before).le) nonbasic basic
  have post : r.stateAt (exchange.probeService+1) = exchange.afterProbe := by
    simp only [Path.stateAt,exchange.probeEvent]
  rw [post,service_head_effect run.2 exchange.probeEvent exchange.probeHead] at probeBasic
  have incident := (G.incident_exact _ _).2 owner
  have bound := exchange.probeResult.least_basic_after_dispatch |>.2.2 q incident probeBasic
  exact ⟨exchange,older,bound,.hold (.accept service head rfl) before
    (fun h start => epoch.stable h ((Nat.succ_le_succ after.le).trans start))⟩

/-- If a settled Report's inherited probe still crosses the completed
component at transmission, it was discharged by an Accept. The ready
matching Test and explicit Reject cases would put its endpoints in the
same completed component. -/
theorem DebitRequestEpoch.crossing_inherited_probe_contributes_to_report
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {i n} {debit : ReportDebitOccurrence W.toLinks r i n} (epoch : DebitRequestEpoch debit)
    (settled : epoch.mode = .settled) {p q : Port}
    (inherited : (r.stateAt epoch.installation (.inl (W.target debit.port))).testing = some p)
    (outside : ¬ (CompletedJoinGraph W r debit.sentAt).Reachable (W.source p) (W.target p))
    (good : InitiatesUseCompletedLinks W r debit.sentAt)
    (counts : ∀ h < debit.sentAt, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (owner : W.source q = W.target debit.port)
    (basic : (r.stateAt debit.sentAt (.inl (W.target debit.port))).status q = .basic) :
    ∃ k, epoch.installation < k ∧ k < debit.sentAt ∧
      ∃ exchange : AcceptExchange W.toLinks r k (W.target debit.port) p,
        exchange.testSend < epoch.installation ∧ W.weight p ≤ W.weight q ∧
        ReportContribution W.toLinks r (W.weight p) (W.target debit.port) debit.sentAt := by
  obtain ⟨k,after,before,t,msg,tail,service,head,_,kept,_,cause⟩ :=
    epoch.inherited_probe_discharge run settled inherited (fun h _ past => counts h past)
  have noRejection (why : RejectionCause (W.incident (W.target debit.port)) W.weight
      {r.stateAt k (.inl (W.target debit.port)) with inbox := tail} msg) : False := by
    have history := rejection_service_already_connects_endpoints W run distinct ⟨t,service⟩ head why
    exact outside ((good.reachable before.le history).mono (completed_join_graph_mono W before.le))
  rcases cause with reply | ⟨l,f,rfl,ready,same⟩
  · cases msg with
    | accept =>
      obtain ⟨exchange,older,bound,contribution⟩ := epoch.inherited_accept_covers_basic_port run settled
        after before service head kept (fun h past => counts h (past.trans before)) owner basic
      exact ⟨k,after,before,exchange,older,bound,contribution⟩
    | reject => exact (noRejection .explicit).elim
    | connect | initiate | test | report | changeRoot => cases reply
  · exact (noRejection (.sameCore ready same)).elim

/-- Every incident port that remains Basic at a settled Report is
bounded by an actual Accept when the sender inherited a live probe.
The Accept can resolve the original probe or one of its later retries. -/
theorem DebitRequestEpoch.settled_report_with_inherited_probe_covers_basic
    {i n} {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G)) (settled : epoch.mode = .settled) {p q : Port}
    (inherited : (r.stateAt epoch.installation (.inl (G.target debit.port))).testing = some p)
    (owner : G.source q = G.target debit.port)
    (basic : (r.stateAt debit.sentAt (.inl (G.target debit.port))).status q = .basic) :
    ∃ k e, epoch.installation < k ∧ k < debit.sentAt ∧
      ∃ _exchange : AcceptExchange G r k (G.target debit.port) e, G.weight e ≤ G.weight q ∧
        ReportContribution G r (G.weight e) (G.target debit.port) debit.sentAt := by
  let peer := G.target debit.port
  have head := (inbox_occurrences_erase G run peer epoch.installation).symm
  rw [epoch.installationHead,List.map_cons,settled] at head
  have post : r.stateAt (epoch.installation+1) = epoch.installedState := by
    simp only [Path.stateAt,epoch.installationEvent]
  have live : (r.stateAt (epoch.installation+1) (.inl peer)).testing ≠ none := by
    rw [post,service_head_effect run.2 epoch.installationEvent head]
    change (r.stateAt epoch.installation (.inl peer)).testing ≠ none
    rw [inherited]
    exact Option.some_ne_none _
  have ready := (sent_report_has_ready_minimum run debit.sendEvent).2.2.1
  rw [G.source_reverse] at ready
  exact live_slot_empty_later_covers_basic run epoch.beforeReport epoch.stable live ready owner basic


end DistributedAlgorithms.GHS.Protocol

