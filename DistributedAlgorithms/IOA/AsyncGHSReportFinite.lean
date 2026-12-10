import DistributedAlgorithms.IOA.AsyncGHSTestFiniteness
import DistributedAlgorithms.IOA.AsyncGHSReportSnapshot
import DistributedAlgorithms.IOA.AsyncGHSOutboxFlush
import DistributedAlgorithms.IOA.AsyncGHSRelayRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private def ReportOn (r : Path (Config Node Port) (Action Node Port)) (p : Port) (n : Nat) : Prop :=
  ∃ value t, r.events.get? n = some (.send p (.report value),t)

private theorem uniform_report_bound {α : Type} [Finite α] {P : α → Nat → Prop}
    (individual : ∀ q, ∃ b, ∀ n, P q n → n < b) :
    ∃ bound, ∀ q n, P q n → n < bound := by
  classical
  let bound (q : α) := (individual q).choose
  obtain ⟨last,upper⟩ := (Set.finite_range bound).bddAbove
  exact ⟨last,fun q n h => ((individual q).choose_spec n h).trans_le (upper ⟨q,rfl⟩)⟩

private theorem physical_report_uses_branch_edge (W : WeightedLinks Node Port)
    (run : r.IsExecution (network W.toLinks)) {e n}
    (sent : ReportOn r e n) :
    (BranchGraph W (r.stateAt n)).Adj (W.source e) (W.target e) := by
  obtain ⟨v,t,hit⟩ := sent
  have parent := sent_report_uses_parent run hit
  obtain ⟨j,before,_,level,core,mode,tail,_,head⟩ :=
    parent_port_has_earlier_initiate run n parent
  obtain ⟨owner,d,delivered,u,receive⟩ :=
    inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)
  obtain ⟨a,earlier,z,input,_⟩ := receive_has_wire_residence run receive
  have edge : InitiatedEdge W.toLinks r n (W.target e) (W.source e) :=
    ⟨W.reverse e,W.source_reverse e,(W.target_reverse e).trans owner,
      a,earlier.trans (delivered.trans before),level,core,mode,z,input⟩
  exact (initiated_edge_in_branch_graph W run edge).symm

private theorem test_reply_pops (run : r.IsExecution (network G))
    {j i p t tail} {reply : TestReply} (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,reply.packet) :: tail) :
    (t (.inl i)).inbox = tail := by
  rw [service_head_effect run.2 event head]
  let s : State Port := {r.stateAt j (.inl i) with inbox := tail}
  cases reply with
  | accept =>
    change (relayReport (updateBest {s with testing := none} p (some (G.weight p)))).inbox = tail
    have same : (updateBest {s with testing := none} p (some (G.weight p))).inbox = tail := by
      unfold updateBest
      split <;> rfl
    unfold relayReport
    split
    · split <;> exact same
    · exact same
  | reject =>
    change (probe (G.incident i) G.weight (rejectBasic s p)).inbox = tail
    rw [probe_inbox]
    unfold rejectBasic
    split <;> rfl

private structure ReplyService (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) where
  wire : Port
  reply : TestReply
  deliveredAt : Nat
  deliveryState : Config Node Port
  serviceState : Config Node Port
  labels : List (Nat × (Port × Packet))
  received : r.events.get? deliveredAt = some (.receive wire reply.packet,deliveryState)
  handled : r.events.get? j = some (.internal (G.target wire) (),serviceState)
  head : inboxOccurrences G r (G.target wire) j =
    (deliveredAt,G.reverse wire,reply.packet) :: labels

private theorem reply_service_origin (run : r.IsExecution (network G))
    {j i p t tail} {reply : TestReply} (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,reply.packet) :: tail) :
    Nonempty (ReplyService G r j) := by
  obtain ⟨d,_,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery G (labeled ▸ List.mem_cons_self ..)
  have service : r.events.get? j = some (.internal (G.target (G.reverse p)) (),t) := owner.symm ▸ event
  have proper : inboxOccurrences G r (G.target (G.reverse p)) j =
      (d,p,reply.packet) :: labels := owner.symm ▸ labeled
  exact ⟨⟨G.reverse p,reply,d,v,t,labels,received,service,
    by simpa only [G.reverse_reverse] using proper⟩⟩

private theorem ReplyService.same_delivery_same_service (run : r.IsExecution (network G))
    {j k} (first : ReplyService G r j) (second : ReplyService G r k)
    (same : first.deliveredAt = second.deliveredAt) : j = k := by
  have sameWire := (PointToPoint.Action.receive.inj (Prod.mk.inj
    (Option.some.inj (first.received.symm.trans (same ▸ second.received)))).1).1
  have gone {j k} (service : ReplyService G r j) (later : j < k) :
      service.deliveredAt ∉ inboxDeliveryLabels G r (G.target service.wire) k := by
    have erased := inbox_occurrences_erase G run (G.target service.wire) j
    rw [service.head,List.map_cons] at erased
    exact consumed_head_label_cannot_recur service.handled service.head
      (test_reply_pops run service.handled erased.symm) later
  rcases lt_trichotomy j k with earlier | equal | later
  · have listed : second.deliveredAt ∈ inboxDeliveryLabels G r (G.target second.wire) k := by
      simp [inboxDeliveryLabels,second.head]
    have atWire : second.deliveredAt ∈ inboxDeliveryLabels G r (G.target first.wire) k := by
      rwa [sameWire]
    exact (gone first earlier (same.symm ▸ atWire)).elim
  · exact equal
  · have listed : first.deliveredAt ∈ inboxDeliveryLabels G r (G.target first.wire) j := by
      simp [inboxDeliveryLabels,first.head]
    have atWire : first.deliveredAt ∈ inboxDeliveryLabels G r (G.target second.wire) j := by
      rwa [←sameWire]
    exact (gone second later (same ▸ atWire)).elim

private theorem reply_services_bounded (run : r.IsExecution (network G)) {b : Nat}
    (receivedBefore : ∀ n p (reply : TestReply) t,
      r.events.get? n = some (.receive p reply.packet,t) → n < b) :
    ∃ cutoff, ∀ j, ReplyService G r j → j < cutoff := by
  classical
  let services := {j : Nat | Nonempty (ReplyService G r j)}
  let origin (j : services) := j.property.some
  let delivery (j : services) : Fin b :=
    ⟨(origin j).deliveredAt,receivedBefore _ _ _ _ (origin j).received⟩
  have injective : Function.Injective delivery := by
    intro j k equal
    exact Subtype.ext ((origin j).same_delivery_same_service run (origin k) (congrArg Fin.val equal))
  let finite : Finite services := Finite.of_injective delivery injective
  obtain ⟨last,upper⟩ := (Set.toFinite services).bddAbove
  exact ⟨last+1,fun j actual => Nat.lt_succ_of_le (upper ⟨actual⟩)⟩

private theorem bounded_report_inputs (run : r.IsExecution (network G))
    {i : Node} {eligible : Port → Prop} {b : Nat}
    (before : ∀ p n, eligible p → ReportOn r (G.reverse p) n → n < b) :
    ∃ cutoff, ∀ j (debit : ReportDebitOccurrence G r i j), eligible debit.port → j < cutoff := by
  classical
  let services := {j : Nat | ∃ debit : ReportDebitOccurrence G r i j, eligible debit.port}
  let origin (j : services) := j.property.choose
  let sendIndex (j : services) : Fin b :=
    ⟨(origin j).sentAt,before _ _ j.property.choose_spec ⟨_,_,(origin j).sendEvent⟩⟩
  have inj : Function.Injective sendIndex := by
    intro j k same
    have matchSend := congrArg Fin.val same
    apply Subtype.ext
    rcases lt_trichotomy j.val k.val with earlier | equal | later
    · exact ((origin j).distinct_send run earlier (origin k) matchSend).elim
    · exact equal
    · exact ((origin k).distinct_send run later (origin j) matchSend.symm).elim
  let finite : Finite services := Finite.of_injective sendIndex inj
  obtain ⟨last,upper⟩ := (Set.toFinite services).bddAbove
  exact ⟨last+1,fun j actual selected => Nat.lt_succ_of_le (upper ⟨actual,selected⟩)⟩

section Fair

variable [Countable Node] [Countable Port] [Finite Node] [Finite Port]

/-- In a live weakly fair run with acyclic actual Branch graphs,
physical Report traffic is bounded in time. Once the finite probe
and installation triggers have ceased, the only cause is a
nonparent Report, which does not backtrack on a forest. -/
theorem branch_forest_report_indices_bounded
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ cutoff, ∀ n, (∃ p, ReportOn r p n) → n < cutoff := by
  classical
  obtain ⟨initEnd,_,_,installFree,_⟩ := stable_control_suffix_of_branch_forest W fair live onePort forest
  obtain ⟨probeEnd,noTest,noReply⟩ := branch_forest_probe_traffic_bounded W fair live onePort forest
  obtain ⟨readyEnd,readyBefore⟩ := ready_tests_from_old_sends_have_bounded_service fair.1 probeEnd
  let tracked (_ : Port) (m : Packet) := ∃ reply : TestReply, m = reply.packet
  have sendBound : ∀ n p m t, tracked p m → r.events.get? n = some (.send p m,t) → n < probeEnd := by
    intro n p m t selected sent
    obtain ⟨reply,rfl⟩ := selected
    exact Nat.lt_of_not_ge (fun later => noReply n later p reply t sent)
  obtain ⟨receivedEnd,receivedBefore⟩ := bounded_packet_receives fair.1 tracked sendBound
  obtain ⟨replyEnd,replyBefore⟩ := reply_services_bounded fair.1
    (fun n p reply t hit => receivedBefore n p _ t ⟨reply,rfl⟩ hit)
  let seeds := max initEnd (max readyEnd replyEnd)
  let marks (n : Nat) := BranchGraph W (r.stateAt n)
  let history := Set.range marks
  let H : SimpleGraph Node := sSup history
  have ordered : DirectedOn (· ≤ ·) history := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨marks (max i j),⟨_,rfl⟩,branch_graph_mono W fair.1.2 (le_max_left i j),
      branch_graph_mono W fair.1.2 (le_max_right i j)⟩
  have allForests : ∀ Q ∈ history, Q.IsAcyclic := by
    rintro _ ⟨n,rfl⟩
    exact forest n
  have forestH : H.IsAcyclic := isAcyclic_sSup_of_isAcyclic_directedOn history allForests ordered
  have held (n : Nat) : marks n ≤ H := le_sSup ⟨n,rfl⟩
  have usesH {e n} (sent : ReportOn r e n) : H.Adj (W.source e) (W.target e) :=
    held n (physical_report_uses_branch_edge W fair.1 sent)
  let rank (e : Port) := (relaySourceSide H (W.source e) (W.target e)).ncard
  have perPort (e : Port) : ∃ b, ∀ n, ReportOn r e n → n < b := by
    refine (measure rank).wf.induction (C := fun e => ∃ b, ∀ n, ReportOn r e n → n < b) e ?_
    intro e ih
    by_cases adjacent : H.Adj (W.source e) (W.target e)
    · let i := W.source e
      let predecessor (p : Port) := H.Adj (W.source (W.reverse p)) (W.target (W.reverse p)) ∧
        W.target (W.reverse p) = i ∧ W.source (W.reverse p) ≠ W.target e
      have previous (p : Port) : ∃ b, ∀ n, predecessor p ∧ ReportOn r (W.reverse p) n → n < b := by
        by_cases eligible : predecessor p
        · obtain ⟨previousEdge,touch,different⟩ := eligible
          have next : H.Adj (W.target (W.reverse p)) (W.target e) := touch.symm ▸ adjacent
          have grows := relaySourceSide_card_lt H forestH previousEdge next different
          have smaller : rank (W.reverse p) < rank e := by
            change (relaySourceSide H (W.source (W.reverse p)) (W.target (W.reverse p))).ncard <
              (relaySourceSide H (W.source e) (W.target e)).ncard
            simpa only [touch,i] using grows
          obtain ⟨b,cut⟩ := ih (W.reverse p) smaller
          exact ⟨b,fun n h => cut n h.2⟩
        · exact ⟨0,fun n h => (eligible h.1).elim⟩
      obtain ⟨inputEnd,inputBefore⟩ := uniform_report_bound previous
      obtain ⟨relayEnd,relayBefore⟩ := bounded_report_inputs (i := i) fair.1
        (fun p n prior sent => inputBefore p n ⟨prior,sent⟩)
      let start := max seeds relayEnd
      obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair (i := i) (first := start) (fun n _ => live n i)
      obtain ⟨afterStart,empty⟩ := flush.empty_at_end
      refine ⟨finish,fun n physical => ?_⟩
      obtain ⟨value,t,sent⟩ := physical
      obtain ⟨j,prior,u,p,msg,tail,service,head,trigger,window⟩ :=
        sent_report_has_actual_staging_window fair.1 sent
      have stage : j < start := by
        by_contra! later
        have seedBefore : seeds ≤ j := (le_max_left ..).trans later
        cases msg with
        | connect | changeRoot => exact trigger.elim
        | initiate l f mode =>
          have old : initEnd ≤ j := (le_max_left ..).trans seedBefore
          exact installFree i (j+1) (old.trans (Nat.le_succ j)) j old (Nat.lt_succ_self j)
            u p l f mode tail service head
        | test l f =>
          obtain ⟨test,_⟩ := ready_test_has_physical_origin fair.1 service head trigger
          have wasOld : test.sentAt < probeEnd := Nat.lt_of_not_ge
            (fun tooLate => noTest test.sentAt tooLate test.wire test.level test.core test.sendState test.sent)
          have after : readyEnd ≤ j := ((le_max_left readyEnd replyEnd).trans (le_max_right ..)).trans seedBefore
          exact (readyBefore j test wasOld).not_ge after
        | accept =>
          obtain ⟨origin⟩ := reply_service_origin fair.1 (reply := .accept) service head
          exact (replyBefore j origin).not_ge
            (((le_max_right readyEnd replyEnd).trans (le_max_right ..)).trans seedBefore)
        | reject =>
          obtain ⟨origin⟩ := reply_service_origin fair.1 (reply := .reject) service head
          exact (replyBefore j origin).not_ge
            (((le_max_right readyEnd replyEnd).trans (le_max_right ..)).trans seedBefore)
        | report previous =>
          obtain ⟨debit⟩ := nonparent_report_has_debit_occurrence fair.1 service head trigger
          have label := (inbox_occurrences_erase W.toLinks fair.1 i j).trans head
          rw [debit.head,List.map_cons] at label
          have samePort := (Prod.mk.inj (List.cons.inj label).1).1
          have owner := (inbox_packet_has_receive fair.1 j (head ▸ List.mem_cons_self ..)).1
          have afterInstall : initEnd ≤ j := (le_max_left ..).trans seedBefore
          have noInstall : NoInstallation r i j n := by
            intro h lower upper
            exact installFree i n (afterInstall.trans prior.le) h (afterInstall.trans lower) upper
          have parentStable := (metadata_preserved_without_installation fair.1 prior.le noInstall).2.2
          have parent := (sent_report_uses_parent fair.1 sent)
          have portDifferent : p ≠ e := fun same => trigger (same.symm ▸ (parentStable.symm.trans parent))
          have before := usesH (show ReportOn r (W.reverse debit.port) debit.sentAt from
            ⟨_,_,debit.sendEvent⟩)
          have selected : predecessor debit.port := by
            refine ⟨before,?_,?_⟩
            · rw [samePort,W.target_reverse]
              exact owner
            · rw [samePort,W.source_reverse]
              exact fun eq => portDifferent (onePort owner eq)
          exact (relayBefore j debit selected).not_ge ((le_max_right ..).trans later)
      by_contra! notBefore
      have pending := window finish (stage.trans_le afterStart) notBefore
      change (e,Packet.report value) ∈ (r.stateAt finish (.inl i)).outbox at pending
      rw [empty] at pending
      exact List.not_mem_nil pending
    · exact ⟨0,fun n sent => (adjacent (usesH sent)).elim⟩
  obtain ⟨allBefore,all⟩ := uniform_report_bound perPort
  exact ⟨allBefore,fun n ⟨p,sent⟩ => all p n sent⟩


end Fair

end DistributedAlgorithms.GHS.Protocol

