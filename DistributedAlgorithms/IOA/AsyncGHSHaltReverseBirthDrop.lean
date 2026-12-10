import DistributedAlgorithms.IOA.AsyncGHSHaltPeerHistory

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem internal_outbox_is_empty
    (run : r.IsExecution (network W.toLinks)) {i j t}
    (event : r.events.get? j = some (.internal i (),t)) :
    (r.stateAt j (.inl i)).outbox = [] := by
  have part : Participates (process W.toLinks i) (r.stateAt j (.inl i))
      (.internal i ()) (t (.inl i)) := (run.2 j _ t event).2 (.inl i)
  have move : localStep W.toLinks i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact move.2.2.2.2.1

omit [DecidableEq Node] [DecidableEq Port] in
private theorem level_descent_between {i : Node} {a b : Nat} (ordered : a ≤ b)
    (drop : (r.stateAt b (.inl i)).level < (r.stateAt a (.inl i)).level) :
    ∃ d, a ≤ d ∧ d < b ∧
      (r.stateAt (d+1) (.inl i)).level < (r.stateAt d (.inl i)).level := by
  induction b with
  | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero ordered
      subst this
      exact (lt_irrefl _ drop).elim
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le ordered with rfl | lt
      · exact (lt_irrefl _ drop).elim
      · have le : a ≤ b := Nat.lt_succ_iff.mp lt
        by_cases step : (r.stateAt (b+1) (.inl i)).level < (r.stateAt b (.inl i)).level
        · exact ⟨b,le,Nat.lt_succ_self b,step⟩
        · have lower : (r.stateAt b (.inl i)).level < (r.stateAt a (.inl i)).level :=
            lt_of_le_of_lt (Nat.le_of_not_lt step) drop
          obtain ⟨d,ad,db,desc⟩ := ih le lower
          exact ⟨d,ad,db.trans (Nat.lt_succ_self b),desc⟩

/-- Under completed-link certification, a fresh core birth on the
reverse orientation of the halt edge strictly precedes the peer's
parent-installation Initiate send on that edge. -/
theorem HaltReportTrace.reverse_fresh_core_precedes_peer_installation_send
    {i h birth level}
    (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r (W.reverse trace.parent) birth level)
    (linked : InitiatesUseCompletedLinks W r h) :
    birth < trace.peerInstall.sentAt := by
  rcases lt_trichotomy trace.peerInstall.sentAt birth with early | equal | later
  · have ph := trace.peerInstall.sendBeforeInstallation.trans
      (trace.peerInstall.installedBeforeObservation.trans (trace.sendBeforeDelivery.trans trace.beforeHalt))
    have completed := linked _ ph _ _ _ _ _ trace.peerInstall.sent
    rw [W.toLinks.reverse_reverse] at completed
    have revCompleted : (CompletedJoinGraph W r trace.peerInstall.sentAt).Adj
        (W.source (W.reverse trace.parent)) (W.target (W.reverse trace.parent)) := by
      rw [W.toLinks.source_reverse,W.toLinks.target_reverse]
      exact completed.symm
    exact (origin.fresh (completed_join_graph_mono W early.le revCompleted)).elim
  · obtain ⟨_,_,_,event,_,_⟩ := origin.completed
    have sent := trace.peerInstall.sent
    rw [equal] at sent
    have conflict := congrArg Prod.fst (Option.some.inj (sent.symm.trans event))
    cases conflict
  · exact later

/-- When the searching successor announcement occurs at a fresh core
birth on the reverse orientation of the halt edge (at `i`), its staged
Initiate is physically sent on `trace.parent` before the peer's
lower-tag parent-installation Initiate. By FIFO delivery and
non-deferred Initiate service, the peer installs the higher level
before `trace.sendAt`, exposing an actual installed-level decrease at
the peer before halt. -/
theorem HaltReportTrace.reverse_birth_lagged_peer_forces_drop
    (run : r.IsExecution (network W.toLinks))
    {i h birth} (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r (W.reverse trace.parent) birth (r.stateAt h (.inl i)).level)
    (announcement : CoreAnnouncementAt W.toLinks r trace.parent birth (r.stateAt h (.inl i)).level)
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ d < h, (r.stateAt (d+1) (.inl (W.target trace.parent))).level <
      (r.stateAt d (.inl (W.target trace.parent))).level := by
  let p := trace.parent
  let peer := W.target p
  let hi := (r.stateAt h (.inl i)).level
  let lo := (r.stateAt trace.sendAt (.inl peer)).level
  have birthBeforeSend : birth < trace.peerInstall.sentAt :=
    trace.reverse_fresh_core_precedes_peer_installation_send origin linked
  obtain ⟨remote,rest,after,atService,head,marked,ready,rank⟩ := announcement
  have effect : (after (.inl (W.source p))).outbox =
      (wake (W.incident (W.source p)) W.weight {r.stateAt birth (.inl (W.source p)) with inbox := rest}).outbox ++
        [(p,.initiate hi (W.weight p) .searching)] := by
    rw [service_head_effect run.2 atService head]
    change (receiveConnect (W.incident (W.source p)) W.weight
      {r.stateAt birth (.inl (W.source p)) with inbox := rest} p remote).outbox = _
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right marked]
    unfold emit
    dsimp [hi]
    rw [rank]
  have queued : (p,.initiate hi (W.weight p) .searching) ∈
      (r.stateAt (birth+1) (.inl (W.source p))).outbox := by
    have start : r.stateAt (birth+1) = after := by simp only [Path.stateAt,atService]
    rw [start,effect]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have peerSent : r.events.get? trace.peerInstall.sentAt =
      some (.send p (.initiate lo trace.peerInstall.core trace.peerInstall.mode),
        trace.peerInstall.sentState) := by
    have payload := trace.peerInstall.sent
    change r.events.get? trace.peerInstall.sentAt =
      some (.send (W.reverse (W.reverse p)) (.initiate
        (r.stateAt trace.sendAt (.inl (W.source (W.reverse p)))).level
        trace.peerInstall.core trace.peerInstall.mode),trace.peerInstall.sentState) at payload
    rw [W.toLinks.reverse_reverse,W.source_reverse] at payload
    exact payload
  obtain ⟨k,kBeforeSend,u,kEvent,kQueued,kCases⟩ := sent_initiate_handler_cases run peerSent
  have birthLtK : birth < k := by
    rcases lt_trichotomy k birth with early | equal | later
    · have inOut := kQueued birth early birthBeforeSend.le
      exact (List.not_mem_nil (internal_outbox_is_empty run atService ▸ inOut)).elim
    · subst equal
      rcases kCases with ⟨_,q,tail',_,kHead⟩ | ⟨kConn,tail',kHead,_,absorb | succ⟩
      · rw [head] at kHead
        cases kHead
      · rw [head] at kHead
        obtain ⟨pairEq,rfl⟩ := List.cons.inj kHead
        have eqRemote : remote = kConn := Packet.connect.inj (Prod.mk.inj pairEq).2
        subst eqRemote
        exact (Nat.not_lt_of_ge ready absorb.1).elim
      · rw [head] at kHead
        obtain ⟨pairEq,rfl⟩ := List.cons.inj kHead
        have eqRemote : remote = kConn := Packet.connect.inj (Prod.mk.inj pairEq).2
        subst eqRemote
        have steady : NoInstallation r (W.source p) (k+1) trace.peerInstall.sentAt := by
          intro s ks sa _ _ _ _ _ _ sEvent _
          exact List.not_mem_nil (internal_outbox_is_empty run sEvent ▸ kQueued s ks sa.le)
        have kept := (metadata_preserved_without_installation run birthBeforeSend steady).2.1
        have atNext : (r.stateAt (k+1) (.inl (W.source p))).level =
            (wake (W.incident (W.source p)) W.weight
              {r.stateAt k (.inl (W.source p)) with inbox := rest}).level := by
          have start : r.stateAt (k+1) = after := by simp only [Path.stateAt,atService]
          rw [start,service_head_effect run.2 atService head]
          change (receiveConnect (W.incident (W.source p)) W.weight
            {r.stateAt k (.inl (W.source p)) with inbox := rest} p remote).level = _
          unfold receiveConnect
          dsimp only
          rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right marked]
          rfl
        have eqLevel : lo = hi := by
          rw [succ.2.1,kept,atNext]
          exact rank.symm
        exact (lower.ne eqLevel).elim
    · exact later
  have absentAtK : (p,.initiate hi (W.weight p) .searching) ∉
      (r.stateAt k (.inl (W.source p))).outbox := by
    rw [internal_outbox_is_empty run kEvent]
    exact List.not_mem_nil
  obtain ⟨s1,_,s1LtK,t1,sentHi⟩ := outgoing_disappearance_has_send run
    (Nat.succ_le_of_lt birthLtK) queued absentAtK
  have s1BeforePeerSend : s1 < trace.peerInstall.sentAt := s1LtK.trans kBeforeSend
  have peerOrdinal : WireOccurrenceMatch r p trace.peerInstall.sentAt trace.peerInstall.delivery := by
    simpa [p,W.toLinks.reverse_reverse] using trace.peerInstall.ordinal
  have installHead := trace.peerInstall.installedHead
  rw [W.source_reverse] at installHead
  obtain ⟨delBeforeInstall,v,peerRecv,peerHere⟩ := inbox_occurrence_label_is_delivery W.toLinks
    (installHead ▸ List.mem_cons_self ..)
  have peerRecvP : r.events.get? trace.peerInstall.delivery =
      some (.receive p (.initiate lo trace.peerInstall.core trace.peerInstall.mode),v) := by
    simpa [p,peer,lo,W.toLinks.reverse_reverse] using peerRecv
  have sendLtDelivery : trace.peerInstall.sentAt < trace.peerInstall.delivery := by
    obtain ⟨a0,a0LtDel,_,sentA0,ordA0⟩ := receive_has_wire_occurrence run peerRecvP
    have sameSend : a0 = trace.peerInstall.sentAt :=
      wire_occurrence_send_unique sentA0 peerSent ordA0 peerOrdinal
    exact sameSend ▸ a0LtDel
  obtain ⟨d1,_,d1LtPeerDel,u1,recvHi,_⟩ := wire_occurrence_earlier_sends_matched run
    sendLtDelivery peerOrdinal s1BeforePeerSend sentHi
  have installLabels : inboxDeliveryLabels W.toLinks r peer trace.peerInstall.installation =
      trace.peerInstall.delivery :: trace.peerInstall.deliveryLabels.map Prod.fst := by
    rw [inboxDeliveryLabels,installHead]
    rfl
  obtain ⟨j1,_,j1LtInstall,t1',rest1,j1Event,j1Labeled⟩ :=
    earlier_delivery_serviced_before_later_head W.toLinks
      recvHi peerRecv rfl peerHere d1LtPeerDel delBeforeInstall installLabels
  cases front : inboxOccurrences W.toLinks r peer j1 with
  | nil =>
      rw [inboxDeliveryLabels,front] at j1Labeled
      cases j1Labeled
  | cons entry labels =>
      obtain ⟨d,q,packet⟩ := entry
      have sameD : d = d1 := by
        rw [inboxDeliveryLabels,front] at j1Labeled
        exact List.cons.inj j1Labeled |>.1
      subst d
      obtain ⟨_,_,actual,_⟩ := inbox_occurrence_label_is_delivery W.toLinks
        (front ▸ List.mem_cons_self ..)
      obtain ⟨revEq,pktEq⟩ := PointToPoint.Action.receive.inj
        (congrArg Prod.fst (Option.some.inj (actual.symm.trans recvHi)))
      subst pktEq
      have inboxEq : (r.stateAt j1 (.inl peer)).inbox =
          (q,.initiate hi (W.weight p) .searching) :: labels.map Prod.snd := by
        rw [← inbox_occurrences_erase W.toLinks run peer j1,front]
        rfl
      have hiAfter : (r.stateAt (j1+1) (.inl peer)).level = hi := by
        have nextSt : r.stateAt (j1+1) = t1' := by simp only [Path.stateAt,j1Event]
        rw [nextSt,service_head_effect run.2 j1Event inboxEq]
        exact dispatch_initiate_sets_level ..
      have j1NextLeSend : j1 + 1 ≤ trace.sendAt :=
        Nat.succ_le_of_lt (j1LtInstall.trans trace.peerInstall.installedBeforeObservation)
      have dropAtSend : (r.stateAt trace.sendAt (.inl peer)).level <
          (r.stateAt (j1+1) (.inl peer)).level := by
        rw [hiAfter]
        exact lower
      obtain ⟨d,_,dLtSend,desc⟩ := level_descent_between j1NextLeSend dropAtSend
      exact ⟨d,dLtSend.trans (trace.sendBeforeDelivery.trans trace.beforeHalt),desc⟩


end DistributedAlgorithms.GHS.Protocol

