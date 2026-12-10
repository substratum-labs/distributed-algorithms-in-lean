import DistributedAlgorithms.IOA.AsyncGHSParentAcceptChronology

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem handler_has_empty_outbox (run : r.IsExecution (network G))
    {j i t} (event : r.events.get? j = some (.internal i (),t)) :
    (r.stateAt j (.inl i)).outbox = [] := by
  have part : Participates (process G i) (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 j _ t event).2 (.inl i)
  have moved : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact moved.2.2.2.2.1

/-- Recover the generating handler and uninterrupted outbox presence
of a physical send whose local dispatch origin is known. -/
private theorem send_has_dispatch_staging
    (run : r.IsExecution (network G)) {n e t packet}
    (sent : r.events.get? n = some (.send e packet,t))
    {cause : State Port → Port → Packet → Prop}
    (wakeOld : ∀ s, (e,packet) ∈ (wake (G.incident (G.source e)) G.weight s).outbox →
      (e,packet) ∈ s.outbox)
    (origin : ∀ s p m, (e,packet) ∈ (dispatch (G.incident (G.source e)) G.weight s p m).outbox →
      (e,packet) ∈ s.outbox ∨ cause s p m) :
    ∃ j < n, ∃ u p m tail,
      r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,m) :: tail ∧
      cause {r.stateAt j (.inl (G.source e)) with inbox := tail} p m ∧
      ∀ k, j < k → k ≤ n → (e,packet) ∈ (r.stateAt k (.inl (G.source e))).outbox := by
  obtain ⟨j,before,a,u,event,absent,window⟩ :=
    staged_packet_has_stable_window run n (sent_packet_in_outbox run sent)
  have next : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have staged := next ▸ (window (j+1) (Nat.lt_succ_self _) before).1
  have part : Participates (process G (G.source e)) (r.stateAt j (.inl (G.source e))) a
      (u (.inl (G.source e))) := (run.2 j a u event).2 (.inl (G.source e))
  unfold Participates at part
  split at part
  · exact (absent (part ▸ staged)).elim
  · rcases local_outbox_origin (cause := cause) wakeOld origin part staged with previous |
      ⟨p,m,tail,rfl,head,produces⟩
    · exact (absent previous).elim
    · exact ⟨j,before,u,p,m,tail,event,head,produces,fun k after before => (window k after before).1⟩

/-- An earlier physical Initiate send on the same wire already took
place when the producing Test handler of this physical Accept began. -/
theorem initiate_send_precedes_later_accept_handler
    (run : r.IsExecution (network G)) {a b e l f mode t u}
    (before : a < b)
    (initiate : r.events.get? a = some (.send e (.initiate l f mode),t))
    (accept : r.events.get? b = some (.send e .accept,u)) :
    ∃ j, a < j ∧ j < b ∧ ∃ v level core tail,
      r.events.get? j = some (.internal (G.source e) (),v) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e,.test level core) :: tail ∧
      let current := wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := tail}
      level ≤ current.level ∧ core ≠ current.core ∧
      ∀ k, j < k → k ≤ b → (e,Packet.accept) ∈ (r.stateAt k (.inl (G.source e))).outbox := by
  obtain ⟨i,first,post,p,m,tail,initHandler,initHead,initOrigin,initWindow⟩ :=
    send_has_dispatch_staging run initiate (cause := fun s q packet =>
      InitiateOrigin (G.incident (G.source e)) G.weight s q packet e l f mode)
      (fun _ => wake_no_initiate) (fun _ _ _ => dispatch_initiate_origin)
  obtain ⟨j,second,post',q,m',tail',acceptHandler,acceptHead,
    ⟨rfl,level,core,rfl,ready,foreign⟩,acceptWindow⟩ :=
    send_has_dispatch_staging run accept (cause := fun s q packet =>
      AcceptOrigin (G.incident (G.source e)) G.weight s e q packet)
      (fun _ => wake_no_accept) (fun _ _ _ => dispatch_accept_origin)
  have emptyInit := handler_has_empty_outbox run initHandler
  have emptyAccept := handler_has_empty_outbox run acceptHandler
  have ordered : a < j := by
    by_contra! backwards
    rcases lt_trichotomy i j with old | same | late
    · have queued := initWindow j old backwards
      exact List.not_mem_nil (emptyAccept ▸ queued)
    · subst i
      have packet := (Prod.mk.inj (List.cons.inj (initHead.symm.trans acceptHead)).1).2
      subst m
      cases initOrigin
    · have queued := acceptWindow i late (first.trans before).le
      exact List.not_mem_nil (emptyInit ▸ queued)
  exact ⟨j,ordered,second,post',level,core,tail',acceptHandler,acceptHead,ready,foreign,acceptWindow⟩

/-- The Accept exchange can be traced through its exact staging
handler, which is after the earlier physical Initiate. -/
theorem accept_exchange_after_initiate_send
    (run : r.IsExecution (network G)) {n i p a b d l f mode t u v}
    (owner : G.source p = i) (before : a < b) (receivedLater : b < d) (buffered : d < n)
    (initiate : r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),t))
    (accept : r.events.get? b = some (.send (G.reverse p) .accept,u))
    (received : r.events.get? d = some (.receive (G.reverse p) .accept,v)) :
    ∃ x : AcceptExchange G r n i p, a < x.replyService ∧ x.acceptSend = b ∧
      x.acceptDelivery = d ∧
      ∀ k, x.replyService < k → k ≤ b →
        (G.reverse p,Packet.accept) ∈ (r.stateAt k (.inl (G.target p))).outbox := by
  obtain ⟨j,beforeReply,replyBefore,w,level,core,tail,event,head,ready,foreign,window⟩ :=
    initiate_send_precedes_later_accept_handler run before initiate accept
  rw [G.source_reverse p] at event head ready foreign window
  have pending : (G.reverse p,Packet.test level core) ∈
      (r.stateAt j (.inl (G.target p))).inbox := head ▸ List.mem_cons_self ..
  obtain ⟨_,_,s,h,_,sentBefore,deliveredBefore,_,_,_,_,_,_,_,testSent,testReceived,_,_⟩ :=
    inbox_test_has_probe_origin run j pending
  rw [G.reverse_reverse p] at testSent testReceived
  obtain ⟨x,_,_,exactReply,exactSend,exactDelivery⟩ := accept_exchange_from_occurrences run owner
    sentBefore deliveredBefore replyBefore receivedLater buffered
    testSent testReceived event head ready foreign accept received
  exact ⟨x,exactReply ▸ beforeReply,exactSend,exactDelivery,exactReply ▸ window⟩

/-- A physical Initiate advertises the sender's current tag unless
it is the successor-level announcement on this port. -/
theorem sent_initiate_advertises_current_tag_or_successor
    (run : r.IsExecution (network G)) {a e l f mode t}
    (sent : r.events.get? a = some (.send e (.initiate l f mode),t)) :
    let sender := r.stateAt a (.inl (G.source e))
    (sender.core = some f ∧ sender.level = l) ∨
      (l = sender.level + 1 ∧ f = G.weight e ∧ mode = .searching) := by
  obtain ⟨j,before,u,p,m,tail,event,head,cause,window⟩ :=
    send_has_dispatch_staging run sent (cause := fun s q packet =>
      InitiateOrigin (G.incident (G.source e)) G.weight s q packet e l f mode)
      (fun _ => wake_no_initiate) (fun _ _ _ => dispatch_initiate_origin)
  let i := G.source e
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have stable := metadata_preserved_without_installation run (i := i) before
    (fun k begin finish v _ _ _ _ _ service _ =>
      List.not_mem_nil (handler_has_empty_outbox run service ▸ window k begin finish.le))
  rw [post] at stable
  have part : Participates (process G i) (r.stateAt j (.inl i)) (.internal i ()) (u (.inl i)) :=
    (run.2 _ _ _ event).2 (.inl i)
  have moved : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (u (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
  have sleeping := sleeping_core_invariant.stateAt run j i
  have zero := coreless_level_invariant.stateAt run j i
  have fromConnect {q k} (input : (r.stateAt j (.inl i)).inbox = (q,.connect k) :: tail) :
      (u (.inl i)).core = (r.stateAt j (.inl i)).core ∧
        (u (.inl i)).level = (r.stateAt j (.inl i)).level := by
    have framed := local_noninstall_keeps_metadata moved sleeping zero (fun e l f mode rest _ install => by
      rw [input] at install
      cases (Prod.mk.inj (List.cons.inj install).1).2)
    exact ⟨framed.1,framed.2.1⟩
  cases cause with
  | forward _ _ _ =>
    have effect := service_head_effect run.2 event head
    exact Or.inl
      ⟨stable.1.trans ((congrArg State.core effect).trans (dispatch_initiate_stores_core ..)),
       stable.2.1.trans ((congrArg State.level effect).trans (dispatch_initiate_sets_level ..))⟩
  | absorb _ named =>
    obtain ⟨core,level⟩ := wake_stored_core (s := {r.stateAt j (.inl i) with inbox := tail}) sleeping named
    have framed := fromConnect head
    exact Or.inl ⟨stable.1.trans (framed.1.trans core),stable.2.1.trans (framed.2.trans level.symm)⟩
  | announce _ _ =>
    have framed := fromConnect head
    have level := wake_keeps_level_of_sleep_zero (ports := G.incident i) (w := G.weight)
      (s := {r.stateAt j (.inl i) with inbox := tail}) (fun asleep => zero (sleeping asleep))
    exact Or.inr ⟨congrArg (· + 1) (level.trans (stable.2.1.trans framed.2).symm),rfl,rfl⟩

/-- If a node later accepts a Test carrying the same tag as its earlier
Initiate, it installed another Initiate between sending the tag and
handling the Test. Forwarded or absorbed tags otherwise fail the
foreign-core check. A successor announcement otherwise fails readiness. -/
theorem accept_of_advertised_tag_requires_installation
    (run : r.IsExecution (network G)) {a b e l f mode t tail}
    (sent : r.events.get? a = some (.send e (.initiate l f mode),t)) (before : a ≤ b)
    (ready : l ≤ (wake (G.incident (G.source e)) G.weight
      {r.stateAt b (.inl (G.source e)) with inbox := tail}).level)
    (foreign : some f ≠ (wake (G.incident (G.source e)) G.weight
      {r.stateAt b (.inl (G.source e)) with inbox := tail}).core) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ u p l' f' mode' rest,
      r.events.get? k = some (.internal (G.source e) (),u) ∧
      (r.stateAt k (.inl (G.source e))).inbox = (p,.initiate l' f' mode') :: rest := by
  by_contra! uninterrupted
  have same := metadata_preserved_without_installation run before uninterrupted
  let current := {r.stateAt b (.inl (G.source e)) with inbox := tail}
  have wakeCore :
      (wake (G.incident (G.source e)) G.weight current).core = current.core := by
    unfold wake
    split
    · split <;> rfl
    · rfl
  have sleeping := sleeping_core_invariant.stateAt run b (G.source e)
  have zero := coreless_level_invariant.stateAt run b (G.source e)
  have wakeLevel := wake_keeps_level_of_sleep_zero (ports := G.incident (G.source e))
    (w := G.weight) (s := current) (fun asleep => zero (sleeping asleep))
  change l ≤ (wake _ _ current).level at ready
  change some f ≠ (wake _ _ current).core at foreign
  rw [wakeLevel] at ready
  rw [wakeCore] at foreign
  rcases sent_initiate_advertises_current_tag_or_successor run sent with currentTag | announcement
  · exact foreign (same.1.trans currentTag.1).symm
  ·
    change l ≤ (r.stateAt b (.inl (G.source e))).level at ready
    rw [same.2.1,announcement.1] at ready
    exact (Nat.not_succ_le_self _ ready)

/-- An exact parent-port Accept either answers a Test with stale
metadata, or the parent installed a tag between sending the
Initiate and handling the Test. -/
theorem saved_parent_accept_requires_stale_test_or_parent_installation_with_head
    (run : r.IsExecution (network G)) {n p}
    (best : (r.stateAt n (.inl (G.source p))).bestHop = some p)
    (parent : (r.stateAt n (.inl (G.source p))).parent = some p) :
    ∃ j k a d l f mode t v, j < k ∧ k < n ∧
      InstallsOn r (G.source p) j p ∧ NoInstallation r (G.source p) (j+1) n ∧
      r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),t) ∧
      a < d ∧ d < j ∧
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v) ∧
      WireOccurrenceMatch r (G.reverse p) a d ∧
      (∃ labels, inboxOccurrences G r (G.source p) j = (d,p,.initiate l f mode) :: labels) ∧
      ∃ x : AcceptExchange G r k (G.source p) p,
        a < x.replyService ∧ d < x.acceptDelivery ∧
        WireOccurrenceMatch r (G.reverse p) x.acceptSend x.acceptDelivery ∧
        ((x.testSend < j ∧ (x.testCore ≠ some f ∨ x.testLevel < l)) ∨
          ∃ h, a < h ∧ h < x.replyService ∧ ∃ u q l' f' mode' rest,
            r.events.get? h = some (.internal (G.target p) (),u) ∧
            (r.stateAt h (.inl (G.target p))).inbox = (q,.initiate l' f' mode') :: rest) := by
  obtain ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,localLevel,localCore,
    sent,received,earlier,arrives,ordinal,firstHead,x,sendOrder,deliveryOrder,acceptOrdinal,weight,split⟩ :=
    saved_parent_accept_chronology_with_installed_tag_and_head run best parent
  obtain ⟨y,after,exactSend,exactDelivery,staging⟩ :=
    accept_exchange_after_initiate_send run rfl sendOrder x.timeDelivery x.timeBuffered
      sent x.acceptSendEvent x.acceptDeliveryEvent
  refine ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,sent,earlier,arrives,received,
    ordinal,firstHead,y,after,exactDelivery ▸ deliveryOrder,?_,?_⟩
  · rw [exactSend,exactDelivery]
    exact acceptOrdinal
  · by_cases stale : y.testCore ≠ some f ∨ y.testLevel < l
    · left
      refine ⟨?_,stale⟩
      by_contra! notOld
      have differentStep : y.testSend ≠ j := by
        intro equal
        obtain ⟨u,l',f',mode',rest,service,input⟩ := installation
        have clash := congrArg Prod.fst
          (Option.some.inj (y.testSendEvent.symm.trans (equal.symm ▸ service)))
        cases clash
      have later := lt_of_le_of_ne notOld (Ne.symm differentStep)
      have testBefore := y.timeTest.trans (y.timeReply.trans
        (y.timeSend.trans (y.timeDelivery.trans (y.timeBuffered.trans before))))
      have metadata := metadata_preserved_without_installation run (i := G.source p) later
        (fun h lower upper => epoch h lower (upper.trans testBefore))
      obtain ⟨testLevel,testCore⟩ := sent_test_has_current_metadata run y.testSendEvent
      have sameLevel := testLevel.symm.trans (metadata.2.1.trans localLevel)
      have sameCore := testCore.symm.trans (metadata.1.trans localCore)
      exact stale.elim (fun different => different sameCore)
        (fun lower => (Nat.ne_of_lt lower) sameLevel)
    · right
      have sameCore : y.testCore = some f := not_not.mp (fun different => stale (Or.inl different))
      have levelBound : l ≤ y.testLevel := Nat.le_of_not_gt (fun lower => stale (Or.inr lower))
      have ready := y.replyReady
      have foreign := y.replyForeign
      rw [sameCore] at foreign
      rw [← G.source_reverse p] at ready foreign
      obtain ⟨h,lower,upper,u,q,l',f',mode',rest,event,head⟩ :=
        accept_of_advertised_tag_requires_installation run sent after.le (levelBound.trans ready) foreign
      have strictly : a < h := by
        rcases lt_or_eq_of_le lower with strict | equal
        · exact strict
        · subst h
          have conflict := congrArg Prod.fst (Option.some.inj (sent.symm.trans event))
          cases conflict
      rw [G.source_reverse p] at event head
      exact ⟨h,strictly,upper,u,q,l',f',mode',rest,event,head⟩

theorem saved_parent_accept_requires_old_test_or_parent_installation_with_head
    (run : r.IsExecution (network G)) {n p}
    (best : (r.stateAt n (.inl (G.source p))).bestHop = some p)
    (parent : (r.stateAt n (.inl (G.source p))).parent = some p) :
    ∃ j k a d l f mode t v, j < k ∧ k < n ∧
      InstallsOn r (G.source p) j p ∧ NoInstallation r (G.source p) (j+1) n ∧
      r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),t) ∧
      a < d ∧ d < j ∧
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v) ∧
      WireOccurrenceMatch r (G.reverse p) a d ∧
      (∃ labels, inboxOccurrences G r (G.source p) j = (d,p,.initiate l f mode) :: labels) ∧
      ∃ x : AcceptExchange G r k (G.source p) p,
        a < x.replyService ∧ d < x.acceptDelivery ∧
        WireOccurrenceMatch r (G.reverse p) x.acceptSend x.acceptDelivery ∧
        (x.testSend < j ∨ (j < x.testSend ∧
          ∃ h, a < h ∧ h < x.replyService ∧ ∃ u q l' f' mode' rest,
            r.events.get? h = some (.internal (G.target p) (),u) ∧
            (r.stateAt h (.inl (G.target p))).inbox = (q,.initiate l' f' mode') :: rest)) := by
  obtain ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,sent,earlier,arrives,received,
    ordinal,head,x,after,receiveOrder,matchAccept,stale | remote⟩ :=
    saved_parent_accept_requires_stale_test_or_parent_installation_with_head run best parent
  · exact ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,sent,earlier,arrives,received,
      ordinal,head,x,after,receiveOrder,matchAccept,Or.inl stale.1⟩
  refine ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,sent,earlier,arrives,received,
    ordinal,head,x,after,receiveOrder,matchAccept,?_⟩
  rcases lt_trichotomy x.testSend j with old | equal | later
  · exact Or.inl old
  · obtain ⟨u,l',f',mode',rest,service,input⟩ := installation
    have conflict := congrArg Prod.fst (Option.some.inj (x.testSendEvent.symm.trans (equal.symm ▸ service)))
    cases conflict
  · exact Or.inr ⟨later,remote⟩

theorem saved_parent_accept_requires_old_test_or_parent_installation
    (run : r.IsExecution (network G)) {n p}
    (best : (r.stateAt n (.inl (G.source p))).bestHop = some p)
    (parent : (r.stateAt n (.inl (G.source p))).parent = some p) :
    ∃ j k a d l f mode t v, j < k ∧ k < n ∧
      InstallsOn r (G.source p) j p ∧ NoInstallation r (G.source p) (j+1) n ∧
      r.events.get? a = some (.send (G.reverse p) (.initiate l f mode),t) ∧
      a < d ∧ d < j ∧
      r.events.get? d = some (.receive (G.reverse p) (.initiate l f mode),v) ∧
      WireOccurrenceMatch r (G.reverse p) a d ∧
      ∃ x : AcceptExchange G r k (G.source p) p,
        a < x.replyService ∧ d < x.acceptDelivery ∧
        WireOccurrenceMatch r (G.reverse p) x.acceptSend x.acceptDelivery ∧
        (x.testSend < j ∨ (j < x.testSend ∧
          ∃ h, a < h ∧ h < x.replyService ∧ ∃ u q l' f' mode' rest,
            r.events.get? h = some (.internal (G.target p) (),u) ∧
            (r.stateAt h (.inl (G.target p))).inbox = (q,.initiate l' f' mode') :: rest)) := by
  obtain ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,sent,earlier,arrives,received,
    ordinal,head,rest⟩ := saved_parent_accept_requires_old_test_or_parent_installation_with_head run best parent
  exact ⟨j,k,a,d,l,f,mode,t,v,prior,before,installation,epoch,sent,earlier,arrives,received,
    ordinal,rest⟩

/-- A physical Initiate carrying the sender's current level precedes
no physical Connect on that same port. A relay or absorption marks
the port Branch at staging, and its generating handler cannot
also stage a Connect. -/
theorem ordinary_initiate_requires_earlier_connect
    (run : r.IsExecution (network G)) {n m e l f mode t v remote}
    (initiated : r.events.get? n = some (.send e (.initiate l f mode),t))
    (ordinary : l = (r.stateAt n (.inl (G.source e))).level)
    (connected : r.events.get? m = some (.send e (.connect remote),v)) : m < n := by
  obtain ⟨j,before,u,p,packet,tail,initiating,head,cause,initWindow⟩ :=
    send_has_dispatch_staging run initiated (cause := fun s q packet =>
      InitiateOrigin (G.incident (G.source e)) G.weight s q packet e l f mode)
      (fun _ => wake_no_initiate) (fun _ _ _ => dispatch_initiate_origin)
  let i := G.source e
  have atPost : r.stateAt (j+1) = u := by simp only [Path.stateAt,initiating]
  have effect := service_head_effect run.2 initiating head
  have sleeping := sleeping_core_invariant.stateAt run j i
  have zero := coreless_level_invariant.stateAt run j i
  have staged : (u (.inl i)).status e = .branch ∧
      ∀ k, (e,Packet.connect k) ∈ (u (.inl i)).outbox → (e,Packet.connect k) ∈ (r.stateAt j (.inl i)).outbox := by
    cases cause with
    | forward _ marked _ =>
      refine ⟨?_,?_⟩
      · rw [effect]
        unfold dispatch receiveInitiate
        dsimp only
        split
        · rw [probe_keeps_status]
          exact marked
        · exact marked
      · intro k queued
        rw [effect] at queued
        rcases dispatch_connect_generation queued with old | impossible
        · exact old
        · cases impossible
    | absorb lower named =>
      refine ⟨?_,?_⟩
      · rw [effect]
        unfold dispatch receiveConnect
        dsimp only
        rw [ite_eq_left lower]
        split
        · simp [select]
        · split <;> simp [emit,select]
      · intro k queued
        rw [effect] at queued
        rcases dispatch_connect_generation queued with old | impossible
        · exact old
        · cases impossible with
          | wakingConnect cause =>
            have present := (wake_stored_core (s := {r.stateAt j (.inl i) with inbox := tail})
              sleeping named).1
            have conflict := (sleeping cause.1).symm.trans present
            cases conflict
    | announce ready marked =>
      have stable := metadata_preserved_without_installation run (i := i) before
        (fun k begin finish s _ _ _ _ _ event _ =>
          List.not_mem_nil (handler_has_empty_outbox run event ▸ initWindow k begin finish.le))
      rw [atPost] at stable
      have part : Participates (process G i) (r.stateAt j (.inl i)) (.internal i ()) (u (.inl i)) :=
        (run.2 _ _ _ initiating).2 (.inl i)
      have moved : localStep G i (r.stateAt j (.inl i)) (.internal i ()) (u (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
      have keep := local_noninstall_keeps_metadata moved sleeping zero (fun q l f mode rest _ install => by
        rw [head] at install
        cases (Prod.mk.inj (List.cons.inj install).1).2)
      have wakeLevel := wake_keeps_level_of_sleep_zero (ports := G.incident i) (w := G.weight)
        (s := {r.stateAt j (.inl i) with inbox := tail}) (fun asleep => zero (sleeping asleep))
      have impossible := (congrArg (· + 1) (wakeLevel.trans (stable.2.1.trans keep.2.1).symm)).symm.trans ordinary
      exact (Nat.succ_ne_self _ impossible).elim
  by_contra! notEarlier
  obtain ⟨k,prior,a,z,generated,absent,connectWindow⟩ := sent_connect_has_staging_snapshot run connected
  have next : r.stateAt (k+1) = z := by simp only [Path.stateAt,generated]
  have queued := next ▸ (connectWindow (k+1) (Nat.lt_succ_self _) prior).1
  have unselected := connect_generation_requires_unselected run generated absent queued
  rcases lt_trichotomy k j with older | equal | newer
  · have stuck := (connectWindow j older (before.le.trans notEarlier)).1
    exact List.not_mem_nil (handler_has_empty_outbox run initiating ▸ stuck)
  · subst k
    have same := (Prod.mk.inj (Option.some.inj (generated.symm.trans initiating))).2
    exact absent (staged.2 remote (same ▸ queued))
  · exact unselected (branch_persists run.2 newer (atPost.symm ▸ staged.1))


end DistributedAlgorithms.GHS.Protocol

