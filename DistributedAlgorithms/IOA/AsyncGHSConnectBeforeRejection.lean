import DistributedAlgorithms.IOA.AsyncGHSRejectionCut
import DistributedAlgorithms.IOA.AsyncGHSInboxBarrier
import DistributedAlgorithms.IOA.AsyncGHSTestTraffic

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem completed_connect_marks_nonbasic
    {ports : List Port} {w : Port → Nat} {s : State Port} {p : Port} {l : Nat}
    (done : CompletedConnect ports w s p l) :
    (receiveConnect ports w s p l).status p ≠ .basic := by
  unfold receiveConnect
  dsimp only
  split
  · split
    · simp [select]
    · split <;> simp [emit,select]
  · rename_i notLower
    have nonbasic := done.resolve_left notLower
    rw [ite_eq_right nonbasic]
    exact nonbasic

private theorem test_delivery_has_no_buffered_test (run : r.IsExecution (network G))
    {d e l f v} (event : r.events.get? d = some (.receive e (.test l f),v))
    (count : ProbeMessageInvariant G (r.stateAt d)) :
    (G.reverse e,Packet.test l f) ∉ (r.stateAt d (.inl (G.target e))).inbox := by
  intro present
  have countPositive : 0 < (portPayloads (G.reverse e)
      (r.stateAt d (.inl (G.target e))).inbox).countP testPacket :=
    List.countP_pos_iff.mpr ⟨_,mem_portPayloads.mpr present,rfl⟩
  have shape : wirePackets (r.stateAt d) e = Packet.test l f :: wirePackets v e := by
    simpa using (receive_wire G (p := e) (run.2 d _ v event))
  have one := pending_test_count_of_probe_invariant count e
  simp only [countOn,pendingOn,List.countP_append,shape,List.countP_cons,testPacket,ite_true] at one
  omega

/-- If a Connect was delivered before an actual Test delivery on the
same wire and the port is still Basic when the Test is serviced, the
receiver first services and defers that Connect. -/
theorem earlier_connect_delivery_before_basic_test_service_defers
    (run : r.IsExecution (network G)) {h d n e k l f u v t tail}
    (connect : r.events.get? h = some (.receive e (.connect k),u))
    (receive : r.events.get? d = some (.receive e (.test l f),v))
    (before : h < d) (later : d < n)
    (counts : ProbeMessageInvariant G (r.stateAt d))
    (event : r.events.get? n = some (.internal (G.target e) (),t))
    (head : (r.stateAt n (.inl (G.target e))).inbox = (G.reverse e,.test l f) :: tail)
    (basic : (r.stateAt n (.inl (G.target e))).status (G.reverse e) = .basic) :
    ∃ j, h < j ∧ j < n ∧ ∃ z rest,
      r.events.get? j = some (.internal (G.target e) (),z) ∧
      (r.stateAt j (.inl (G.target e))).inbox = (G.reverse e,.connect k) :: rest ∧
      ¬ CompletedConnect (G.incident (G.target e)) G.weight
        {r.stateAt j (.inl (G.target e)) with inbox := rest} (G.reverse e) k := by
  have deferOnly {j z rest}
      (prior : j < n)
      (service : r.events.get? j = some (.internal (G.target e) (),z))
      (connectHead : (r.stateAt j (.inl (G.target e))).inbox = (G.reverse e,.connect k) :: rest)
      (done : CompletedConnect (G.incident (G.target e)) G.weight
        {r.stateAt j (.inl (G.target e)) with inbox := rest} (G.reverse e) k) : False := by
    have post : r.stateAt (j+1) = z := by simp only [Path.stateAt,service]
    have stateNonbasic : (z (.inl (G.target e))).status (G.reverse e) ≠ .basic := by
      rw [service_head_effect run.2 service connectHead]
      exact completed_connect_marks_nonbasic done
    exact nonbasic_persists run.2 prior (post.symm ▸ stateNonbasic) basic
  rcases received_connect_pending_or_completed run connect before with pending |
      ⟨j,start,finish,z,rest,service,connectHead,done⟩
  · obtain ⟨j,start,finish,z,rest,service,connectHead⟩ :=
      earlier_inbox_entry_serviced_before_new_delivery run receive later pending
        (test_delivery_has_no_buffered_test run receive counts) (by simp) event head
    exact ⟨j,before.trans start,finish,z,rest,service,connectHead,deferOnly finish service connectHead⟩
  · exact (deferOnly (finish.trans later) service connectHead done).elim

/-- When the earlier forward Connect was transmitted before the
inbound Test that is being serviced on a Basic port, the Connect was
already delivered and deferred before that service. -/
theorem earlier_forward_connect_before_inbound_rejection_was_deferred
    (run : r.IsExecution (network G)) {n p}
    (trace : SameCoreTestTrace G r n p) (now : trace.service = n)
    (basic : (r.stateAt n (.inl (G.source p))).status p = .basic)
    (counts : ProbeMessageInvariant G (r.stateAt trace.delivery))
    {a k u} (before : a < trace.send)
    (connect : r.events.get? a = some (.send (G.reverse p) (.connect k),u)) :
    ∃ j, a < j ∧ j < n ∧ ∃ t tail,
      r.events.get? j = some (.internal (G.source p) (),t) ∧
      (r.stateAt j (.inl (G.source p))).inbox = (p,.connect k) :: tail ∧
      ¬ CompletedConnect (G.incident (G.source p)) G.weight
        {r.stateAt j (.inl (G.source p)) with inbox := tail} p k := by
  obtain ⟨d,after,earlier,v,delivered⟩ := trace.earlierSendsDelivered a before _ _ connect
  have basic' : (r.stateAt trace.service (.inl (G.target (G.reverse p)))).status
      (G.reverse (G.reverse p)) = .basic := by
    rwa [now,G.target_reverse,G.reverse_reverse]
  have event := trace.serviceEvent
  have head := trace.head
  rw [← G.target_reverse p] at event head
  have head' : (r.stateAt trace.service (.inl (G.target (G.reverse p)))).inbox =
      (G.reverse (G.reverse p),.test trace.level (some trace.core)) :: trace.tail := by
    rwa [G.reverse_reverse]
  obtain ⟨j,start,finish,t,tail,service,atHead,deferred⟩ :=
    earlier_connect_delivery_before_basic_test_service_defers run delivered trace.receiveEvent
      earlier trace.deliveryBeforeService counts event head' basic'
  rw [now] at finish
  simp only [G.target_reverse,G.reverse_reverse] at service atHead deferred
  refine ⟨j,after.trans start,finish,t,tail,service,?_,?_⟩
  · exact Eq.mp (congrArg
      (fun node => (r.stateAt j (.inl node)).inbox = (p,.connect k) :: tail)
      (G.target_reverse p)) atHead
  · exact Eq.mp (congrArg
      (fun node => ¬ CompletedConnect (G.incident (G.source p)) G.weight
        {r.stateAt j (.inl node) with inbox := tail} p k)
      (G.target_reverse p)) deferred


/-- A Connect delivered to a port before the creation of its Rejected
mark is still queued immediately after that rejection service. -/
theorem earlier_connect_stays_queued_through_first_rejection
    (run : r.IsExecution (network G)) {h n e k msg u t tail}
    (connect : r.events.get? h = some (.receive e (.connect k),u))
    (earlier : h < n)
    (event : r.events.get? n = some (.internal (G.target e) (),t))
    (head : (r.stateAt n (.inl (G.target e))).inbox = (G.reverse e,msg) :: tail)
    (basic : (r.stateAt n (.inl (G.target e))).status (G.reverse e) = .basic)
    (cause : RejectionCause (G.incident (G.target e)) G.weight
      {r.stateAt n (.inl (G.target e)) with inbox := tail} msg) :
    (G.reverse e,.connect k) ∈ (r.stateAt (n+1) (.inl (G.target e))).inbox := by
  rcases received_connect_pending_or_completed run connect earlier with pending |
      ⟨j,_,prior,z,rest,service,connectHead,done⟩
  · have inTail : (G.reverse e,.connect k) ∈ tail := by
      rw [head,List.mem_cons] at pending
      rcases pending with equal | inTail
      · cases cause <;> simp at equal
      · exact inTail
    have post : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
    rw [post,service_head_effect run.2 event head]
    cases cause with
    | explicit =>
      rw [dispatch,probe_inbox]
      simpa only [rejectBasic,basic,ite_true] using inTail
    | sameCore ready same =>
      rw [dispatch,receiveTest,ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right (not_not_intro same)]
      split
      · rw [probe_inbox]
        unfold rejectBasic
        split <;> rwa [wake_inbox]
      · simp only [emit]
        unfold rejectBasic
        split <;> rwa [wake_inbox]
  · have post : r.stateAt (j+1) = z := by simp only [Path.stateAt,service]
    have marked : (z (.inl (G.target e))).status (G.reverse e) ≠ .basic := by
      rw [service_head_effect run.2 service connectHead]
      exact completed_connect_marks_nonbasic done
    exact (nonbasic_persists run.2 prior (post.symm ▸ marked) basic).elim


/-- The exact incoming Connect behind a successor announcement stays
in the local inbox from delivery to the announcing service. -/
theorem CoreAnnouncementAt.input_pending_until_service
    (run : r.IsExecution (network G)) {p j l}
    (announcement : CoreAnnouncementAt G r p j l) :
    ∃ a d k u t, a < d ∧ d < j ∧
      r.events.get? a = some (.send (G.reverse p) (.connect k),u) ∧
      r.events.get? d = some (.receive (G.reverse p) (.connect k),t) ∧
      ∀ n, d < n → n ≤ j →
        (p,.connect k) ∈ (r.stateAt n (.inl (G.source p))).inbox := by
  obtain ⟨k,tail,z,event,head,mark,_,_⟩ := announcement
  have inInbox : (p,Packet.connect k) ∈ (r.stateAt j (.inl (G.source p))).inbox :=
    head ▸ List.mem_cons_self ..
  obtain ⟨_,d,before,t,receive⟩ := inbox_packet_has_receive run j inInbox
  obtain ⟨a,earlier,u,send,_⟩ := receive_has_wire_residence run receive
  refine ⟨a,d,k,u,t,earlier,before,send,receive,?_⟩
  intro n start finish
  have target : G.target (G.reverse p) = G.source p := G.target_reverse p
  have reversed : G.reverse (G.reverse p) = p := G.reverse_reverse p
  rcases received_connect_pending_or_completed run receive start with pending |
      ⟨m,_,prior,v,rest,service,inbox,done⟩
  · exact Eq.mp (congrArg₂ (fun (q : Port) (i : Node) =>
      (q,Packet.connect k) ∈ (r.stateAt n (.inl i)).inbox) reversed target) pending
  · have service' : r.events.get? m = some (.internal (G.source p) (),v) :=
      Eq.mp (congrArg (fun i => r.events.get? m = some (.internal i (),v)) target) service
    have inbox' : (r.stateAt m (.inl (G.source p))).inbox = (p,.connect k) :: rest :=
      Eq.mp (congrArg₂ (fun (q : Port) (i : Node) =>
        (r.stateAt m (.inl i)).inbox = (q,.connect k) :: rest) reversed target) inbox
    have done' : CompletedConnect (G.incident (G.source p)) G.weight
        {r.stateAt m (.inl (G.source p)) with inbox := rest} p k :=
      Eq.mp (congrArg₂ (fun (q : Port) (i : Node) => CompletedConnect
        (G.incident i) G.weight {r.stateAt m (.inl i) with inbox := rest} q k)
        reversed target) done
    have unique := completed_connect_index_unique run service' inbox' done' event head (.inr mark)
    exact ((prior.trans_le finish).ne unique).elim


/-- The forward Connect in the acyclic-history alternative is the
actual input to the earlier reverse announcement, rather than a
different message on that port. -/
theorem higher_reciprocal_tracks_forward_input_of_earlier_announcement
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e b a h l f remote} (reply : ReciprocalCoreCompletion W.toLinks r e b a h l f remote)
    (announcement : CoreAnnouncementAt W.toLinks r e b l)
    (weight : W.weight e = f) (same : remote = l)
    (named : (r.stateAt reply.connectSend (.inl (W.target e))).core = some f) :
    ∃ z j, z < j ∧ j < reply.connectSend ∧
      CoreAnnouncementAt W.toLinks r (W.reverse e) j l ∧
      ∃ t msg tail,
        r.events.get? z = some (.internal (W.target e) (),t) ∧
        (r.stateAt z (.inl (W.target e))).status (W.reverse e) = .basic ∧
        (r.stateAt z (.inl (W.target e))).inbox = (W.reverse e,msg) :: tail ∧
        RejectionCause (W.incident (W.target e)) W.weight
          {r.stateAt z (.inl (W.target e)) with inbox := tail} msg ∧
        ∃ c d k u v, c < d ∧ d < j ∧
          r.events.get? c = some (.send e (.connect k),u) ∧
          r.events.get? d = some (.receive e (.connect k),v) ∧
          (∀ n, d < n → n ≤ j →
            (W.reverse e,.connect k) ∈ (r.stateAt n (.inl (W.target e))).inbox) ∧
          (c < z ∨ ¬ (ConnectSentGraph W r (reply.connectSend+1)).IsAcyclic) := by
  rcases higher_reciprocal_same_core_has_parallel_or_earlier_rejection W run distinct
    reply announcement weight same named with
      ⟨p,q,_,different,src,dst⟩ | ⟨j,m,after,before,origin,z,early,t,msg,tail,event,basic,head,cause,_⟩
  · exact (different (onePort src dst)).elim
  · have zBefore := early.trans (after.trans before)
    obtain ⟨c,d,k,u,v,sendBefore,receiveBefore,send,receive,pending⟩ :=
      origin.input_pending_until_service run
    rw [W.reverse_reverse] at send receive
    have queue n (start : d < n) (finish : n ≤ j) :
        (W.reverse e,.connect k) ∈ (r.stateAt n (.inl (W.target e))).inbox := by
      have existsInInbox := pending n start finish
      exact Eq.mp (congrArg (fun node =>
        (W.reverse e,Packet.connect k) ∈ (r.stateAt n (.inl node)).inbox)
        (W.source_reverse e)) existsInInbox
    have obstruction := later_rejected_port_connect_has_earlier_reverse_or_cycle W run distinct
      onePort ⟨t,event⟩ head cause zBefore reply.connectEvent
    rw [W.reverse_reverse] at obstruction
    have result : c < z ∨ ¬ (ConnectSentGraph W r (reply.connectSend+1)).IsAcyclic := by
      rcases obstruction with ⟨c',prior,k',u',sent'⟩ | cycle
      · exact Or.inl ((connect_send_index_unique run sent' send) ▸ prior)
      · exact Or.inr cycle
    exact ⟨z,j,early,after.trans before,origin,t,msg,tail,event,basic,head,cause,
      c,d,k,u,v,sendBefore,receiveBefore,send,receive,queue,result⟩





end DistributedAlgorithms.GHS.Protocol

