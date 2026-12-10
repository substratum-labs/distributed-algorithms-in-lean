import DistributedAlgorithms.IOA.AsyncGHSFairHandler
import DistributedAlgorithms.IOA.AsyncGHSConnectDelivery
import DistributedAlgorithms.IOA.AsyncGHSRejectStatus

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem nonbasic_awake_at (run : r.IsExecution (network G))
    {n i p} (marked : (r.stateAt n (.inl i)).status p ≠ .basic) :
    (r.stateAt n (.inl i)).phase ≠ .asleep :=
  fun sleeping => marked ((sleeping_quiet_at run n i sleeping).2.2 p)

omit [DecidableEq Node] in
private theorem awake_completed_guard {i : Node} {s : State Port} {p l tail}
    (awake : s.phase ≠ .asleep) (marked : s.status p ≠ .basic) :
    CompletedConnect (G.incident i) G.weight {s with inbox := tail} p l := by
  exact Or.inr (by simpa [wake,awake] using marked)

omit [DecidableEq Node] in
theorem OutboxFlush.member_sent_and_received {i first queue finish p packet}
    (flush : OutboxFlush r i first queue finish) (queued : (p,packet) ∈ queue) :
    ∃ j ≥ first, ∃ t, r.events.get? j = some (.send p packet,t) ∧
      ∃ k > j, ∃ u, r.events.get? k = some (.receive p packet,u) ∧
        (PointToPoint.linkReceived r p k).length = (PointToPoint.linkSent r p j).length := by
  induction flush with
  | empty => simp at queued
  | @next start j k finish q msg rest t u after send later receive ordinal remaining ih =>
    rcases List.mem_cons.mp queued with equal | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      exact ⟨j,after,t,send,k,later,u,receive,ordinal⟩
    · obtain ⟨h,afterHead,v,event,b,strict,w,delivered,rank⟩ := ih tail
      exact ⟨h,after.trans ((Nat.le_succ j).trans afterHead),v,event,b,strict,w,delivered,rank⟩

section Fair

variable [Countable Node] [Countable Port]

/-- A buffered Connect with a non-Basic receiving port has an
actual nondeferring service if its receiver remains live and
nonhalted. The mark is required at one observation only. -/
theorem fair_buffered_connect_completes_at_nonbasic (fair : r.IsFairExecution (tasks G))
    {n i p level} (queued : (p,Packet.connect level) ∈ (r.stateAt n (.inl i)).inbox)
    (ready : (r.stateAt n (.inl i)).status p ≠ .basic)
    (live : ∀ h, n ≤ h → (r.stateAt h (.inl i)).stopped = false)
    (active : ∀ h, n ≤ h → (r.stateAt h (.inl i)).phase ≠ .halted) :
    ∃ j ≥ n, ∃ t tail, r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox = (p,.connect level) :: tail ∧
      CompletedConnect (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail} p level := by
  obtain ⟨index,position⟩ := List.mem_iff_getElem?.mp queued
  have persistent (h : Nat) (after : n ≤ h) : (r.stateAt h (.inl i)).status p ≠ .basic :=
    nonbasic_persists fair.1.2 after ready
  obtain ⟨j,later,t,tail,event,head,_⟩ := fair_buffered_occurrence_eventually_serviced fair
    position live (fun h after => nonbasic_awake_at fair.1 (persistent h after)) active
  have marked := persistent j later
  exact ⟨j,later,t,tail,event,head,awake_completed_guard (nonbasic_awake_at fair.1 marked) marked⟩

/-- An actual Connect send completes under weak fairness once its
receiver's reverse port is non-Basic, provided that receiver stays
live and nonhalted from the readiness observation. -/
theorem fair_sent_connect_completes_at_nonbasic (fair : r.IsFairExecution (tasks G))
    {s a : Nat} {e level t} (sent : r.events.get? s = some (.send e (.connect level),t))
    (ready : (r.stateAt a (.inl (G.target e))).status (G.reverse e) ≠ .basic)
    (live : ∀ h, a ≤ h → (r.stateAt h (.inl (G.target e))).stopped = false)
    (active : ∀ h, a ≤ h → (r.stateAt h (.inl (G.target e))).phase ≠ .halted) :
    ∃ d > s, ∃ u, r.events.get? d = some (.receive e (.connect level),u) ∧
      (PointToPoint.linkReceived r e d).length = (PointToPoint.linkSent r e s).length ∧
      ∃ j > d, ∃ v tail, r.events.get? j = some (.internal (G.target e) (),v) ∧
        (r.stateAt j (.inl (G.target e))).inbox = (G.reverse e,.connect level) :: tail ∧
        CompletedConnect (G.incident (G.target e)) G.weight
          {r.stateAt j (.inl (G.target e)) with inbox := tail} (G.reverse e) level := by
  obtain ⟨d,after,u,received,ordinal⟩ :=
    PointToPoint.network_send_eventually_received (endpoints G) (processTasks G) r e fair sent
  refine ⟨d,after,u,received,ordinal,?_⟩
  let n := max a (d+1)
  have receivedBefore : d < n := (Nat.lt_succ_self d).trans_le (le_max_right a (d+1))
  have readyBefore : a ≤ n := le_max_left a (d+1)
  rcases received_connect_pending_or_completed fair.1 received receivedBefore with pending |
    ⟨j,later,_,v,tail,event,head,completed⟩
  · have marked := nonbasic_persists fair.1.2 readyBefore ready
    obtain ⟨j,later,v,tail,event,head,completed⟩ :=
      fair_buffered_connect_completes_at_nonbasic fair pending marked
        (fun h lower => live h (readyBefore.trans lower))
        (fun h lower => active h (readyBefore.trans lower))
    exact ⟨j,receivedBefore.trans_le later,v,tail,event,head,completed⟩
  · exact ⟨j,later,v,tail,event,head,completed⟩

/-- A completed service stages the corresponding Initiate reply.
A live responder physically sends it, and FIFO fairness supplies
the matching later delivery, independent of next local service. -/
theorem fair_completed_connect_delivers_reply (fair : r.IsFairExecution (tasks G))
    {j i p level t tail} (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.connect level) :: tail)
    (completed : CompletedConnect (G.incident i) G.weight
      {r.stateAt j (.inl i) with inbox := tail} p level)
    (live : ∀ h, j < h → (r.stateAt h (.inl i)).stopped = false) :
    ∃ send > j, ∃ l core mode u,
      r.events.get? send = some (.send p (.initiate l core mode),u) ∧
      InitiateOrigin (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
        p (.connect level) p l core mode ∧
      ∃ d > send, ∃ v, r.events.get? d = some (.receive p (.initiate l core mode),v) ∧
        (PointToPoint.linkReceived r p d).length = (PointToPoint.linkSent r p send).length := by
  obtain ⟨l,core,mode,queued,origin⟩ := completed_connect_stages_reply fair.1 event head completed
  have post : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have atPost : (p,Packet.initiate l core mode) ∈ (r.stateAt (j+1) (.inl i)).outbox :=
    post.symm ▸ queued
  obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair
    (fun h (after : j+1 ≤ h) => live h after)
  obtain ⟨send,after,u,hit,d,later,v,received,ordinal⟩ := flush.member_sent_and_received atPost
  exact ⟨send,after,l,core,mode,u,hit,origin,d,later,v,received,ordinal⟩

/-- The exact delivered Initiate occurrence installs its advertised
metadata if the receiving process stays live, awake and nonhalted
after that delivery. Earlier identical payloads occupy other slots. -/
theorem fair_received_initiate_installs (fair : r.IsFairExecution (tasks G))
    {d e l core mode u} (received : r.events.get? d = some (.receive e (.initiate l core mode),u))
    (live : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).stopped = false)
    (awake : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).phase ≠ .asleep)
    (active : ∀ h, d < h → (r.stateAt h (.inl (G.target e))).phase ≠ .halted) :
    ∃ j > d, ∃ v tail, r.events.get? j = some (.internal (G.target e) (),v) ∧
      (r.stateAt j (.inl (G.target e))).inbox = (G.reverse e,.initiate l core mode) :: tail ∧
      HandlerTurn r (G.target e) (d+1) (r.stateAt d (.inl (G.target e))).inbox.length j ∧
      (v (.inl (G.target e))).level = l ∧ (v (.inl (G.target e))).core = some core ∧
      (v (.inl (G.target e))).parent = some (G.reverse e) := by
  let i := G.target e
  let oldInbox := (r.stateAt d (.inl i)).inbox
  have part : Participates (process G i) (r.stateAt d (.inl i))
      (.receive e (.initiate l core mode)) (u (.inl i)) := (fair.1.2 _ _ _ received).2 (.inl i)
  have delivery : localStep G i (r.stateAt d (.inl i)) (.receive e (.initiate l core mode))
      (u (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,i] using part
  obtain ⟨_,updated⟩ := delivery
  have post : r.stateAt (d+1) = u := by simp only [Path.stateAt,received]
  have atPosition : (r.stateAt (d+1) (.inl i)).inbox[oldInbox.length]? =
      some (G.reverse e,.initiate l core mode) := by
    rw [post,updated]
    change (oldInbox ++ [(G.reverse e,Packet.initiate l core mode)])[oldInbox.length]? = _
    simp
  obtain ⟨j,later,v,tail,service,head,rank⟩ := fair_buffered_occurrence_eventually_serviced fair
    atPosition (fun h after => live h after) (fun h after => awake h after) (fun h after => active h after)
  refine ⟨j,later,v,tail,service,head,rank,?_⟩
  rw [service_head_effect fair.1.2 service head]
  exact ⟨dispatch_initiate_sets_level ..,dispatch_initiate_stores_core ..,
    dispatch_initiate_sets_parent ..⟩

/-- From an actual Connect send through the exact reply installation.
The responder's mark may appear before or after the input delivery.
Liveness and the nonhalted conditions concern the two endpoints. -/
theorem fair_sent_connect_installs_reply (fair : r.IsFairExecution (tasks G))
    {s a : Nat} {e level t} (sent : r.events.get? s = some (.send e (.connect level),t))
    (ready : (r.stateAt a (.inl (G.target e))).status (G.reverse e) ≠ .basic)
    (responderLive : ∀ h, min s a ≤ h → (r.stateAt h (.inl (G.target e))).stopped = false)
    (responderActive : ∀ h, a ≤ h → (r.stateAt h (.inl (G.target e))).phase ≠ .halted)
    (senderLive : ∀ h, s < h → (r.stateAt h (.inl (G.source e))).stopped = false)
    (senderActive : ∀ h, s < h → (r.stateAt h (.inl (G.source e))).phase ≠ .halted) :
    ∃ d > s, ∃ u, r.events.get? d = some (.receive e (.connect level),u) ∧
      (PointToPoint.linkReceived r e d).length = (PointToPoint.linkSent r e s).length ∧
      ∃ j > d, ∃ v tail, r.events.get? j = some (.internal (G.target e) (),v) ∧
        (r.stateAt j (.inl (G.target e))).inbox = (G.reverse e,.connect level) :: tail ∧
        ∃ out > j, ∃ inc core mode w,
          r.events.get? out = some (.send (G.reverse e) (.initiate inc core mode),w) ∧
          InitiateOrigin (G.incident (G.target e)) G.weight
            {r.stateAt j (.inl (G.target e)) with inbox := tail}
            (G.reverse e) (.connect level) (G.reverse e) inc core mode ∧
          ∃ back > out, ∃ received,
            r.events.get? back = some (.receive (G.reverse e) (.initiate inc core mode),received) ∧
            (PointToPoint.linkReceived r (G.reverse e) back).length =
              (PointToPoint.linkSent r (G.reverse e) out).length ∧
            ∃ k > back, ∃ installed rest,
              r.events.get? k = some (.internal (G.source e) (),installed) ∧
              (r.stateAt k (.inl (G.source e))).inbox = (e,.initiate inc core mode) :: rest ∧
              HandlerTurn r (G.source e) (back+1) (r.stateAt back (.inl (G.source e))).inbox.length k ∧
              (installed (.inl (G.source e))).level = inc ∧
              (installed (.inl (G.source e))).core = some core ∧
              (installed (.inl (G.source e))).parent = some e := by
  obtain ⟨d,after,u,delivery,connectOrdinal,j,later,v,tail,service,head,completed⟩ :=
    fair_sent_connect_completes_at_nonbasic fair sent ready
      (fun h bound => responderLive h ((min_le_right s a).trans bound)) responderActive
  have afterSend := after.trans later
  obtain ⟨out,emitted,inc,core,mode,w,reply,origin,back,returned,received,hit,replyOrdinal⟩ :=
    fair_completed_connect_delivers_reply fair service head completed
      (fun h bound => responderLive h ((min_le_left s a).trans (afterSend.trans bound).le))
  have senderAwake (h : Nat) (afterBack : back < h) :
      (r.stateAt h (.inl (G.source e))).phase ≠ .asleep := by
    have marked := branch_persists fair.1.2
      (afterSend.trans (emitted.trans (returned.trans afterBack))).le (sent_connect_has_branch fair.1 sent)
    apply nonbasic_awake_at fair.1 (p := e)
    change (r.stateAt h (.inl (G.source e))).status e = .branch at marked
    rw [marked]
    decide
  have sameNode := G.target_reverse e
  have atSender : ∀ h, back < h → (r.stateAt h (.inl (G.target (G.reverse e)))).stopped = false :=
    fun h bound => sameNode.symm ▸ senderLive h (afterSend.trans (emitted.trans (returned.trans bound)))
  have awakeSender : ∀ h, back < h → (r.stateAt h (.inl (G.target (G.reverse e)))).phase ≠ .asleep :=
    fun h bound => sameNode.symm ▸ senderAwake h bound
  have activeSender : ∀ h, back < h → (r.stateAt h (.inl (G.target (G.reverse e)))).phase ≠ .halted :=
    fun h bound => sameNode.symm ▸ senderActive h (afterSend.trans (emitted.trans (returned.trans bound)))
  obtain ⟨k,installedAfter,t',rest,notice,front,rank,level',core',parent'⟩ :=
    fair_received_initiate_installs fair hit atSender awakeSender activeSender
  refine ⟨d,after,u,delivery,connectOrdinal,j,later,v,tail,service,head,out,emitted,inc,core,mode,w,reply,origin,
    back,returned,received,hit,replyOrdinal,k,installedAfter,t',rest,sameNode ▸ notice,?_,?_,
    sameNode ▸ level',sameNode ▸ core',?_⟩
  · have localFront : (r.stateAt k (.inl (G.source e))).inbox =
        (G.reverse (G.reverse e),.initiate inc core mode) :: rest := sameNode ▸ front
    simpa only [G.reverse_reverse] using localFront
  · exact sameNode ▸ rank
  · have localParent : (t' (.inl (G.source e))).parent = some (G.reverse (G.reverse e)) :=
      sameNode ▸ parent'
    simpa only [G.reverse_reverse] using localParent



end Fair

end DistributedAlgorithms.GHS.Protocol

