import DistributedAlgorithms.IOA.AsyncGHSSearchRound
import DistributedAlgorithms.IOA.AsyncGHSProbeOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

inductive TestReply
  | accept
  | reject

def TestReply.packet : TestReply → Packet
  | .accept => .accept
  | .reject => .reject

variable {reply : TestReply}

omit [DecidableEq Port] in
private theorem emit_reply_cases {s : State Port} {p e : Port} {m : Packet}
    (mem : (e, reply.packet) ∈ (emit s p m).outbox) :
    (e, reply.packet) ∈ s.outbox ∨ (e = p ∧ m = reply.packet) := by
  change (e, reply.packet) ∈ s.outbox ++ [(p,m)] at mem
  rcases List.mem_append.mp mem with old | fresh
  · exact Or.inl old
  · obtain ⟨port, packet⟩ := Prod.mk.inj (List.mem_singleton.mp fresh)
    exact Or.inr ⟨port, packet.symm⟩

omit [DecidableEq Port] in
private theorem emit_no_reply {s : State Port} {p e : Port} {m : Packet}
    (different : m ≠ reply.packet) (mem : (e, reply.packet) ∈ (emit s p m).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  rcases emit_reply_cases mem with old | ⟨_, new⟩
  · exact old
  · exact False.elim (different new)

theorem wake_no_reply {s : State Port} {ports : List Port} {w : Port → Nat} {e : Port}
    (mem : (e, reply.packet) ∈ (wake ports w s).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  unfold wake at mem
  split at mem
  · split at mem
    · exact mem
    · exact emit_no_reply (by cases reply <;> simp [TestReply.packet]) mem
  · exact mem

omit [DecidableEq Port] in
private theorem relay_no_reply {s : State Port} {e : Port}
    (mem : (e, reply.packet) ∈ (relayReport s).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  unfold relayReport at mem
  split at mem
  · split at mem
    · exact mem
    · exact emit_no_reply (by cases reply <;> simp [TestReply.packet]) mem
  · exact mem

omit [DecidableEq Port] in
private theorem probe_no_reply {s : State Port} {ports : List Port} {w : Port → Nat} {e : Port}
    (mem : (e, reply.packet) ∈ (probe ports w s).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  unfold probe at mem
  split at mem
  · exact relay_no_reply (s := {s with testing := none}) mem
  · exact emit_no_reply (by cases reply <;> simp [TestReply.packet]) mem

private theorem follow_no_reply {s : State Port} {e : Port}
    (mem : (e, reply.packet) ∈ (followBest s).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  unfold followBest at mem
  split at mem
  · exact mem
  · split at mem <;> exact emit_no_reply (by cases reply <;> simp [TestReply.packet]) mem

private theorem reject_no_reply {s : State Port} {e p : Port}
    (mem : (e, reply.packet) ∈ (rejectBasic s p).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  unfold rejectBasic at mem
  split at mem <;> exact mem

omit [DecidableEq Port] in
private theorem best_no_reply {s : State Port} {e p : Port} {w : Option Nat}
    (mem : (e, reply.packet) ∈ (updateBest s p w).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  unfold updateBest at mem
  split at mem <;> exact mem

private theorem connect_no_reply {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {l : Nat} (mem : (e, reply.packet) ∈ (receiveConnect ports w s p l).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  apply wake_no_reply (ports := ports) (w := w)
  unfold receiveConnect at mem
  dsimp only at mem
  split at mem
  · split at mem
    · exact mem
    · split at mem <;> exact emit_no_reply (by cases reply <;> simp [TestReply.packet]) mem
  · split at mem
    · exact mem
    · exact emit_no_reply (by cases reply <;> simp [TestReply.packet]) mem

private theorem initiate_no_reply {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {l f : Nat} {mode : Mode}
    (mem : (e, reply.packet) ∈ (receiveInitiate ports w s p l f mode).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  have fromBroadcast {ports : List Port}
      (found : (e, reply.packet) ∈ s.outbox ++ ports.map (fun d => (d, .initiate l f mode))) :
      (e, reply.packet) ∈ s.outbox := by
    rcases List.mem_append.mp found with old | forwarded
    · exact old
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp forwarded
      cases reply <;> cases congrArg Prod.snd eq
  unfold receiveInitiate at mem
  dsimp only at mem
  split at mem
  · exact fromBroadcast (probe_no_reply mem)
  · exact fromBroadcast mem

private theorem report_no_reply {s : State Port} {p e : Port} {w : Option Nat}
    (mem : (e, reply.packet) ∈ (receiveReport s p w).outbox) :
    (e, reply.packet) ∈ s.outbox := by
  unfold receiveReport at mem
  split at mem
  · exact best_no_reply (s := {s with reportsDue := s.reportsDue - 1}) (relay_no_reply mem)
  · split at mem
    · exact mem
    · split at mem
      · exact follow_no_reply mem
      · split at mem <;> exact mem

/-- This relation describes the exact incoming Test and the receiver's
post-wake conditions when a handler generates Accept on the tested port. -/
def AcceptOrigin (ports : List Port) (w : Port → Nat) (s : State Port)
    (e p : Port) (m : Packet) : Prop :=
  p = e ∧ ∃ l f, m = .test l f ∧ l ≤ (wake ports w s).level ∧ f ≠ (wake ports w s).core

/-- A Reject is sent in response to a ready Test carrying the receiver's own
core, when the tested port is not the receiver's outstanding test slot. -/
def RejectOrigin (ports : List Port) (w : Port → Nat) (s : State Port)
    (e p : Port) (m : Packet) : Prop :=
  p = e ∧ ∃ l f, m = .test l f ∧ l ≤ (wake ports w s).level ∧
    f = (wake ports w s).core ∧ (wake ports w s).testing ≠ some p

def ReplyOrigin (reply : TestReply) (ports : List Port) (w : Port → Nat)
    (s : State Port) (e p : Port) (m : Packet) : Prop :=
  match reply with
  | .accept => AcceptOrigin ports w s e p m
  | .reject => RejectOrigin ports w s e p m

theorem dispatch_reply_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {m : Packet} (mem : (e, reply.packet) ∈ (dispatch ports w s p m).outbox) :
    (e, reply.packet) ∈ s.outbox ∨ ReplyOrigin reply ports w s e p m := by
  cases m with
  | connect => exact Or.inl (connect_no_reply mem)
  | initiate => exact Or.inl (initiate_no_reply mem)
  | accept =>
    exact Or.inl (best_no_reply (s := {s with testing := none}) (relay_no_reply mem))
  | reject => exact Or.inl (reject_no_reply (probe_no_reply mem))
  | report => exact Or.inl (report_no_reply mem)
  | changeRoot => exact Or.inl (follow_no_reply mem)
  | test l f =>
    change (e, reply.packet) ∈ (receiveTest ports w s p l f).outbox at mem
    unfold receiveTest at mem
    dsimp only at mem
    split at mem
    · exact Or.inl (wake_no_reply mem)
    · rename_i enough
      split at mem
      · rename_i different
        rcases emit_reply_cases mem with previous | ⟨same, made⟩
        · exact Or.inl (wake_no_reply previous)
        · cases reply
          · exact Or.inr ⟨same.symm, l, f, rfl, Nat.le_of_not_gt enough, different⟩
          · cases made
      · rename_i sameCore
        split at mem
        · exact Or.inl (wake_no_reply (reject_no_reply (probe_no_reply mem)))
        · rename_i otherSlot
          rcases emit_reply_cases mem with previous | ⟨same, made⟩
          · exact Or.inl (wake_no_reply (reject_no_reply previous))
          · cases reply
            · cases made
            · exact Or.inr ⟨same.symm, l, f, rfl, Nat.le_of_not_gt enough,
                Classical.not_not.mp sameCore, otherSlot⟩

theorem wake_no_accept {ports : List Port} {w : Port → Nat} {s : State Port} {e : Port}
    (pending : (e,Packet.accept) ∈ (wake ports w s).outbox) : (e,Packet.accept) ∈ s.outbox :=
  wake_no_reply (reply := .accept) pending

theorem dispatch_accept_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {m : Packet} (mem : (e, .accept) ∈ (dispatch ports w s p m).outbox) :
    (e, .accept) ∈ s.outbox ∨ AcceptOrigin ports w s e p m :=
  dispatch_reply_origin (reply := .accept) mem

theorem wake_no_reject {ports : List Port} {w : Port → Nat} {s : State Port} {e : Port}
    (pending : (e,Packet.reject) ∈ (wake ports w s).outbox) : (e,Packet.reject) ∈ s.outbox :=
  wake_no_reply (reply := .reject) pending

theorem dispatch_reject_origin {ports : List Port} {w : Port → Nat} {s : State Port}
    {p e : Port} {m : Packet} (mem : (e,.reject) ∈ (dispatch ports w s p m).outbox) :
    (e,.reject) ∈ s.outbox ∨ RejectOrigin ports w s e p m :=
  dispatch_reply_origin (reply := .reject) mem

variable [DecidableEq Node] {G : Links Node Port}

/-- A staged Accept has an earlier handler with a ready, foreign Test
at the head of the inbox, on the same local port. -/
theorem queued_accept_has_test_service {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {e}
    (pending : (e, Packet.accept) ∈ (r.stateAt n (.inl (G.source e))).outbox) :
    ∃ j < n, ∃ s l f rest, r.events.get? j = some (.internal (G.source e) (),s) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e, .test l f) :: rest ∧
      l ≤ (wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := rest}).level ∧
      f ≠ (wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := rest}).core := by
  obtain ⟨j, earlier, s, p, m, rest, hit, head, origin⟩ :=
    pending_outbox_has_origin (cause := fun s p m =>
      AcceptOrigin (G.incident (G.source e)) G.weight s e p m) run n
      (fun _ => wake_no_reply (reply := .accept)) (fun _ _ _ => dispatch_accept_origin)
      pending
  obtain ⟨rfl, l, f, rfl, ready, foreign⟩ := origin
  exact ⟨j, earlier, s, l, f, rest, hit, head, ready, foreign⟩

/-- An actual Accept send has an earlier handler with a ready, foreign Test
at the head of the inbox, on the same local port. -/
theorem sent_accept_has_test_service {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e t}
    (event : r.events.get? n = some (.send e .accept, t)) :
    ∃ j < n, ∃ s l f rest, r.events.get? j = some (.internal (G.source e) (),s) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e, .test l f) :: rest ∧
      l ≤ (wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := rest}).level ∧
      f ≠ (wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := rest}).core :=
  queued_accept_has_test_service run n (sent_packet_in_outbox run event)

/-- A queued Reject has the actual earlier Test at its generating
handler's inbox head and records the branch conditions for that response. -/
theorem queued_reject_has_test_service {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {e}
    (pending : (e, Packet.reject) ∈ (r.stateAt n (.inl (G.source e))).outbox) :
    ∃ j < n, ∃ s l f rest, r.events.get? j = some (.internal (G.source e) (),s) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e, .test l f) :: rest ∧
      let current := wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := rest}
      l ≤ current.level ∧ f = current.core ∧ current.testing ≠ some e := by
  obtain ⟨j, earlier, s, p, m, rest, hit, head, origin⟩ :=
    pending_outbox_has_origin (cause := fun s p m =>
      RejectOrigin (G.incident (G.source e)) G.weight s e p m) run n
      (fun _ => wake_no_reply (reply := .reject))
      (fun _ _ _ => dispatch_reply_origin (reply := .reject))
      pending
  obtain ⟨rfl, l, f, rfl, ready, sameCore, otherSlot⟩ := origin
  exact ⟨j, earlier, s, l, f, rest, hit, head, ready, sameCore, otherSlot⟩

/-- An explicit Reject has the actual earlier Test at its generating
handler's inbox head and records the branch conditions for that response. -/
theorem sent_reject_has_test_service {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n e t}
    (event : r.events.get? n = some (.send e .reject, t)) :
    ∃ j < n, ∃ s l f rest, r.events.get? j = some (.internal (G.source e) (),s) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e, .test l f) :: rest ∧
      let current := wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := rest}
      l ≤ current.level ∧ f = current.core ∧ current.testing ≠ some e :=
  queued_reject_has_test_service run n (sent_packet_in_outbox run event)


/-- A Test–Accept exchange ending with a buffered reply. Each stage refers to
a real occurrence on the original network execution. -/
structure AcceptExchange (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) (i : Node) (p : Port) where
  sourcePort : G.source p = i
  probeService : Nat
  testSend : Nat
  testDelivery : Nat
  replyService : Nat
  acceptSend : Nat
  acceptDelivery : Nat
  timeProbe : probeService < testSend
  timeTest : testSend < testDelivery
  timeReply : testDelivery < replyService
  timeSend : replyService < acceptSend
  timeDelivery : acceptSend < acceptDelivery
  timeBuffered : acceptDelivery < n
  testLevel : Nat
  testCore : Option Nat
  probePort : Port
  probePacket : Packet
  probeTail : List (Port × Packet)
  replyTail : List (Port × Packet)
  afterProbe : Config Node Port
  afterTestSend : Config Node Port
  afterTestDelivery : Config Node Port
  afterReply : Config Node Port
  afterAcceptSend : Config Node Port
  afterAcceptDelivery : Config Node Port
  probeEvent : r.events.get? probeService = some (.internal i (),afterProbe)
  testSendEvent : r.events.get? testSend = some (.send p (.test testLevel testCore),afterTestSend)
  testDeliveryEvent :
    r.events.get? testDelivery = some (.receive p (.test testLevel testCore),afterTestDelivery)
  replyEvent : r.events.get? replyService = some (.internal (G.target p) (),afterReply)
  acceptSendEvent :
    r.events.get? acceptSend = some (.send (G.reverse p) .accept,afterAcceptSend)
  acceptDeliveryEvent :
    r.events.get? acceptDelivery = some (.receive (G.reverse p) .accept,afterAcceptDelivery)
  probeHead : (r.stateAt probeService (.inl i)).inbox = (probePort,probePacket) :: probeTail
  probeResult : ProbeOrigin (G.incident i) G.weight
    {r.stateAt probeService (.inl i) with inbox := probeTail} probePort probePacket p testLevel testCore
  replyHead : (r.stateAt replyService (.inl (G.target p))).inbox =
    (G.reverse p, .test testLevel testCore) :: replyTail
  replyReady : testLevel ≤ (wake (G.incident (G.target p)) G.weight
    {r.stateAt replyService (.inl (G.target p)) with inbox := replyTail}).level
  replyForeign : testCore ≠ (wake (G.incident (G.target p)) G.weight
    {r.stateAt replyService (.inl (G.target p)) with inbox := replyTail}).core

/-- Assemble an Accept exchange from the supplied physical send and delivery
occurrences, carrying the actual Test-service guard and generator witness. -/
theorem accept_exchange_from_occurrences {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n : Nat} {i : Node} {p : Port}
    (owner : G.source p = i)
    {a d b u v l f replyTail sa sd sb su sv}
    (timeTest : a < d) (timeReply : d < b) (timeSend : b < u)
    (timeDelivery : u < v) (timeBuffered : v < n)
    (testSent : r.events.get? a = some (.send p (.test l f),sa))
    (testReceived : r.events.get? d = some (.receive p (.test l f),sd))
    (replyEvent : r.events.get? b = some (.internal (G.target p) (),sb))
    (replyHead : (r.stateAt b (.inl (G.target p))).inbox = (G.reverse p,.test l f) :: replyTail)
    (ready : l ≤ (wake (G.incident (G.target p)) G.weight
      {r.stateAt b (.inl (G.target p)) with inbox := replyTail}).level)
    (foreign : f ≠ (wake (G.incident (G.target p)) G.weight
      {r.stateAt b (.inl (G.target p)) with inbox := replyTail}).core)
    (acceptSent : r.events.get? u = some (.send (G.reverse p) .accept,su))
    (acceptReceived : r.events.get? v = some (.receive (G.reverse p) .accept,sv)) :
    ∃ x : AcceptExchange G r n i p,
      x.testSend = a ∧ x.testDelivery = d ∧ x.replyService = b ∧
      x.acceptSend = u ∧ x.acceptDelivery = v := by
  obtain ⟨j,prior,sj,q,packet,tail,probeEvent,probeHead,probeOrigin⟩ :=
    sent_test_has_probe_origin run testSent
  rw [owner] at probeEvent probeHead probeOrigin
  refine ⟨{
    sourcePort := owner
    probeService := j
    testSend := a
    testDelivery := d
    replyService := b
    acceptSend := u
    acceptDelivery := v
    timeProbe := prior
    timeTest := timeTest
    timeReply := timeReply
    timeSend := timeSend
    timeDelivery := timeDelivery
    timeBuffered := timeBuffered
    testLevel := l
    testCore := f
    probePort := q
    probePacket := packet
    probeTail := tail
    replyTail := replyTail
    afterProbe := sj
    afterTestSend := sa
    afterTestDelivery := sd
    afterReply := sb
    afterAcceptSend := su
    afterAcceptDelivery := sv
    probeEvent := probeEvent
    testSendEvent := testSent
    testDeliveryEvent := testReceived
    replyEvent := replyEvent
    acceptSendEvent := acceptSent
    acceptDeliveryEvent := acceptReceived
    probeHead := probeHead
    probeResult := probeOrigin
    replyHead := replyHead
    replyReady := ready
    replyForeign := foreign },rfl,rfl,rfl,rfl,rfl⟩

/-- Trace a supplied physical Accept send back to the ready Test service
that staged it, with the supplied receipt preserved in the witness. -/
theorem accept_exchange_from_delivery_pair {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p u v su sv}
    (localPort : G.source p = i)
    (beforeAcceptDelivery : u < v) (beforeBuffered : v < n)
    (acceptSent : r.events.get? u = some (.send (G.reverse p) .accept,su))
    (acceptReceived : r.events.get? v = some (.receive (G.reverse p) .accept,sv)) :
    ∃ x : AcceptExchange G r n i p, x.acceptSend = u ∧ x.acceptDelivery = v := by
  obtain ⟨h, beforeAcceptSend, sh, l, f, replyRest, replyHandled, replyHead, ready, foreign⟩ :=
    sent_accept_has_test_service run acceptSent
  have receiver :
      (r.stateAt h (.inl (G.source (G.reverse p))) : State Port) =
        r.stateAt h (.inl (G.target p)) :=
    congrArg (fun v : Node => (r.stateAt h (.inl v) : State Port)) (G.source_reverse p)
  rw [receiver] at replyHead ready foreign
  have inInbox : (G.reverse p, Packet.test l f) ∈ (r.stateAt h (.inl (G.target p))).inbox :=
    replyHead ▸ List.mem_cons_self ..
  obtain ⟨_, _, k, d, _, beforeTestDelivery, beforeReply, _, _, _, _, _, _,
    _, testSent, testReceived, _, _⟩ := inbox_test_has_probe_origin run h inInbox
  rw [G.reverse_reverse] at testSent testReceived
  rw [G.source_reverse p] at replyHandled ready foreign
  obtain ⟨exchange,_,_,_,sameSend,sameDelivery⟩ := accept_exchange_from_occurrences run localPort beforeTestDelivery
    beforeReply beforeAcceptSend beforeAcceptDelivery beforeBuffered testSent testReceived
    replyHandled replyHead ready foreign acceptSent acceptReceived
  exact ⟨exchange,sameSend,sameDelivery⟩

/-- A buffered Accept has actual command, send and delivery evidence for
both directions. Live-slot matching at the consuming handler is separate. -/
theorem buffered_accept_has_exchange {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i p}
    (mem : (p, .accept) ∈ (r.stateAt n (.inl i)).inbox) :
    Nonempty (AcceptExchange G r n i p) := by
  obtain ⟨localPort, v, beforeBuffered, sv, acceptReceived⟩ := inbox_packet_has_receive run n mem
  obtain ⟨u, beforeAcceptDelivery, su, acceptSent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run acceptReceived
  obtain ⟨exchange,_,_⟩ := accept_exchange_from_delivery_pair run localPort beforeAcceptDelivery
    beforeBuffered acceptSent acceptReceived
  exact ⟨exchange⟩

/-- An Accept belongs to the same live test if its source has not serviced
any intervening inbox event since sending the witnessed Test. -/
theorem AcceptExchange.matches_slot_without_service
    {r : Path (Config Node Port) (Action Node Port)} {n i p}
    (x : AcceptExchange G r n i p) (run : r.IsExecution (network G))
    (quiet : ∀ k, x.testSend ≤ k → k < n → ∀ t,
      r.events.get? k ≠ some (.internal i (),t)) :
    (r.stateAt n (.inl i)).testing = some p := by
  have earlier : x.testSend ≤ n :=
    (x.timeTest.trans (x.timeReply.trans (x.timeSend.trans
      (x.timeDelivery.trans x.timeBuffered)))).le
  have sending := sent_test_matches_slot run x.testSendEvent
  have same : (r.stateAt x.testSend (.inl (G.source p)) : State Port) =
      r.stateAt x.testSend (.inl i) :=
    congrArg (fun v : Node => (r.stateAt x.testSend (.inl v) : State Port)) x.sourcePort
  rw [same] at sending
  exact (testing_preserved_without_service run.2 earlier quiet).trans sending

/-- A mismatching buffered reply implies that an actual handler event at
the source changed the slot after the witnessed physical Test send. -/
theorem AcceptExchange.mismatch_requires_slot_change
    {r : Path (Config Node Port) (Action Node Port)} {n i p}
    (x : AcceptExchange G r n i p) (run : r.IsExecution (network G))
    (mismatch : (r.stateAt n (.inl i)).testing ≠ some p) :
    ∃ k, x.testSend < k ∧ k < n ∧ ∃ t, r.events.get? k = some (.internal i (),t) ∧
      (t (.inl i)).testing ≠ (r.stateAt k (.inl i)).testing := by
  have earlier : x.testSend ≤ n :=
    (x.timeTest.trans (x.timeReply.trans (x.timeSend.trans
      (x.timeDelivery.trans x.timeBuffered)))).le
  have sending := sent_test_matches_slot run x.testSendEvent
  have same : (r.stateAt x.testSend (.inl (G.source p)) : State Port) =
      r.stateAt x.testSend (.inl i) :=
    congrArg (fun v : Node => (r.stateAt x.testSend (.inl v) : State Port)) x.sourcePort
  rw [same] at sending
  obtain ⟨k, low, high, t, hit, changed⟩ :=
    testing_change_between run.2 earlier (sending.symm ▸ mismatch)
  rcases eq_or_lt_of_le low with rfl | later
  · rw [x.testSendEvent] at hit
    cases hit
  · exact ⟨k, later, high, t, hit, changed⟩


end DistributedAlgorithms.GHS.Protocol

