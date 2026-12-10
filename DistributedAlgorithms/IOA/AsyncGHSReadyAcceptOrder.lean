import DistributedAlgorithms.IOA.AsyncGHSLiveProbeCoreEpoch
import DistributedAlgorithms.IOA.AsyncGHSAcceptTraffic
import DistributedAlgorithms.IOA.AsyncGHSInboxBarrier

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem test_delivery_precedes_buffered_accept
    (run : r.IsExecution (network G)) {n i p l f tail t d u}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (dn : d < n)
    (received : r.events.get? d = some (.receive (G.reverse p) (.test l f), u))
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k))
    (x : AcceptExchange G r n i p)
    (continuous : ∀ k, x.acceptDelivery < k → k ≤ n →
      (p, Packet.accept) ∈ (r.stateAt k (.inl i)).inbox) :
    d < x.acceptDelivery := by
  have owner := x.sourcePort
  have target : G.target (G.reverse p) = i := (G.target_reverse p).trans owner
  have node (k : Nat) : (r.stateAt k (.inl (G.target (G.reverse p))) : State Port) = r.stateAt k (.inl i) :=
    congrArg (fun j : Node => (r.stateAt k (.inl j) : State Port)) target
  have distinct : d ≠ x.acceptDelivery := by
    intro eq
    rw [eq, x.acceptDeliveryEvent] at received
    cases received
  by_contra! earlier
  have acceptEarlier : x.acceptDelivery < d := Nat.lt_of_le_of_ne earlier distinct.symm
  have wire : wirePackets (r.stateAt d) (G.reverse p) =
      Packet.test l f :: wirePackets u (G.reverse p) := by
    rw [receive_wire G (run.2 _ _ _ received), ite_eq_left rfl]
  have absent : (p, Packet.test l f) ∉ (r.stateAt d (.inl i)).inbox := by
    intro duplicate
    have pos : 0 < (portPayloads p (r.stateAt d (.inl i)).inbox).countP testPacket :=
      List.countP_pos_iff.mpr ⟨_, mem_portPayloads.mpr duplicate, rfl⟩
    have limit := pending_test_count_of_probe_invariant (counts d dn.le) (G.reverse p)
    simp only [countOn, pendingOn, G.reverse_reverse, List.countP_append, wire,
      List.countP_cons, testPacket, ite_true] at limit
    rw [node d] at limit
    omega
  have deliveredEarlier := continuous d acceptEarlier dn.le
  have nonidentical : (p, Packet.test l f) ≠ (p, Packet.accept) := by simp
  have old := earlier_inbox_entry_serviced_before_new_delivery run received dn
    (by rwa [target]) (by rwa [G.reverse_reverse, target])
    (by simpa only [G.reverse_reverse] using nonidentical) (by rwa [target])
    (by rwa [G.reverse_reverse, target])
  obtain ⟨k, dk, kn, v, rest, accepted, acceptHead⟩ := old
  rw [target] at accepted acceptHead
  have seenAfter := continuous (k+1) (acceptEarlier.trans (dk.trans (Nat.lt_succ_self k))) kn
  have effect := service_head_effect run.2 accepted acceptHead
  have after : (r.stateAt (k+1) (.inl i)).inbox = rest := by
    simp only [Path.stateAt, accepted, effect, dispatch]
    unfold relayReport
    split
    · split <;> (unfold updateBest; split <;> rfl)
    · unfold updateBest
      split <;> rfl
  rw [after] at seenAfter
  have twice : 0 < (portPayloads p rest).countP testReply :=
    List.countP_pos_iff.mpr ⟨_, mem_portPayloads.mpr seenAfter, rfl⟩
  have limit := counts k kn.le p
  unfold probeMessages at limit
  have forwardLimit : countOn G (r.stateAt k) (G.reverse p) testReply ≤ 1 := by
    by_cases present : (r.stateAt k (.inl (G.source p))).testing = some p <;>
      simp only [present, ite_true, ite_false] at limit <;> omega
  simp only [countOn, pendingOn, G.reverse_reverse, List.countP_append] at forwardLimit
  rw [node k, acceptHead] at forwardLimit
  have prepend : portPayloads p ((p, Packet.accept) :: rest) =
      Packet.accept :: portPayloads p rest := by simp [portPayloads]
  rw [prepend] at forwardLimit
  simp only [List.countP_cons, testReply, ite_true] at forwardLimit
  omega


private theorem service_outbox_empty (run : r.IsExecution (network G))
    {a i t} (service : r.events.get? a = some (.internal i (), t)) :
    (r.stateAt a (.inl i)).outbox = [] := by
  have part : Participates (process G i) (r.stateAt a (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 _ _ _ service).2 (.inl i)
  have move : localStep G i (r.stateAt a (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control] using part
  exact move.2.2.2.2.1

private theorem accept_staged_after_test_send
    (run : r.IsExecution (network G)) {a k e l f t}
    (sent : r.events.get? a = some (.send e (.test l f), t)) (ak : a ≤ k)
    (queued : (e, Packet.accept) ∈ (r.stateAt k (.inl (G.source e))).outbox) :
    ∃ j, a < j ∧ j < k ∧ ∃ u l' f' tail,
      r.events.get? j = some (.internal (G.source e) (), u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (e, .test l' f') :: tail ∧
      (let z := wake (G.incident (G.source e)) G.weight
        {r.stateAt j (.inl (G.source e)) with inbox := tail}
       l' ≤ z.level ∧ f' ≠ z.core) ∧
      ∀ h, j < h → h ≤ k → (e, Packet.accept) ∈ (r.stateAt h (.inl (G.source e))).outbox := by
  obtain ⟨j, jk, u, l', f', tail, reply, replyHead, ⟨ready, foreign⟩, window⟩ :=
    queued_accept_has_staging_window run queued
  refine ⟨j, ?_, jk, u, l', f', tail, reply, replyHead, ⟨ready, foreign⟩, window⟩
  by_contra! ja
  have ne : j ≠ a := by
    intro same
    rw [same, sent] at reply
    cases reply
  have ja := lt_of_le_of_ne ja ne
  obtain ⟨b, ba, v, q, packet, rest, generation, _, _, testWindow⟩ :=
    staged_test_has_current_metadata run a (sent_packet_in_outbox run sent)
  rcases lt_trichotomy b j with bj | eq | jb
  · have contradiction := (testWindow j bj ja.le).1
    rw [service_outbox_empty run reply] at contradiction
    exact List.not_mem_nil contradiction
  · subst b
    have contradiction := (testWindow (j+1) (Nat.lt_succ_self j) ja).1
    let popped : State Port := {r.stateAt j (.inl (G.source e)) with inbox := tail}
    let awake := wake (G.incident (G.source e)) G.weight popped
    have effect : (u (.inl (G.source e))) = emit awake e .accept := by
      rw [service_head_effect run.2 reply replyHead]
      change receiveTest (G.incident (G.source e)) G.weight popped e l' f' = _
      unfold receiveTest
      rw [ite_eq_right (Nat.not_lt.mpr ready), ite_eq_left foreign]
    have next : r.stateAt (j+1) = u := by simp only [Path.stateAt, reply]
    rw [next, effect] at contradiction
    have oldTest : (e, Packet.test l f) ∈ awake.outbox := by
      unfold emit at contradiction
      simpa using contradiction
    have was := wake_no_test oldTest
    have empty : popped.outbox = [] := service_outbox_empty run reply
    rw [empty] at was
    exact List.not_mem_nil was
  · have contradiction := window b jb (ba.le.trans ak)
    rw [service_outbox_empty run generation] at contradiction
    exact List.not_mem_nil contradiction

private theorem pending_accept_stage_after_received_test
    (run : r.IsExecution (network G)) {n i p l f tail t a d u v}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (pending : Packet.accept ∈ pendingOn G (r.stateAt n) (G.reverse p))
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k))
    (ad : a < d) (dn : d < n)
    (sent : r.events.get? a = some (.send (G.reverse p) (.test l f), u))
    (received : r.events.get? d = some (.receive (G.reverse p) (.test l f), v))
    (ordinal : WireOccurrenceMatch r (G.reverse p) a d) :
    let q := G.reverse p
    ∃ j, a < j ∧ j < n ∧ ∃ w l' f' rest,
      r.events.get? j = some (.internal (G.source q) (), w) ∧
      (r.stateAt j (.inl (G.source q))).inbox = (q, .test l' f') :: rest ∧
      (let z := wake (G.incident (G.source q)) G.weight
        {r.stateAt j (.inl (G.source q)) with inbox := rest}
       l' ≤ z.level ∧ f' ≠ z.core) ∧
      ∀ h, j < h → h ≤ n → Packet.accept ∈ pendingOn G (r.stateAt h) q := by
  let q := G.reverse p
  have mem : (p, Packet.test l f) ∈ (r.stateAt n (.inl i)).inbox := head ▸ List.mem_cons_self ..
  have owner := (inbox_packet_has_receive run n mem).1
  have localNode : (r.stateAt n (.inl (G.target q)) : State Port) = r.stateAt n (.inl i) :=
    congrArg (fun j : Node => (r.stateAt n (.inl j) : State Port)) ((G.target_reverse p).trans owner)
  let chronology : Prop := ∃ j, a < j ∧ j < n ∧ ∃ w l' f' rest,
      r.events.get? j = some (.internal (G.source q) (), w) ∧
      (r.stateAt j (.inl (G.source q))).inbox = (q, .test l' f') :: rest ∧
      (let z := wake (G.incident (G.source q)) G.weight
        {r.stateAt j (.inl (G.source q)) with inbox := rest}
       l' ≤ z.level ∧ f' ≠ z.core) ∧
      ∀ h, j < h → h ≤ n → Packet.accept ∈ pendingOn G (r.stateAt h) q
  have later : chronology := by
    have fromSend {s t} (as' : a < s) (sn : s < n) (accept : r.events.get? s = some (.send q .accept, t))
        (afterSend : ∀ h, s < h → h ≤ n → Packet.accept ∈ pendingOn G (r.stateAt h) q) : chronology := by
      obtain ⟨j, aj, js, w, l', f', rest, service, head, guards, inOutbox⟩ :=
        accept_staged_after_test_send run sent as'.le (sent_packet_in_outbox run accept)
      refine ⟨j, aj, js.trans sn, w, l', f', rest, service, head, guards, ?_⟩
      intro h jh hn
      rcases le_or_gt h s with hs | sh
      · exact List.mem_append_right _ (mem_portPayloads.mpr (inOutbox h jh hs))
      · exact afterSend h sh hn
    unfold pendingOn at pending
    change Packet.accept ∈ portPayloads (G.reverse q) (r.stateAt n (.inl (G.target q))).inbox ++
      wirePackets (r.stateAt n) q ++ portPayloads q (r.stateAt n (.inl (G.source q))).outbox at pending
    rcases List.mem_append.mp pending with emitted | staged
    · rcases List.mem_append.mp emitted with inbox | wire
      · rw [G.reverse_reverse p, localNode] at inbox
        obtain ⟨x, continuous, _, _⟩ := buffered_basic_accept_has_live_exchange
          run (mem_portPayloads.mp inbox) basic counts
        have receiptOrder := test_delivery_precedes_buffered_accept run event head dn received counts x continuous
        obtain ⟨a', prior, u', sentAccept, acceptOrdinal⟩ := receive_has_wire_occurrence run x.acceptDeliveryEvent
        have sendOrder := wire_occurrence_send_lt_of_receive_lt receiptOrder received ordinal acceptOrdinal
        refine fromSend sendOrder (prior.trans x.timeBuffered) sentAccept ?_
        intro h sh hn
        rcases le_or_gt h x.acceptDelivery with early | late
        · exact List.mem_append_left _ (List.mem_append_right _
            (wire_occurrence_residence run sentAccept acceptOrdinal h sh early))
        · have target : G.target q = i := (G.target_reverse p).trans owner
          have atTarget : (r.stateAt h (.inl (G.target q)) : State Port) = r.stateAt h (.inl i) :=
            congrArg (fun j : Node => (r.stateAt h (.inl j) : State Port)) target
          unfold pendingOn
          rw [G.reverse_reverse p, atTarget]
          exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads.mpr (continuous h late hn)))
      · obtain ⟨b, ab, bn, w, sendAccept, residence⟩ :=
          pending_wire_packet_has_exact_residence_after_delivered run ordinal received dn wire
        exact fromSend ab bn sendAccept (fun h bh hn =>
          List.mem_append_left _ (List.mem_append_right _ (residence h bh hn)))
    · obtain ⟨j, aj, jn, w, l', f', rest, service, head, guards, resident⟩ :=
        accept_staged_after_test_send run sent (ad.trans dn).le (mem_portPayloads.mp staged)
      exact ⟨j, aj, jn, w, l', f', rest, service, head, guards,
        fun h jh hn => List.mem_append_right _ (mem_portPayloads.mpr (resident h jh hn))⟩
  exact later

/-- A pending Accept on the incoming direction was generated strictly after
the actual Test at the receiver's head was sent. This accounts for the
receiver inbox, the wire FIFO, and transmissions still staged at the sender.
The earlier Test that elicited that Accept retains its own physical occurrence.
If the incoming Test now matches the receiver's core, an actual intervening
Initiate installed metadata at one of the two endpoints. -/
theorem ready_test_precedes_pending_accept_generation
    (run : r.IsExecution (network G)) {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (pending : Packet.accept ∈ pendingOn G (r.stateAt n) (G.reverse p))
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ a d u v, a < d ∧ d < n ∧
      r.events.get? a = some (.send (G.reverse p) (.test l f), u) ∧
      r.events.get? d = some (.receive (G.reverse p) (.test l f), v) ∧
      WireOccurrenceMatch r (G.reverse p) a d ∧
      ∃ j, a < j ∧ j < n ∧ ∃ w l' f' rest b c x y,
        r.events.get? j = some (.internal (G.target p) (), w) ∧
        (r.stateAt j (.inl (G.target p))).inbox = (G.reverse p, .test l' f') :: rest ∧
        b < c ∧ c < j ∧
        r.events.get? b = some (.send p (.test l' f'), x) ∧
        r.events.get? c = some (.receive p (.test l' f'), y) ∧
        WireOccurrenceMatch r p b c ∧
        (let awake := wake (G.incident (G.target p)) G.weight
          {r.stateAt j (.inl (G.target p)) with inbox := rest}
         l' ≤ awake.level ∧ f' ≠ awake.core) ∧
        (f = (r.stateAt n (.inl i)).core →
          ∃ h node post input level core mode other,
            ((node = G.target p ∧ a < h ∧ h < j) ∨ (node = i ∧ b < h ∧ h < n)) ∧
            r.events.get? h = some (.internal node (), post) ∧
            (r.stateAt h (.inl node)).inbox = (input, .initiate level core mode) :: other) := by
  obtain ⟨d, dn, _, v, _, received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a, ad, u, sent, ordinal⟩ := receive_has_wire_occurrence run received
  let q := G.reverse p
  have peer : G.source q = G.target p := G.source_reverse p
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  obtain ⟨j, aj, jn, w, l', f', rest, service, testHead, ⟨ready, foreign⟩, _⟩ :=
    pending_accept_stage_after_received_test run event head basic pending counts ad dn sent received ordinal
  obtain ⟨c, cj, _, y, _, receivedBack⟩ := inbox_head_occurrence_has_delivery G run testHead
  have back : G.reverse q = p := G.reverse_reverse p
  rw [back] at receivedBack
  obtain ⟨b, bc, x, sentBack, backOrdinal⟩ := receive_has_wire_occurrence run receivedBack
  rw [peer] at service testHead ready foreign
  refine ⟨a, d, u, v, ad, dn, sent, received, ordinal, j, aj, jn,
    w, l', f', rest, b, c, x, y, service, testHead, bc, cj, sentBack, receivedBack, backOrdinal,
    ⟨ready, foreign⟩, ?_⟩
  intro matched
  have foreignCore : f' ≠ (r.stateAt j (.inl (G.target p))).core := by
    have wakesWithCore : (wake (G.incident (G.target p)) G.weight
        {r.stateAt j (.inl (G.target p)) with inbox := rest}).core =
          (r.stateAt j (.inl (G.target p))).core := by
      unfold wake
      split
      · split <;> rfl
      · rfl
    rwa [wakesWithCore] at foreign
  by_cases stable : (r.stateAt j (.inl (G.target p))).core = f
  · have atBackSend := (sent_test_has_current_metadata run sentBack).2
    rw [owner] at atBackSend
    have changeCore : (r.stateAt n (.inl i)).core ≠ (r.stateAt b (.inl i)).core := by
      rw [← matched, atBackSend]
      exact Ne.symm (stable ▸ foreignCore)
    obtain ⟨h, bh, hn, post, input, level, core, mode, other, installed, installHead⟩ :=
      core_change_requires_installation run (bc.trans (cj.trans jn)).le changeCore
    have strictly : b < h := by
      apply lt_of_le_of_ne bh
      intro eq
      rw [← eq, sentBack] at installed
      cases installed
    exact ⟨h, i, post, input, level, core, mode, other, Or.inr ⟨rfl, strictly, hn⟩,
      installed, installHead⟩
  · have atSend := (sent_test_has_current_metadata run sent).2
    rw [peer] at atSend
    have changeCore : (r.stateAt j (.inl (G.target p))).core ≠
        (r.stateAt a (.inl (G.target p))).core := by rwa [atSend]
    obtain ⟨h, ah, hj, post, input, level, core, mode, other, installed, installHead⟩ :=
      core_change_requires_installation run aj.le changeCore
    have strictly : a < h := by
      apply lt_of_le_of_ne ah
      intro eq
      rw [← eq, sent] at installed
      cases installed
    exact ⟨h, G.target p, post, input, level, core, mode, other, Or.inl ⟨rfl, strictly, hj⟩,
      installed, installHead⟩

/-- A pending Accept on the incoming direction was generated strictly after
the actual Test at the receiver's head was sent. This accounts for the
receiver inbox, the wire FIFO, and transmissions still staged at the sender.
The earlier Test that elicited that Accept retains its own physical occurrence.
If the incoming Test now matches the receiver's core, an actual intervening
Initiate installed metadata at one of the two endpoints. -/
theorem matching_ready_test_with_pending_accept_has_exact_occurrences
    (run : r.IsExecution (network G)) {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (peerBasic : (r.stateAt n (.inl (G.target p))).status (G.reverse p) = .basic)
    (initialReady : l ≤ (wake (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail}).level)
    (pending : Packet.accept ∈ pendingOn G (r.stateAt n) (G.reverse p))
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ a d u v, a < d ∧ d < n ∧
      r.events.get? a = some (.send (G.reverse p) (.test l f), u) ∧
      r.events.get? d = some (.receive (G.reverse p) (.test l f), v) ∧
      WireOccurrenceMatch r (G.reverse p) a d ∧
      ∃ j, a < j ∧ j < n ∧ ∃ w l' f' rest b c x y,
        r.events.get? j = some (.internal (G.target p) (), w) ∧
        (r.stateAt j (.inl (G.target p))).inbox = (G.reverse p, .test l' f') :: rest ∧
        b < c ∧ c < j ∧
        r.events.get? b = some (.send p (.test l' f'), x) ∧
        r.events.get? c = some (.receive p (.test l' f'), y) ∧
        WireOccurrenceMatch r p b c ∧
        (let awake := wake (G.incident (G.target p)) G.weight
          {r.stateAt j (.inl (G.target p)) with inbox := rest}
         l' ≤ awake.level ∧ f' ≠ awake.core) ∧
        (∀ h, j < h → h ≤ n → Packet.accept ∈ pendingOn G (r.stateAt h) (G.reverse p)) ∧
        (∀ h, a ≤ h → h < j → (r.stateAt h (.inl (G.target p))).testing = some (G.reverse p)) ∧
        (∀ h, b ≤ h → h < n → (r.stateAt h (.inl i)).testing = some p) ∧
        (f = (r.stateAt n (.inl i)).core →
          ∃ h node core,
            ((node = G.target p ∧ a < h ∧ h < j ∧
                (r.stateAt j (.inl node)).core = some core) ∨
              (node = i ∧ b < h ∧ h < n ∧ f = some core)) ∧
            Nonempty (SettledProbeCoreEntry G r node h core)) ∧
        ∃ first : ReadyTestOccurrence G r n, ∃ second : ReadyTestOccurrence G r j,
          first.wire = G.reverse p ∧ first.level = l ∧ first.core = f ∧
          first.sentAt = a ∧ first.receivedAt = d ∧
          second.wire = p ∧ second.level = l' ∧ second.core = f' ∧
          second.sentAt = b ∧ second.receivedAt = c := by
  obtain ⟨d, dn, labels, v, labeled, received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a, ad, u, sent, ordinal⟩ := receive_has_wire_occurrence run received
  let q := G.reverse p
  have peer : G.source q = G.target p := G.source_reverse p
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  have later := pending_accept_stage_after_received_test run event head basic pending
    counts ad dn sent received ordinal
  obtain ⟨j, aj, jn, w, l', f', rest, service, testHead, ⟨ready, foreign⟩, resident⟩ := later
  obtain ⟨c, cj, backLabels, y, backLabeled, receivedBack⟩ := inbox_head_occurrence_has_delivery G run testHead
  have back : G.reverse q = p := G.reverse_reverse p
  rw [back] at receivedBack
  obtain ⟨b, bc, x, sentBack, backOrdinal⟩ := receive_has_wire_occurrence run receivedBack
  have testReceiver : G.target q = i := (G.target_reverse p).trans owner
  have firstTail := (inbox_occurrences_erase G run i n).trans head
  rw [labeled, List.map_cons] at firstTail
  have firstTail := (List.cons.inj firstTail).2
  let first : ReadyTestOccurrence G r n :=
    ⟨q, l, f, a, d, u, v, t, labels, sent, received, by rwa [testReceiver],
      by rwa [back, testReceiver], by rwa [testReceiver, firstTail], ordinal⟩
  have secondTail := (inbox_occurrences_erase G run (G.source q) j).trans testHead
  rw [backLabeled, List.map_cons] at secondTail
  have secondTail := (List.cons.inj secondTail).2
  let second : ReadyTestOccurrence G r j :=
    ⟨p, l', f', b, c, x, y, w, backLabels, sentBack, receivedBack,
      by rwa [← peer], by rwa [← peer], by rwa [← peer, secondTail], backOrdinal⟩
  rw [peer] at service testHead ready foreign
  have oldBasic : (r.stateAt j (.inl (G.source p))).status p = .basic := by
    rw [owner]
    by_contra nonbasic
    exact nonbasic_persists run.2 jn.le nonbasic basic
  have localLive (h : Nat) (bh : b ≤ h) (hn : h < n) : (r.stateAt h (.inl i)).testing = some p := by
    by_cases early : h ≤ j
    · have here := second.basic_source_keeps_slot run oldBasic
        (fun k kj => counts k (kj.trans jn.le)) bh early
      change (r.stateAt h (.inl (G.source p))).testing = some p at here
      rwa [owner] at here
    · have reply : 0 < countOn G (r.stateAt h) (G.reverse p) testReply :=
        List.countP_pos_iff.mpr ⟨_, resident h (Nat.lt_of_not_ge early) hn.le, rfl⟩
      by_contra missing
      have count := counts h hn.le p
      rw [owner, ite_eq_right missing] at count
      unfold probeMessages at count
      omega
  have firstBasic : (r.stateAt n (.inl (G.source first.wire))).status first.wire = .basic := by
    change (r.stateAt n (.inl (G.source q))).status q = .basic
    rwa [peer]
  have peerLive (h : Nat) (ah : a ≤ h) (hj : h < j) :
      (r.stateAt h (.inl (G.target p))).testing = some q := by
    have here := first.basic_source_keeps_slot run firstBasic counts ah (hj.trans jn).le
    change (r.stateAt h (.inl (G.source q))).testing = some q at here
    rwa [peer] at here
  refine ⟨a, d, u, v, ad, dn, sent, received, ordinal, j, aj, jn,
    w, l', f', rest, b, c, x, y, service, testHead, bc, cj, sentBack, receivedBack, backOrdinal,
    ⟨ready, foreign⟩, resident, peerLive, localLive, ?_,
    first, second, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro matched
  have foreignCore : f' ≠ (r.stateAt j (.inl (G.target p))).core := by
    have wakesWithCore : (wake (G.incident (G.target p)) G.weight
        {r.stateAt j (.inl (G.target p)) with inbox := rest}).core =
          (r.stateAt j (.inl (G.target p))).core := by
      unfold wake
      split
      · split <;> rfl
      · rfl
    rwa [wakesWithCore] at foreign
  by_cases stable : (r.stateAt j (.inl (G.target p))).core = f
  · have atBackSend := (sent_test_has_current_metadata run sentBack).2
    rw [owner] at atBackSend
    have changeCore : (r.stateAt n (.inl i)).core ≠ (r.stateAt b (.inl i)).core := by
      rw [← matched, atBackSend]
      exact Ne.symm (stable ▸ foreignCore)
    have haveName := sent_test_has_name run a _ _ _ _ sent
    cases named : f with
    | none => exact (haveName named).elim
    | some core =>
      have observed : (r.stateAt n (.inl i)).core = some core := matched.symm.trans named
      have before : (r.stateAt b (.inl i)).core ≠ some core := by
        rw [← observed]
        exact Ne.symm changeCore
      obtain ⟨h, bh, hn, ⟨entry⟩⟩ := live_probe_core_entry_has_settled_wave run
        (bc.trans (cj.trans jn)).le owner counts localLive before observed
      have strictly : b < h := by
        apply lt_of_le_of_ne bh
        intro eq
        have clash := sentBack.symm.trans ((congrArg r.events.get? eq).trans entry.installation)
        cases clash
      exact ⟨h, i, core, Or.inr ⟨rfl, strictly, hn, rfl⟩, ⟨entry⟩⟩
  · have atSend := (sent_test_has_current_metadata run sent).2
    rw [peer] at atSend
    have changeCore : (r.stateAt j (.inl (G.target p))).core ≠
        (r.stateAt a (.inl (G.target p))).core := by rwa [atSend]
    have present : (r.stateAt a (.inl (G.target p))).core ≠ none :=
      atSend ▸ sent_test_has_name run a _ _ _ _ sent
    have presentAtReply := core_present_persists run aj.le present
    cases observed : (r.stateAt j (.inl (G.target p))).core with
    | none => exact (presentAtReply observed).elim
    | some core =>
      have before : (r.stateAt a (.inl (G.target p))).core ≠ some core := by
        rw [← observed]
        exact Ne.symm changeCore
      obtain ⟨h, ah, hj, ⟨entry⟩⟩ := live_probe_core_entry_has_settled_wave run aj.le peer
        (fun k kj => counts k (kj.trans jn.le)) peerLive before observed
      have strictly : a < h := by
        apply lt_of_le_of_ne ah
        intro eq
        have clash := sent.symm.trans ((congrArg r.events.get? eq).trans entry.installation)
        cases clash
      exact ⟨h, G.target p, core, Or.inl ⟨rfl, strictly, hj, observed⟩, ⟨entry⟩⟩

theorem matching_ready_test_with_pending_accept_has_settled_core_entry
    (run : r.IsExecution (network G)) {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (basic : (r.stateAt n (.inl i)).status p = .basic)
    (peerBasic : (r.stateAt n (.inl (G.target p))).status (G.reverse p) = .basic)
    (initialReady : l ≤ (wake (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail}).level)
    (pending : Packet.accept ∈ pendingOn G (r.stateAt n) (G.reverse p))
    (counts : ∀ k ≤ n, ProbeMessageInvariant G (r.stateAt k)) :
    ∃ a d u v, a < d ∧ d < n ∧
      r.events.get? a = some (.send (G.reverse p) (.test l f), u) ∧
      r.events.get? d = some (.receive (G.reverse p) (.test l f), v) ∧
      WireOccurrenceMatch r (G.reverse p) a d ∧
      ∃ j, a < j ∧ j < n ∧ ∃ w l' f' rest b c x y,
        r.events.get? j = some (.internal (G.target p) (), w) ∧
        (r.stateAt j (.inl (G.target p))).inbox = (G.reverse p, .test l' f') :: rest ∧
        b < c ∧ c < j ∧
        r.events.get? b = some (.send p (.test l' f'), x) ∧
        r.events.get? c = some (.receive p (.test l' f'), y) ∧
        WireOccurrenceMatch r p b c ∧
        (let awake := wake (G.incident (G.target p)) G.weight
          {r.stateAt j (.inl (G.target p)) with inbox := rest}
         l' ≤ awake.level ∧ f' ≠ awake.core) ∧
        (∀ h, j < h → h ≤ n → Packet.accept ∈ pendingOn G (r.stateAt h) (G.reverse p)) ∧
        (∀ h, a ≤ h → h < j → (r.stateAt h (.inl (G.target p))).testing = some (G.reverse p)) ∧
        (∀ h, b ≤ h → h < n → (r.stateAt h (.inl i)).testing = some p) ∧
        (f = (r.stateAt n (.inl i)).core →
          ∃ h node core,
            ((node = G.target p ∧ a < h ∧ h < j ∧
                (r.stateAt j (.inl node)).core = some core) ∨
              (node = i ∧ b < h ∧ h < n ∧ f = some core)) ∧
            Nonempty (SettledProbeCoreEntry G r node h core)) := by
  obtain ⟨a,d,u,v,ad,dn,sent,received,ordinal,j,aj,jn,w,l',f',rest,b,c,x,y,service,testHead,bc,cj,sentBack,receivedBack,backOrdinal,guards,resident,peerLive,localLive,settled,_⟩ :=
    matching_ready_test_with_pending_accept_has_exact_occurrences run event head basic peerBasic
      initialReady pending counts
  exact ⟨a,d,u,v,ad,dn,sent,received,ordinal,j,aj,jn,w,l',f',rest,b,c,x,y,service,testHead,bc,cj,sentBack,receivedBack,backOrdinal,guards,resident,peerLive,localLive,settled⟩


/-- In the remaining matching-core failure case, the newly installed core
has a strict absorption origin on the completed component of the installer.
Both Basic slots are derived from the failed transition. -/
theorem matching_ready_probe_failure_has_completed_absorption
    {W : WeightedLinks Node Port} (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (linked : InitiatesUseCompletedLinks W r n)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ k < n, ∃ node core, ∃ entry : SettledProbeCoreEntry W.toLinks r node k core, ∃ root stage,
      (node = i ∨ node = W.target p) ∧ stage < entry.sendAt ∧
      Nonempty (SettledAbsorption W.toLinks r root stage entry.level core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) node := by
  obtain ⟨_, _, _, a, d, u, v, ad, dn, sent, received, ordinal, foreign | matching⟩ :=
    ready_test_failure_has_rejection_or_old_accept run distinct event head awake ready counts linked failure
  · exact (foreign.1 same).elim
  · have initialReady : l ≤ (wake (W.incident i) W.weight
        {r.stateAt n (.inl i) with inbox := tail}).level := by
      simpa only [wake, ite_eq_right awake] using ready
    obtain ⟨_, _, _, _, _, _, _, _, _, j, _, jn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, install⟩ :=
      matching_ready_test_with_pending_accept_has_settled_core_entry run event head matching.2.1
        matching.2.2.1 initialReady matching.2.2.2.2.2.1 counts
    obtain ⟨k, node, core, atNode, ⟨entry⟩⟩ := install.2.2.2 same
    have before := atNode.elim (fun h => h.2.2.1.trans jn) (fun h => h.2.2.1)
    have location : node = i ∨ node = W.target p :=
      atNode.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
    obtain ⟨root, stage, early, origin, path⟩ :=
      entry.has_connected_absorption run (fun b bk => linked b (bk.trans before))
    exact ⟨k, before, node, core, entry, root, stage, location, early, origin, path⟩


end DistributedAlgorithms.GHS.Protocol

