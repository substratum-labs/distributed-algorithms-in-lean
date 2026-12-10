import DistributedAlgorithms.IOA.AsyncGHSTrafficView
import DistributedAlgorithms.IOA.AsyncGHSReportMinimum

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

def testPacket : Packet → Bool
  | .test .. => true
  | _ => false

def testReply : Packet → Bool
  | .accept | .reject => true
  | _ => false

def countOn (s : Config Node Port) (p : Port) (selects : Packet → Bool) : Nat :=
  (pendingOn G s p).countP selects

/-- Pending messages that can resolve the probe on the directed port p.
A rejected sender's crossed Test can itself serve as the response. -/
def probeMessages (s : Config Node Port) (p : Port) : Nat :=
  (if (s (.inl (G.source p))).status p = .rejected then 0 else countOn G s p testPacket) +
    countOn G s (G.reverse p) testReply +
    (if (s (.inl (G.target p))).status (G.reverse p) = .rejected
      then countOn G s (G.reverse p) testPacket else 0)

def ProbeMessageInvariant (s : Config Node Port) : Prop :=
  ∀ p, probeMessages G s p = if (s (.inl (G.source p))).testing = some p then 1 else 0

theorem probe_messages_initial {s : Config Node Port} (init : (network G).initial s) :
    ProbeMessageInvariant G s := by
  have localInit (i : Node) : (s (.inl i) : State Port) = initial := init (.inl i)
  have linkInit (p : Port) : wirePackets s p = [] := init (.inr p)
  intro p
  simp [probeMessages, countOn, pendingOn, localInit, linkInit, initial, portPayloads]

theorem probe_messages_send {s t : Config Node Port} {p q : Port} {m : Packet}
    (step : (network G).step s (.send q m) t) :
    probeMessages G t p = probeMessages G s p := by
  simp only [probeMessages, countOn, send_preserves_status G step, send_preserves_pending G step]

theorem probe_messages_receive {s t : Config Node Port} {p q : Port} {m : Packet}
    (step : (network G).step s (.receive q m) t) :
    probeMessages G t p = probeMessages G s p := by
  simp only [probeMessages, countOn, receive_preserves_status G step, receive_preserves_pending G step]

theorem probe_messages_invariant_send {s t : Config Node Port} {q : Port} {m : Packet}
    (step : (network G).step s (.send q m) t) (before : ProbeMessageInvariant G s) :
    ProbeMessageInvariant G t := by
  intro p
  rw [probe_messages_send G step, before p]
  rw [network_testing_unchanged step (by intro h; cases h)]

theorem probe_messages_invariant_receive {s t : Config Node Port} {q : Port} {m : Packet}
    (step : (network G).step s (.receive q m) t) (before : ProbeMessageInvariant G s) :
    ProbeMessageInvariant G t := by
  intro p
  rw [probe_messages_receive G step, before p]
  rw [network_testing_unchanged step (by intro h; cases h)]

omit [DecidableEq Port] in
private theorem relay_report_outbox_shape (s : State Port) :
    (relayReport s).outbox = s.outbox ∨
      ∃ q v, (relayReport s).outbox = s.outbox ++ [(q, .report v)] := by
  unfold relayReport
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr ⟨_,_,rfl⟩
  · exact Or.inl rfl

omit [DecidableEq Node] in
private theorem accept_outbox_shape {s : State Port} {p : Port} :
    (dispatch ([] : List Port) G.weight s p .accept).outbox = s.outbox ∨
      ∃ q v, (dispatch [] G.weight s p .accept).outbox = s.outbox ++ [(q,.report v)] := by
  have shape := relay_report_outbox_shape (updateBest {s with testing := none} p (some (G.weight p)))
  have unchanged : (updateBest {s with testing := none} p (some (G.weight p))).outbox = s.outbox := by
    unfold updateBest
    split <;> rfl
  rw [unchanged] at shape
  exact shape

omit [DecidableEq Port] in
private theorem relay_status (s : State Port) : (relayReport s).status = s.status := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem update_status (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).status = s.status := by
  unfold updateBest
  split <;> rfl

omit [DecidableEq Port] in
private theorem relay_inbox_unchanged (s : State Port) :
    (relayReport s).inbox = s.inbox := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem update_inbox_unchanged (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).inbox = s.inbox := by
  unfold updateBest
  split <;> rfl

theorem accept_preserves_status {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.accept) :: tail) (j : Node) :
    (t (.inl j)).status = (r.stateAt n (.inl j)).status := by
  by_cases same : i = j
  · subst j
    rw [service_head_effect run event head]
    simp only [dispatch, relay_status, update_status]
  · rw [internal_other_node G (run n _ t event) same]

/-- Account for one consumed local inbox head and a known change in the
sender outbox. Transport buffers are untouched by inbox service. -/
theorem serviced_head_count {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p m t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,m) :: tail)
    (tailInbox : (t (.inl i)).inbox = tail) (q : Port) (selects : Packet → Bool) (added : Nat)
    (outbox : (portPayloads q (t (.inl (G.source q))).outbox).countP selects =
      (portPayloads q (r.stateAt n (.inl (G.source q))).outbox).countP selects + added) :
    countOn G t q selects + (if G.reverse q = p ∧ selects m = true then 1 else 0) =
      countOn G (r.stateAt n) q selects + added := by
  let s := r.stateAt n
  have actual := run.2 n _ t event
  have owned : G.source p = i :=
    (inbox_packet_has_receive run n (head ▸ List.mem_cons_self (a := (p, m)) (l := tail))).1
  have inbox :
      (portPayloads (G.reverse q) (t (.inl (G.target q))).inbox).countP selects +
        (if G.reverse q = p ∧ selects m = true then 1 else 0) =
      (portPayloads (G.reverse q) (s (.inl (G.target q))).inbox).countP selects := by
    by_cases here : i = G.target q
    · rw [← here, tailInbox]
      change _ = (portPayloads (G.reverse q) (r.stateAt n (.inl i)).inbox).countP selects
      rw [head]
      by_cases same : G.reverse q = p
      · simp [portPayloads, same, List.countP_cons]
      · simp [portPayloads, same, Ne.symm same]
    · have different : G.reverse q ≠ p := by
        intro same
        exact here (owned.symm.trans (same ▸ G.source_reverse q))
      rw [internal_other_node G actual here]
      simp [different, s]
  simp only [countOn, pendingOn, List.countP_append, internal_preserves_wire G actual, outbox]
  dsimp only [s] at inbox
  omega

/-- Accept consumes one inbox head and appends at most a Report. -/
theorem accept_service_count {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.accept) :: tail)
    (q : Port) (selects : Packet → Bool)
    (ignoresReports : ∀ v, selects (.report v) = false) :
    countOn G t q selects + (if G.reverse q = p ∧ selects .accept = true then 1 else 0) =
      countOn G (r.stateAt n) q selects := by
  let s := r.stateAt n
  have actual := run.2 n _ t event
  have after := service_head_effect run.2 event head
  have tailInbox : (t (.inl i)).inbox = tail := by
    rw [after]
    simp only [dispatch, relay_inbox_unchanged, update_inbox_unchanged]
  have outbox :
      (portPayloads q (t (.inl (G.source q))).outbox).countP selects =
        (portPayloads q (s (.inl (G.source q))).outbox).countP selects := by
    by_cases here : i = G.source q
    · rw [← here, after]
      rcases accept_outbox_shape G (s := {s (.inl i) with inbox := tail}) (p := p) with
        unchanged | ⟨d,v, emitted⟩
      · change (portPayloads q (dispatch [] G.weight {s (.inl i) with inbox := tail} p .accept).outbox).countP
          selects = _
        rw [unchanged]
      · change (portPayloads q (dispatch [] G.weight {s (.inl i) with inbox := tail} p .accept).outbox).countP
          selects = _
        rw [emitted]
        simp only [portPayloads, List.filterMap_append, List.countP_append]
        by_cases same : d = q <;> simp [same, ignoresReports]
    · rw [internal_other_node G actual here]
  exact serviced_head_count G run event head tailInbox q selects 0 outbox

theorem accept_service_probe_messages
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.accept) :: tail) (q : Port) :
    probeMessages G t q + (if q = p then 1 else 0) = probeMessages G (r.stateAt n) q := by
  have outgoing := accept_service_count G run event head q testPacket (fun _ => rfl)
  have crossed := accept_service_count G run event head (G.reverse q) testPacket (fun _ => rfl)
  have incoming := accept_service_count G run event head (G.reverse q) testReply (fun _ => rfl)
  simp [testPacket] at outgoing crossed
  simp [testReply, G.reverse_reverse] at incoming
  simp only [probeMessages, accept_preserves_status G run.2 event head, outgoing, crossed]
  omega

/-- An entry in a receiver's inbox lies on the associated directed port
in the logical traffic view. -/
theorem buffered_count_positive
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i p m}
    (mem : (p,m) ∈ (r.stateAt n (.inl i)).inbox)
    (selects : Packet → Bool) (selected : selects m = true) :
    G.source p = i ∧ 0 < countOn G (r.stateAt n) (G.reverse p) selects := by
  have owned := (inbox_packet_has_receive run n mem).1
  have inLogical : m ∈ pendingOn G (r.stateAt n) (G.reverse p) := by
    unfold pendingOn
    rw [G.reverse_reverse]
    have same :
        (r.stateAt n (.inl (G.target (G.reverse p))) : State Port) = r.stateAt n (.inl i) :=
      congrArg (fun v : Node => (r.stateAt n (.inl v) : State Port))
        ((G.target_reverse p).trans owned)
    rw [same]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨(p,m),mem,by simp⟩
  exact ⟨owned, List.countP_pos_iff.mpr ⟨m,inLogical,selected⟩⟩

/-- Every buffered explicit reply belongs to the matching test slot if the
protocol-message invariant holds, including before the reply is handled. -/
theorem buffered_test_reply_matches
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {i p m}
    (mem : (p,m) ∈ (r.stateAt n (.inl i)).inbox)
    (isReply : testReply m = true) (before : ProbeMessageInvariant G (r.stateAt n)) :
    G.source p = i ∧ (r.stateAt n (.inl i)).testing = some p := by
  obtain ⟨owned, positive⟩ := buffered_count_positive G run n mem testReply isReply
  have positiveCount : 0 < probeMessages G (r.stateAt n) p := by
    unfold probeMessages
    omega
  have localState :
      (r.stateAt n (.inl (G.source p)) : State Port) = r.stateAt n (.inl i) :=
    congrArg (fun j : Node => (r.stateAt n (.inl j) : State Port)) owned
  refine ⟨owned, ?_⟩
  by_contra different
  have slot := before p
  rw [localState, ite_eq_right different] at slot
  omega

/-- The protocol-message invariant implies a serviced Accept corresponds to
the live slot and is preserved by this actual handler. The other generating
and consuming handler cases require separate fragment invariants. -/
theorem accept_service_matches_and_preserves
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n i p t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.accept) :: tail)
    (before : ProbeMessageInvariant G (r.stateAt n)) :
    (r.stateAt n (.inl i)).testing = some p ∧ ProbeMessageInvariant G t := by
  obtain ⟨owned, slot⟩ := buffered_test_reply_matches G run n
    (head ▸ List.mem_cons_self (a := (p, Packet.accept)) (l := tail)) rfl before
  have owner (c : Config Node Port) : (c (.inl (G.source p)) : State Port) = c (.inl i) :=
    congrArg (fun j : Node => (c (.inl j) : State Port)) owned
  have here := before p
  rw [owner (r.stateAt n)] at here
  have cleared := (serviced_accept_minimum run.2 event head).1
  refine ⟨slot, fun q => ?_⟩
  have changeCount := accept_service_probe_messages G run event head q
  by_cases same : q = p
  · subst q
    simp [slot] at here
    rw [owner t, cleared]
    simp
    simp [here] at changeCount
    omega
  · have unchanged : probeMessages G t q = probeMessages G (r.stateAt n) q := by
      simpa [same] using changeCount
    rw [unchanged, before q]
    by_cases localPort : i = G.source q
    · have toLocal (c : Config Node Port) : (c (.inl (G.source q)) : State Port) = c (.inl i) :=
        congrArg (fun j : Node => (c (.inl j) : State Port)) localPort.symm
      rw [toLocal (r.stateAt n), toLocal t, slot, cleared]
      simp [Ne.symm same]
    · rw [internal_other_node G (run.2 n _ t event) localPort]


end DistributedAlgorithms.GHS.Protocol

