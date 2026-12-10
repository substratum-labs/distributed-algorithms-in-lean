import DistributedAlgorithms.IOA.AsyncGHSAcceptOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable (G : Links Node Port)

def portPayloads (p : Port) (queue : List (Port × Packet)) : List Packet :=
  queue.filterMap fun entry => if entry.1 = p then some entry.2 else none

abbrev wirePackets (s : Config Node Port) (p : Port) : List Packet :=
  s (.inr p)

/-- Oldest first. The delivered prefix comes before the link's in-flight
messages, which in turn come before transmissions still queued by the sender. -/
def pendingOn (s : Config Node Port) (p : Port) : List Packet :=
  portPayloads (G.reverse p) (s (.inl (G.target p))).inbox ++ wirePackets s p ++
    portPayloads p (s (.inl (G.source p))).outbox

private theorem payloads_append (p : Port) (q r : List (Port × Packet)) :
    portPayloads p (q ++ r) = portPayloads p q ++ portPayloads p r := by
  simp [portPayloads]

private theorem send_source {s t : Config Node Port} {e : Port} {m : Packet}
    (step : (network G).step s (.send e m) t) :
    ∃ tail, (s (.inl (G.source e))).outbox = (e,m) :: tail ∧
      t (.inl (G.source e)) = {s (.inl (G.source e)) with outbox := tail} := by
  have part : Participates (process G (G.source e)) (s (.inl (G.source e))) (.send e m)
      (t (.inl (G.source e))) := step.2 (.inl (G.source e))
  have atSource : localStep G (G.source e) (s (.inl (G.source e))) (.send e m)
      (t (.inl (G.source e))) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control] using part
  exact atSource.2.2

private theorem receive_target {s t : Config Node Port} {e : Port} {m : Packet}
    (step : (network G).step s (.receive e m) t) :
    t (.inl (G.target e)) =
      {s (.inl (G.target e)) with inbox := (s (.inl (G.target e))).inbox ++ [(G.reverse e,m)]} := by
  have part : Participates (process G (G.target e)) (s (.inl (G.target e))) (.receive e m)
      (t (.inl (G.target e))) := step.2 (.inl (G.target e))
  have atTarget : localStep G (G.target e) (s (.inl (G.target e))) (.receive e m)
      (t (.inl (G.target e))) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control,
      PointToPoint.listener] using part
  exact atTarget.2

private theorem send_other_node {s t : Config Node Port} {e : Port} {m : Packet} {i : Node}
    (step : (network G).step s (.send e m) t) (off : G.source e ≠ i) :
    (t (.inl i) : State Port) = s (.inl i) := by
  have part : Participates (process G i) (s (.inl i)) (.send e m) (t (.inl i)) :=
    step.2 (.inl i)
  simp [Participates, process, PointToPoint.role, PointToPoint.control,
    PointToPoint.listener, off] at part
  exact part

private theorem receive_other_node {s t : Config Node Port} {e : Port} {m : Packet} {i : Node}
    (step : (network G).step s (.receive e m) t) (off : G.target e ≠ i) :
    (t (.inl i) : State Port) = s (.inl i) := by
  have part : Participates (process G i) (s (.inl i)) (.receive e m) (t (.inl i)) :=
    step.2 (.inl i)
  simp [Participates, process, PointToPoint.role, PointToPoint.control,
    PointToPoint.listener, off] at part
  exact part

private theorem send_wire {s t : Config Node Port} {e p : Port} {m : Packet}
    (step : (network G).step s (.send e m) t) :
    wirePackets t p = if e = p then wirePackets s p ++ [m] else wirePackets s p := by
  have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
      (s (.inr p)) (.send e m) (t (.inr p)) := step.2 (.inr p)
  by_cases same : e = p
  · subst p
    simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single,
      SerialFIFO.channel] using part
  · simpa [Participates, LabeledFIFO.channel, PointToPoint.port, same] using part

theorem receive_wire {s t : Config Node Port} {e p : Port} {m : Packet}
    (step : (network G).step s (.receive e m) t) :
    wirePackets s p = if e = p then m :: wirePackets t p else wirePackets t p := by
  have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
      (s (.inr p)) (.receive e m) (t (.inr p)) := step.2 (.inr p)
  by_cases same : e = p
  · subst p
    simpa [Participates, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single,
      SerialFIFO.channel] using part
  · have prior : wirePackets t p = wirePackets s p := by
      simpa [Participates, LabeledFIFO.channel, PointToPoint.port, same] using part
    simpa [same] using prior.symm

/-- Sending merely moves the first queued transmission into the link. The
composed ordered list on every port remains identical. -/
theorem send_preserves_pending {s t : Config Node Port} {e : Port} {m : Packet}
    (step : (network G).step s (.send e m) t) (p : Port) :
    pendingOn G t p = pendingOn G s p := by
  obtain ⟨tail, front, source⟩ := send_source G step
  have inbox (i : Node) : (t (.inl i)).inbox = (s (.inl i)).inbox := by
    by_cases here : G.source e = i
    · subst i
      rw [source]
    · rw [send_other_node G step here]
  unfold pendingOn
  rw [inbox, send_wire G step]
  by_cases same : e = p
  · subst p
    rw [source, front]
    simp [portPayloads, List.append_assoc]
  · have outbox :
        portPayloads p (t (.inl (G.source p))).outbox =
          portPayloads p (s (.inl (G.source p))).outbox := by
      by_cases here : G.source e = G.source p
      · rw [← here, source, front]
        simp [portPayloads, same]
      · rw [send_other_node G step here]
    rw [outbox, ite_eq_right same]

/-- A delivery transfers the link head to the local inbox tail. When
filtered by a single port this preserves the same composed ordered list. -/
theorem receive_preserves_pending {s t : Config Node Port} {e : Port} {m : Packet}
    (step : (network G).step s (.receive e m) t) (p : Port) :
    pendingOn G t p = pendingOn G s p := by
  have target := receive_target G step
  have outbox (i : Node) : (t (.inl i)).outbox = (s (.inl i)).outbox := by
    by_cases here : G.target e = i
    · subst i
      rw [target]
    · rw [receive_other_node G step here]
  unfold pendingOn
  rw [outbox, receive_wire G step]
  by_cases same : e = p
  · subst p
    rw [target, payloads_append]
    simp [portPayloads, List.append_assoc]
  · have inbox :
        portPayloads (G.reverse p) (t (.inl (G.target p))).inbox =
          portPayloads (G.reverse p) (s (.inl (G.target p))).inbox := by
      by_cases here : G.target e = G.target p
      · have different : G.reverse e ≠ G.reverse p := by
          intro equal
          exact same ((G.reverse_reverse e).symm.trans
            ((congrArg G.reverse equal).trans (G.reverse_reverse p)))
        rw [← here, target, payloads_append]
        simp [portPayloads, different]
      · rw [receive_other_node G step here]
    rw [inbox, ite_eq_right same]

theorem send_preserves_status {s t : Config Node Port} {e : Port} {m : Packet}
    (step : (network G).step s (.send e m) t) (i : Node) :
    (t (.inl i)).status = (s (.inl i)).status := by
  by_cases here : G.source e = i
  · subst i
    obtain ⟨_, _, source⟩ := send_source G step
    rw [source]
  · rw [send_other_node G step here]

theorem receive_preserves_status {s t : Config Node Port} {e : Port} {m : Packet}
    (step : (network G).step s (.receive e m) t) (i : Node) :
    (t (.inl i)).status = (s (.inl i)).status := by
  by_cases here : G.target e = i
  · subst i
    rw [receive_target G step]
  · rw [receive_other_node G step here]

theorem internal_other_node {s t : Config Node Port} {i j : Node}
    (step : (network G).step s (.internal i ()) t) (off : i ≠ j) :
    (t (.inl j) : State Port) = s (.inl j) := by
  have part : Participates (process G j) (s (.inl j)) (.internal i ()) (t (.inl j)) :=
    step.2 (.inl j)
  simp [Participates, process, PointToPoint.role, PointToPoint.control,
    PointToPoint.listener, off] at part
  exact part

theorem internal_preserves_wire {s t : Config Node Port} {i : Node}
    (step : (network G).step s (.internal i ()) t) (p : Port) :
    wirePackets t p = wirePackets s p := by
  have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
      (s (.inr p)) (.internal i ()) (t (.inr p)) := step.2 (.inr p)
  simpa [Participates, LabeledFIFO.channel, PointToPoint.port] using part

theorem wire_other_step {s t : Config Node Port} {a : Action Node Port} {p : Port}
    (step : (network G).step s a t)
    (notSend : ∀ e m, a ≠ .send e m) (notReceive : ∀ e m, a ≠ .receive e m) :
    wirePackets t p = wirePackets s p := by
  have part : Participates (PointToPoint.fifo p : Automaton (List Packet) (Action Node Port))
      (s (.inr p)) a (t (.inr p)) := step.2 (.inr p)
  cases a with
  | send e m => exact (notSend e m rfl).elim
  | receive e m => exact (notReceive e m rfl).elim
  | invoke | respond | stop | internal =>
    simpa [Participates, LabeledFIFO.channel, PointToPoint.port] using part

/-- A packet in a physical FIFO was sent on that same oriented port at
an earlier event. Matching identical occurrences is unnecessary here. -/
theorem wire_packet_has_send {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {p m}
    (mem : m ∈ wirePackets (r.stateAt n) p) :
    ∃ j < n, ∃ t, r.events.get? j = some (.send p m,t) := by
  induction n with
  | zero =>
    have initialized : wirePackets r.start p = [] := run.1 (.inr p)
    simp [Path.stateAt, initialized] at mem
  | succ n ih =>
    have fromEarlier (old : m ∈ wirePackets (r.stateAt n) p) :
        ∃ j < n+1, ∃ t, r.events.get? j = some (.send p m,t) := by
      obtain ⟨j, earlier, t, sent⟩ := ih old
      exact ⟨j, earlier.trans (Nat.lt_succ_self n), t, sent⟩
    cases event : r.events.get? n with
    | none =>
      exact fromEarlier (by simpa only [Path.stateAt,event] using mem)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have current : m ∈ wirePackets t p := by simpa only [Path.stateAt,event] using mem
      have step := run.2 n a t event
      cases a with
      | send e k =>
        rw [send_wire G step] at current
        by_cases same : e = p
        · subst e
          rw [ite_eq_left rfl] at current
          rcases List.mem_append.mp current with old | fresh
          · exact fromEarlier old
          · obtain rfl := List.mem_singleton.mp fresh
            exact ⟨n, Nat.lt_succ_self n, t, event⟩
        · rw [ite_eq_right same] at current
          exact fromEarlier current
      | receive e k =>
        apply fromEarlier
        rw [receive_wire G step]
        by_cases same : e = p
        · rw [ite_eq_left same]
          exact List.mem_cons_of_mem _ current
        · rwa [ite_eq_right same]
      | invoke | respond | stop | internal =>
        exact fromEarlier (wire_other_step G step (by intro e m h; cases h)
          (by intro e m h; cases h) ▸ current)

omit [DecidableEq Node] in
theorem mem_portPayloads {p : Port} {m : Packet} {queue : List (Port × Packet)} :
    m ∈ portPayloads p queue ↔ (p,m) ∈ queue := by
  constructor
  · intro mem
    obtain ⟨⟨q,k⟩, inQueue, found⟩ := List.mem_filterMap.mp mem
    by_cases same : q = p
    · subst q
      have eq : k = m := by simpa using found
      exact eq ▸ inQueue
    · simp [same] at found
  · intro mem
    exact List.mem_filterMap.mpr ⟨(p,m), mem, by simp⟩

/-- Every item in the logical pending traffic list was in its source's
staged outbox at or before this index. This covers all three queue stages. -/
theorem pending_packet_was_staged {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) (n : Nat) {p m}
    (mem : m ∈ pendingOn G (r.stateAt n) p) :
    ∃ j ≤ n, (p,m) ∈ (r.stateAt j (.inl (G.source p))).outbox := by
  have fromSend {j t} (before : j < n) (sent : r.events.get? j = some (.send p m,t)) :
      ∃ j ≤ n, (p,m) ∈ (r.stateAt j (.inl (G.source p))).outbox :=
    ⟨j,before.le,sent_packet_in_outbox run sent⟩
  unfold pendingOn at mem
  rcases List.mem_append.mp mem with older | staged
  · rcases List.mem_append.mp older with delivered | wire
    · obtain ⟨_, k, before, t, received⟩ := inbox_packet_has_receive run n
        (mem_portPayloads.mp delivered)
      rw [G.reverse_reverse] at received
      obtain ⟨j, earlier, u, sent, _⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints G) r p run received
      exact fromSend (earlier.trans before) sent
    · obtain ⟨j, before, t, sent⟩ := wire_packet_has_send G run n wire
      exact fromSend before sent
  · exact ⟨n,le_rfl,mem_portPayloads.mp staged⟩


end DistributedAlgorithms.GHS.Protocol

