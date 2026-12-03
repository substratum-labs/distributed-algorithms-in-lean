import DistributedAlgorithms.IOA.ReliableFIFO

/-! Label adapter lifting a single reliable FIFO channel (`SerialFIFO.single M`)
to arbitrary network action labels via a partial decoder. -/
namespace DistributedAlgorithms.IOA.LabeledFIFO

/-- A single reliable FIFO queue whose actions are decoded from an arbitrary
action alphabet `Act`. Actions decoding to `.send` are inputs, actions decoding
to `.receive` are outputs, and all other actions (including `.pass` and `none`)
are absent. -/
def channel {Act M : Type} (decode : Act → Option (SerialFIFO.Port × M)) :
    Automaton (List M) Act where
  role a := match decode a with
    | some (.send, _) => .input
    | some (.receive, _) => .output
    | _ => .absent
  initial q := q = []
  step q a t := ∃ p, decode a = some p ∧ (SerialFIFO.single M).step q p t
  initialized := ⟨[], rfl⟩
  step_labeled := by
    intro q a t h
    rcases h with ⟨⟨port, m⟩, hdec, hstep⟩
    cases port with
    | send => simp [hdec]
    | pass => exact (ReliableFIFO.step_pass hstep).elim
    | receive => simp [hdec]
  input_enabled := by
    intro q a hrole
    cases hdec : decode a with
    | none => simp [hdec] at hrole
    | some p =>
      rcases p with ⟨port, m⟩
      cases port with
      | send =>
        obtain ⟨t, hstep⟩ := (SerialFIFO.single M).input_enabled q (.send, m) (by
          simp [SerialFIFO.single, SerialFIFO.channel])
        exact ⟨t, (.send, m), rfl, hstep⟩
      | pass => simp [hdec] at hrole
      | receive => simp [hdec] at hrole

/-- The single locally controlled task consisting of all labels decoding to
`receive`. Requiring a witness label `receiveLabel m` for every payload `m`
ensures enabledness coincides with queue nonemptiness without assuming
injectivity or surjectivity. -/
def deliveryTask {Act M : Type} [hM : Nonempty M]
    (decode : Act → Option (SerialFIFO.Port × M))
    (receiveLabel : M → Act)
    (decodesReceive : ∀ m, decode (receiveLabel m) = some (.receive, m)) :
    TaskPartition (channel decode) where
  Task := Unit
  member _ a := ∃ m, decode a = some (.receive, m)
  nonempty _ := by
    obtain ⟨m⟩ := hM
    exact ⟨receiveLabel m, m, decodesReceive m⟩
  covers a := by
    cases hdec : decode a with
    | none =>
      simp [LocallyControlled, channel, hdec]
    | some p =>
      rcases p with ⟨port, m⟩
      cases port with
      | send => simp [LocallyControlled, channel, hdec]
      | pass => simp [LocallyControlled, channel, hdec]
      | receive =>
        constructor
        · intro _
          exact ⟨(), m, rfl⟩
        · intro _
          left
          simp [channel, hdec]
  disjoint := fun _ _ => Subsingleton.elim _ _

/-- The delivery task is enabled at a queue state iff the queue is nonempty. -/
theorem deliveryTask_enabled_iff {Act M : Type} [Nonempty M]
    (decode : Act → Option (SerialFIFO.Port × M))
    (receiveLabel : M → Act)
    (decodesReceive : ∀ m, decode (receiveLabel m) = some (.receive, m))
    (q : List M) :
    (deliveryTask decode receiveLabel decodesReceive).Enabled () q ↔ q ≠ [] := by
  constructor
  · rintro ⟨a, t, ⟨m, hdec⟩, ⟨p, hdec', hstep⟩⟩ rfl
    rw [hdec] at hdec'
    cases hdec'
    have h : ([] : List M) = m :: t := ReliableFIFO.step_receive hstep
    cases h
  · intro hne
    cases q with
    | nil => exact (hne rfl).elim
    | cons m t =>
      refine ⟨receiveLabel m, t, ⟨m, decodesReceive m⟩, (.receive, m), decodesReceive m, ?_⟩
      simp [SerialFIFO.single, SerialFIFO.channel]

/-- Map every event of a labeled channel path at the same index by decoding its
action into `SerialFIFO.Port × M`, defaulting undecodable actions to `.pass`. -/
noncomputable def portPath {Act M : Type} [hM : Nonempty M]
    (decode : Act → Option (SerialFIFO.Port × M))
    (r : Path (List M) Act) : Path (List M) (SerialFIFO.Port × M) where
  start := r.start
  events := {
    get? := fun n =>
      (r.events.get? n).map fun e =>
        ((decode e.1).getD (.pass, Classical.choice hM), e.2)
    noHoles := by
      intro i j hij hj
      have h : (r.events.get? j).isSome := by
        cases hget : r.events.get? j <;> simp [hget] at hj ⊢
      have hi : (r.events.get? i).isSome := r.events.noHoles hij h
      cases hget : r.events.get? i <;> simp [hget] at hi ⊢
  }

/-- `portPath` preserves the queue state at every boundary index. -/
theorem portPath_stateAt {Act M : Type} [Nonempty M]
    (decode : Act → Option (SerialFIFO.Port × M))
    (r : Path (List M) Act) (n : Nat) :
    (portPath decode r).stateAt n = r.stateAt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : r.events.get? n with
    | none =>
      simpa [Path.stateAt, portPath, h] using ih
    | some e =>
      rcases e with ⟨a, t⟩
      simp [Path.stateAt, portPath, h]

/-- On any legal path of `channel decode`, an event appears in `portPath decode r`
at index `n` with port-payload pair `p` iff an event appears in `r` at index `n`
whose action decodes to `p`. -/
theorem decode_event_iff {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {r : Path (List M) Act}
    (hlegal : r.Legal (channel decode))
    {n : Nat} {p : SerialFIFO.Port × M} {q : List M} :
    (portPath decode r).events.get? n = some (p, q) ↔
      ∃ a, r.events.get? n = some (a, q) ∧ decode a = some p := by
  constructor
  · intro he
    cases hget : r.events.get? n with
    | none =>
      simp [portPath, hget] at he
    | some e =>
      rcases e with ⟨a, q'⟩
      simp [portPath, hget] at he
      rcases he with ⟨hp, rfl⟩
      obtain ⟨p', hdec, _⟩ := hlegal n a q' hget
      rw [hdec] at hp
      simp at hp
      subst hp
      exact ⟨a, rfl, hdec⟩
  · rintro ⟨a, hget, hdec⟩
    simp [portPath, hget, hdec]

/-- Legality transfers from `channel decode` to `SerialFIFO.single M`. -/
theorem portPath_legal {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {r : Path (List M) Act}
    (hlegal : r.Legal (channel decode)) :
    (portPath decode r).Legal (SerialFIFO.single M) := by
  intro n p t he
  obtain ⟨a, hget, hdec⟩ := (decode_event_iff hlegal).1 he
  obtain ⟨p', hdec', hstep⟩ := hlegal n a t hget
  rw [hdec] at hdec'
  cases hdec'
  rw [portPath_stateAt]
  exact hstep

/-- Initialized executions transfer from `channel decode` to `SerialFIFO.single M`. -/
theorem portPath_execution {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {r : Path (List M) Act}
    (exec : r.IsExecution (channel decode)) :
    (portPath decode r).IsExecution (SerialFIFO.single M) := by
  refine ⟨?_, portPath_legal exec.2⟩
  have hstart : r.start = [] := exec.1
  change (SerialFIFO.single M).initial r.start
  rw [hstart]
  simp [SerialFIFO.single, SerialFIFO.channel]

/-- Weak fairness of `deliveryTask` transfers to `ReliableFIFO.receiveTask M`. -/
theorem portPath_fair {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {receiveLabel : M → Act}
    {decodesReceive : ∀ m, decode (receiveLabel m) = some (.receive, m)}
    {r : Path (List M) Act}
    (hfair : r.Fair (deliveryTask decode receiveLabel decodesReceive)) :
    (portPath decode r).Fair (ReliableFIFO.receiveTask M) := by
  intro c
  cases c
  rcases hfair () with hacts | hdisabled
  · left
    intro n
    obtain ⟨k, hnk, a, t, hget, m, hdec⟩ := hacts n
    refine ⟨k, hnk, (.receive, m), t, ?_, rfl⟩
    simp [portPath, hget, hdec]
  · right
    intro n
    obtain ⟨k, hnk, hdis⟩ := hdisabled n
    refine ⟨k, hnk, ?_⟩
    intro enabled
    have nonempty := (ReliableFIFO.receiveTask_enabled_iff _).1 enabled
    rw [portPath_stateAt] at nonempty
    exact hdis ((deliveryTask_enabled_iff _ _ _ _).2 nonempty)

/-- Fair executions transfer from `deliveryTask` to `ReliableFIFO.receiveTask M`. -/
theorem portPath_fairExecution {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {receiveLabel : M → Act}
    {decodesReceive : ∀ m, decode (receiveLabel m) = some (.receive, m)}
    {r : Path (List M) Act}
    (fairExec : r.IsFairExecution (deliveryTask decode receiveLabel decodesReceive)) :
    (portPath decode r).IsFairExecution (ReliableFIFO.receiveTask M) :=
  ⟨portPath_execution fairExec.1, portPath_fair fairExec.2⟩

/-- Every receive event in an initialized execution of `channel decode` has an
earlier matching send event at the same FIFO rank on `portPath decode r`. -/
theorem receive_has_earlier_send {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {r : Path (List M) Act}
    (exec : r.IsExecution (channel decode))
    {n : Nat} {label : Act} {post : List M} {m : M}
    (event : r.events.get? n = some (label, post))
    (hdecode : decode label = some (.receive, m)) :
    ∃ j < n, ∃ a q,
      r.events.get? j = some (a, q) ∧
      decode a = some (.send, m) ∧
      (ReliableFIFO.sent (portPath decode r) j).length =
        (ReliableFIFO.received (portPath decode r) n).length := by
  have he : (portPath decode r).events.get? n = some ((.receive, m), post) :=
    (decode_event_iff exec.2).2 ⟨label, event, hdecode⟩
  obtain ⟨j, hlt, q, hsend, hrank⟩ :=
    ReliableFIFO.receive_has_earlier_send (portPath_execution exec) he
  obtain ⟨a, hget, hdec⟩ := (decode_event_iff exec.2).1 hsend
  exact ⟨j, hlt, a, q, hget, hdec, hrank⟩

/-- Every send event in a fair execution of `channel decode` is eventually
matched by a later receive event at the same FIFO rank on `portPath decode r`. -/
theorem send_eventually_received {Act M : Type} [Nonempty M]
    {decode : Act → Option (SerialFIFO.Port × M)}
    {receiveLabel : M → Act}
    {decodesReceive : ∀ m, decode (receiveLabel m) = some (.receive, m)}
    {r : Path (List M) Act}
    (fairExec : r.IsFairExecution (deliveryTask decode receiveLabel decodesReceive))
    {n : Nat} {label : Act} {post : List M} {m : M}
    (event : r.events.get? n = some (label, post))
    (hdecode : decode label = some (.send, m)) :
    ∃ j > n, ∃ a q,
      r.events.get? j = some (a, q) ∧
      decode a = some (.receive, m) ∧
      (ReliableFIFO.received (portPath decode r) j).length =
        (ReliableFIFO.sent (portPath decode r) n).length := by
  have he : (portPath decode r).events.get? n = some ((.send, m), post) :=
    (decode_event_iff fairExec.1.2).2 ⟨label, event, hdecode⟩
  obtain ⟨j, q, hgt, hrecv, hrank⟩ :=
    ReliableFIFO.send_eventually_received
      (portPath_execution fairExec.1) (portPath_fair fairExec.2) he
  obtain ⟨a, hget, hdec⟩ := (decode_event_iff fairExec.1.2).1 hrecv
  exact ⟨j, hgt, a, q, hget, hdec, hrank⟩

end DistributedAlgorithms.IOA.LabeledFIFO
