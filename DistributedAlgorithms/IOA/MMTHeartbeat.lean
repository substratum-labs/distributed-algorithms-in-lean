import DistributedAlgorithms.IOA.MMTComposition
import DistributedAlgorithms.IOA.MMTFIFO
import DistributedAlgorithms.IOA.MMTTimeout

/-! Three-component heartbeat/timeout MMT system (Lynch, *Distributed Algorithms*,
§23.1; MIT 6.852J): `MMT.product` of a fixed-status sender (`alive : Bool`,
both initial choices allowed), a timed FIFO channel wrapping `MMTFIFO.channel`, and
a one-shot timeout receiver wrapping `MMT.Timeout.automaton` on the common alphabet
`send m / receive m / decrement / timeout`.

Under policy `u + d < k * lo`:
- Safety (finite runs, without admissibility): if initially alive, `timeout` never
  occurs, even with tied event timestamps.
- Dead stopping & exclusion of infinite dead runs: if initially dead, the sender
  never sends, the queue stays empty, every run has length `≤ k + 1`, and no
  infinite run can start from dead.
- Complete characterization on admissible finite and infinite runs: `timeout` occurs
  iff initially dead, and whenever it occurs it does so within `[k * lo, k * hi + u]`,
  exactly once. -/

namespace DistributedAlgorithms.IOA.MMTHeartbeat

/-- Timing parameters for the heartbeat/timeout system: receiver decrement count `k`,
decrement bounds `[lo, hi]`, sender/timeout upper bound `u`, and FIFO head bound `d`. -/
structure Params where
  k : Nat
  lo : Real
  hi : Real
  u : Real
  d : Real
  lo_pos : 0 < lo
  lo_le_hi : lo ≤ hi
  u_pos : 0 < u
  d_pos : 0 < d

/-- Projection of heartbeat parameters to `MMT.Timeout.Params`. -/
def Params.toTimeout (p : Params) : MMT.Timeout.Params where
  k := p.k
  lo := p.lo
  hi := p.hi
  u := p.u
  lo_pos := p.lo_pos
  lo_le_hi := p.lo_le_hi
  u_pos := p.u_pos

/-- Heartbeat timeout policy `u + d < k * lo`. -/
def Policy (p : Params) : Prop :=
  p.u + p.d < (↑p.k : Real) * p.lo

/-- Common action alphabet shared by sender, FIFO channel, and timeout receiver. -/
inductive Action (M : Type) where
  | send (m : M)
  | receive (m : M)
  | decrement
  | timeout

/-- Predicate identifying `send` actions. -/
def isSend {M : Type} : Action M → Prop
  | .send _ => True
  | _ => False

/-- Predicate identifying `receive` actions. -/
def isReceive {M : Type} : Action M → Prop
  | .receive _ => True
  | _ => False

/-- Predicate identifying the `timeout` action. -/
def isTimeout {M : Type} : Action M → Prop
  | .timeout => True
  | _ => False

/-! ### Component 1: Fixed-status heartbeat sender -/

/-- Sender action classification: only `send` is present (as output). -/
def senderRole {M : Type} : Action M → IOA.Role
  | .send _ => .output
  | .receive _ => .absent
  | .decrement => .absent
  | .timeout => .absent

/-- Sender transitions: `send m` is enabled iff `alive = true`, leaving `alive` fixed. -/
inductive SenderStep {M : Type} : Bool → Action M → Bool → Prop where
  | send (m : M) : SenderStep true (.send m) true

theorem senderStep_send_iff {M : Type} {b b' : Bool} {m : M} :
    SenderStep b (.send m) b' ↔ b = true ∧ b' = true := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact SenderStep.send m

/-- Untimed I/O automaton for the heartbeat sender; both `true` and `false` are initial. -/
def senderBase (M : Type) : IOA.Automaton Bool (Action M) where
  role := senderRole
  initial := fun _ => True
  step := SenderStep
  initialized := ⟨true, trivial⟩
  step_labeled := by
    intro s a t hstep habs
    cases hstep
    cases habs
  input_enabled := by
    intro s a hrole
    cases a <;> cases hrole

/-- MMT timed heartbeat sender: single `send` task with bounds `[0, u]`. -/
def sender (M : Type) (p : Params) : MMT.Automaton Bool (Action M) 1 where
  base := senderBase M
  task
    | .send _ => some 0
    | .receive _ => none
    | .decrement => none
    | .timeout => none
  task_local := by
    intro a
    cases a with
    | send _ =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨0, rfl⟩
    | receive _ =>
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro (h | h) <;> cases h
    | decrement =>
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro (h | h) <;> cases h
    | timeout =>
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro (h | h) <;> cases h
  lower _ := 0
  upper _ := some p.u
  lower_nonneg _ := le_refl 0
  upper_pos _ _ hu := by
    cases hu
    exact p.u_pos
  lower_le_upper _ _ hu := by
    cases hu
    exact le_of_lt p.u_pos

theorem sender_taskEnabled_iff {M : Type} [Nonempty M] {p : Params}
    (b : Bool) (c : Fin 1) :
    MMT.taskEnabled (sender M p) b c ↔ b = true := by
  constructor
  · rintro ⟨a, b', htask, hstep⟩
    cases hstep
    rfl
  · intro hb
    subst hb
    let m₀ : M := Classical.choice ‹Nonempty M›
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    exact ⟨.send m₀, true, rfl, SenderStep.send m₀⟩

/-! ### Component 2: FIFO channel wrapper around `MMTFIFO.channel` -/

/-- Map common actions into `SerialFIFO.Port × M` (`decrement`/`timeout` absent). -/
def toFifoAction {M : Type} : Action M → Option (SerialFIFO.Port × M)
  | .send m => some (.send, m)
  | .receive m => some (.receive, m)
  | .decrement => none
  | .timeout => none

/-- Untimed I/O automaton wrapping `SerialFIFO.single M` on `Action M`. -/
def fifoBase (M : Type) : IOA.Automaton (List M) (Action M) where
  role a :=
    match toFifoAction a with
    | some a' => (SerialFIFO.single M).role a'
    | none => .absent
  initial := (SerialFIFO.single M).initial
  step q a q' :=
    match toFifoAction a with
    | some a' => (SerialFIFO.single M).step q a' q'
    | none => False
  initialized := (SerialFIFO.single M).initialized
  step_labeled := by
    intro q a q' hstep
    cases a with
    | send m => exact (SerialFIFO.single M).step_labeled hstep
    | receive m => exact (SerialFIFO.single M).step_labeled hstep
    | decrement => exact False.elim hstep
    | timeout => exact False.elim hstep
  input_enabled := by
    intro q a hrole
    cases a with
    | send m => exact (SerialFIFO.single M).input_enabled q (.send, m) hrole
    | receive m => exact (SerialFIFO.single M).input_enabled q (.receive, m) hrole
    | decrement => cases hrole
    | timeout => cases hrole

/-- MMT timed FIFO channel wrapping `MMTFIFO.channel M p.d p.d_pos` on `Action M`. -/
def fifo (M : Type) (p : Params) : MMT.Automaton (List M) (Action M) 1 where
  base := fifoBase M
  task a :=
    match toFifoAction a with
    | some a' => (MMTFIFO.channel M p.d p.d_pos).task a'
    | none => none
  task_local := by
    intro a
    cases a with
    | send m => exact (MMTFIFO.channel M p.d p.d_pos).task_local (.send, m)
    | receive m => exact (MMTFIFO.channel M p.d p.d_pos).task_local (.receive, m)
    | decrement =>
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro (h | h) <;> cases h
    | timeout =>
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro (h | h) <;> cases h
  lower := (MMTFIFO.channel M p.d p.d_pos).lower
  upper := (MMTFIFO.channel M p.d p.d_pos).upper
  lower_nonneg := (MMTFIFO.channel M p.d p.d_pos).lower_nonneg
  upper_pos := (MMTFIFO.channel M p.d p.d_pos).upper_pos
  lower_le_upper := (MMTFIFO.channel M p.d p.d_pos).lower_le_upper

theorem fifo_role_send (M : Type) (m : M) :
    (fifoBase M).role (.send m) = .input := by
  simp [fifoBase, toFifoAction, SerialFIFO.single, SerialFIFO.channel]

theorem fifo_role_receive (M : Type) (m : M) :
    (fifoBase M).role (.receive m) = .output := by
  simp [fifoBase, toFifoAction, SerialFIFO.single, SerialFIFO.channel]

theorem fifo_initial_iff {M : Type} (q : List M) :
    (fifoBase M).initial q ↔ q = [] := by
  simp [fifoBase, SerialFIFO.single, SerialFIFO.channel]

theorem fifo_step_send_iff {M : Type} {q q' : List M} {m : M} :
    (fifoBase M).step q (.send m) q' ↔ q' = q ++ [m] := by
  change (if SerialFIFO.Port.send = SerialFIFO.Port.send then q' = q ++ [m]
    else SerialFIFO.Port.send = SerialFIFO.Port.receive ∧ q = m :: q') ↔ q' = q ++ [m]
  simp

theorem fifo_step_receive_iff {M : Type} {q q' : List M} {m : M} :
    (fifoBase M).step q (.receive m) q' ↔ q = m :: q' := by
  change (if SerialFIFO.Port.receive = SerialFIFO.Port.send then q' = q ++ [m]
    else SerialFIFO.Port.receive = SerialFIFO.Port.receive ∧ q = m :: q') ↔ q = m :: q'
  simp

theorem fifo_taskEnabled_iff {M : Type} {p : Params} (q : List M) (c : Fin 1) :
    MMT.taskEnabled (fifo M p) q c ↔ q ≠ [] := by
  rw [← MMTFIFO.taskEnabled_iff_nonempty (d := p.d) (hd := p.d_pos) q c]
  constructor
  · rintro ⟨a, q', htask, hstep⟩
    cases a with
    | send m => cases htask
    | receive m => exact ⟨(.receive, m), q', htask, hstep⟩
    | decrement => cases htask
    | timeout => cases htask
  · rintro ⟨⟨port, m⟩, q', htask, hstep⟩
    have hport : port = .receive :=
      (MMTFIFO.task_eq_some_iff (d := p.d) (hd := p.d_pos) (port, m) c).mp htask
    subst hport
    exact ⟨.receive m, q', htask, hstep⟩

/-! ### Component 3: One-shot timeout receiver wrapper around `MMT.Timeout.automaton` -/

/-- Map common actions into `MMT.Timeout.Action M` (`send` absent). -/
def toTimeoutAction {M : Type} : Action M → Option (MMT.Timeout.Action M)
  | .send _ => none
  | .receive m => some (.receive m)
  | .decrement => some .decrement
  | .timeout => some .timeout

/-- Untimed I/O automaton wrapping `MMT.Timeout.baseAutomaton` on `Action M`. -/
def receiverBase (M : Type) (p : Params) : IOA.Automaton MMT.Timeout.State (Action M) where
  role a :=
    match toTimeoutAction a with
    | some a' => (MMT.Timeout.baseAutomaton M p.toTimeout).role a'
    | none => .absent
  initial := (MMT.Timeout.baseAutomaton M p.toTimeout).initial
  step s a t :=
    match toTimeoutAction a with
    | some a' => (MMT.Timeout.baseAutomaton M p.toTimeout).step s a' t
    | none => False
  initialized := (MMT.Timeout.baseAutomaton M p.toTimeout).initialized
  step_labeled := by
    intro s a t hstep
    cases a with
    | send _ => exact False.elim hstep
    | receive m => exact (MMT.Timeout.baseAutomaton M p.toTimeout).step_labeled hstep
    | decrement => exact (MMT.Timeout.baseAutomaton M p.toTimeout).step_labeled hstep
    | timeout => exact (MMT.Timeout.baseAutomaton M p.toTimeout).step_labeled hstep
  input_enabled := by
    intro s a hrole
    cases a with
    | send _ => cases hrole
    | receive m => exact (MMT.Timeout.baseAutomaton M p.toTimeout).input_enabled s (.receive m) hrole
    | decrement => exact (MMT.Timeout.baseAutomaton M p.toTimeout).input_enabled s .decrement hrole
    | timeout => exact (MMT.Timeout.baseAutomaton M p.toTimeout).input_enabled s .timeout hrole

/-- MMT timed one-shot receiver wrapping `MMT.Timeout.automaton` on `Action M`. -/
def receiver (M : Type) (p : Params) : MMT.Automaton MMT.Timeout.State (Action M) 2 where
  base := receiverBase M p
  task a :=
    match toTimeoutAction a with
    | some a' => (MMT.Timeout.automaton M p.toTimeout).task a'
    | none => none
  task_local := by
    intro a
    cases a with
    | send _ =>
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro (h | h) <;> cases h
    | receive m => exact (MMT.Timeout.automaton M p.toTimeout).task_local (.receive m)
    | decrement => exact (MMT.Timeout.automaton M p.toTimeout).task_local .decrement
    | timeout => exact (MMT.Timeout.automaton M p.toTimeout).task_local .timeout
  lower := (MMT.Timeout.automaton M p.toTimeout).lower
  upper := (MMT.Timeout.automaton M p.toTimeout).upper
  lower_nonneg := (MMT.Timeout.automaton M p.toTimeout).lower_nonneg
  upper_pos := (MMT.Timeout.automaton M p.toTimeout).upper_pos
  lower_le_upper := (MMT.Timeout.automaton M p.toTimeout).lower_le_upper

/-! ### Three-component MMT product -/

theorem compatible_sender_fifo (M : Type) (p : Params) :
    MMT.Compatible (sender M p) (fifo M p) := by
  intro a
  cases a with
  | send m =>
    have hf : (fifo M p).base.role (.send m) = .input := fifo_role_send M m
    simp [sender, senderBase, senderRole, hf]
  | receive m =>
    have hf : (fifo M p).base.role (.receive m) = .output := fifo_role_receive M m
    simp [sender, senderBase, senderRole, hf]
  | decrement =>
    simp [sender, senderBase, senderRole, fifo, fifoBase, toFifoAction]
  | timeout =>
    simp [sender, senderBase, senderRole, fifo, fifoBase, toFifoAction]

/-- Binary MMT product of sender and FIFO channel. -/
def senderFifo (M : Type) (p : Params) :
    MMT.Automaton (Bool × List M) (Action M) (1 + 1) :=
  MMT.product (sender M p) (fifo M p) (compatible_sender_fifo M p)

theorem compatible_senderFifo_receiver (M : Type) (p : Params) :
    MMT.Compatible (senderFifo M p) (receiver M p) := by
  intro a
  cases a with
  | send m =>
    simp [senderFifo, MMT.product, IOA.product, IOA.combinedRole,
      sender, senderBase, senderRole, receiver, receiverBase, toTimeoutAction]
  | receive m =>
    have hf : (fifo M p).base.role (.receive m) = .output := fifo_role_receive M m
    simp [senderFifo, MMT.product, IOA.product, IOA.combinedRole,
      sender, senderBase, senderRole, receiver, receiverBase, toTimeoutAction,
      MMT.Timeout.baseAutomaton, MMT.Timeout.role, hf]
  | decrement =>
    simp [senderFifo, MMT.product, IOA.product, IOA.combinedRole,
      sender, senderBase, senderRole, fifo, fifoBase, toFifoAction,
      receiver, receiverBase, toTimeoutAction,
      MMT.Timeout.baseAutomaton, MMT.Timeout.role]
  | timeout =>
    simp [senderFifo, MMT.product, IOA.product, IOA.combinedRole,
      sender, senderBase, senderRole, fifo, fifoBase, toFifoAction,
      receiver, receiverBase, toTimeoutAction,
      MMT.Timeout.baseAutomaton, MMT.Timeout.role]

/-- Combined state of the three-component product: `((alive, queue), receiver)`. -/
abbrev SystemState (M : Type) := (Bool × List M) × MMT.Timeout.State

/-- Sender `alive` bit in a product state. -/
def aliveOf {M : Type} (s : SystemState M) : Bool := s.1.1

/-- FIFO queue in a product state. -/
def queueOf {M : Type} (s : SystemState M) : List M := s.1.2

/-- Receiver state in a product state. -/
def recvOf {M : Type} (s : SystemState M) : MMT.Timeout.State := s.2

/-- Full three-component MMT product `(sender × fifo) × receiver`. -/
def system (M : Type) (p : Params) :
    MMT.Automaton (SystemState M) (Action M) ((1 + 1) + 2) :=
  MMT.product (senderFifo M p) (receiver M p) (compatible_senderFifo_receiver M p)

/-- Task index for sender `send` in `system`. -/
def senderTask : Fin ((1 + 1) + 2) := Fin.castAdd 2 (Fin.castAdd 1 (0 : Fin 1))

/-- Task index for FIFO `receive` in `system`. -/
def fifoTask : Fin ((1 + 1) + 2) := Fin.castAdd 2 (Fin.natAdd 1 (0 : Fin 1))

/-- Task index for receiver `decrement` in `system`. -/
def decTask : Fin ((1 + 1) + 2) := Fin.natAdd (1 + 1) MMT.Timeout.decTask

/-- Task index for receiver `timeout` in `system`. -/
def timeoutTask : Fin ((1 + 1) + 2) := Fin.natAdd (1 + 1) MMT.Timeout.timeoutTask

theorem senderTask_ne_fifoTask : senderTask ≠ fifoTask := by
  intro h; have hv : (0 : Nat) = 1 := congrArg Fin.val h; cases hv

theorem senderTask_ne_decTask : senderTask ≠ decTask := by
  intro h; have hv : (0 : Nat) = 2 := congrArg Fin.val h; cases hv

theorem senderTask_ne_timeoutTask : senderTask ≠ timeoutTask := by
  intro h; have hv : (0 : Nat) = 3 := congrArg Fin.val h; cases hv

theorem fifoTask_ne_decTask : fifoTask ≠ decTask := by
  intro h; have hv : (1 : Nat) = 2 := congrArg Fin.val h; cases hv

theorem fifoTask_ne_timeoutTask : fifoTask ≠ timeoutTask := by
  intro h; have hv : (1 : Nat) = 3 := congrArg Fin.val h; cases hv

theorem decTask_ne_timeoutTask : decTask ≠ timeoutTask := by
  intro h; have hv : (2 : Nat) = 3 := congrArg Fin.val h; cases hv

/-! ### Initial states, transitions, and task enablement of `system` -/

theorem system_initial_iff {M : Type} {p : Params} (s : SystemState M) :
    (system M p).base.initial s ↔
      s.1.2 = [] ∧ s.2 = MMT.Timeout.initState p.toTimeout := by
  simp [system, senderFifo, MMT.product, IOA.product,
    sender, senderBase, fifo, receiver, receiverBase,
    MMT.Timeout.baseAutomaton, fifo_initial_iff]

/-- Both `alive = true` and `alive = false` are valid initial states of `system`. -/
theorem system_initial_bool (M : Type) (p : Params) (b : Bool) :
    (system M p).base.initial ((b, []), MMT.Timeout.initState p.toTimeout) :=
  (system_initial_iff _).mpr ⟨rfl, rfl⟩

theorem system_mkInitial_ok (M : Type) (p : Params) (b : Bool) :
    MMT.Initial (system M p)
      (MMT.Config.mkInitial ((b, []), MMT.Timeout.initState p.toTimeout) ((1 + 1) + 2)) :=
  MMT.initial_mkInitial (system M p) (system_initial_bool M p b)

theorem system_step_send_iff {M : Type} {p : Params}
    {s s' : SystemState M} {m : M} :
    (system M p).base.step s (.send m) s' ↔
      s.1.1 = true ∧ s'.1.1 = true ∧ s'.1.2 = s.1.2 ++ [m] ∧ s'.2 = s.2 := by
  have hf : (fifoBase M).role (.send m) = .input := fifo_role_send M m
  simp [system, senderFifo, MMT.product, IOA.product, IOA.combinedRole, IOA.Participates,
    sender, senderBase, senderRole, fifo, receiver, receiverBase, toTimeoutAction,
    hf, senderStep_send_iff, fifo_step_send_iff, and_assoc]

theorem system_step_receive_iff {M : Type} {p : Params}
    {s s' : SystemState M} {m : M} :
    (system M p).base.step s (.receive m) s' ↔
      s'.1.1 = s.1.1 ∧ s.1.2 = m :: s'.1.2 ∧ MMT.Timeout.Trans s.2 (.receive m) s'.2 := by
  have hf : (fifoBase M).role (.receive m) = .output := fifo_role_receive M m
  simp [system, senderFifo, MMT.product, IOA.product, IOA.combinedRole, IOA.Participates,
    sender, senderBase, senderRole, fifo, receiver, receiverBase, toTimeoutAction,
    MMT.Timeout.baseAutomaton, MMT.Timeout.role, hf, fifo_step_receive_iff, and_assoc]

theorem system_step_decrement_iff {M : Type} {p : Params}
    {s s' : SystemState M} :
    (system M p).base.step s .decrement s' ↔
      s'.1.1 = s.1.1 ∧ s'.1.2 = s.1.2 ∧ MMT.Timeout.Trans (Msg := M) s.2 .decrement s'.2 := by
  simp [system, senderFifo, MMT.product, IOA.product, IOA.combinedRole, IOA.Participates,
    sender, senderBase, senderRole, fifo, fifoBase, toFifoAction,
    receiver, receiverBase, toTimeoutAction,
    MMT.Timeout.baseAutomaton, MMT.Timeout.role, Prod.ext_iff, and_assoc]

theorem system_step_timeout_iff {M : Type} {p : Params}
    {s s' : SystemState M} :
    (system M p).base.step s .timeout s' ↔
      s'.1.1 = s.1.1 ∧ s'.1.2 = s.1.2 ∧ MMT.Timeout.Trans (Msg := M) s.2 .timeout s'.2 := by
  simp [system, senderFifo, MMT.product, IOA.product, IOA.combinedRole, IOA.Participates,
    sender, senderBase, senderRole, fifo, fifoBase, toFifoAction,
    receiver, receiverBase, toTimeoutAction,
    MMT.Timeout.baseAutomaton, MMT.Timeout.role, Prod.ext_iff, and_assoc]

theorem system_step_alive_eq {M : Type} {p : Params}
    {s s' : SystemState M} {a : Action M}
    (hstep : (system M p).base.step s a s') :
    s'.1.1 = s.1.1 := by
  cases a with
  | send m =>
    rcases system_step_send_iff.mp hstep with ⟨h1, h2, _, _⟩
    rw [h1, h2]
  | receive m => exact (system_step_receive_iff.mp hstep).1
  | decrement => exact (system_step_decrement_iff.mp hstep).1
  | timeout => exact (system_step_timeout_iff.mp hstep).1

theorem system_exec_alive_eq {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hexec : MMT.TimedExecution (system M p) cfg es cfg') :
    cfg'.state.1.1 = cfg.state.1.1 := by
  induction hexec with
  | nil _ => rfl
  | cons hstep _ ih =>
    exact Eq.trans ih (system_step_alive_eq hstep.base_step)

private theorem trans_decrement_eq {M : Type} {s s' : MMT.Timeout.State}
    (h : MMT.Timeout.Trans (Msg := M) s .decrement s') :
    ∃ c, s = ⟨c + 1, .active⟩ ∧ s' = ⟨c, .active⟩ := by
  cases h with
  | decrement c => exact ⟨c, rfl, rfl⟩

private theorem trans_timeout_eq {M : Type} {s s' : MMT.Timeout.State}
    (h : MMT.Timeout.Trans (Msg := M) s .timeout s') :
    s = ⟨0, .active⟩ ∧ s' = ⟨0, .done⟩ := by
  cases h with
  | timeout => exact ⟨rfl, rfl⟩

theorem system_taskEnabled_sender_iff {M : Type} [Nonempty M] {p : Params}
    (s : SystemState M) :
    MMT.taskEnabled (system M p) s senderTask ↔ s.1.1 = true := by
  constructor
  · rintro ⟨a, s', htask, hstep⟩
    cases a with
    | send m => exact (system_step_send_iff.mp hstep).1
    | receive m => exact False.elim (senderTask_ne_fifoTask (Option.some.inj htask).symm)
    | decrement => exact False.elim (senderTask_ne_decTask (Option.some.inj htask).symm)
    | timeout => exact False.elim (senderTask_ne_timeoutTask (Option.some.inj htask).symm)
  · intro hal
    let m₀ : M := Classical.choice ‹Nonempty M›
    refine ⟨.send m₀, ((true, s.1.2 ++ [m₀]), s.2), rfl, ?_⟩
    exact system_step_send_iff.mpr ⟨hal, rfl, rfl, rfl⟩

theorem system_taskEnabled_fifo_iff {M : Type} {p : Params}
    (s : SystemState M) :
    MMT.taskEnabled (system M p) s fifoTask ↔ s.1.2 ≠ [] := by
  constructor
  · rintro ⟨a, s', htask, hstep⟩
    cases a with
    | send m => exact False.elim (senderTask_ne_fifoTask (Option.some.inj htask))
    | receive m =>
      have hq := (system_step_receive_iff.mp hstep).2.1
      rw [hq]
      intro hnil
      cases hnil
    | decrement => exact False.elim (fifoTask_ne_decTask (Option.some.inj htask).symm)
    | timeout => exact False.elim (fifoTask_ne_timeoutTask (Option.some.inj htask).symm)
  · intro hne
    cases hq : s.1.2 with
    | nil => exact False.elim (hne hq)
    | cons m t =>
      have hrole : (MMT.Timeout.baseAutomaton M p.toTimeout).role (.receive m) = .input := rfl
      rcases (MMT.Timeout.baseAutomaton M p.toTimeout).input_enabled s.2 (.receive m) hrole with
        ⟨r', hr'⟩
      refine ⟨.receive m, ((s.1.1, t), r'), rfl, ?_⟩
      exact system_step_receive_iff.mpr ⟨rfl, hq, hr'⟩

theorem system_taskEnabled_dec_iff {M : Type} {p : Params}
    (s : SystemState M) :
    MMT.taskEnabled (system M p) s decTask ↔ ∃ c, s.2 = ⟨c + 1, .active⟩ := by
  constructor
  · rintro ⟨a, s', htask, hstep⟩
    cases a with
    | send m => exact False.elim (senderTask_ne_decTask (Option.some.inj htask))
    | receive m => exact False.elim (fifoTask_ne_decTask (Option.some.inj htask))
    | decrement =>
      rcases trans_decrement_eq (system_step_decrement_iff.mp hstep).2.2 with ⟨c, hs2, _⟩
      exact ⟨c, hs2⟩
    | timeout => exact False.elim (decTask_ne_timeoutTask (Option.some.inj htask).symm)
  · rintro ⟨c, hs2⟩
    refine ⟨.decrement, (s.1, ⟨c, .active⟩), rfl, ?_⟩
    apply system_step_decrement_iff.mpr
    refine ⟨rfl, rfl, ?_⟩
    rw [hs2]
    exact MMT.Timeout.Trans.decrement c

theorem system_taskEnabled_timeout_iff {M : Type} {p : Params}
    (s : SystemState M) :
    MMT.taskEnabled (system M p) s timeoutTask ↔ s.2 = ⟨0, .active⟩ := by
  constructor
  · rintro ⟨a, s', htask, hstep⟩
    cases a with
    | send m => exact False.elim (senderTask_ne_timeoutTask (Option.some.inj htask))
    | receive m => exact False.elim (fifoTask_ne_timeoutTask (Option.some.inj htask))
    | decrement => exact False.elim (decTask_ne_timeoutTask (Option.some.inj htask))
    | timeout => exact (trans_timeout_eq (system_step_timeout_iff.mp hstep).2.2).1
  · intro hs2
    refine ⟨.timeout, (s.1, ⟨0, .done⟩), rfl, ?_⟩
    apply system_step_timeout_iff.mpr
    refine ⟨rfl, rfl, ?_⟩
    rw [hs2]
    exact MMT.Timeout.Trans.timeout

/-! ### List, execution, and timeout-counting helpers -/

private theorem append_singleton_ne_nil {α : Type} (xs : List α) (a : α) :
    xs ++ [a] ≠ [] := by
  cases xs with
  | nil => intro h; cases h
  | cons _ _ => intro h; cases h

private theorem timedExecution_split_append {State Act : Type} {n : Nat}
    {M : MMT.Automaton State Act n}
    {cfg cfg' : MMT.Config State n}
    {es₁ es₂ : List (MMT.TimedAction Act)}
    (h : MMT.TimedExecution M cfg (es₁ ++ es₂) cfg') :
    ∃ cfgMid, MMT.TimedExecution M cfg es₁ cfgMid ∧ MMT.TimedExecution M cfgMid es₂ cfg' := by
  induction es₁ generalizing cfg with
  | nil => exact ⟨cfg, MMT.TimedExecution.nil cfg, h⟩
  | cons e es₁ ih =>
    cases h with
    | cons hstep hrest =>
      rcases ih hrest with ⟨cfgMid, h1, h2⟩
      exact ⟨cfgMid, MMT.TimedExecution.cons hstep h1, h2⟩

private theorem nat_eq_or_lt_of_le {a b : Nat} (h : a ≤ b) : a = b ∨ a < b := by
  cases h with
  | refl => exact Or.inl rfl
  | step h' => exact Or.inr (Nat.succ_le_succ h')

private theorem prefixFrom_length {State Act : Type} {n : Nat}
    {M : MMT.Automaton State Act n}
    (r : MMT.InfiniteRun M) (len k : Nat) :
    (r.prefixFrom k len).length = len := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih => simp [MMT.InfiniteRun.prefixFrom, ih]

private theorem prefixEvents_length {State Act : Type} {n : Nat}
    {M : MMT.Automaton State Act n}
    (r : MMT.InfiniteRun M) (m : Nat) :
    (r.prefixEvents m).length = m :=
  prefixFrom_length r m 0

private theorem mem_prefixFrom_of_lt {State Act : Type} {n : Nat}
    {M : MMT.Automaton State Act n}
    (r : MMT.InfiniteRun M) (len k i : Nat) (hki : k ≤ i) (hlt : i < k + len) :
    r.event i ∈ r.prefixFrom k len := by
  induction len generalizing k with
  | zero =>
    rw [Nat.add_zero] at hlt
    exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hki))
  | succ len ih =>
    cases nat_eq_or_lt_of_le hki with
    | inl heq =>
      subst heq
      exact List.Mem.head _
    | inr hlt' =>
      have h2 : i < (k + 1) + len := by
        rw [Nat.succ_add]
        exact hlt
      exact List.Mem.tail _ (ih (k + 1) hlt' h2)

private theorem mem_prefixEvents_of_lt {State Act : Type} {n : Nat}
    {M : MMT.Automaton State Act n}
    (r : MMT.InfiniteRun M) {i m : Nat} (hlt : i < m) :
    r.event i ∈ r.prefixEvents m := by
  apply mem_prefixFrom_of_lt r m 0 i (Nat.zero_le i)
  rw [Nat.zero_add]
  exact hlt

private theorem exists_index_of_mem_prefixFrom {State Act : Type} {n : Nat}
    {M : MMT.Automaton State Act n}
    (r : MMT.InfiniteRun M) (len k : Nat) {e : MMT.TimedAction Act}
    (hmem : e ∈ r.prefixFrom k len) :
    ∃ i, k ≤ i ∧ i < k + len ∧ r.event i = e := by
  induction len generalizing k with
  | zero => cases hmem
  | succ len ih =>
    cases hmem with
    | head =>
      refine ⟨k, Nat.le_refl k, ?_, rfl⟩
      rw [Nat.add_succ]
      exact Nat.lt_succ_of_le (Nat.le_add_right k len)
    | tail _ htail =>
      rcases ih (k + 1) htail with ⟨i, h1, h2, heq⟩
      refine ⟨i, Nat.le_trans (Nat.le_succ k) h1, ?_, heq⟩
      rw [Nat.succ_add] at h2
      exact h2

private theorem exists_index_of_mem_prefixEvents {State Act : Type} {n : Nat}
    {M : MMT.Automaton State Act n}
    (r : MMT.InfiniteRun M) (m : Nat) {e : MMT.TimedAction Act}
    (hmem : e ∈ r.prefixEvents m) :
    ∃ i, i < m ∧ r.event i = e := by
  rcases exists_index_of_mem_prefixFrom r m 0 hmem with ⟨i, _, hlt, heq⟩
  rw [Nat.zero_add] at hlt
  exact ⟨i, hlt, heq⟩

/-- Number of `timeout` occurrences in a finite timed action list. -/
def countTimeout {M : Type} : List (MMT.TimedAction (Action M)) → Nat
  | [] => 0
  | e :: es =>
    match e.action with
    | .timeout => countTimeout es + 1
    | _ => countTimeout es

theorem countTimeout_append {M : Type}
    (es₁ es₂ : List (MMT.TimedAction (Action M))) :
    countTimeout (es₁ ++ es₂) = countTimeout es₁ + countTimeout es₂ := by
  induction es₁ with
  | nil => simp [countTimeout]
  | cons e es₁ ih =>
    cases ha : e.action with
    | send _ => simp [countTimeout, ha, ih]
    | receive _ => simp [countTimeout, ha, ih]
    | decrement => simp [countTimeout, ha, ih]
    | timeout =>
      simp only [List.cons_append, countTimeout, ha, ih]
      rw [Nat.add_assoc, Nat.add_comm (countTimeout es₂) 1, ← Nat.add_assoc]

theorem countTimeout_eq_zero_of_no_timeout {M : Type}
    {es : List (MMT.TimedAction (Action M))}
    (hno : ∀ e ∈ es, e.action ≠ .timeout) :
    countTimeout es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hne : e.action ≠ .timeout := hno e (List.Mem.head es)
    have ih' : countTimeout es = 0 := ih (fun x hx => hno x (List.Mem.tail e hx))
    cases ha : e.action with
    | send _ => simp [countTimeout, ha, ih']
    | receive _ => simp [countTimeout, ha, ih']
    | decrement => simp [countTimeout, ha, ih']
    | timeout => exact False.elim (hne ha)

/-! ### Projection from `system` to `MMT.Timeout.automaton` -/

/-- Filter and translate receiver-signature events into `MMT.Timeout.Action M`. -/
def filterTimeoutEvents {M : Type} :
    List (MMT.TimedAction (Action M)) → List (MMT.TimedAction (MMT.Timeout.Action M))
  | [] => []
  | e :: es =>
    match toTimeoutAction e.action with
    | some a' => ⟨a', e.time⟩ :: filterTimeoutEvents es
    | none => filterTimeoutEvents es

theorem filterTimeoutEvents_append {M : Type}
    (es₁ es₂ : List (MMT.TimedAction (Action M))) :
    filterTimeoutEvents (es₁ ++ es₂) = filterTimeoutEvents es₁ ++ filterTimeoutEvents es₂ := by
  induction es₁ with
  | nil => rfl
  | cons e es₁ ih =>
    cases ha : e.action <;> simp [filterTimeoutEvents, toTimeoutAction, ha, ih]

theorem filterTimeoutEvents_filter_signature {M : Type} {p : Params}
    (es : List (MMT.TimedAction (Action M))) :
    filterTimeoutEvents (es.filter (fun e => IOA.signature (receiver M p).base e.action)) =
      filterTimeoutEvents es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases ha : e.action with
    | send m =>
      have hsig : IOA.signature (receiver M p).base e.action = false := by rw [ha]; rfl
      rw [List.filter_cons, hsig]
      simp [filterTimeoutEvents, toTimeoutAction, ha, ih]
    | receive m =>
      have hsig : IOA.signature (receiver M p).base e.action = true := by rw [ha]; rfl
      rw [List.filter_cons, hsig]
      simp [filterTimeoutEvents, toTimeoutAction, ha, ih]
    | decrement =>
      have hsig : IOA.signature (receiver M p).base e.action = true := by rw [ha]; rfl
      rw [List.filter_cons, hsig]
      simp [filterTimeoutEvents, toTimeoutAction, ha, ih]
    | timeout =>
      have hsig : IOA.signature (receiver M p).base e.action = true := by rw [ha]; rfl
      rw [List.filter_cons, hsig]
      simp [filterTimeoutEvents, toTimeoutAction, ha, ih]

theorem mem_filterTimeoutEvents_of_mem {M : Type}
    {es : List (MMT.TimedAction (Action M))} {e : MMT.TimedAction (Action M)}
    {a' : MMT.Timeout.Action M}
    (hmem : e ∈ es) (ha : toTimeoutAction e.action = some a') :
    (⟨a', e.time⟩ : MMT.TimedAction (MMT.Timeout.Action M)) ∈ filterTimeoutEvents es := by
  induction es with
  | nil => cases hmem
  | cons x xs ih =>
    cases hmem with
    | head => simp [filterTimeoutEvents, ha]
    | tail _ htail =>
      cases hxa : toTimeoutAction x.action with
      | none =>
        simp [filterTimeoutEvents, hxa]
        exact ih htail
      | some b =>
        simp [filterTimeoutEvents, hxa]
        exact Or.inr (ih htail)

theorem mem_of_mem_filterTimeoutEvents {M : Type}
    {es : List (MMT.TimedAction (Action M))}
    {x : MMT.TimedAction (MMT.Timeout.Action M)}
    (hmem : x ∈ filterTimeoutEvents es) :
    ∃ e ∈ es, toTimeoutAction e.action = some x.action ∧ e.time = x.time := by
  induction es with
  | nil => cases hmem
  | cons y ys ih =>
    cases hya : toTimeoutAction y.action with
    | none =>
      simp [filterTimeoutEvents, hya] at hmem
      rcases ih hmem with ⟨e, he, ha, ht⟩
      exact ⟨e, List.Mem.tail y he, ha, ht⟩
    | some b =>
      simp [filterTimeoutEvents, hya] at hmem
      cases hmem with
      | inl heq =>
        refine ⟨y, List.Mem.head ys, ?_, ?_⟩
        · rw [hya, heq]
        · rw [heq]
      | inr htail =>
        rcases ih htail with ⟨e, he, ha, ht⟩
        exact ⟨e, List.Mem.tail y he, ha, ht⟩

theorem receiver_taskEnabled_iff {M : Type} {p : Params}
    (s : MMT.Timeout.State) (c : Fin 2) :
    MMT.taskEnabled (receiver M p) s c ↔
      MMT.taskEnabled (MMT.Timeout.automaton M p.toTimeout) s c := by
  constructor
  · rintro ⟨a, s', htask, hstep⟩
    cases a with
    | send m => cases htask
    | receive m => exact ⟨.receive m, s', htask, hstep⟩
    | decrement => exact ⟨.decrement, s', htask, hstep⟩
    | timeout => exact ⟨.timeout, s', htask, hstep⟩
  · rintro ⟨a', s', htask, hstep⟩
    cases a' with
    | receive m => exact ⟨.receive m, s', htask, hstep⟩
    | decrement => exact ⟨.decrement, s', htask, hstep⟩
    | timeout => exact ⟨.timeout, s', htask, hstep⟩

theorem receiver_hasEnabledFiniteTask_iff {M : Type} {p : Params}
    (s : MMT.Timeout.State) :
    MMT.HasEnabledFiniteTask (receiver M p) s ↔
      MMT.HasEnabledFiniteTask (MMT.Timeout.automaton M p.toTimeout) s := by
  constructor
  · rintro ⟨c, u, hen, hu⟩
    exact ⟨c, u, (receiver_taskEnabled_iff s c).mp hen, hu⟩
  · rintro ⟨c, u, hen, hu⟩
    exact ⟨c, u, (receiver_taskEnabled_iff s c).mpr hen, hu⟩

theorem receiver_initial_to_timeout {M : Type} {p : Params}
    {cfg : MMT.Config MMT.Timeout.State 2}
    (h : MMT.Initial (receiver M p) cfg) :
    MMT.Initial (MMT.Timeout.automaton M p.toTimeout) cfg :=
  ⟨h.1, h.2.1, fun c hen => h.2.2 c ((receiver_taskEnabled_iff cfg.state c).mpr hen)⟩

theorem receiver_step_to_timeout {M : Type} {p : Params}
    {cfg cfg' : MMT.Config MMT.Timeout.State 2}
    {e : MMT.TimedAction (Action M)}
    (h : MMT.Step (receiver M p) cfg e cfg') :
    ∃ a', toTimeoutAction e.action = some a' ∧
      MMT.Step (MMT.Timeout.automaton M p.toTimeout) cfg ⟨a', e.time⟩ cfg' := by
  cases e with
  | mk act t =>
    cases act <;> first
    | exact False.elim h.base_step
    | refine ⟨_, rfl, ?_⟩
    all_goals
      exact {
        base_step := h.base_step
        time_ge := h.time_ge
        time_eq := h.time_eq
        lower_bound := fun c hc => h.lower_bound c hc
        upper_bound := fun c u hen hu =>
          h.upper_bound c u ((receiver_taskEnabled_iff cfg.state c).mpr hen) hu
        start_reset := fun c hen' hcond =>
          h.start_reset c ((receiver_taskEnabled_iff cfg'.state c).mpr hen')
            (match hcond with
            | Or.inl hnot => Or.inl (fun hen => hnot ((receiver_taskEnabled_iff cfg.state c).mp hen))
            | Or.inr htask => Or.inr htask)
        start_preserve := fun c hen hen' hne =>
          h.start_preserve c
            ((receiver_taskEnabled_iff cfg.state c).mpr hen)
            ((receiver_taskEnabled_iff cfg'.state c).mpr hen') hne
      }

theorem receiver_exec_to_timeout {M : Type} {p : Params}
    {cfg cfg' : MMT.Config MMT.Timeout.State 2}
    {es : List (MMT.TimedAction (Action M))}
    (h : MMT.TimedExecution (receiver M p) cfg es cfg') :
    MMT.TimedExecution (MMT.Timeout.automaton M p.toTimeout)
      cfg (filterTimeoutEvents es) cfg' := by
  induction h with
  | nil c => exact MMT.TimedExecution.nil c
  | cons hstep _ ih =>
    rcases receiver_step_to_timeout hstep with ⟨a', ha', hstep'⟩
    simp [filterTimeoutEvents, ha']
    exact MMT.TimedExecution.cons hstep' ih

theorem system_finiteRun_project_timeout {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (system M p) cfg es cfg') :
    ∃ cfgMid,
      MMT.FiniteRun (MMT.Timeout.automaton M p.toTimeout)
        cfg.projRight (filterTimeoutEvents es) cfgMid := by
  have hinitR : MMT.Initial (receiver M p) cfg.projRight :=
    ((MMT.finiteRun_iff (senderFifo M p) (receiver M p)
      (compatible_senderFifo_receiver M p) cfg cfg' es).mp hrun).2.2.1
  rcases hrun.2.project_local_right with ⟨cfgMid, hexecR, _⟩
  refine ⟨cfgMid, receiver_initial_to_timeout hinitR, ?_⟩
  have hto := receiver_exec_to_timeout hexecR
  rw [filterTimeoutEvents_filter_signature] at hto
  exact hto

theorem system_finiteAdmissible_project_timeout {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hadm : MMT.FiniteAdmissible (system M p) cfg es cfg') :
    ∃ cfgMid,
      MMT.FiniteAdmissible (MMT.Timeout.automaton M p.toTimeout)
        cfg.projRight (filterTimeoutEvents es) cfgMid := by
  rcases hadm.project_local_right with ⟨cfgMid, hadmR, _⟩
  refine ⟨cfgMid, ⟨receiver_initial_to_timeout hadmR.1.1, ?_⟩, ?_⟩
  · have hto := receiver_exec_to_timeout hadmR.1.2
    rw [filterTimeoutEvents_filter_signature] at hto
    exact hto
  · intro hfin
    exact hadmR.2 ((receiver_hasEnabledFiniteTask_iff cfgMid.state).mpr hfin)

/-- On any finite run of `system`, a `timeout` occurs within `[k * lo, k * hi + u]`,
is preceded by no receipt or earlier timeout, is followed by no timeout, and occurs
exactly once. -/
theorem finiteRun_timeout_split {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {pre suf : List (MMT.TimedAction (Action M))}
    {e : MMT.TimedAction (Action M)}
    (hrun : MMT.FiniteRun (system M p) cfg (pre ++ e :: suf) cfg')
    (he : e.action = .timeout) :
    ((↑p.k : Real) * p.lo ≤ e.time ∧ e.time ≤ (↑p.k : Real) * p.hi + p.u) ∧
    (∀ x ∈ pre, ¬ isReceive x.action ∧ x.action ≠ .timeout) ∧
    (∀ x ∈ suf, x.action ≠ .timeout) ∧
    countTimeout (pre ++ e :: suf) = 1 := by
  rcases system_finiteRun_project_timeout hrun with ⟨cfgMid, hrec⟩
  have hfilt : filterTimeoutEvents (pre ++ e :: suf) =
      filterTimeoutEvents pre ++ ⟨.timeout, e.time⟩ :: filterTimeoutEvents suf := by
    rw [filterTimeoutEvents_append]
    simp [filterTimeoutEvents, toTimeoutAction, he]
  rw [hfilt] at hrec
  rcases MMT.Timeout.timeout_bounds_and_prefix hrec rfl with
    ⟨⟨hlb, hub⟩, hpre_dec, _, hsuf_rec, _⟩
  have hpre_ok : ∀ x ∈ pre, ¬ isReceive x.action ∧ x.action ≠ .timeout := by
    intro x hx
    constructor
    · intro hrx
      cases hxa : x.action with
      | receive m =>
        have hmem : (⟨.receive m, x.time⟩ : MMT.TimedAction (MMT.Timeout.Action M)) ∈
            filterTimeoutEvents pre :=
          mem_filterTimeoutEvents_of_mem hx (by rw [hxa]; rfl)
        have hdec := hpre_dec _ hmem
        cases hdec
      | send _ => rw [hxa] at hrx; exact hrx
      | decrement => rw [hxa] at hrx; exact hrx
      | timeout => rw [hxa] at hrx; exact hrx
    · intro hto
      have hmem : (⟨.timeout, x.time⟩ : MMT.TimedAction (MMT.Timeout.Action M)) ∈
          filterTimeoutEvents pre :=
        mem_filterTimeoutEvents_of_mem hx (by rw [hto]; rfl)
      have hdec := hpre_dec _ hmem
      cases hdec
  have hsuf_ok : ∀ x ∈ suf, x.action ≠ .timeout := by
    intro x hx hto
    have hmem : (⟨.timeout, x.time⟩ : MMT.TimedAction (MMT.Timeout.Action M)) ∈
        filterTimeoutEvents suf :=
      mem_filterTimeoutEvents_of_mem hx (by rw [hto]; rfl)
    exact hsuf_rec _ hmem
  have hcnt : countTimeout (pre ++ e :: suf) = 1 := by
    rw [countTimeout_append]
    have h1 : countTimeout pre = 0 :=
      countTimeout_eq_zero_of_no_timeout (fun x hx => (hpre_ok x hx).2)
    have h2 : countTimeout suf = 0 :=
      countTimeout_eq_zero_of_no_timeout hsuf_ok
    simp [countTimeout, he, h1, h2]
  exact ⟨⟨hlb, hub⟩, hpre_ok, hsuf_ok, hcnt⟩

theorem finiteRun_timeout_bounds_and_unique {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    {e : MMT.TimedAction (Action M)}
    (hrun : MMT.FiniteRun (system M p) cfg es cfg')
    (hmem : e ∈ es) (he : e.action = .timeout) :
    (↑p.k : Real) * p.lo ≤ e.time ∧
    e.time ≤ (↑p.k : Real) * p.hi + p.u ∧
    countTimeout es = 1 := by
  rcases List.append_of_mem hmem with ⟨pre, suf, rfl⟩
  rcases finiteRun_timeout_split hrun he with ⟨⟨hlb, hub⟩, _, _, hcnt⟩
  exact ⟨hlb, hub, hcnt⟩

theorem finiteRun_countTimeout_le_one {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (system M p) cfg es cfg') :
    countTimeout es ≤ 1 := by
  cases Classical.em (∃ e ∈ es, e.action = .timeout) with
  | inl hex =>
    rcases hex with ⟨e, hmem, he⟩
    have hcnt := (finiteRun_timeout_bounds_and_unique hrun hmem he).2.2
    rw [hcnt]
  | inr hno =>
    have hzero : countTimeout es = 0 :=
      countTimeout_eq_zero_of_no_timeout (fun e hmem he => hno ⟨e, hmem, he⟩)
    rw [hzero]
    exact Nat.zero_le 1

/-! ### Dead sender: empty queue, bounded step count `≤ k + 1`, and finite stopping -/

/-- Remaining receiver steps before stopping when no receipt can occur. -/
def receiverMeasure (s : MMT.Timeout.State) : Nat :=
  match s.status with
  | .active => s.count + 1
  | .done => 0
  | .disabled => 0

theorem dead_step_measure {M : Type} {p : Params}
    {s s' : SystemState M} {a : Action M}
    (hstep : (system M p).base.step s a s')
    (hdead : s.1.1 = false) (hq : s.1.2 = []) :
    s'.1.1 = false ∧ s'.1.2 = [] ∧ ¬ isSend a ∧ ¬ isReceive a ∧
      receiverMeasure s'.2 + 1 = receiverMeasure s.2 ∧
      (s'.2.status = .active ∨ s'.2 = ⟨0, .done⟩) := by
  cases a with
  | send m =>
    have hs := (system_step_send_iff.mp hstep).1
    rw [hdead] at hs
    cases hs
  | receive m =>
    have hr := (system_step_receive_iff.mp hstep).2.1
    rw [hq] at hr
    cases hr
  | decrement =>
    rcases system_step_decrement_iff.mp hstep with ⟨ha', hq', htr⟩
    rcases trans_decrement_eq htr with ⟨c, hs2, hs2'⟩
    refine ⟨by rw [ha', hdead], by rw [hq', hq], fun h => h, fun h => h, ?_, ?_⟩
    · rw [hs2, hs2']
      rfl
    · left
      rw [hs2']
  | timeout =>
    rcases system_step_timeout_iff.mp hstep with ⟨ha', hq', htr⟩
    rcases trans_timeout_eq htr with ⟨hs2, hs2'⟩
    refine ⟨by rw [ha', hdead], by rw [hq', hq], fun h => h, fun h => h, ?_, ?_⟩
    · rw [hs2, hs2']
      rfl
    · right
      exact hs2'

theorem dead_exec_invariant {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hexec : MMT.TimedExecution (system M p) cfg es cfg')
    (hdead : cfg.state.1.1 = false) (hq : cfg.state.1.2 = [])
    (hst : cfg.state.2.status = .active ∨ cfg.state.2 = ⟨0, .done⟩) :
    cfg'.state.1.1 = false ∧ cfg'.state.1.2 = [] ∧
      (∀ e ∈ es, ¬ isSend e.action ∧ ¬ isReceive e.action) ∧
      es.length + receiverMeasure cfg'.state.2 = receiverMeasure cfg.state.2 ∧
      (cfg'.state.2.status = .active ∨ cfg'.state.2 = ⟨0, .done⟩) := by
  induction hexec with
  | nil c =>
    refine ⟨hdead, hq, ?_, by simp, hst⟩
    intro e he
    cases he
  | cons hstep _ ih =>
    rcases dead_step_measure hstep.base_step hdead hq with
      ⟨hd₁, hq₁, hns, hnr, hmeas, hst₁⟩
    rcases ih hd₁ hq₁ hst₁ with ⟨hd₂, hq₂, hall, hlen, hst₂⟩
    refine ⟨hd₂, hq₂, ?_, ?_, hst₂⟩
    · intro x hx
      cases hx with
      | head => exact ⟨hns, hnr⟩
      | tail _ htail => exact hall x htail
    · simp only [List.length_cons]
      rw [Nat.succ_add, hlen]
      exact hmeas

theorem dead_finiteRun_invariant {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (system M p) cfg es cfg')
    (hdead : aliveOf cfg.state = false) :
    cfg'.state.1.1 = false ∧ cfg'.state.1.2 = [] ∧
      (∀ e ∈ es, ¬ isSend e.action ∧ ¬ isReceive e.action) ∧
      es.length + receiverMeasure cfg'.state.2 = p.k + 1 ∧
      (cfg'.state.2.status = .active ∨ cfg'.state.2 = ⟨0, .done⟩) := by
  rcases (system_initial_iff cfg.state).mp hrun.1.1 with ⟨hq, hr⟩
  have hst0 : cfg.state.2.status = .active ∨ cfg.state.2 = ⟨0, .done⟩ :=
    Or.inl (by rw [hr]; rfl)
  rcases dead_exec_invariant hrun.2 hdead hq hst0 with ⟨hd', hq', hall, hmeas, hst'⟩
  have hrm : receiverMeasure cfg.state.2 = p.k + 1 := by
    rw [hr]
    rfl
  rw [hrm] at hmeas
  exact ⟨hd', hq', hall, hmeas, hst'⟩

/-- Every finite run from a dead sender takes at most `k + 1` steps. -/
theorem dead_finiteRun_length_le {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (system M p) cfg es cfg')
    (hdead : aliveOf cfg.state = false) :
    es.length ≤ p.k + 1 := by
  have hmeas := (dead_finiteRun_invariant hrun hdead).2.2.2.1
  have hle : es.length ≤ es.length + receiverMeasure cfg'.state.2 := Nat.le_add_right _ _
  rw [hmeas] at hle
  exact hle

/-- No infinite run (admissible or not) can start from a dead sender. -/
theorem infiniteRun_initially_alive {M : Type} {p : Params}
    (r : MMT.InfiniteRun (system M p)) :
    aliveOf (r.cfg 0).state = true := by
  cases hal : aliveOf (r.cfg 0).state with
  | true => rfl
  | false =>
    have hle : (r.prefixEvents (p.k + 2)).length ≤ p.k + 1 :=
      dead_finiteRun_length_le (r.prefix_finiteRun (p.k + 2)) hal
    rw [prefixEvents_length] at hle
    exact False.elim (Nat.lt_irrefl (p.k + 1) hle)

/-- Every finite admissible run from a dead sender stops in `⟨0, .done⟩` after
`k + 1` steps with a unique `timeout` in `[k * lo, k * hi + u]`. -/
theorem dead_finiteAdmissible_timeout {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hadm : MMT.FiniteAdmissible (system M p) cfg es cfg')
    (hdead : aliveOf cfg.state = false) :
    cfg'.state = ((false, []), ⟨0, .done⟩) ∧
    es.length = p.k + 1 ∧
    countTimeout es = 1 ∧
    ∃ e ∈ es, e.action = .timeout ∧
      (↑p.k : Real) * p.lo ≤ e.time ∧ e.time ≤ (↑p.k : Real) * p.hi + p.u := by
  rcases dead_finiteRun_invariant hadm.1 hdead with ⟨hd', hq', hall, hmeas, hst⟩
  have hdone : cfg'.state.2 = ⟨0, .done⟩ := by
    cases hst with
    | inr h => exact h
    | inl hact =>
      cases hr : cfg'.state.2 with
      | mk cnt st =>
        rw [hr] at hact
        dsimp at hact
        subst hact
        cases cnt with
        | zero =>
          have hen : MMT.taskEnabled (system M p) cfg'.state timeoutTask :=
            (system_taskEnabled_timeout_iff cfg'.state).mpr hr
          exact False.elim (hadm.2 ⟨timeoutTask, p.u, hen, rfl⟩)
        | succ c =>
          have hen : MMT.taskEnabled (system M p) cfg'.state decTask :=
            (system_taskEnabled_dec_iff cfg'.state).mpr ⟨c, hr⟩
          exact False.elim (hadm.2 ⟨decTask, p.hi, hen, rfl⟩)
  have hstate : cfg'.state = ((false, []), ⟨0, .done⟩) := by
    cases hs : cfg'.state with
    | mk sf r =>
      cases sf with
      | mk b q =>
        rw [hs] at hd' hq' hdone
        dsimp at hd' hq' hdone
        rw [hd', hq', hdone]
  have hlen : es.length = p.k + 1 := by
    rw [hdone] at hmeas
    simpa [receiverMeasure] using hmeas
  rcases system_finiteAdmissible_project_timeout hadm with ⟨cfgMid, hadmR⟩
  have hnoRec : ∀ x ∈ filterTimeoutEvents es, ¬ MMT.Timeout.isReceive x.action := by
    intro x hx hrx
    rcases mem_of_mem_filterTimeoutEvents hx with ⟨e, he, ha, _⟩
    have hnr := (hall e he).2
    cases hea : e.action with
    | send _ => rw [hea] at ha; cases ha
    | receive m => rw [hea] at hnr; exact hnr trivial
    | decrement =>
      rw [hea] at ha
      have hxact : x.action = .decrement := (Option.some.inj ha).symm
      rw [hxact] at hrx
      exact hrx
    | timeout =>
      rw [hea] at ha
      have hxact : x.action = .timeout := (Option.some.inj ha).symm
      rw [hxact] at hrx
      exact hrx
  rcases MMT.Timeout.finiteAdmissible_progress_no_receive hadmR hnoRec with
    ⟨_, x, hxmem, hxto, hlb, hub⟩
  rcases mem_of_mem_filterTimeoutEvents hxmem with ⟨e, hemem, hea, het⟩
  have heto : e.action = .timeout := by
    rw [hxto] at hea
    cases ha : e.action with
    | send _ => simp [toTimeoutAction, ha] at hea
    | receive _ => simp [toTimeoutAction, ha] at hea
    | decrement => simp [toTimeoutAction, ha] at hea
    | timeout => rfl
  have hcnt : countTimeout es = 1 :=
    (finiteRun_timeout_bounds_and_unique hadm.1 hemem heto).2.2
  rw [← het] at hlb hub
  exact ⟨hstate, hlen, hcnt, e, hemem, heto, hlb, hub⟩

/-- Every finite admissible run must start from a dead sender (since an alive sender
always has its finite-upper `send` task enabled). -/
theorem finiteAdmissible_initially_dead {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hadm : MMT.FiniteAdmissible (system M p) cfg es cfg') :
    aliveOf cfg.state = false := by
  cases hal : aliveOf cfg.state with
  | false => rfl
  | true =>
    have hal' : cfg'.state.1.1 = true := by
      rw [system_exec_alive_eq hadm.1.2]
      exact hal
    have hen : MMT.taskEnabled (system M p) cfg'.state senderTask :=
      (system_taskEnabled_sender_iff cfg'.state).mpr hal'
    exact False.elim (hadm.2 ⟨senderTask, p.u, hen, rfl⟩)

/-! ### Alive safety: pre-receipt clock invariant and exclusion of `timeout` -/

/-- Before the first receipt on an alive run: if the queue is empty then the sender
clock is still `0`, and once the queue becomes nonempty the FIFO receive clock stays
bounded by `u` until a receipt occurs. -/
def AliveNoReceiveInv {M : Type} (p : Params)
    (cfg : MMT.Config (SystemState M) ((1 + 1) + 2)) : Prop :=
  cfg.state.1.1 = true ∧
  (cfg.state.1.2 = [] → cfg.start senderTask = 0) ∧
  (cfg.state.1.2 ≠ [] → cfg.start fifoTask ≤ p.u)

theorem aliveNoReceiveInv_initial {M : Type} [Nonempty M] {p : Params}
    {cfg : MMT.Config (SystemState M) ((1 + 1) + 2)}
    (hinit : MMT.Initial (system M p) cfg)
    (halive : aliveOf cfg.state = true) :
    AliveNoReceiveInv p cfg := by
  have hq : cfg.state.1.2 = [] := ((system_initial_iff cfg.state).mp hinit.1).1
  refine ⟨halive, ?_, fun hne => False.elim (hne hq)⟩
  intro _
  have hen : MMT.taskEnabled (system M p) cfg.state senderTask :=
    (system_taskEnabled_sender_iff cfg.state).mpr halive
  exact hinit.2.2 senderTask hen

theorem aliveNoReceiveInv_step {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {e : MMT.TimedAction (Action M)}
    (hinv : AliveNoReceiveInv p cfg)
    (hstep : MMT.Step (system M p) cfg e cfg')
    (hnotrec : ¬ isReceive e.action) :
    AliveNoReceiveInv p cfg' := by
  have hal' : cfg'.state.1.1 = true := by
    rw [system_step_alive_eq hstep.base_step]
    exact hinv.1
  cases ha : e.action with
  | send m =>
    have hst := hstep.base_step
    rw [ha] at hst
    have hq' : cfg'.state.1.2 = cfg.state.1.2 ++ [m] := (system_step_send_iff.mp hst).2.2.1
    have hne' : cfg'.state.1.2 ≠ [] := by
      rw [hq']
      exact append_singleton_ne_nil cfg.state.1.2 m
    refine ⟨hal', fun hnil => False.elim (hne' hnil), fun _ => ?_⟩
    cases hq : cfg.state.1.2 with
    | nil =>
      have hstart0 : cfg.start senderTask = 0 := hinv.2.1 hq
      have htask : (system M p).task e.action = some senderTask := by rw [ha]; rfl
      have hub : e.time ≤ cfg.start senderTask + p.u :=
        hstep.upper_bound_self htask rfl
      rw [hstart0, zero_add] at hub
      have hnoten : ¬ MMT.taskEnabled (system M p) cfg.state fifoTask := by
        rw [system_taskEnabled_fifo_iff, hq]
        intro h
        exact h rfl
      have hen' : MMT.taskEnabled (system M p) cfg'.state fifoTask :=
        (system_taskEnabled_fifo_iff cfg'.state).mpr hne'
      rw [hstep.start_newly_enabled hnoten hen']
      exact hub
    | cons m₀ t =>
      have hne : cfg.state.1.2 ≠ [] := by rw [hq]; intro h; cases h
      have hstart_le : cfg.start fifoTask ≤ p.u := hinv.2.2 hne
      have hen : MMT.taskEnabled (system M p) cfg.state fifoTask :=
        (system_taskEnabled_fifo_iff cfg.state).mpr hne
      have hen' : MMT.taskEnabled (system M p) cfg'.state fifoTask :=
        (system_taskEnabled_fifo_iff cfg'.state).mpr hne'
      have hneTask : (system M p).task e.action ≠ some fifoTask := by
        rw [ha]
        intro h
        exact senderTask_ne_fifoTask (Option.some.inj h)
      rw [hstep.start_preserved hen hen' hneTask]
      exact hstart_le
  | receive m =>
    rw [ha] at hnotrec
    exact False.elim (hnotrec trivial)
  | decrement =>
    have hst := hstep.base_step
    rw [ha] at hst
    have hq' : cfg'.state.1.2 = cfg.state.1.2 := (system_step_decrement_iff.mp hst).2.1
    refine ⟨hal', ?_, ?_⟩
    · intro hnil'
      have hnil : cfg.state.1.2 = [] := by rw [← hq']; exact hnil'
      have hen : MMT.taskEnabled (system M p) cfg.state senderTask :=
        (system_taskEnabled_sender_iff cfg.state).mpr hinv.1
      have hen' : MMT.taskEnabled (system M p) cfg'.state senderTask :=
        (system_taskEnabled_sender_iff cfg'.state).mpr hal'
      have hneTask : (system M p).task e.action ≠ some senderTask := by
        rw [ha]
        intro h
        exact senderTask_ne_decTask (Option.some.inj h).symm
      rw [hstep.start_preserved hen hen' hneTask]
      exact hinv.2.1 hnil
    · intro hne'
      have hne : cfg.state.1.2 ≠ [] := by rw [← hq']; exact hne'
      have hen : MMT.taskEnabled (system M p) cfg.state fifoTask :=
        (system_taskEnabled_fifo_iff cfg.state).mpr hne
      have hen' : MMT.taskEnabled (system M p) cfg'.state fifoTask :=
        (system_taskEnabled_fifo_iff cfg'.state).mpr hne'
      have hneTask : (system M p).task e.action ≠ some fifoTask := by
        rw [ha]
        intro h
        exact fifoTask_ne_decTask (Option.some.inj h).symm
      rw [hstep.start_preserved hen hen' hneTask]
      exact hinv.2.2 hne
  | timeout =>
    have hst := hstep.base_step
    rw [ha] at hst
    have hq' : cfg'.state.1.2 = cfg.state.1.2 := (system_step_timeout_iff.mp hst).2.1
    refine ⟨hal', ?_, ?_⟩
    · intro hnil'
      have hnil : cfg.state.1.2 = [] := by rw [← hq']; exact hnil'
      have hen : MMT.taskEnabled (system M p) cfg.state senderTask :=
        (system_taskEnabled_sender_iff cfg.state).mpr hinv.1
      have hen' : MMT.taskEnabled (system M p) cfg'.state senderTask :=
        (system_taskEnabled_sender_iff cfg'.state).mpr hal'
      have hneTask : (system M p).task e.action ≠ some senderTask := by
        rw [ha]
        intro h
        exact senderTask_ne_timeoutTask (Option.some.inj h).symm
      rw [hstep.start_preserved hen hen' hneTask]
      exact hinv.2.1 hnil
    · intro hne'
      have hne : cfg.state.1.2 ≠ [] := by rw [← hq']; exact hne'
      have hen : MMT.taskEnabled (system M p) cfg.state fifoTask :=
        (system_taskEnabled_fifo_iff cfg.state).mpr hne
      have hen' : MMT.taskEnabled (system M p) cfg'.state fifoTask :=
        (system_taskEnabled_fifo_iff cfg'.state).mpr hne'
      have hneTask : (system M p).task e.action ≠ some fifoTask := by
        rw [ha]
        intro h
        exact fifoTask_ne_timeoutTask (Option.some.inj h).symm
      rw [hstep.start_preserved hen hen' hneTask]
      exact hinv.2.2 hne

theorem aliveNoReceiveInv_exec {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hexec : MMT.TimedExecution (system M p) cfg es cfg')
    (hinv : AliveNoReceiveInv p cfg)
    (hno : ∀ e ∈ es, ¬ isReceive e.action) :
    AliveNoReceiveInv p cfg' := by
  induction hexec with
  | nil _ => exact hinv
  | cons hstep _ ih =>
    have hinv₁ := aliveNoReceiveInv_step hinv hstep (hno _ (List.Mem.head _))
    exact ih hinv₁ (fun x hx => hno x (List.Mem.tail _ hx))

theorem aliveNoReceiveInv_of_finiteRun {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (system M p) cfg es cfg')
    (halive : aliveOf cfg.state = true)
    (hno : ∀ e ∈ es, ¬ isReceive e.action) :
    AliveNoReceiveInv p cfg' :=
  aliveNoReceiveInv_exec hrun.2 (aliveNoReceiveInv_initial hrun.1 halive) hno

theorem aliveNoReceiveInv_step_time_le {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {e : MMT.TimedAction (Action M)}
    (hinv : AliveNoReceiveInv p cfg)
    (hstep : MMT.Step (system M p) cfg e cfg') :
    e.time ≤ p.u + p.d := by
  cases hq : cfg.state.1.2 with
  | nil =>
    have hstart0 : cfg.start senderTask = 0 := hinv.2.1 hq
    have hen : MMT.taskEnabled (system M p) cfg.state senderTask :=
      (system_taskEnabled_sender_iff cfg.state).mpr hinv.1
    have hub : e.time ≤ cfg.start senderTask + p.u :=
      hstep.upper_bound senderTask p.u hen rfl
    rw [hstart0, zero_add] at hub
    have hud : p.u < p.u + p.d := by
      have h0 : p.u + 0 < p.u + p.d :=
        add_lt_add_of_le_of_lt (le_refl p.u) p.d_pos
      rw [add_zero] at h0
      exact h0
    exact le_trans hub (le_of_lt hud)
  | cons m t =>
    have hne : cfg.state.1.2 ≠ [] := by rw [hq]; intro h; cases h
    have hstart : cfg.start fifoTask ≤ p.u := hinv.2.2 hne
    have hen : MMT.taskEnabled (system M p) cfg.state fifoTask :=
      (system_taskEnabled_fifo_iff cfg.state).mpr hne
    have hub : e.time ≤ cfg.start fifoTask + p.d :=
      hstep.upper_bound fifoTask p.d hen rfl
    exact le_trans hub (add_le_add hstart (le_refl p.d))

/-- Finite-run safety (without admissibility): under policy `u + d < k * lo`, an
initially alive sender can never trigger `timeout`, even with tied timestamps. -/
theorem finiteRun_alive_no_timeout {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p)
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (system M p) cfg es cfg')
    (halive : aliveOf cfg.state = true) :
    ∀ e ∈ es, e.action ≠ .timeout := by
  intro e hmem he
  rcases List.append_of_mem hmem with ⟨pre, suf, rfl⟩
  rcases finiteRun_timeout_split hrun he with ⟨⟨hlb, _⟩, hpre_ok, _, _⟩
  rcases timedExecution_split_append hrun.2 with ⟨cfg₁, hpre_exec, htail_exec⟩
  cases htail_exec with
  | cons hstep _ =>
    have hinv₁ : AliveNoReceiveInv p cfg₁ :=
      aliveNoReceiveInv_exec hpre_exec
        (aliveNoReceiveInv_initial hrun.1 halive)
        (fun x hx => (hpre_ok x hx).1)
    have hub : e.time ≤ p.u + p.d := aliveNoReceiveInv_step_time_le hinv₁ hstep
    exact lt_irrefl _ (lt_of_lt_of_le hpol (le_trans hlb hub))

theorem finiteRun_alive_countTimeout_zero {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p)
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (system M p) cfg es cfg')
    (halive : aliveOf cfg.state = true) :
    countTimeout es = 0 :=
  countTimeout_eq_zero_of_no_timeout (finiteRun_alive_no_timeout hpol hrun halive)

/-! ### Main theorems for admissible finite and infinite runs -/

/-- Complete characterization on every admissible finite run: `timeout` occurs iff
initially dead, within `[k * lo, k * hi + u]`, and exactly once. -/
theorem finiteAdmissible_timeout_iff_dead {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hadm : MMT.FiniteAdmissible (system M p) cfg es cfg') :
    ((∃ e ∈ es, e.action = .timeout) ↔ aliveOf cfg.state = false) ∧
    (∀ e ∈ es, e.action = .timeout →
      (↑p.k : Real) * p.lo ≤ e.time ∧ e.time ≤ (↑p.k : Real) * p.hi + p.u) ∧
    ((∃ e ∈ es, e.action = .timeout) → countTimeout es = 1) := by
  have hdead : aliveOf cfg.state = false := finiteAdmissible_initially_dead hadm
  rcases dead_finiteAdmissible_timeout hadm hdead with ⟨_, _, hcnt, e₀, he₀mem, he₀to, _, _⟩
  refine ⟨⟨fun _ => hdead, fun _ => ⟨e₀, he₀mem, he₀to⟩⟩, ?_, fun _ => hcnt⟩
  intro e hmem he
  rcases finiteRun_timeout_bounds_and_unique hadm.1 hmem he with ⟨hlb, hub, _⟩
  exact ⟨hlb, hub⟩

/-- On any infinite run under policy `u + d < k * lo`, `timeout` never occurs. -/
theorem infiniteRun_no_timeout {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p) (r : MMT.InfiniteRun (system M p)) :
    ∀ i, (r.event i).action ≠ .timeout := by
  intro i
  have halive : aliveOf (r.cfg 0).state = true := infiniteRun_initially_alive r
  have hrun := r.prefix_finiteRun (i + 1)
  have hmem : r.event i ∈ r.prefixEvents (i + 1) :=
    mem_prefixEvents_of_lt r (Nat.lt_succ_self i)
  exact finiteRun_alive_no_timeout hpol hrun halive (r.event i) hmem

/-- Complete characterization on every (admissible) infinite run: `timeout` occurs
iff initially dead, and any timeout satisfies `[k * lo, k * hi + u]` and uniqueness. -/
theorem infiniteRun_timeout_iff_dead {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p) (r : MMT.InfiniteRun (system M p)) :
    ((∃ i, (r.event i).action = .timeout) ↔ aliveOf (r.cfg 0).state = false) ∧
    (∀ i, (r.event i).action = .timeout →
      (↑p.k : Real) * p.lo ≤ (r.event i).time ∧
      (r.event i).time ≤ (↑p.k : Real) * p.hi + p.u ∧
      ∀ j, (r.event j).action = .timeout → j = i) := by
  have halive : aliveOf (r.cfg 0).state = true := infiniteRun_initially_alive r
  have hno : ∀ i, (r.event i).action ≠ .timeout := infiniteRun_no_timeout hpol r
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      exact False.elim (hno i hi)
    · intro hdead
      rw [halive] at hdead
      cases hdead
  · intro i hi
    exact False.elim (hno i hi)

/-- On every admissible infinite run, a heartbeat is received by time `u + d`. -/
theorem admissibleInfiniteRun_receives_by_bound {M : Type} [Nonempty M] {p : Params}
    (r : MMT.InfiniteRun (system M p)) (hadm : r.Admissible) :
    ∃ i, isReceive (r.event i).action ∧ (r.event i).time ≤ p.u + p.d := by
  classical
  have halive : aliveOf (r.cfg 0).state = true := infiniteRun_initially_alive r
  have hex : ∃ j, isReceive (r.event j).action := by
    apply Classical.byContradiction
    intro hno
    have hnorec : ∀ l, ¬ isReceive (r.event l).action := fun l hl => hno ⟨l, hl⟩
    rcases hadm (p.u + p.d) with ⟨j, hj⟩
    cases j with
    | zero =>
      have ht0 : (r.cfg 0).time = 0 := r.initial_ok.2.1
      rw [ht0] at hj
      have h0_lt_ud : (0 : Real) < p.u + p.d := by
        have h1 : p.u + 0 < p.u + p.d :=
          add_lt_add_of_le_of_lt (le_refl p.u) p.d_pos
        rw [add_zero] at h1
        exact lt_of_lt_of_le p.u_pos (le_of_lt h1)
      exact lt_irrefl _ (lt_of_lt_of_le h0_lt_ud (le_of_lt hj))
    | succ m =>
      have hpre := r.prefix_finiteRun m
      have hinv : AliveNoReceiveInv p (r.cfg m) :=
        aliveNoReceiveInv_of_finiteRun hpre halive (fun x hx => by
          rcases exists_index_of_mem_prefixEvents r m hx with ⟨l, _, rfl⟩
          exact hnorec l)
      have hub : (r.event m).time ≤ p.u + p.d :=
        aliveNoReceiveInv_step_time_le hinv (r.step_ok m)
      have heq : (r.cfg (m + 1)).time = (r.event m).time := (r.step_ok m).time_eq
      rw [heq] at hj
      exact lt_irrefl _ (lt_of_lt_of_le hj hub)
  let i := Nat.find hex
  have hi : isReceive (r.event i).action := Nat.find_spec hex
  have hmin : ∀ l, l < i → ¬ isReceive (r.event l).action := fun _ hl => Nat.find_min hex hl
  have hpre := r.prefix_finiteRun i
  have hinv : AliveNoReceiveInv p (r.cfg i) :=
    aliveNoReceiveInv_of_finiteRun hpre halive (fun x hx => by
      rcases exists_index_of_mem_prefixEvents r i hx with ⟨l, hli, rfl⟩
      exact hmin l hli)
  exact ⟨i, hi, aliveNoReceiveInv_step_time_le hinv (r.step_ok i)⟩

/-- Unified type of admissible finite or infinite runs of `system M p`. -/
inductive AdmissibleRun (M : Type) (p : Params) where
  | finite (cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2))
      (es : List (MMT.TimedAction (Action M)))
      (hadm : MMT.FiniteAdmissible (system M p) cfg es cfg') : AdmissibleRun M p
  | infinite (r : MMT.InfiniteRun (system M p)) (hadm : r.Admissible) : AdmissibleRun M p

def AdmissibleRun.initiallyDead {M : Type} {p : Params} : AdmissibleRun M p → Prop
  | .finite cfg _ _ _ => aliveOf cfg.state = false
  | .infinite r _ => aliveOf (r.cfg 0).state = false

def AdmissibleRun.hasTimeout {M : Type} {p : Params} : AdmissibleRun M p → Prop
  | .finite _ _ es _ => ∃ e ∈ es, e.action = .timeout
  | .infinite r _ => ∃ i, (r.event i).action = .timeout

def AdmissibleRun.timeoutByBoundOnce {M : Type} {p : Params} : AdmissibleRun M p → Prop
  | .finite _ _ es _ =>
      (∀ e ∈ es, e.action = .timeout →
        (↑p.k : Real) * p.lo ≤ e.time ∧ e.time ≤ (↑p.k : Real) * p.hi + p.u) ∧
      ((∃ e ∈ es, e.action = .timeout) → countTimeout es = 1)
  | .infinite r _ =>
      ∀ i, (r.event i).action = .timeout →
        (↑p.k : Real) * p.lo ≤ (r.event i).time ∧
        (r.event i).time ≤ (↑p.k : Real) * p.hi + p.u ∧
        ∀ j, (r.event j).action = .timeout → j = i

/-- Unified heartbeat/timeout specification on every admissible finite or infinite run
under policy `u + d < k * lo`: `timeout` occurs iff initially dead, and whenever it
occurs it happens within `[k * lo, k * hi + u]`, exactly once. -/
theorem admissibleRun_timeout_iff_dead {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p) (run : AdmissibleRun M p) :
    (run.hasTimeout ↔ run.initiallyDead) ∧ run.timeoutByBoundOnce := by
  cases run with
  | finite _ _ _ hadm =>
    rcases finiteAdmissible_timeout_iff_dead hadm with ⟨hiff, hbd, honce⟩
    exact ⟨hiff, hbd, honce⟩
  | infinite r _ =>
    exact infiniteRun_timeout_iff_dead hpol r

end DistributedAlgorithms.IOA.MMTHeartbeat
