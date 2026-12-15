import DistributedAlgorithms.Synchronous

namespace DistributedAlgorithms.SynchronousIO

/-- A deterministic synchronous network protocol with per-round environmental inputs and
boundary observations over reliable directed edges.

Each node `v` starts at boundary `0` in state `init v (input v)`. During round `t`
(transitioning from boundary `t` to boundary `t + 1`), node `v` first consumes its sampled
local environmental input `sched t v` via `prepare`, sends from that prepared state on
outgoing edges with `edge u v = true`, and updates its prepared state using the resulting
sender-indexed inbox. Boundary states are observed as `Option Output` via `observe` at every
boundary `t : Nat`, including boundary `0`. No termination assumptions or adversary
restrictions are built into the model. -/
structure Protocol (n : Nat) (InitialInput EnvInput State Message Output : Type) where
  edge : Fin n → Fin n → Bool
  init : Fin n → InitialInput → State
  prepare : Fin n → State → EnvInput → State
  send : Fin n → State → Fin n → Option Message
  update : Fin n → State → (Fin n → Option Message) → State
  observe : Fin n → State → Option Output

/-- A per-round environmental input schedule: round `t` samples `sched t`, delivering
`sched t v` to node `v`. -/
abbrev Schedule (n : Nat) (X : Type) : Type := Nat → Fin n → X

/-- Pre-send prepared configuration obtained by consuming environmental input slice `env`. -/
def prepared {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (env : Fin n → X) (s : Fin n → S) : Fin n → S :=
  fun v => p.prepare v (s v) (env v)

/-- Reliable directed edge delivery from the sender's prepared state. -/
def delivery {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (env : Fin n → X) (s : Fin n → S) (sender recipient : Fin n) : Option M :=
  if p.edge sender recipient then
    p.send sender (prepared p env s sender) recipient
  else
    none

/-- Explicit local transition for node `v` in one round with environmental input slice `env`. -/
def step {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (env : Fin n → X) (s : Fin n → S) (v : Fin n) : S :=
  p.update v (prepared p env s v) (fun u => delivery p env s u v)

/-- Apply one synchronous I/O round to all nodes from the same boundary configuration `s`. -/
def round {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (env : Fin n → X) (s : Fin n → S) : Fin n → S :=
  fun v => step p env s v

/-- Indexed execution defined for every `t : Nat` without built-in termination assumptions.
Boundary `0` is the initial configuration; round `t` transitions from boundary `t` to
boundary `t + 1` and samples environmental input slice `sched t`. -/
def run {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) : Nat → Fin n → S
  | 0 => fun v => p.init v (input v)
  | t + 1 => round p (sched t) (run p input sched t)

@[simp] theorem run_zero {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) :
    run p input sched 0 = fun v => p.init v (input v) := rfl

@[simp] theorem run_succ {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) :
    run p input sched (t + 1) = round p (sched t) (run p input sched t) := rfl

theorem run_invariant {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (P : Nat → (Fin n → S) → Prop)
    (initial : P 0 (fun v => p.init v (input v)))
    (preserved : ∀ t s, P t s → P (t + 1) (round p (sched t) s)) (t : Nat) :
    P t (run p input sched t) := by
  induction t with
  | zero => exact initial
  | succ t ih => exact preserved t _ ih

/-- Output observed at node `v` at boundary `t`, including boundary `0`. -/
def output {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) : Option O :=
  p.observe v (run p input sched t v)

@[simp] theorem output_zero {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (v : Fin n) :
    output p input sched 0 v = p.observe v (p.init v (input v)) := rfl

/-- Finite prefix of boundary outputs at node `v` over boundaries `0, ..., t - 1`, excluding
the upper bound `t`. -/
def outputPrefix {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) : List (Option O) :=
  (List.range t).map (fun k => output p input sched k v)

@[simp] theorem outputPrefix_zero {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (v : Fin n) :
    outputPrefix p input sched 0 v = [] := rfl

theorem outputPrefix_succ {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) :
    outputPrefix p input sched (t + 1) v =
      outputPrefix p input sched t v ++ [output p input sched t v] := by
  simp [outputPrefix, List.range_succ]

theorem outputPrefix_length {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) :
    (outputPrefix p input sched t v).length = t := by
  simp [outputPrefix]

/-- Per-node initialization input for the `Synchronous.Protocol` encoding: the initial value
paired with the node's local environmental input stream. -/
structure EncodedInput (I X : Type) where
  initial : I
  stream : Nat → X

/-- Per-node state for the `Synchronous.Protocol` encoding: a local clock incremented once per
completed round, the unchanged local input stream, and the protocol state. -/
structure EncodedState (X S : Type) where
  clock : Nat
  stream : Nat → X
  state : S

/-- Compile initial inputs and a schedule into per-node inputs for the encoded protocol. -/
def encodeInput {n : Nat} {I X : Type}
    (input : Fin n → I) (sched : Schedule n X) : Fin n → EncodedInput I X :=
  fun v => { initial := input v, stream := fun t => sched t v }

/-- Independently encode an I/O protocol as an existing `Synchronous.Protocol`. -/
def encode {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O) :
    Synchronous.Protocol n (EncodedInput I X) (EncodedState X S) M where
  edge := p.edge
  init := fun v inp =>
    { clock := 0
      stream := inp.stream
      state := p.init v inp.initial }
  send := fun u st v =>
    p.send u (p.prepare u st.state (st.stream st.clock)) v
  update := fun v st inbox =>
    { clock := st.clock + 1
      stream := st.stream
      state := p.update v (p.prepare v st.state (st.stream st.clock)) inbox }

/-- The existing `Synchronous.run` evaluator agrees with `run` at every boundary `t`, input,
and schedule, while preserving each node's local stream and advancing its local clock by one
per completed round. -/
theorem encode_run {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) :
    Synchronous.run (encode p) (encodeInput input sched) t =
      fun v => { clock := t, stream := fun k => sched k v, state := run p input sched t v } := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Synchronous.run_succ, ih]
    rfl

theorem encode_delivery {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (u v : Fin n) :
    Synchronous.delivery (encode p)
        (Synchronous.run (encode p) (encodeInput input sched) t) u v =
      delivery p (sched t) (run p input sched t) u v := by
  rw [encode_run]
  rfl

/-- Output observed at boundary `t` from the encoded `Synchronous.run` state at node `v`. -/
def encodedOutput {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) : Option O :=
  p.observe v (Synchronous.run (encode p) (encodeInput input sched) t v).state

/-- Finite prefix of boundary outputs from the encoded run at node `v` over boundaries
`0, ..., t - 1`, excluding the upper bound `t`. -/
def encodedOutputPrefix {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) : List (Option O) :=
  (List.range t).map (fun k => encodedOutput p input sched k v)

theorem encode_output {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) :
    encodedOutput p input sched t v = output p input sched t v := by
  unfold encodedOutput output
  rw [encode_run]

theorem encode_outputPrefix {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) :
    encodedOutputPrefix p input sched t v = outputPrefix p input sched t v := by
  simp [encodedOutputPrefix, outputPrefix, encode_output]

/-- A legal indexed history starts at the initialized states at boundary `0` and advances each
node at every round `t` via the explicit local `step` consuming `sched t`. -/
structure IsLegalHistory {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (hist : Nat → Fin n → S) : Prop where
  init_eq : ∀ v : Fin n, hist 0 v = p.init v (input v)
  step_eq : ∀ (t : Nat) (v : Fin n), hist (t + 1) v = step p (sched t) (hist t) v

theorem run_isLegalHistory {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) :
    IsLegalHistory p input sched (run p input sched) where
  init_eq := fun _ => rfl
  step_eq := fun _ _ => rfl

theorem isLegalHistory_eq_run {n : Nat} {I X S M O : Type} {p : Protocol n I X S M O}
    {input : Fin n → I} {sched : Schedule n X} {hist : Nat → Fin n → S}
    (h : IsLegalHistory p input sched hist) :
    hist = run p input sched := by
  funext t
  induction t with
  | zero => exact funext h.init_eq
  | succ t ih =>
    funext v
    rw [h.step_eq t v, ih]
    rfl

theorem isLegalHistory_iff_eq_run {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (hist : Nat → Fin n → S) :
    IsLegalHistory p input sched hist ↔ hist = run p input sched := by
  constructor
  · exact isLegalHistory_eq_run
  · intro h
    rw [h]
    exact run_isLegalHistory p input sched

/-- A network state at boundary `t` depends only on inputs from rounds before `t`. -/
theorem run_eq_of_schedule_prefix (p : Protocol n I X S M O)
    (input : Fin n → I) (left right : Schedule n X) (t : Nat)
    (agree : ∀ k < t, left k = right k) :
    run p input left t = run p input right t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run_succ]
    rw [ih (fun k hk => agree k (Nat.lt_succ_of_lt hk)), agree t (Nat.lt_succ_self t)]

/-- Use the start-state input and expose observations without adding new round inputs. -/
def initialOnly (p : Synchronous.Protocol n I S M) (observe : Fin n → S → Option O) :
    Protocol n I Unit S M O where
  edge := p.edge
  init := p.init
  prepare _ state _ := state
  send := p.send
  update := p.update
  observe := observe

theorem initialOnly_run (p : Synchronous.Protocol n I S M)
    (observe : Fin n → S → Option O) (input : Fin n → I) (t : Nat) :
    run (initialOnly p observe) input (fun _ _ => ()) t = Synchronous.run p input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, Synchronous.run_succ, ih]
    rfl

/-- Store the first output proposed at a boundary, including boundary zero. The first
coordinate still follows the original machine. The second coordinate is readable at
every boundary and retains its value if the machine proposes a later output. -/
def latchOutputs (p : Protocol n I X S M O) : Protocol n I X (S × Option O) M O where
  edge := p.edge
  init v input :=
    let state := p.init v input
    (state, p.observe v state)
  prepare v state input := (p.prepare v state.1 input, state.2)
  send v state recipient := p.send v state.1 recipient
  update v state inbox :=
    let next := p.update v state.1 inbox
    (next, state.2.or (p.observe v next))
  observe _ state := state.2

/-- Adding a write-once observer leaves the protocol's underlying local state intact. -/
theorem latchOutputs_state (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) :
    (run (latchOutputs p) input sched t v).1 = run p input sched t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    let old := run (latchOutputs p) input sched t
    change p.update v (p.prepare v (old v).1 (sched t v))
        (fun u => if p.edge u v then p.send u (p.prepare u (old u).1 (sched t u)) v
          else none) = _
    simp only [old, ih]
    rfl

/-- At each boundary the register keeps a previous write or records the new proposal. -/
theorem latchOutputs_step (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) :
    output (latchOutputs p) input sched (t + 1) v =
      (output (latchOutputs p) input sched t v).or (output p input sched (t + 1) v) := by
  have state := latchOutputs_state p input sched (t + 1) v
  change ((run (latchOutputs p) input sched t v).2.or
      (p.observe v (run (latchOutputs p) input sched (t + 1) v).1)) = _
  rw [state]
  rfl

/-- Once the register records a value, every later observation returns it. -/
theorem latchOutputs_persists (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (v : Fin n) {t later : Nat} {value : O}
    (written : output (latchOutputs p) input sched t v = some value) (le : t ≤ later) :
    output (latchOutputs p) input sched later v = some value := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k with
  | zero => exact written
  | succ k ih => rw [Nat.add_succ, latchOutputs_step, ih]; rfl

end DistributedAlgorithms.SynchronousIO
