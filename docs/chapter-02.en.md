# Chapter 2 · A network running in rounds

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Separate sending, delivery and state updates, then define the cost of a round.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/2"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 59 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[2.1 Synchronous Network Systems](#section-2-1) · [2.2 Failures](#section-2-2) · [2.3 Inputs and Outputs](#section-2-3) · [2.4 Executions](#section-2-4) · [2.5 Proof Methods](#section-2-5) · [2.6 Complexity Measures](#section-2-6) · [2.7 Randomization](#section-2-7) · [2.8 Bibliographic Notes](#section-2-8)

<a id="section-2-1"></a>

## 2.1 Synchronous Network Systems

A round starts at a state boundary. Each process chooses outgoing messages from its current state. Directed links deliver those messages and each process updates from its old state and inbox. The directed adjacency predicate allows at most one slot per ordered pair, including a self-slot where the predicate permits it. The evaluator passes process indices to the protocol and indexes each inbox by the actual sender. A protocol can carry application-specific identifiers in its input or state. The checked base execution initializes every process at boundary zero. A variable-start protocol still shares round boundaries, but must specify what a dormant process sends and when it begins. See [the reliable round and flooding model](#synchronous).

<a id="section-2-2"></a>

## 2.2 Failures

A link may lose a message after emission. Send omissions suppress emission and receive omissions suppress delivery. An honest process that crashes in a round can emit on selected outgoing slots during that round. Its state stays at the opening boundary’s value and its later sends are silent. A Byzantine schedule can select each faulty sender’s payload separately for each recipient and choose its next state. The model preserves directed endpoints and the identity of the immediate sender. See [the fault model](#synchronous-faults) and [receive omissions in flooding](#omission).

<a id="section-2-3"></a>

## 2.3 Inputs and Outputs

Put each initial input in the starting-state computation. The round-input extension specializes to that initialization-only case. An output can be observed at a round boundary, including the initial boundary. A write-once register exposes the first value it records and keeps it through later attempted writes. See [round I/O and execution correspondence](#synchronous-io).

<a id="section-2-4"></a>

## 2.4 Executions

The initial boundary and each legal round determine the execution. A round’s directed deliveries sit between two boundaries. The model indexes a round by its opening boundary, so a prefix ending at boundary t contains the deliveries of rounds with indices below t. In the reliable model the sent and received slots coincide. The fault model distinguishes attempted, emitted and delivered slots. See [trace legality](#synchronous-execution-views).

<a id="section-2-5"></a>

## 2.5 Proof Methods

To establish an invariant, prove it for initialization and prove preservation by each round. This yields a property of reachable states. The flooding characterization gives both directions of the connection between local knowledge and bounded walks. An execution correspondence checks each encoded step and then the observed prefix. A local-view proof uses only starting state and earlier inbound slots to determine the selected processes’ states and their outgoing deliveries at the observed boundary. See [invariance and flooding](#synchronous), [the evaluator correspondence](#synchronous-io) and [local views](#synchronous-execution-views).

<a id="section-2-6"></a>

## 2.6 Complexity Measures

Choose the required completion observation before counting rounds. Count occupied single-hop slots strictly before the completion boundary. Two flooding examples first inform the target after two rounds and use three and five messages respectively. The round program can keep running after that observation. Under faults, attempted, emitted and delivered counts may differ. Message counts treat each occupied slot as one message. A bit bound additionally needs an encoding and the lengths of the transmitted values. See [completion and cost](#synchronous-execution-views).

<a id="section-2-7"></a>

## 2.7 Randomization

A process may use its fresh sample when preparing the state for the send stage. The prepared state determines outgoing messages, and the inbox then contributes to the next state. Fixing a tape fixes the execution. Agreeing on earlier tape slices and the sender’s current sample fixes a directed delivery in the current round. Probability claims require a law for the samples and a specification of what a scheduler can observe. The linked Chapter 5 bound fixes an oblivious link mask before sampling. The mask can vary from round to round. See [the random round model](#synchronous-randomization) and [Chapter 5](chapter-05.en.md).

<a id="section-2-8"></a>

## 2.8 Bibliographic Notes

Nancy A. Lynch’s Distributed Algorithms introduces the round model before its first applications to ring election. Her first MIT 6.852J lecture develops state assignments, directed message assignments, reachability invariants and complexity using the ring example. See the [publisher’s contents](https://www.educate.elsevier.com/book/details/9781558603486) and [MIT 6.852J lecture 1](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/77a61f8306aa20cbd64a022a08864526_MIT6_852JF09_lec01.pdf).

<a id="synchronous"></a>

## §§2.1, 2.3–2.6 · flooding example · How do synchronous rounds propagate information along directed edges?

Start with explicit inputs and reliable delivery, then compare actual message counts with bounded directed walks.

#### delivery

The send rule receives the sender ID, its own old state, and recipient ID; only actual edges deliver, and inboxes are indexed by sender.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L13)

```lean
def delivery {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (s : Fin n → S) (sender recipient : Fin n) : Option M :=
  if p.edge sender recipient then p.send sender (s sender) recipient else none
```

#### step

The update rule receives the node ID, its old state, and the inbox computed from the old configuration.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L17)

```lean
def step {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (s : Fin n → S) (v : Fin n) : S :=
  p.update v (s v) (fun u => delivery p s u v)
```

#### round

Apply step at every node, using the same old configuration for all sends and updates.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L21)

```lean
/-- Apply all local steps to the same previous configuration. -/
def round {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (s : Fin n → S) : Fin n → S :=
  fun v => step p s v
```

#### run

Initialization receives the node ID and its input; each round applies round to one previous configuration.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L26)

```lean
/-- The execution is defined for every natural number of rounds. -/
def run {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) : Nat → Fin n → S
  | 0 => fun v => p.init v (input v)
  | t + 1 => round p (run p input t)
```

#### run_zero

The initial configuration uses each node ID and input.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L32)

```lean
@[simp] theorem run_zero {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) : run p input 0 = fun v => p.init v (input v) := rfl
```

#### run_succ

The next configuration applies round to the current configuration.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L35)

```lean
@[simp] theorem run_succ {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) :
    run p input (t + 1) = round p (run p input t) := rfl
```

#### run_invariant

A property holds at every natural-numbered round if it holds initially and is preserved by round.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L39)

```lean
theorem run_invariant {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (P : (Fin n → S) → Prop)
    (initial : P (fun v => p.init v (input v)))
    (preserved : ∀ s, P s → P (round p s)) (t : Nat) : P (run p input t) := by
  induction t with
  | zero => exact initial
  | succ t ih => exact preserved _ ih
```

#### roundMessages

Enumerate directed node pairs and count only nonempty delivered single-hop slots; silence costs zero.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L55)

```lean
def roundMessages {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (s : Fin n → S) : Nat :=
  occupied ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v))))
    (fun uv => (delivery p s uv.1 uv.2).isSome)
```

#### messages

The empty execution prefix costs zero. Each completed round adds its count of occupied directed slots.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L60)

```lean
def messages {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) : Nat → Nat
  | 0 => 0
  | t + 1 => messages p input t + roundMessages p (run p input t)
```

#### messages_le_rounds

At most t·n·n actual transmissions occur in the first t rounds. This is a node-pair bound, not an exact edge-count bound.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L65)

```lean
theorem messages_le_rounds {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) : messages p input t ≤ t * n * n := by
  have bound (s : Fin n → S) : roundMessages p s ≤ n * n := by
    have h := occupied_le ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v))))
      (fun uv => (delivery p s uv.1 uv.2).isSome)
    simpa [roundMessages, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm] using h
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    simp only [messages, Nat.succ_mul, Nat.add_mul]
    exact Nat.add_le_add ih (bound _)
```

#### flood

Flood ignores node IDs; informed nodes send on every allowed outgoing edge and remain informed.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L83)

```lean
/-- Every informed sender sends a unit message on each allowed outgoing port. -/
def flood {n : Nat} (edge : Fin n → Fin n → Bool) : Protocol n Bool Bool Unit where
  edge := edge
  init := fun _ input => input
  send := fun _ s _ => if s then some () else none
  update := fun _ s inbox => s || (List.finRange n).any (fun u => (inbox u).isSome)
```

#### Walk

Start at a seed at round zero. Each step either waits at the same node or follows a directed edge, giving at most t hops in t steps. This inductive relation is defined independently of protocol execution and compared with the state reached by flooding.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L77)

```lean
/-- A directed walk of at most the indexed number of hops, starting at a seed. -/
inductive Walk {n : Nat} (edge : Fin n → Fin n → Bool) (seed : Fin n → Bool) : Nat → Fin n → Prop
  | seed (v) : seed v = true → Walk edge seed 0 v
  | wait {t v} : Walk edge seed t v → Walk edge seed (t+1) v
  | hop {t u v} : Walk edge seed t u → edge u v = true → Walk edge seed (t+1) v
```

#### flood_iff_walk

Starting from the designated seeds, a node is informed after t rounds exactly when a directed walk of at most t hops from a seed reaches it. This follows from the send and update rules. This deterministic reliable submodel excludes failures and randomization. See Lynch, Distributed Algorithms (1996), Chapter 2, and MIT 6.852J, Lecture 1.

[Lean source](../DistributedAlgorithms/Synchronous.lean#L90)

```lean
theorem flood_iff_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (seed : Fin n → Bool) (t : Nat) (v : Fin n) :
    run (flood edge) seed t v = true ↔ Walk edge seed t v := by
  induction t generalizing v with
  | zero =>
    simp only [run, flood]
    constructor
    · exact Walk.seed v
    · intro h; cases h with | seed _ h => exact h
  | succ t ih =>
    have received (u v : Fin n) :
        (delivery (flood edge) (run (flood edge) seed t) u v).isSome = true ↔
          edge u v = true ∧ run (flood edge) seed t u = true := by
      cases he : edge u v <;> cases hs : run (flood edge) seed t u <;>
        simp only [flood] at hs ⊢ <;> simp [delivery, he, hs]
    change (run (flood edge) seed t v || (List.finRange n).any
      (fun u => (delivery (flood edge) (run (flood edge) seed t) u v).isSome)) = true ↔ _
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, received]
    constructor
    · intro h
      rcases h with h | ⟨u, e, h⟩
      · exact Walk.wait ((ih v).mp h)
      · exact Walk.hop ((ih u).mp h) e
    · intro h
      cases h with
      | wait h => exact Or.inl ((ih v).mpr h)
      | @hop _ u _ h e => exact Or.inr ⟨u, e, (ih u).mpr h⟩
```

<a id="omission"></a>

## §2.2 receive-omission subset · §2.5 counterexample · How do omissions change temporal reachability in flooding?

Count attempts and deliveries from the same old state; each hop must be open in its actual sending round. This covers one link fault type.

#### Mask

Indexed by zero-based sending round, sender and recipient; it only suppresses existing messages.

[Lean source](../DistributedAlgorithms/Omission.lean#L6)

```lean
/-- The first index is the zero-based sending round. -/
abbrev Mask (n : Nat) := Nat → Fin n → Fin n → Bool
```

#### delivery

Apply the mask to reliable delivery; no message is fabricated.

[Lean source](../DistributedAlgorithms/Omission.lean#L9)

```lean
def delivery {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) (u v : Fin n) : Option M :=
  if mask t u v then Synchronous.delivery p s u v else none
```

#### round

All nodes send and update from the same old configuration.

[Lean source](../DistributedAlgorithms/Omission.lean#L13)

```lean
def round {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) : Fin n → S :=
  fun v => p.update v (s v) (fun u => delivery p mask t s u v)
```

#### run

Recur with actually delivered inboxes; round indices start at zero.

[Lean source](../DistributedAlgorithms/Omission.lean#L17)

```lean
def run {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) : Nat → Fin n → S
  | 0 => fun v => p.init v (input v)
  | t + 1 => round p mask t (run p input mask t)
```

#### roundAttempted

Count nonempty sends on original edges in the old state.

[Lean source](../DistributedAlgorithms/Omission.lean#L25)

```lean
/-- Attempted messages are nonempty outputs on original edges. -/
def roundAttempted {n : Nat} {I S M : Type} (p : Protocol n I S M) (s : Fin n → S) : Nat :=
  roundMessages p s
```

#### roundDelivered

Count the open slots among attempts from the same old state.

[Lean source](../DistributedAlgorithms/Omission.lean#L29)

```lean
/-- Delivered messages are attempted messages whose mask is open. -/
def roundDelivered {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) : Nat :=
  (((ports n).filter (fun uv => (Synchronous.delivery p s uv.1 uv.2).isSome)).filter
    (fun uv => mask t uv.1 uv.2)).length
```

#### roundDelivered_eq_occupied

The filtered count equals the number of occupied delivered inbox slots.

[Lean source](../DistributedAlgorithms/Omission.lean#L35)

```lean
/-- The filtered count is exactly the number of nonempty delivered inbox slots. -/
theorem roundDelivered_eq_occupied {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) :
    roundDelivered p mask t s = occupied (ports n)
      (fun uv => (delivery p mask t s uv.1 uv.2).isSome) := by
  simp only [roundDelivered, occupied, List.filter_filter]
  congr 1
  congr 1
  funext uv
  cases h : mask t uv.1 uv.2 <;> simp [delivery, h]
```

#### attempted

Sum attempts over the omission execution.

[Lean source](../DistributedAlgorithms/Omission.lean#L46)

```lean
def attempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) : Nat → Nat
  | 0 => 0
  | t + 1 => attempted p input mask t + roundAttempted p (run p input mask t)
```

#### delivered

Sum deliveries over the omission execution.

[Lean source](../DistributedAlgorithms/Omission.lean#L51)

```lean
def delivered {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) : Nat → Nat
  | 0 => 0
  | t + 1 => delivered p input mask t + roundDelivered p mask t (run p input mask t)
```

#### delivered_le_attempted

For every mask and prefix, sum the per-round filter bound.

[Lean source](../DistributedAlgorithms/Omission.lean#L56)

```lean
theorem delivered_le_attempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) (t : Nat) :
    delivered p input mask t ≤ attempted p input mask t := by
  induction t with
  | zero => simp [delivered, attempted]
  | succ t ih =>
    apply Nat.add_le_add ih
    exact List.length_filter_le _ _
```

#### run_all_open

For every protocol, the all-open omission run equals the reliable run at every round.

[Lean source](../DistributedAlgorithms/Omission.lean#L68)

```lean
theorem run_all_open {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) : run p input allOpen t = Synchronous.run p input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change round p allOpen t (run p input allOpen t) = Synchronous.round p (Synchronous.run p input t)
    rw [ih]
    rfl
```

#### costs_all_open

Both cumulative counts equal the reliable model’s actual message count.

[Lean source](../DistributedAlgorithms/Omission.lean#L77)

```lean
theorem costs_all_open {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) :
    attempted p input allOpen t = messages p input t ∧
    delivered p input allOpen t = messages p input t := by
  induction t with
  | zero => simp [attempted, delivered, messages]
  | succ t ih =>
    simp [attempted, delivered, messages, ih.1, ih.2, run_all_open,
      roundAttempted, roundDelivered, roundMessages, occupied, ports, allOpen]
```

#### TemporalWalk

A walk starts at a seed, may wait, and may hop at time t only on an original edge open in sending round t.

[Lean source](../DistributedAlgorithms/Omission.lean#L87)

```lean
/-- Independent time-respecting walk: a hop at time t uses the mask for round t. -/
inductive TemporalWalk {n : Nat} (edge : Fin n → Fin n → Bool)
    (seed : Fin n → Bool) (mask : Mask n) : Nat → Fin n → Prop
  | seed (v) : seed v = true → TemporalWalk edge seed mask 0 v
  | wait {t v} : TemporalWalk edge seed mask t v → TemporalWalk edge seed mask (t+1) v
  | hop {t u v} : TemporalWalk edge seed mask t u → edge u v = true →
      mask t u v = true → TemporalWalk edge seed mask (t+1) v
```

#### flood_iff_temporal_walk

A node is informed after t rounds exactly when a time-respecting walk of t transitions reaches it, with waits allowing at most t hops.

[Lean source](../DistributedAlgorithms/Omission.lean#L95)

```lean
theorem flood_iff_temporal_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (seed : Fin n → Bool) (mask : Mask n) (t : Nat) (v : Fin n) :
    run (flood edge) seed mask t v = true ↔ TemporalWalk edge seed mask t v := by
  induction t generalizing v with
  | zero =>
    simp only [run, flood]
    constructor
    · exact TemporalWalk.seed v
    · intro h; cases h with | seed _ h => exact h
  | succ t ih =>
    have received (u v : Fin n) :
        (delivery (flood edge) mask t (run (flood edge) seed mask t) u v).isSome = true ↔
          edge u v = true ∧ mask t u v = true ∧ run (flood edge) seed mask t u = true := by
      cases he : edge u v <;> cases hm : mask t u v <;>
        cases hs : run (flood edge) seed mask t u <;>
        simp only [flood] at hs ⊢ <;> simp [delivery, Synchronous.delivery, he, hm, hs]
    change (run (flood edge) seed mask t v || (List.finRange n).any
      (fun u => (delivery (flood edge) mask t (run (flood edge) seed mask t) u v).isSome)) = true ↔ _
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, received]
    constructor
    · intro h
      rcases h with h | ⟨u, e, m, h⟩
      · exact TemporalWalk.wait ((ih v).mp h)
      · exact TemporalWalk.hop ((ih u).mp h) e m
    · intro h
      cases h with
      | wait h => exact Or.inl ((ih v).mpr h)
      | @hop _ u _ h e m => exact Or.inr ⟨u, e, m, (ih u).mpr h⟩
```

#### all_blocked_nonseed

Every nonseed stays uninformed for every round. This model covers receive omissions only; it assumes no wall-clock scheduler fairness and models no crashes, Byzantine behavior, or random faults.

[Lean source](../DistributedAlgorithms/Omission.lean#L124)

```lean
theorem all_blocked_nonseed {n : Nat} (edge : Fin n → Fin n → Bool)
    (seed : Fin n → Bool) (v : Fin n) (h : seed v = false) (t : Nat) :
    run (flood edge) seed allBlocked t v = false := by
  induction t with
  | zero => exact h
  | succ t ih => simpa [run, round, delivery, allBlocked, flood, ih]
```

<a id="synchronous-faults"></a>

## §2.2 · Process and link faults · Where can a synchronous round depart from the protocol?

A send omission suppresses a prescribed send. A receive omission suppresses an emitted message at its destination. A crash allows only selected sends in its final round and freezes the local state from that round on. A Byzantine process can choose different payloads for different recipients and arbitrary local states. Each port still has a fixed sender and recipient. The reliable and link-omission specializations recover the original executions at every boundary.

#### Schedule

Send omissions gate the sender’s chosen slots. A second mask represents link loss or receiver omissions at the inbox. In this one-phase delivery model those two causes have the same effect on the observable inbox. The crash round allows a selected subset of outgoing messages.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L7)

```lean
/-- Per-round fault schedule combining send-omission masks, receive/link-loss masks,
and crash-stop timing. `crashAt u = none` means process `u` never crashes;
`crashAt u = some c` means `u` crashes during round `c`, letting only recipients with
`crashSend u v = true` pass the crash filter in round `c`, emitting nothing in rounds
`t > c`, and freezing its state from round boundary `c` onward. -/
structure Schedule (n : Nat) where
  sendOpen : Mask n
  receiveOpen : Mask n
  crashAt : Fin n → Option Nat
  crashSend : Fin n → Fin n → Bool
```

#### Byzantine

The designated set is fixed for an execution. Its processes may coordinate payloads across rounds and recipients and choose their next states. Their choices override sender-side crash and omission settings. The receive mask still applies.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L53)

```lean
/-- Preselected (possibly coordinated) adversary actions for a fixed Byzantine process set.
A Byzantine process may emit arbitrary `M`-valued claimed sends (or silence) per round
and per recipient, and adopt an arbitrary next state at each round transition. Actual
directed edges and sender identity remain enforced by the round semantics. -/
structure Byzantine (n : Nat) (S M : Type) where
  isByzantine : Fin n → Bool
  claimedSend : Nat → Fin n → Fin n → Option M
  nextState : Nat → Fin n → S → (Fin n → Option M) → S
```

#### run_reliable

With all ports open and no crashes or Byzantine processes, the two evaluators agree on the configuration at every round boundary.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L375)

```lean
theorem run_reliable {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) :
    run p input Schedule.reliable Byzantine.none t = Synchronous.run p input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [run, ih, round_reliable]
```

#### run_linkLoss

With faults only at delivery, the boundary sequence is the existing omission run for that same mask.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L407)

```lean
theorem run_linkLoss {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) (t : Nat) :
    run p input (Schedule.linkLoss mask) Byzantine.none t = Omission.run p input mask t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [run, ih, round_linkLoss, Omission.run]
```

#### run_omission

With send and receive omission as the only faults, a slot reaches the inbox exactly when both masks allow it. The boundaries then agree with the single-mask evaluator, even though the emission counts can differ.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L466)

```lean
theorem run_omission {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sendMask receiveMask : Mask n) (t : Nat) :
    run p input (Schedule.omission sendMask receiveMask) Byzantine.none t =
      Omission.run p input (fun r a b => sendMask r a b && receiveMask r a b) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [run, ih, round_omission, Omission.run]
```

#### delivered_le_emitted

Over the first t rounds, every delivered payload occupied an emitted slot. The companion bound says emissions are at most attempts. The round count is t in each case.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L331)

```lean
theorem delivered_le_emitted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M) (t : Nat) :
    delivered p input sched byz t ≤ emitted p input sched byz t := by
  induction t with
  | zero => simp [delivered, emitted]
  | succ t ih =>
    exact Nat.add_le_add ih (roundDelivered_le_roundEmitted p sched byz t _)
```

#### crashOnly_finalRound_selected_emit

An allowed port carries its prescribed old-state message if there is an edge and that message is present. The complementary proof shows that omitted ports in this final round send nothing.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L527)

```lean
theorem crashOnly_finalRound_selected_emit {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (crashAt : Fin n → Option Nat) (crashSend : Fin n → Fin n → Bool)
    (c : Nat) (s : Fin n → S) (u v : Fin n)
    (hcrash : crashAt u = some c) (hsel : crashSend u v = true) :
    emit p (Schedule.crashOnly crashAt crashSend) Byzantine.none c s u v =
      Synchronous.delivery p s u v := by
  have hnotlt : ¬ c < c := Nat.lt_irrefl c
  simp [emit, Schedule.crashOnly, Byzantine.none, sendGate, crashAllowsSend,
    Omission.allOpen, hcrash, hnotlt, hsel, Synchronous.delivery]
```

#### emit_after_crash

Once a process under the crash rules has completed its final sending round, later rounds have no emissions from it.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L477)

```lean
theorem emit_after_crash {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t c : Nat) (s : Fin n → S) (u v : Fin n)
    (hhonest : byz.isByzantine u = false)
    (hcrash : sched.crashAt u = some c) (hlt : c < t) :
    emit p sched byz t s u v = none := by
  have hnotlt : ¬ t < c := fun h => Nat.lt_irrefl c (Nat.lt_trans hlt h)
  have hne : ¬ t = c := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  cases he : p.edge u v <;>
    simp [emit, sendGate, crashAllowsSend, he, hhonest, hcrash, hnotlt, hne]
```

#### run_frozen_after_crash

The process stops updating in its final sending round. Every later boundary retains its state from the start of that round, regardless of arrivals on incoming ports.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L496)

```lean
theorem run_frozen_after_crash {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (sched : Schedule n) (byz : Byzantine n S M)
    (c t : Nat) (v : Fin n)
    (hhonest : byz.isByzantine v = false)
    (hcrash : sched.crashAt v = some c) (hle : c ≤ t) :
    run p input sched byz t v = run p input sched byz c v := by
  induction hle with
  | refl => rfl
  | @step m hle' ih =>
    change step p sched byz m (run p input sched byz m) v = run p input sched byz c v
    rw [step_frozen_of_crash p sched byz m c _ v hhonest hcrash hle']
    exact ih
```

#### honest_delivery_some

A delivered slot from an honest sender establishes an actual directed edge and the original send result at the sender’s current state. Earlier Byzantine messages may have changed that state through prior rounds.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L563)

```lean
theorem honest_delivery_some {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n) (m : M)
    (hhonest : byz.isByzantine u = false)
    (h : delivery p sched byz t s u v = some m) :
    p.edge u v = true ∧ p.send u (s u) v = some m :=
  honest_emit_some p sched byz t s u v m hhonest
    (delivery_some_implies_emit_some p sched byz t s u v m h)
```

#### byzantine_delivery_eq

On each open actual edge from a designated process, its chosen payload is delivered in that process’s inbox slot at the recipient. Separate choices for two recipients can give different values.

[Lean source](../DistributedAlgorithms/SynchronousFaults.lean#L572)

```lean
theorem byzantine_delivery_eq {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (sched : Schedule n) (byz : Byzantine n S M)
    (t : Nat) (s : Fin n → S) (u v : Fin n)
    (hbyz : byz.isByzantine u = true) (hedge : p.edge u v = true)
    (hrecv : sched.receiveOpen t u v = true) :
    delivery p sched byz t s u v = byz.claimedSend t u v := by
  simp [delivery, emit, hbyz, hedge, hrecv]
```

<a id="synchronous-io"></a>

## §§2.3–2.5 · inputs, outputs and execution correspondence · How do start states and rounds determine the observed execution?

In §2.3, initial input is encoded in the start state and output variables keep their first write. The initial-input specialization and output register model these conventions. The round-input extension also accepts one local sample in each round. Its fixed-schedule encoding preserves the legal execution and its observations. The directed-path example checks that a message advances at most one edge in a round.

#### Protocol

A process starts with its own initial input. In round t it consumes its local sample before sending, then updates from the resulting sender-indexed inbox. Boundary observations can be empty.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L5)

```lean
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
```

#### initialOnly_run

With the unit round input and identity preparation, runs agree at every boundary with the original reliable synchronous evaluator. Initial inputs determine the start states.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L236)

```lean
theorem initialOnly_run (p : Synchronous.Protocol n I S M)
    (observe : Fin n → S → Option O) (input : Fin n → I) (t : Nat) :
    run (initialOnly p observe) input (fun _ _ => ()) t = Synchronous.run p input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, Synchronous.run_succ, ih]
    rfl
```

#### isLegalHistory_iff_eq_run

The initial states and every local round step uniquely determine the whole indexed sequence of boundary configurations. The delivered messages of a round are determined by that round’s input samples and starting configuration.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L206)

```lean
theorem isLegalHistory_iff_eq_run {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (hist : Nat → Fin n → S) :
    IsLegalHistory p input sched hist ↔ hist = run p input sched := by
  constructor
  · exact isLegalHistory_eq_run
  · intro h
    rw [h]
    exact run_isLegalHistory p input sched
```

#### run_eq_of_schedule_prefix

Agreement of the schedules on all rounds strictly before t suffices for equality of every process state at boundary t. Round t first affects boundary t + 1.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L215)

```lean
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
```

#### encode_run

Each process stores its own stream and a clock that counts completed rounds. Its simulated state agrees with the direct state at every boundary. Sends and updates both sample the input at the old clock.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L138)

```lean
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
```

#### encode_outputPrefix

Both representations give the same local list of optional boundary observations. The list starts at boundary 0 and excludes the upper bound. An empty observation retains its slot.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L176)

```lean
theorem encode_outputPrefix {n : Nat} {I X S M O : Type} (p : Protocol n I X S M O)
    (input : Fin n → I) (sched : Schedule n X) (t : Nat) (v : Fin n) :
    encodedOutputPrefix p input sched t v = outputPrefix p input sched t v := by
  simp [encodedOutputPrefix, outputPrefix, encode_output]
```

#### latchOutputs_step

The wrapper uses the initial observation at boundary zero. At each next boundary it keeps a previous value or records the current proposal. The wrapped state follows the original state transition.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L274)

```lean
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
```

#### latchOutputs_persists

Once the register contains a value, it returns that value at every later boundary. The controls distinguish the first proposal, a conflicting later proposal and a round without a proposal.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L285)

```lean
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
```

<a id="synchronous-execution-views"></a>

## §§2.4–2.6 · Executions, local views and cost · What can a process infer from its local execution?

A finite view through boundary t records the initial local states and the inboxes of rounds 0 through t − 1. On a directed path, the last process sees identical views through the first round in a seeded run and a silent run, yet receives the seed in the second round of the seeded run. A distant initial state can already differ. For a cost comparison, start with the first process informed, then add a fourth informed process with an edge to the first. In both runs the last process first learns at boundary two. The first two rounds carry three messages with one seed and five with two seeds. The controls count transmissions on individual directed edges and distinguish the completion boundary from later traffic. A payload’s bit length is a separate measure that requires an encoding.

#### Trace

Round t starts in boundary t. Its slots record directed deliveries before the update to boundary t + 1.

[Lean source](../DistributedAlgorithms/SynchronousExecution.lean#L7)

```lean
/-- Round t uses boundary t and delivers its slots before boundary t + 1. -/
structure Trace (n : Nat) (S M : Type) where
  boundary : Nat → Fin n → S
  slot : Nat → Fin n → Fin n → Option M
```

#### Legal

Initial inputs fix boundary zero. Each slot follows the sender state and directed edge, and each next state follows the receiver state and inbox.

[Lean source](../DistributedAlgorithms/SynchronousExecution.lean#L19)

```lean
structure Legal (p : Protocol n I S M) (input : Fin n → I) (e : Trace n S M) : Prop where
  initial : e.boundary 0 = fun v => p.init v (input v)
  delivers : ∀ t u v, e.slot t u v = delivery p (e.boundary t) u v
  updates : ∀ t v, e.boundary (t + 1) v = p.update v (e.boundary t v) (e.inbox t v)
```

#### legal_boundary_eq

Induct over round boundaries. At each step the legal message slots give the same inboxes as the evaluator, so the updates agree.

[Lean source](../DistributedAlgorithms/SynchronousExecution.lean#L27)

```lean
theorem legal_boundary_eq {p : Protocol n I S M} {input : Fin n → I} {e : Trace n S M}
    (h : Legal p input e) (t : Nat) : e.boundary t = run p input t := by
  induction t with
  | zero => exact h.initial
  | succ t ih =>
    funext v
    rw [h.updates, run_succ]
    have inbox : e.inbox t v = fun u => delivery p (run p input t) u v := by
      funext u
      change e.slot t u v = _
      rw [h.delivers, ih]
    rw [inbox, ih]
    rfl
```

#### legal_slot_eq

The sender state at the beginning of a round fixes its outgoing slot on each reliable directed edge.

[Lean source](../DistributedAlgorithms/SynchronousExecution.lean#L41)

```lean
theorem legal_slot_eq {p : Protocol n I S M} {input : Fin n → I} {e : Trace n S M}
    (h : Legal p input e) (t : Nat) (u v : Fin n) : e.slot t u v = (trace p input).slot t u v := by
  rw [h.delivers, legal_boundary_eq h t]
  rfl
```

#### boundary_eq

For each process in the selected group, the same starting state and inboxes before the chosen boundary give equal states at every boundary up to and including it.

[Lean source](../DistributedAlgorithms/SynchronousExecution.lean#L52)

```lean
theorem ViewEq.boundary_eq {p : Protocol n I S M} {x y : Fin n → I}
    {group : Fin n → Prop} {a b : Trace n S M} {endRound : Nat}
    (h : ViewEq group a b endRound) (ha : Legal p x a) (hb : Legal p y b)
    (t : Nat) (ht : t ≤ endRound) (v : Fin n) (hv : group v) :
    a.boundary t v = b.boundary t v := by
  induction t with
  | zero => exact h.1 v hv
  | succ t ih =>
    rw [ha.updates, hb.updates, ih (Nat.le_of_succ_le ht), h.2 t (Nat.lt_of_succ_le ht) v hv]
```

#### outgoing_eq

A group member with the same state at the last boundary sends the same messages in the following round, even when its inbox for that round can differ.

[Lean source](../DistributedAlgorithms/SynchronousExecution.lean#L62)

```lean
theorem ViewEq.outgoing_eq {p : Protocol n I S M} {x y : Fin n → I}
    {group : Fin n → Prop} {a b : Trace n S M} {endRound : Nat}
    (h : ViewEq group a b endRound) (ha : Legal p x a) (hb : Legal p y b)
    (t : Nat) (ht : t ≤ endRound) (u v : Fin n) (hu : group u) :
    a.slot t u v = b.slot t u v := by
  rw [ha.delivers, hb.delivers]
  simp only [delivery, h.boundary_eq ha hb t ht u hu]
```

#### messageCost_trace

The count of actual reliable deliveries before boundary t equals the evaluator’s message count for the first t rounds. The count gives one unit per message regardless of payload size.

[Lean source](../DistributedAlgorithms/SynchronousExecution.lean#L78)

```lean
theorem messageCost_trace (p : Protocol n I S M) (input : Fin n → I) (t : Nat) :
    messageCost (trace p input) t = messages p input t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [messageCost, messages, ih]; rfl
```

#### unique

Two different boundaries cannot both satisfy the completion predicate before any earlier boundary does. The model still defines all later rounds.

[Lean source](../DistributedAlgorithms/SynchronousExecution.lean#L89)

```lean
theorem FirstCompletion.unique {e : Trace n S M} {done : (Fin n → S) → Prop} {t u : Nat}
    (ht : FirstCompletion e done t) (hu : FirstCompletion e done u) : t = u := by
  rcases Nat.lt_trichotomy t u with h | h | h
  · exact (hu.2 t h ht.1).elim
  · exact h
  · exact (ht.2 u h hu.1).elim
```

<a id="synchronous-randomization"></a>

## §2.7 · Randomization · When can a local random choice affect a message?

A process can advertise the result of its current sample in the same round. Fixing all local tapes gives a deterministic execution, which the ordinary synchronous evaluator can replay. To make a probability claim, specify a law for the samples. The local preparation rule can turn a sample into a state-dependent choice. Independent private samples require a law that makes the samples independent. A common coin may correlate the tapes. This round trace uses reliable links. With failures, specify when the schedule is chosen and what it can observe. For [Chapter 5’s threshold example](chapter-05.en.md#network-random-coordination), the omission schedule is fixed before the uniform key is sampled.

#### RoundTrace

The trace separates boundary states, states prepared by local samples, directed deliveries and next states. On reliable links, the sent and received message assignments coincide.

[Lean source](../DistributedAlgorithms/SynchronousRandom.lean#L19)

```lean
/-- The four observable stages of a single synchronous randomized round: the boundary
configuration entering the round, the post-sample (`prepare`) configuration after consuming
that round's local random choices, the reliable directed deliveries sent from those sampled
states in the same round, and the resulting next boundary configuration. -/
structure RoundTrace (n : Nat) (S M : Type) where
  boundary : Fin n → S
  sampled : Fin n → S
  deliveries : Fin n → Fin n → Option M
  next : Fin n → S
```

#### observeRound

The tape supplies one sample per process and round. The process applies its state-dependent preparation rule before it sends. Each process then applies its deterministic update to the prepared state and inbox.

[Lean source](../DistributedAlgorithms/SynchronousRandom.lean#L29)

```lean
/-- Observe the four stages of round `t` in the actual `SynchronousIO.run` conditioned on the
realized random tape `tape`. -/
def observeRound {n : Nat} {I R S M O : Type} (p : Protocol n I R S M O)
    (input : Fin n → I) (tape : Schedule n R) (t : Nat) : RoundTrace n S M where
  boundary := run p input tape t
  sampled := prepared p (tape t) (run p input tape t)
  deliveries := delivery p (tape t) (run p input tape t)
  next := round p (tape t) (run p input tape t)
```

#### delivery_eq_of_sender_sample

When the earlier tape slices and the sender's current sample agree, this directed delivery agrees. Other current samples can differ.

[Lean source](../DistributedAlgorithms/SynchronousRandom.lean#L70)

```lean
/-- The message delivered from `sender` to `recipient` in round `t` depends only on all
earlier tape slices (`k < t`) and the current sample at `sender`, regardless of all other
nodes' current samples or any later tape slices. -/
theorem delivery_eq_of_sender_sample {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I)
    (left right : Schedule n R) (t : Nat) (sender recipient : Fin n)
    (earlier : ∀ k < t, left k = right k)
    (sameSample : left t sender = right t sender) :
    (observeRound p input left t).deliveries sender recipient =
      (observeRound p input right t).deliveries sender recipient := by
  have hsampled :
      (observeRound p input left t).sampled sender =
        (observeRound p input right t).sampled sender :=
    sampled_eq_of_node_sample p input left right t sender earlier sameSample
  change (if p.edge sender recipient then
      p.send sender ((observeRound p input left t).sampled sender) recipient
    else none) =
    (if p.edge sender recipient then
      p.send sender ((observeRound p input right t).sampled sender) recipient
    else none)
  rw [hsampled]
```

#### observeRound_eq_of_tape_prefix

Agreement on every sample through this round fixes the complete round trace. The remaining tape has no effect on these observations.

[Lean source](../DistributedAlgorithms/SynchronousRandom.lean#L92)

```lean
/-- All four stages of `observeRound` at round `t` depend only on the tape prefix through
round `t` inclusive. -/
theorem observeRound_eq_of_tape_prefix {n : Nat} {I R S M O : Type}
    (p : Protocol n I R S M O) (input : Fin n → I)
    (left right : Schedule n R) (t : Nat)
    (agree : ∀ k ≤ t, left k = right k) :
    observeRound p input left t = observeRound p input right t := by
  have hboundary : run p input left t = run p input right t :=
    run_eq_of_schedule_prefix p input left right t (fun k hk => agree k (Nat.le_of_lt hk))
  have hcurr : left t = right t := agree t (Nat.le_refl t)
  unfold observeRound
  rw [hboundary, hcurr]
```

#### encode_run

Each process stores its own stream and a clock that counts completed rounds. Its simulated state agrees with the direct state at every boundary. Sends and updates both sample the input at the old clock.

[Lean source](../DistributedAlgorithms/SynchronousIO.lean#L138)

```lean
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
```

## Supporting definitions and lemmas
