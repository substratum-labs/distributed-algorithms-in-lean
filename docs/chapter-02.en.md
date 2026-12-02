# Chapter 2 · A network running in rounds

[Book outline](README.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Separate sending, delivery and state updates, then define the cost of a round.

<a href="https://github.com/substratum-labs/distributed-algorithms-in-lean/archive/refs/heads/main.zip"><img src="stars.svg" alt="Download the interactive proof atlas" width="180"></a>

This chapter contributes 28 declarations to the shared atlas. [Open the downloaded reader](README.en.md#interactive)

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

## Supporting definitions and lemmas
