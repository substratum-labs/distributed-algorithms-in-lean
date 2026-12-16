# Chapter 5 · When messages can be lost

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

A sender cannot tell whether its last message arrived.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/5"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 107 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[5.1 · Two-process coordination](#section-5-1) · [5.1 · Arbitrary finite networks](#section-5-2) · [5.2.1 · Fixed worlds and random tapes](#section-5-3) · [5.2.2 · A finite private threshold for two processes](#section-5-4) · [5.2.2 · A private threshold on a complete network](#section-5-5) · [5.2.2 · Signal and private threshold on a directed network](#section-5-6) · [5.2.2 · A continuous private threshold](#section-5-7) · [5.2.3 · A finite-coin disagreement lower bound](#section-5-8) · [5.2.3 · The safety–liveness tradeoff over probability spaces](#section-5-9) · [5.2.3 · Causal clipping and absence of a signal](#section-5-10) · [5.2.3 · The information-level probability bound](#section-5-11) · [5.3 · Bibliographic notes](#section-5-12) · [5.4 · Exercises](#section-5-13)

<a id="section-5-1"></a>

## 5.1 · Two-process coordination

On the fully reliable run with both inputs one, both nodes must eventually decide one. The proof takes a finite cutoff from this run and removes permitted deliveries one slot at a time. The sender sees the same local history after each removal. Agreement and termination on the changed run then force the other decision, possibly later. Once all links are blocked, changing a remote input is invisible locally. A mixed-input run connects the all-one and all-zero cases and contradicts zero validity. The theorem covers two deterministic nodes and arbitrary receive omissions. The sender has no delivery confirmation. [Lynch, MIT lecture 4](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/c7d84af00dee6d548c959b4dfc418614_MIT6_852JF09_lec04.pdf#page=5) [Read the proof](chapter-05.en.md#coordination). Randomized protocols are outside this result.

<a id="section-5-2"></a>

## 5.1 · Arbitrary finite networks

For any graph with two distinct nodes a and b, retain all slots before round h and close those after it. First keep only deliveries to a in round h; then close those too, preserving b. Common old configurations determine sends, and all later inboxes are empty. Termination on each changed run and cross-time agreement transfer decisions without a shared deadline. Total blocking connects all-one, mixed and all-zero inputs. A singleton can decide its own input immediately. This is the project’s general-edge derivation of the finite-network impossibility, alongside the original two-node proof. [Read the extension](chapter-05.en.md#network-coordination).

<a id="section-5-3"></a>

## 5.2.1 · Fixed worlds and random tapes

A world fixes the Boolean inputs and permitted deliveries before the tape is sampled. The tape selects a protocol and an output map. Each process votes from its own state at the common horizon. For the information-level bound, the protocols selected by all tapes share one directed topology. The probability-space model assumes measurability of each local true-vote event. Unanimous true output is the intersection of these events. Disagreement means at least one true and at least one false vote. All-zero validity forbids a true vote on every tape in a world without a true input. The stronger zero-input veto forbids every true vote as soon as one input is false. The paper encodes the inputs as signals received in its initial round on an undirected network. Its fixed delivery patterns and the Lean fixed-world bounds exclude a schedule chosen using the sampled tape. [Varghese–Lynch, §2](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf#page=3) · [Probability model](#coordination-probability).

<a id="section-5-4"></a>

## 5.2.2 · A finite private threshold for two processes

Two processes have private bits and decide after r ≥ 1 rounds. The root samples a uniform key from 1 to r. Its peer can learn the key only from a message. For a fixed omission mask disagreement has probability at most 1/r. With both inputs one, delivering all but the last round reliably and then delivering in only one direction attains equality. A mask that observes the key changes the experiment. This finite-uniform Boolean-input companion specializes the threshold method to two nodes. The paper uses input signals and a continuous threshold. The next route treats larger complete networks. [Varghese & Lynch, §§2, 7](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf).

<a id="section-5-5"></a>

## 5.2.2 · A private threshold on a complete network

On a complete network with n ≥ 2, each node starts with its own bit, and only the root knows the key. A received table can convey information from a third process. Tracing the evidence establishes that true levels differ by at most one. For a fixed omission mask at most one of r keys causes disagreement. Deliver all peer traffic for r−1 rounds and then deliver to only one recipient to attain the bound. This is a finite-uniform, Boolean-input companion. [Varghese & Lynch, §§2, 7](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf).

<a id="section-5-6"></a>

## 5.2.2 · Signal and private threshold on a directed network

Fix Boolean input signals, a directed topology and an omission mask before sampling the root’s cutoff uniformly from 1 through W. A process starts counting once it learns both a true signal and the root’s threshold. Each further height requires causal evidence that every other process reached the preceding height. The modified level is at most the ordinary level and at least that level minus one. Unanimous true output occurs for exactly the smaller of W and the minimum modified level many cutoffs. At most one cutoff can split the votes, so the disagreement probability is at most 1/W. With no true input every vote is false. The earlier complete-network protocol requires all inputs to be true for a true vote. The source uses a real-valued threshold. For integer levels and an integer upper endpoint W, the W unit intervals give the same vote tests as their integer right endpoints; Lean checks the discrete law here. [Varghese–Lynch, §7](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf#page=8). [Follow the signal and threshold proof](chapter-05.en.md#coordination-modified-threshold).

<a id="section-5-7"></a>

## 5.2.2 · A continuous private threshold

For any real B > 0 the root samples uniformly from (0, B]. It forwards the integer ceiling of its cutoff, which gives the same comparison against every integer level. The topology, input signals and omission schedule are fixed before sampling. With at least two processes, let m and M be the smallest and largest terminal modified levels. Every process votes true exactly when the cutoff is in (0, m], which is empty when m = 0. Under the sampling law, unanimous true output has probability min(B, m)/B. Disagreement has probability max(0, min(B, M) − m)/B and is at most 1/B because M ≤ m + 1. Without an input signal all votes are false. [Varghese–Lynch, §7](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf#page=8) · [Follow the continuous cutoff proof](chapter-05.en.md#coordination-continuous-threshold).

<a id="section-5-8"></a>

## 5.2.3 · A finite-coin disagreement lower bound

For any local protocol on n ≥ 2 nodes, use W equally likely coupled tapes and a fixed horizon r ≥ 1. Inputs and the omission mask are fixed independently of the tape. Weak all-zero validity and reliable all-one success force some fixed world to have at least W/(r+1) bad tapes in the cross-multiplied integer sense. A strong zero-input veto removes the final mixed-world error, giving W/r. The earlier threshold protocol attains 1/r in this strong-veto class. Each edit preserves one witness on the same tape; the middle world spends its disagreement count. The bounds use a fixed horizon, Boolean inputs and equally likely tapes. Varghese–Lynch §4 and Lemma 2.1 use input signals and probability differences. [Varghese–Lynch](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf#page=5). [Follow the proof from tapes to optimality](chapter-05.en.md#coordination-lower).

<a id="section-5-9"></a>

## 5.2.3 · The safety–liveness tradeoff over probability spaces

For n ≥ 2 nodes, fix the Boolean inputs and omission mask before sampling a tape. Every node emits a Boolean vote at the fixed horizon r ≥ 0, and each node’s true-vote event is measurable. Suppose that every fixed world has disagreement probability at most ε. On the reliable all-one run, unanimous true output has probability at most (r + 1)ε if all-zero inputs forbid true votes on every tape and mask. A zero-input veto on every tape and mask strengthens the bound to rε. The proof removes one delivery round at a time and compares terminal observations on the same tapes. [Follow the probability argument](chapter-05.en.md#coordination-probability). The independently published [Varghese–Lynch Theorem 6.4](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf#page=8) treats input signals and measures causal information levels. The Lean result here uses Boolean initial inputs and a bound in terms of the horizon.

<a id="section-5-10"></a>

## 5.2.3 · Causal clipping and absence of a signal

A terminal observation depends on the process's own earlier state and on deliveries along enabled open links. Trace both kinds of predecessor backwards from one target process. Keep incoming deliveries to this cone and reset all inputs outside it to false. Lean proves that the cone and the target's local state survive clipping. When the topology is fixed across tapes and the cone includes no true input, all-zero validity forces the target's true-vote probability to be zero. This is the base case of the information-level argument in [Varghese–Lynch §§5–6](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf#page=6), expressed with Boolean initial inputs. [Read the clipping proof](chapter-05.en.md#coordination-clipping).

<a id="section-5-11"></a>

## 5.2.3 · The information-level probability bound

At least two processes share a fixed directed topology across random tapes. Fix the Boolean initial inputs and omission mask before sampling a tape. A process reaches height one when a true input is in its causal past. To reach each higher height it needs causal evidence that every other process reached the preceding height. Clipping preserves the target’s information level and vote and leaves some process below the target’s level whenever that level is positive. Under all-zero validity and a uniform disagreement bound ε in every fixed world, the probability of a true vote is at most the process’s level times ε. Unanimous true output satisfies the same bound at each process, hence at the minimum level. This uses Boolean inputs and fixed worlds. [Varghese–Lynch, §§5–6](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf#page=6). [Follow the level argument](chapter-05.en.md#coordination-information-bound).

<a id="section-5-12"></a>

## 5.3 · Bibliographic notes

Lynch’s lecture gives the deterministic impossibility argument for a bidirected network. The finite-network Lean proof allows a directed topology. Varghese and Lynch’s basic bound in §6 uses the ordinary information level, and their protocol in §7 uses the modified level and a continuous cutoff. The Lean comparison proves the one-level gap and gives exact probabilities for the encoded local protocol. The paper’s separate refined comparison in §8 uses independent process randomness, a connected graph with diameter at most the round horizon, and a disagreement budget below one half. The checked comparison here is the basic bound and the protocol guarantee. [Textbook outline](https://shop.elsevier.com/books/distributed-algorithms/lynch/978-1-55860-348-6) · [Lynch lecture 4](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec04/) · [Varghese–Lynch](https://groups.csail.mit.edu/tds/papers/Lynch/ic96.pdf)

<a id="section-5-13"></a>

## 5.4 · Exercises

Standalone exercises remain deferred. The sections above link the Lean proofs and state the assumptions of the chapter’s core results.

<a id="coordination"></a>

## §5.1 · Why can two processes not reach binary agreement under arbitrary omissions?

Remove finitely many directed slots one by one, then connect inputs using locality under total blocking.

#### run

Recur with actually delivered inboxes; round indices start at zero.

[Lean source](../DistributedAlgorithms/Omission.lean#L17)

```lean
def run {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) : Nat → Fin n → S
  | 0 => fun v => p.init v (input v)
  | t + 1 => round p mask t (run p input mask t)
```

#### TwoLinks

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L6)

```lean
/-- The network contains exactly the two directed links between distinct nodes. -/
def TwoLinks {S M : Type} (p : Protocol 2 Bool S M) : Prop :=
  ∀ u v, p.edge u v = (u != v)
```

#### Solution

Decision observations are irrevocable. Agreement compares any two decision times; termination supplies an individual witness for each run and node.

[Lean source](../DistributedAlgorithms/Coordination.lean#L134)

```lean
/-- Decisions are local observations; once emitted they cannot be retracted. -/
structure Solution {S M : Type} (p : Protocol 2 Bool S M)
    (out : Fin 2 → S → Option Bool) : Prop where
  topology : TwoLinks p
  persistent : ∀ input mask v t u b, t ≤ u →
    out v (Omission.run p input mask t v) = some b →
    out v (Omission.run p input mask u v) = some b
  terminates : ∀ input mask v, ∃ t b, out v (Omission.run p input mask t v) = some b
  agreement : ∀ input mask v w t u b c,
    out v (Omission.run p input mask t v) = some b →
    out w (Omission.run p input mask u w) = some c → b = c
  zero_valid : ∀ mask v t b, out v (Omission.run p (fun _ => false) mask t v) = some b → b = false
  one_valid : ∀ v t b, out v (Omission.run p (fun _ => true) allOpen t v) = some b → b = true
```

#### cut

Cut k opens exactly the off-diagonal slots numbered below k.

[Lean source](../DistributedAlgorithms/Coordination.lean#L14)

```lean
def cut (k : Nat) : Mask 2 := fun t u v => u != v && decide (slot t u v < k)
```

#### mask_prefix

Matching masks on earlier rounds yield the same full configuration.

[Lean source](../DistributedAlgorithms/Coordination.lean#L22)

```lean
/-- Identical masks through the previous round give identical configurations. -/
theorem mask_prefix {n : Nat} {S M : Type} (p : Protocol n Bool S M) (input : Fin n → Bool)
    (a b : Mask n) (t : Nat)
    (h : ∀ r, r < t → ∀ u v, a r u v = b r u v) :
    Omission.run p input a t = Omission.run p input b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun r hr => h r (by omega))
    change Omission.round p a t (Omission.run p input a t) = Omission.round p b t (Omission.run p input b t)
    rw [prev]
    funext v
    change p.update v _ _ = p.update v _ _
    congr 1
    funext u
    simp [Omission.delivery, h t (by omega) u v]
```

#### adjacent_cut_sender

Before the edited slot both configurations agree. The sender receives the same reverse message in that round, then both inboxes are empty forever.

[Lean source](../DistributedAlgorithms/Coordination.lean#L93)

```lean
/-- Removing one slot preserves the full local history of that slot's sender. -/
theorem adjacent_cut_sender {S M : Type} (p : Protocol 2 Bool S M)
    (input : Fin 2 → Bool) (k t : Nat) :
    Omission.run p input (cut (k+1)) t (sender k) =
      Omission.run p input (cut k) t (sender k) := by
  by_cases ht : t ≤ k/2
  · have h := mask_prefix p input (cut (k+1)) (cut k) t
      (fun r hr u v => cuts_before k r (by omega) u v)
    exact congrFun h _
  · have base := mask_prefix p input (cut (k+1)) (cut k) (k/2)
      (fun r hr u v => cuts_before k r hr u v)
    have first : Omission.run p input (cut (k+1)) (k/2+1) (sender k) =
        Omission.run p input (cut k) (k/2+1) (sender k) := by
      simp only [Omission.run, Omission.round, base]
      congr 1
      funext u
      simp [Omission.delivery, cuts_sender_round]
    have later : ∀ d, Omission.run p input (cut (k+1)) (k/2+1+d) (sender k) =
        Omission.run p input (cut k) (k/2+1+d) (sender k) := by
      intro d
      induction d with
      | zero => simpa using first
      | succ d ih =>
        change p.update (sender k) (Omission.run p input (cut (k+1)) (k/2+1+d) (sender k))
          (fun u => Omission.delivery p (cut (k+1)) (k/2+1+d) (Omission.run p input (cut (k+1)) (k/2+1+d)) u (sender k)) =
          p.update (sender k) (Omission.run p input (cut k) (k/2+1+d) (sender k))
          (fun u => Omission.delivery p (cut k) (k/2+1+d) (Omission.run p input (cut k) (k/2+1+d)) u (sender k))
        rw [ih]
        congr 1
        funext u
        have h := cuts_after k (k/2+1+d) (by omega) u (sender k)
        simp [Omission.delivery, h.1, h.2]
    have h := later (t-(k/2+1))
    have : k/2+1+(t-(k/2+1)) = t := by omega
    simpa [this] using h
```

#### blocked_locality

With no deliveries, a node’s state depends only on its own input and local update rule.

[Lean source](../DistributedAlgorithms/Coordination.lean#L60)

```lean
/-- With every delivery blocked, a process depends only on its own private input. -/
theorem blocked_locality {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (a b : Fin n → Bool) (v : Fin n) (h : a v = b v) (t : Nat) :
    Omission.run p a allBlocked t v = Omission.run p b allBlocked t v := by
  induction t with
  | zero => simp [Omission.run, h]
  | succ t ih => simp [Omission.run, Omission.round, Omission.delivery, allBlocked, ih]
```

#### no_deterministic_agreement

A finite reliable prefix starts an induction on slot cutoffs, carrying eventual one-decisions without a shared deadline. Two blocked local comparisons pass through mixed inputs to contradict zero validity.

[Lean source](../DistributedAlgorithms/Coordination.lean#L148)

```lean
theorem no_deterministic_agreement {S M : Type} (p : Protocol 2 Bool S M)
    (out : Fin 2 → S → Option Bool) : ¬ Solution p out := by
  intro sol
  let ones : Fin 2 → Bool := fun _ => true
  obtain ⟨t0, b0, h0⟩ := sol.terminates ones allOpen 0
  obtain ⟨t1, b1, h1⟩ := sol.terminates ones allOpen 1
  have hb0 : b0 = true := sol.one_valid 0 t0 b0 h0
  have hb1 : b1 = true := sol.one_valid 1 t1 b1 h1
  subst b0; subst b1
  let T := max t0 t1
  -- Persistence lets the two initial witnesses share one finite cutoff. Cross-time
  -- agreement means no later part of the proof needs a common decision time.
  have d0 := sol.persistent ones allOpen 0 t0 T true (Nat.le_max_left _ _) h0
  have d1 := sol.persistent ones allOpen 1 t1 T true (Nat.le_max_right _ _) h1
  have full : Omission.run p ones (cut (2*T)) T = Omission.run p ones allOpen T := by
    rw [mask_prefix p ones (cut (2*T)) reliable T (fun r hr u v => cut_reliable_before T r hr u v)]
    exact reliable_eq_allOpen p sol.topology ones T
  have initial : ∀ v, ∃ t, out v (Omission.run p ones (cut (2*T)) t v) = some true := by
    intro v
    have hv : v = 0 ∨ v = 1 := by
      have := v.isLt
      by_cases h : v.val = 0
      · left; apply Fin.ext; simpa using h
      · right; apply Fin.ext; simp; omega
    rcases hv with rfl | rfl
    · exact ⟨T, by simpa [full] using d0⟩
    · exact ⟨T, by simpa [full] using d1⟩
  have descend : ∀ n, (∀ v, ∃ t, out v (Omission.run p ones (cut n) t v) = some true) →
      ∀ v, ∃ t, out v (Omission.run p ones (cut 0) t v) = some true := by
    intro n
    induction n with
    | zero => intro h; exact h
    | succ n ih =>
      intro h
      apply ih
      obtain ⟨t, ht⟩ := h (sender n)
      have known : out (sender n) (Omission.run p ones (cut n) t (sender n)) = some true := by
        rw [← adjacent_cut_sender p ones n t]
        exact ht
      intro v
      obtain ⟨u, b, hu⟩ := sol.terminates ones (cut n) v
      have eq : true = b := sol.agreement ones (cut n) (sender n) v t u true b known hu
      subst b
      exact ⟨u, hu⟩
  have blocked := descend (2*T) initial
  simp only [cut_zero] at blocked
  let mixed : Fin 2 → Bool := fun v => if v = 0 then true else false
  obtain ⟨t, ht⟩ := blocked 0
  have mixed0 : out 0 (Omission.run p mixed allBlocked t 0) = some true := by
    rw [← blocked_locality p ones mixed 0 (by simp [ones, mixed]) t]
    exact ht
  obtain ⟨u, b, hu⟩ := sol.terminates mixed allBlocked 1
  have eq : true = b := sol.agreement mixed allBlocked 0 1 t u true b mixed0 hu
  subst b
  have zero1 : out 1 (Omission.run p (fun _ => false) allBlocked u 1) = some true := by
    rw [← blocked_locality p mixed (fun _ => false) 1 (by simp [mixed]) u]
    exact hu
  have impossible := sol.zero_valid allBlocked 1 u true zero1
  contradiction
```

<a id="network-coordination"></a>

## §5.1 · How does the impossibility extend to finite networks?

Remove each round in two recipient batches, then connect inputs using locality under total blocking.

#### run

Recur with actually delivered inboxes; round indices start at zero.

[Lean source](../DistributedAlgorithms/Omission.lean#L17)

```lean
def run {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) : Nat → Fin n → S
  | 0 => fun v => p.init v (input v)
  | t + 1 => round p mask t (run p input mask t)
```

#### DecisionProperties

Decisions persist, terminate per execution, agree across time, and satisfy the two validity conditions.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L6)

```lean
structure DecisionProperties {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (out : Fin n → S → Option Bool) : Prop where
  persistent : ∀ input mask v t u b, t ≤ u →
    out v (Omission.run p input mask t v) = some b →
    out v (Omission.run p input mask u v) = some b
  terminates : ∀ input mask v, ∃ t b, out v (Omission.run p input mask t v) = some b
  agreement : ∀ input mask v w t u b c,
    out v (Omission.run p input mask t v) = some b →
    out w (Omission.run p input mask u w) = some c → b = c
  zero_valid : ∀ mask v t b, out v (Omission.run p (fun _ => false) mask t v) = some b → b = false
  one_valid : ∀ v t b, out v (Omission.run p (fun _ => true) allOpen t v) = some b → b = true
```

#### roundPrefix

All slots before the cutoff are open; all later slots are closed.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L22)

```lean
def roundPrefix {n : Nat} (h : Nat) : Mask n := fun t _ _ => decide (t < h)
```

#### midpoint

At the boundary only slots addressed to the witness remain open, including its self slot.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L23)

```lean
def midpoint {n : Nat} (h : Nat) (a : Fin n) : Mask n :=
  fun t _ v => decide (t < h ∨ t = h ∧ v = a)
```

#### local_history

A common prefix, matching boundary inbox and empty later inboxes preserve one local state at every time.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L26)

```lean
/-- A matching inbound boundary and empty later inboxes preserve a local history. -/
theorem local_history {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (x y : Mask n) (h : Nat) (v : Fin n)
    (before : ∀ r, r < h → ∀ u w, x r u w = y r u w)
    (boundary : ∀ u, x h u v = y h u v)
    (after : ∀ r, h < r → ∀ u, x r u v = false ∧ y r u v = false)
    (t : Nat) : Omission.run p input x t v = Omission.run p input y t v := by
  by_cases ht : t ≤ h
  · exact congrFun (Coordination.mask_prefix p input x y t (fun r hr => before r (by omega))) v
  · have base := Coordination.mask_prefix p input x y h before
    have first : Omission.run p input x (h+1) v = Omission.run p input y (h+1) v := by
      simp only [Omission.run, Omission.round, base]
      congr 1
      funext u
      simp [Omission.delivery, boundary]
    have later : ∀ d, Omission.run p input x (h+1+d) v = Omission.run p input y (h+1+d) v := by
      intro d
      induction d with
      | zero => simpa using first
      | succ d ih =>
        change p.update v (Omission.run p input x (h+1+d) v)
          (fun u => Omission.delivery p x (h+1+d) (Omission.run p input x (h+1+d)) u v) =
          p.update v (Omission.run p input y (h+1+d) v)
          (fun u => Omission.delivery p y (h+1+d) (Omission.run p input y (h+1+d)) u v)
        rw [ih]
        congr 1
        funext u
        have hh := after (h+1+d) (by omega) u
        simp [Omission.delivery, hh.1, hh.2]
    have hh := later (t-(h+1))
    have eq : h+1+(t-(h+1)) = t := by omega
    simpa [eq] using hh
```

#### first_edit

Removing other recipients preserves a throughout the run.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L59)

```lean
theorem first_edit {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (h : Nat) (a : Fin n) (t : Nat) :
    Omission.run p input (roundPrefix (h+1)) t a = Omission.run p input (midpoint h a) t a := by
  apply local_history p input _ _ h a
  · intro r hr u v; simp [roundPrefix, midpoint, hr, show r < h+1 by omega]
  · intro u; simp [roundPrefix, midpoint]
  · intro r hr u; simp [roundPrefix, midpoint, show ¬ r < h+1 by omega, show ¬ r < h by omega, show r ≠ h by omega]
```

#### second_edit

Removing the remaining slots to a preserves distinct b throughout the run.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L67)

```lean
theorem second_edit {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (h : Nat) (a b : Fin n) (hab : a ≠ b) (t : Nat) :
    Omission.run p input (midpoint h a) t b = Omission.run p input (roundPrefix h) t b := by
  apply local_history p input _ _ h b
  · intro r hr u v; simp [roundPrefix, midpoint, hr]
  · intro u; simp [roundPrefix, midpoint, Ne.symm hab]
  · intro r hr u; simp [roundPrefix, midpoint, show ¬ r < h by omega, show r ≠ h by omega]
```

#### no_agreement_of_distinct

Start from a reliable decision; alternate local equality with fresh termination and agreement, then connect inputs under total blocking. No common deadline is assumed.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L75)

```lean
theorem no_agreement_of_distinct {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (out : Fin n → S → Option Bool) (a b : Fin n) (hab : a ≠ b) : ¬ DecisionProperties p out := by
  intro sol
  let ones : Fin n → Bool := fun _ => true
  obtain ⟨T, z, hz⟩ := sol.terminates ones allOpen a
  have ztrue : z = true := sol.one_valid a T z hz
  subst z
  have full := Coordination.mask_prefix p ones (roundPrefix T) allOpen T
    (fun r hr u v => by simp [roundPrefix, allOpen, hr])
  have initial : out a (Omission.run p ones (roundPrefix T) T a) = some true := by
    simpa [full] using hz
  have descend : ∀ h, (∃ t, out a (Omission.run p ones (roundPrefix h) t a) = some true) →
      ∃ t, out a (Omission.run p ones (roundPrefix 0) t a) = some true := by
    intro h
    induction h with
    | zero => exact id
    | succ h ih =>
      rintro ⟨t, ht⟩
      have da : out a (Omission.run p ones (midpoint h a) t a) = some true := by
        rw [← first_edit p ones h a t]; exact ht
      obtain ⟨u, c, dc⟩ := sol.terminates ones (midpoint h a) b
      have hc : true = c := sol.agreement ones (midpoint h a) a b t u true c da dc
      subst c
      have db : out b (Omission.run p ones (roundPrefix h) u b) = some true := by
        rw [← second_edit p ones h a b hab u]; exact dc
      obtain ⟨v, c, dv⟩ := sol.terminates ones (roundPrefix h) a
      have hc : true = c := sol.agreement ones (roundPrefix h) b a u v true c db dv
      subst c
      exact ih ⟨v, dv⟩
  obtain ⟨t, ht⟩ := descend T ⟨T, initial⟩
  have blocked : roundPrefix (n := n) 0 = allBlocked := by funext r u v; simp [roundPrefix, allBlocked]
  rw [blocked] at ht
  let mixed : Fin n → Bool := fun v => if v = a then true else false
  have da : out a (Omission.run p mixed allBlocked t a) = some true := by
    rw [← Coordination.blocked_locality p ones mixed a (by simp [ones, mixed]) t]; exact ht
  obtain ⟨u, c, dc⟩ := sol.terminates mixed allBlocked b
  have hc : true = c := sol.agreement mixed allBlocked a b t u true c da dc
  subst c
  have dz : out b (Omission.run p (fun _ => false) allBlocked u b) = some true := by
    rw [← Coordination.blocked_locality p mixed (fun _ => false) b (by simp [mixed, Ne.symm hab]) u]; exact dc
  have := sol.zero_valid allBlocked b u true dz
  contradiction
```

#### no_agreement_of_two_le

Finite networks with at least two nodes cannot satisfy the decision properties, for any edge predicate.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L118)

```lean
theorem no_agreement_of_two_le {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (out : Fin n → S → Option Bool) (hn : 2 ≤ n) : ¬ DecisionProperties p out := by
  apply no_agreement_of_distinct p out ⟨0, by omega⟩ ⟨1, by omega⟩
  intro h
  have := congrArg Fin.val h
  simp at this
```

#### singleton_satisfies

For any edge predicate the singleton protocol satisfies the decision properties under every mask.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L141)

```lean
theorem singleton_satisfies (edge : Fin 1 → Fin 1 → Bool) :
    DecisionProperties (singletonProtocol edge) singletonOutput := by
  constructor
  · intro input mask v t u b _ ht
    simpa [singletonOutput, singleton_run] using ht
  · intro input mask v
    exact ⟨0, input v, rfl⟩
  · intro input mask v w t u b c hb hc
    have hvw : v = w := Subsingleton.elim _ _
    simp only [singletonOutput, singleton_run, Option.some.injEq] at hb hc
    rw [← hb, ← hc, hvw]
  · intro mask v t b hb
    simpa [singletonOutput, singleton_run] using hb.symm
  · intro v t b hb
    simpa [singletonOutput, singleton_run] using hb.symm
```

<a id="random-coordination"></a>

## §5.2 · two processes · Why can only one threshold cause disagreement?

With four rounds and a single missed final delivery, the levels are 3 and 4. Keys 1, 2 and 3 give joint success on all-one inputs. Only key 4 separates the decisions. Follow the proof for any positive horizon.

#### machine

Sends the local bit, level and optional key on each peer edge.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L22)

```lean
/-- The key parameter affects the root's initialization only; sends are unconditional. -/
def machine (k : Nat) : Protocol 2 Bool LocalState Packet where
  edge := fun u v => u != v
  init := fun v b => ⟨b, none, 0, if v = 0 then some k else none⟩
  send := fun _ s _ => some ⟨s.own, s.level, s.key⟩
  update := fun v s inbox =>
    match inbox (peer v) with
    | none => s
    | some p => ⟨s.own, some p.bit, max s.level (p.level + 1),
        match s.key with | some k => some k | none => p.key⟩
```

#### levels

A pair recurrence driven only by the fixed delivery mask.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L33)

```lean
/-- Key-free arithmetic simulation of the two level registers. -/
def levels (mask : Omission.Mask 2) : Nat → Nat × Nat
  | 0 => (0, 0)
  | t + 1 =>
    let p := levels mask t
    (if mask t 1 0 then max p.1 (p.2 + 1) else p.1,
     if mask t 0 1 then max p.2 (p.1 + 1) else p.2)
```

#### level_simulation

Actual omission runs agree with the arithmetic recurrence.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L41)

```lean
theorem level_simulation (k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) :
    (Omission.run (machine k) input mask t 0).level = (levels mask t).1 ∧
    (Omission.run (machine k) input mask t 1).level = (levels mask t).2 := by
  induction t with
  | zero => simp [Omission.run, machine, levels]
  | succ t ih =>
    rcases ih with ⟨h0, h1⟩
    simp only [machine, peer] at h0 h1
    cases h10 : mask t 1 0 <;> cases h01 : mask t 0 1 <;>
      simp [Omission.run, Omission.round, Omission.delivery, Synchronous.delivery,
        machine, peer, levels, h10, h01, h0, h1]
```

#### actual_level_bounds

Transfers the arithmetic bounds to the local states in the omission run.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L74)

```lean
theorem actual_level_bounds (k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) :
    (Omission.run (machine k) input mask t 0).level ≤ t ∧
    (Omission.run (machine k) input mask t 1).level ≤ t ∧
    (Omission.run (machine k) input mask t 0).level ≤
      (Omission.run (machine k) input mask t 1).level + 1 ∧
    (Omission.run (machine k) input mask t 1).level ≤
      (Omission.run (machine k) input mask t 0).level + 1 := by
  rcases level_simulation k input mask t with ⟨h0, h1⟩
  rw [h0, h1]
  exact levels_bounds mask t
```

#### level_independent

For a fixed mask, actual levels do not depend on the coin or private inputs.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L65)

```lean
theorem level_independent (k k' : Nat) (input input' : Fin 2 → Bool)
    (mask : Omission.Mask 2) (t : Nat) (v : Fin 2) :
    (Omission.run (machine k) input mask t v).level =
      (Omission.run (machine k') input' mask t v).level := by
  have hv : v = 0 ∨ v = 1 := by omega
  rcases hv with rfl | rfl
  · exact (level_simulation k input mask t).1.trans (level_simulation k' input' mask t).1.symm
  · exact (level_simulation k input mask t).2.trans (level_simulation k' input' mask t).2.symm
```

#### root_key

A received key cannot overwrite the root’s initial key.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L86)

```lean
theorem root_key (k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) : (Omission.run (machine k) input mask t 0).key = some k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [machine, peer] at ih
    cases h : mask t 1 0 <;>
      simp [Omission.run, Omission.round, Omission.delivery, Synchronous.delivery,
        machine, peer, h, ih]
```

#### observe

Before r there is no decision; after r observe the same terminal snapshot.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L113)

```lean
/-- Observe the terminal snapshot at every time after the deadline. -/
def observe (r k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) (v : Fin 2) : Option Bool :=
  if t < r then none else some (decision (Omission.run (machine k) input mask r v))
```

#### observation_irrevocable

The terminal snapshot gives the same observation at all later times.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L133)

```lean
theorem observation_irrevocable (r k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t u : Nat) (v : Fin 2) (h : r ≤ t) (h' : t ≤ u) :
    observe r k input mask t v = observe r k input mask u v := by
  simp [observe, Nat.not_lt.mpr h, Nat.not_lt.mpr (Nat.le_trans h h')]
```

#### disagreementCount

Fix the inputs and the omission pattern. Among all r equally likely thresholds count the runs whose terminal decisions differ.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L118)

```lean
/-- A finite uniform experiment, represented by the number of real runs. -/
def disagreementCount (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2) : Nat :=
  ((List.finRange r).filter fun c =>
    decision (Omission.run (machine (c.val + 1)) input mask r 0) !=
    decision (Omission.run (machine (c.val + 1)) input mask r 1)).length
```

#### jointCount

In the same uniform experiment count the terminal runs in which both nodes decide one.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L124)

```lean
def jointCount (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2) : Nat :=
  ((List.finRange r).filter fun c =>
    decision (Omission.run (machine (c.val + 1)) input mask r 0) &&
    decision (Omission.run (machine (c.val + 1)) input mask r 1)).length
```

#### positive_level_information

At a positive level the stored peer bit equals the peer’s private input, and the installed key is the one selected by the root.

[Lean source](../DistributedAlgorithms/RandomCoordinationBounds.lean#L36)

```lean
/-- A positive level witnesses both the true peer input and the installed threshold. -/
theorem positive_level_information (input : Fin 2 → Bool) (k : Nat) (mask : Omission.Mask 2)
    (t : Nat) (v : Fin 2) (pos : 0 < (Omission.run (machine k) input mask t v).level) :
    (Omission.run (machine k) input mask t v).peer = some (input (peer v)) ∧
    (Omission.run (machine k) input mask t v).key = some k := by
  obtain ⟨_,bit,key⟩ := knowledge_invariant input k mask t v
  exact ⟨by simpa [pos] using bit, by simpa [pos] using key⟩
```

#### terminal_decision_iff

For a positive threshold k, a node votes one exactly when both inputs are one and its level is at least k. The proof derives this characterization from received information.

[Lean source](../DistributedAlgorithms/RandomCoordinationBounds.lean#L44)

```lean
theorem terminal_decision_iff (input : Fin 2 → Bool) (k : Nat) (hk : 0 < k)
    (mask : Omission.Mask 2) (t : Nat) (v : Fin 2) :
    decision (Omission.run (machine k) input mask t v) = true ↔
      input 0 = true ∧ input 1 = true ∧ k ≤ (Omission.run (machine k) input mask t v).level := by
  let s := Omission.run (machine k) input mask t v
  obtain ⟨own,other,key⟩ := knowledge_invariant input k mask t v
  change s.own = input v at own
  change s.peer = (if 0<s.level then some (input (peer v)) else none) at other
  change s.key = (if v=0 ∨ 0<s.level then some k else none) at key
  change decision s = true ↔ _ ∧ _ ∧ k ≤ s.level
  by_cases pos : 0<s.level
  · have hv : v=0 ∨ v=1 := by omega
    rcases hv with h|h <;> simp [decision, own,other,key,pos,peer,h,and_assoc,and_comm]
  · have no : ¬ k ≤ s.level := by omega
    simp [decision,other,pos,no]
```

#### exact_counts

For all-one inputs and terminal levels a,b, each positive key up to min(a,b) gives joint success. Keys strictly above the lower level and at most the higher level give disagreement. With a zero input both counts vanish.

[Lean source](../DistributedAlgorithms/RandomCoordinationBounds.lean#L111)

```lean
/-- Exact counts in a uniform experiment. The same loss mask is used in every
coin run. The minimum level counts successful keys; their gap counts disagreements. -/
theorem exact_counts (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2) :
    let a := (levels mask r).1
    let b := (levels mask r).2
    jointCount r input mask = (if input 0 && input 1 then min a b else 0) ∧
    disagreementCount r input mask = (if input 0 && input 1 then max a b - min a b else 0) := by
  let a := (levels mask r).1
  let b := (levels mask r).2
  have ⟨ha,hb,_,_⟩ := levels_bounds mask r
  change a ≤ r at ha
  change b ≤ r at hb
  by_cases yes : input 0 = true ∧ input 1 = true
  · obtain ⟨v0,v1⟩ := yes
    have votes (i : Fin r) :
        decision (Omission.run (machine (i.val+1)) input mask r 0) = decide (i.val < a) ∧
        decision (Omission.run (machine (i.val+1)) input mask r 1) = decide (i.val < b) := by
      constructor <;> rw [actual_vote _ _ (by omega)] <;> simp [v0,v1,a,b,Nat.lt_iff_add_one_le]
    have joint (i : Fin r) : (decision (Omission.run (machine (i.val+1)) input mask r 0) &&
        decision (Omission.run (machine (i.val+1)) input mask r 1)) = decide (i.val < min a b) := by
      rw [(votes i).1,(votes i).2]; simp [Nat.lt_min]
    have gap (i : Fin r) : (decision (Omission.run (machine (i.val+1)) input mask r 0) !=
        decision (Omission.run (machine (i.val+1)) input mask r 1)) =
        decide (min a b ≤ i.val ∧ i.val < max a b) := by
      rw [(votes i).1,(votes i).2]
      by_cases x : i.val < a <;> by_cases y : i.val < b <;> simp [x,y] <;> omega
    simp only [jointCount,disagreementCount,joint,gap,v0,v1,Bool.and_self,ite_true]
    exact ⟨count_below (by omega), count_interval (by omega) (by omega)⟩
  · have no (i : Fin r) (v : Fin 2) :
        decision (Omission.run (machine (i.val+1)) input mask r v) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have ⟨x,y,_⟩ := (terminal_decision_iff input _ (by omega) mask r v).mp h
      exact yes ⟨x,y⟩
    have hb : (input 0 && input 1) = false := by simpa using yes
    simp [jointCount,disagreementCount,hb,no,List.filter_eq_nil_iff.mpr]
```

#### zero_input_veto

If either input is zero, neither node can confirm two one bits. Both terminal observations are zero, even under omissions.

[Lean source](../DistributedAlgorithms/RandomCoordinationBounds.lean#L197)

```lean
/-- A zero private input prevents every node from deciding one, for every coin. -/
theorem zero_input_veto (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (coin : Fin r) (v w : Fin 2) (hz : input w = false) :
    observe r (coin.val+1) input mask r v = some false := by
  have hnot : decision (Omission.run (machine (coin.val+1)) input mask r v) ≠ true := by
    intro yes
    obtain ⟨i,j,_⟩ := (terminal_decision_iff input _ (by omega) mask r v).mp yes
    have hw : w=0 ∨ w=1 := by omega
    rcases hw with rfl|rfl <;> simp_all
  simp [observe,Bool.eq_false_iff.mpr hnot]
```

#### reliable_joint_success

With both inputs one and full delivery, both levels reach r in r rounds. Every possible key yields joint success.

[Lean source](../DistributedAlgorithms/RandomCoordinationBounds.lean#L164)

```lean
theorem reliable_joint_success (r : Nat) (coin : Fin r) (v : Fin 2) :
    decision (Omission.run (machine (coin.val+1)) (fun _ => true) Omission.allOpen r v) = true := by
  have full := full_levels Omission.allOpen r (fun _ _ => ⟨rfl,rfl⟩)
  rw [actual_vote _ _ (by omega)]
  simp [full, Nat.succ_le_of_lt coin.isLt]
```

#### disagreement_probability_le

The true levels differ by at most one, so at most one of the r equally likely keys causes disagreement under the fixed mask. The bound is the rational number 1/r.

[Lean source](../DistributedAlgorithms/RandomCoordinationBounds.lean#L187)

```lean
theorem disagreement_probability_le (r : Nat) (hr : 0 < r) (input : Fin 2 → Bool)
    (mask : Omission.Mask 2) : disagreementProbability r hr input mask ≤ 1 / (r : Rat) := by
  apply Rat.mul_le_mul_of_nonneg_right
  · exact Rat.natCast_le_natCast.mpr (disagreement_count_le_one r input mask)
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hr))
```

#### lastOneWay

Deliver everything for r−1 rounds and in the final round deliver only to node 1. This schedule is fixed before sampling the key.

[Lean source](../DistributedAlgorithms/RandomCoordinationBounds.lean#L170)

```lean
/-- All peer slots are open up to the final round, which delivers only to node 1. -/
def lastOneWay (r : Nat) : Omission.Mask 2 :=
  fun t u v => decide (t+1 < r ∨ (t+1 = r ∧ u = 0 ∧ v = 1))
```

#### tight_disagreement_probability

The two levels end at r−1 and r. For all-one inputs exactly key r makes the decisions differ.

[Lean source](../DistributedAlgorithms/RandomCoordinationBounds.lean#L193)

```lean
theorem tight_disagreement_probability (r : Nat) (hr : 0 < r) :
    disagreementProbability r hr (fun _ => true) (lastOneWay r) = 1 / (r : Rat) := by
  simp [disagreementProbability,tight_disagreement_count r hr]
```

<a id="network-random-coordination"></a>

## §5.2 · complete networks · Why does the same probability bound hold with many receivers?

With three nodes, hearing one peer need not advance the receiver: its table may still be missing the third bit. Follow the evidence until every input is known, then count the keys between the lowest and highest levels.

#### machine

Initialize only the local input and send the local table through the omission model.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L45)

```lean
def machine (n k : Nat) : Protocol n Bool (LocalState n) (LocalState n) where
  edge := fun u v => u != v
  init := fun v b => ⟨fun j => if j = v then ⟨1, b⟩ else ⟨0, false⟩,
    0, if v.val = 0 then some k else none⟩
  send := fun _ s _ => some s
  update := fun v s inbox =>
    let table := aggregate v s inbox
    let level := max s.level (remoteMinimum v table)
    ⟨fun j => if j = v then ⟨level + 1, (s.table v).bit⟩ else table j,
      level, receiveKey v s inbox⟩
```

#### aggregate

Keep the maximum observed height and its accompanying bit, with a deterministic tie rule.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L23)

```lean
def aggregate {n : Nat} (v : Fin n) (s : LocalState n)
    (inbox : Fin n → Option (LocalState n)) (subject : Fin n) : Evidence :=
  (List.finRange n).foldl (fun acc sender =>
    if sender = v then acc else
      match inbox sender with
      | none => acc
      | some p => best acc (p.table subject)) (s.table subject)
```

#### remoteMinimum

Unknown entries have height zero. The lowest height among all peer entries determines how far this round can advance the node.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L40)

```lean
/-- Minimum height known for any other process. Unknown evidence contributes zero.
The empty peer set also contributes zero. -/
def remoteMinimum {n : Nat} (v : Fin n) (table : Fin n → Evidence) : Nat :=
  (((List.finRange n).filter (fun j => j != v)).map (fun j => (table j).height)).min?.getD 0
```

#### own_bit

The local own bit remains the actual input.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L61)

```lean
theorem own_bit (n k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) :
    ((Omission.run (machine n k) input mask t v).table v).bit = input v := by
  induction t with
  | zero => simp [Omission.run, machine]
  | succ t ih =>
    simpa [Omission.run, Omission.round, machine] using ih
```

#### own_height

The own table entry encodes the current level plus one.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L69)

```lean
theorem own_height (n k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) :
    ((Omission.run (machine n k) input mask t v).table v).height =
      (Omission.run (machine n k) input mask t v).level + 1 := by
  cases t with
  | zero => simp [Omission.run, machine]
  | succ t => simp [Omission.run, Omission.round, machine]
```

#### level_monotone_step

Each local step retains or increases its level.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L77)

```lean
theorem level_monotone_step (n k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) :
    (Omission.run (machine n k) input mask t v).level ≤
      (Omission.run (machine n k) input mask (t+1) v).level := by
  exact level_step_monotone k v _ _
```

#### decision

A one decision checks local evidence, key, and threshold.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L83)

```lean
def decision {n : Nat} (s : LocalState n) : Bool :=
  (List.finRange n).all (fun v => (s.table v).height > 0 && (s.table v).bit) &&
    match s.key with
    | none => false
    | some k => decide (k ≤ s.level)
```

#### observe

Observation after the deadline reads the same terminal state.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L89)

```lean
def observe {n : Nat} (r k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) : Option Bool :=
  if t < r then none else some (decision (Omission.run (machine n k) input mask r v))
```

#### observation_irrevocable

After the deadline the snapshot does not change.

[Lean source](../DistributedAlgorithms/NetworkRandomCoordination.lean#L93)

```lean
theorem observation_irrevocable {n : Nat} (r k : Nat) (input : Fin n → Bool)
    (mask : Omission.Mask n) (t u : Nat) (v : Fin n) (h : r ≤ t) (h' : t ≤ u) :
    observe r k input mask t v = observe r k input mask u v := by
  simp [observe, Nat.not_lt.mpr h, Nat.not_lt.mpr (Nat.le_trans h h')]
```

#### table_height_upper

A table entry for a subject is bounded by that subject’s actual level plus one. The bound survives further relays.

[Lean source](../DistributedAlgorithms/NetworkRandomLevels.lean#L103)

```lean
theorem table_height_upper {n} (k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v j : Fin n) : ((states k input mask t v).table j).height ≤ (states k input mask t j).level+1 := by
  induction t generalizing v j with
  | zero => by_cases eq : j=v <;> simp [states,Omission.run,machine,eq]
  | succ t ih =>
    by_cases eq : j=v
    · subst j; exact Nat.le_of_eq (own_height n k input mask _ v)
    · have bound := aggregate_property (s := states k input mask t) (mask := mask) (t := t) (v := v) (j := j)
          (fun a => a.height ≤ (states k input mask t j).level+1) (ih v j) (fun u _ => ih u j)
      calc
        _ = (aggregate v (states k input mask t v) (heard mask t v (states k input mask t)) j).height := by
          rw [actual_next]; simp [machine,eq]
        _ ≤ _ := Nat.le_trans bound (Nat.add_le_add_right (level_monotone_step n k input mask t j) 1)
```

#### levels_spread

To advance to h, a node needs sufficiently high evidence about every other node. Actual levels never decrease, so no node can lead another by more than one.

[Lean source](../DistributedAlgorithms/NetworkRandomLevels.lean#L117)

```lean
theorem levels_spread {n} (hn : 2 ≤ n) (k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v j : Fin n) : (states k input mask t v).level ≤ (states k input mask t j).level + 1 := by
  induction t generalizing v j with
  | zero => simp [states,Omission.run,machine]
  | succ t ih =>
    by_cases eq : v=j
    · subst j; omega
    let s := states k input mask t
    let tab := aggregate v (s v) (heard mask t v s)
    have bound : (tab j).height ≤ (s j).level+1 := aggregate_property (s := s) (mask := mask) (t := t) (v := v) (j := j)
      (fun a => a.height ≤ (s j).level+1) (table_height_upper k input mask t v j) (fun u _ => table_height_upper k input mask t u j)
    have floor := (floor_spec hn v tab _).mp (Nat.le_refl _) j (Ne.symm eq)
    have step : (states k input mask (t+1) v).level = max (s v).level (remoteMinimum v tab) := by
      rw [actual_next]; rfl
    rw [step]
    exact Nat.le_trans (Nat.max_le.mpr ⟨ih v j,Nat.le_trans floor bound⟩)
      (Nat.add_le_add_right (level_monotone_step n k input mask t j) 1)
```

#### heights_independent

With a fixed mask, changing the root threshold and every private bit preserves all numerical heights and levels at each round.

[Lean source](../DistributedAlgorithms/NetworkRandomLevels.lean#L157)

```lean
/-- Erasing bits and keys leaves the same full table of heights and the same
local level, even though the machines carry different private information. -/
theorem heights_independent {n} (k q : Nat) (x y : Fin n → Bool) (m : Omission.Mask n) (t : Nat) (v : Fin n) :
    (states k x m t v).level = (states q y m t v).level ∧ ∀ j,
      ((states k x m t v).table j).height = ((states q y m t v).table j).height := by
  induction t generalizing v with
  | zero =>
    refine ⟨rfl,fun j => ?_⟩
    by_cases eq : j=v <;> simp [states,Omission.run,machine,eq]
  | succ t ih =>
    let s := states k x m t
    let z := states q y m t
    let left := aggregate v (s v) (heard m t v s)
    let right := aggregate v (z v) (heard m t v z)
    have heights (j : Fin n) : (left j).height = (right j).height := by
      apply merge_congr (List.finRange n) (takeEntry v j _) (takeEntry v j _) (fun a b => a.height = b.height) _ ((ih v).2 j)
      intro a b u eq
      have hu : ((s u).table j).height = ((z u).table j).height := (ih u).2 j
      by_cases recv : incoming m t v u
      · simp [takeEntry,heard,incoming,recv.1,recv.2,best_height,eq,hu]
      · by_cases same : u=v <;> simp [takeEntry,heard,recv,same,eq]
    have floor : remoteMinimum v left = remoteMinimum v right := by
      unfold remoteMinimum
      rw [funext heights]
    have lev : max (s v).level (remoteMinimum v left) = max (z v).level (remoteMinimum v right) :=
      by rw [floor, show (s v).level = (z v).level from (ih v).1]
    rw [actual_next,actual_next q]
    refine ⟨lev,fun j => ?_⟩
    by_cases eq : j=v
    · subst j; simpa only [machine,ite_true] using congrArg (·+1) lev
    · simpa only [machine,eq,ite_false] using heights j
```

#### accurate_run

A positive entry contains the subject’s actual bit. Positive evidence about the root comes with the true key. A positive own level requires a complete table.

[Lean source](../DistributedAlgorithms/NetworkRandomKnowledge.lean#L47)

```lean
/-- Every positive entry records its subject's actual bit. Evidence for the
root carries the true threshold. A positive own level certifies a complete table. -/
theorem accurate_run {n} (hn : 2 ≤ n) (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v : Fin n) : Accurate x k v (states k x m t v) := by
  induction t generalizing v with
  | zero =>
    constructor
    · intro j; by_cases eq : j=v <;> simp [states,Omission.run,machine,eq]
    · by_cases h : v.val=0 <;> simp [states,Omission.run,machine,h]
    · intro o ho; by_cases eq : o=v <;> simp_all [states,Omission.run,machine]
    · simp [states,Omission.run,machine]
  | succ t ih =>
    let s := states k x m t
    let box := heard m t v s
    let tab := aggregate v (s v) box
    let l := max (s v).level (remoteMinimum v tab)
    let key := receiveKey v (s v) box
    have ownBit : ((s v).table v).bit = x v := own_bit n k x m t v
    have ⟨valid,oldKey,recvKey⟩ := key_source s m t v k (fun u => (ih u).keys)
    rw [actual_next]
    constructor
    · intro j
      by_cases eq : j=v
      · subst j; simpa [machine] using (fun _ => ownBit : 0 < l+1 → ((s v).table v).bit = x v)
      · have bit := aggregate_property (s := s) (mask := m) (t := t) (v := v) (j := j)
          (fun a => 0 < a.height → a.bit = x j) ((ih v).bits j) (fun u _ => (ih u).bits j)
        simpa only [machine,eq,ite_false] using bit
    · exact valid
    · intro o ho
      by_cases eq : o=v
      · subst o
        intro _
        exact oldKey ((ih v).root v ho (by rw [show ((s v).table v).height = (s v).level+1 from own_height n k x m t v]; omega))
      · change 0 < (if o=v then _ else tab o).height → key = some k
        rw [ite_eq_right eq]
        intro pos
        apply Classical.byContradiction; intro missing
        have zero : (tab o).height = 0 := by
          apply aggregate_property (s := s) (mask := m) (t := t) (v := v) (j := o) (fun a => a.height = 0)
          · apply Classical.byContradiction; intro nz
            exact missing (oldKey ((ih v).root o ho (Nat.pos_of_ne_zero nz)))
          · intro u recv
            apply Classical.byContradiction; intro nz
            exact missing (recvKey u recv ((ih u).root o ho (Nat.pos_of_ne_zero nz)))
        omega
    · change 0 < l → ∀ j, 0 < (if j=v then Evidence.mk (l+1) ((s v).table v).bit else tab j).height
      intro pos j
      by_cases eq : j=v
      · simp [eq]
      rw [ite_eq_right eq]
      by_cases old : 0 < (s v).level
      · exact Nat.lt_of_lt_of_le ((ih v).complete old j) (aggregate_ge_old v j _ _)
      · have fresh : 1 ≤ remoteMinimum v tab := by dsimp [l] at pos; omega
        exact (floor_spec hn v tab 1).mp fresh j eq
```

#### positive_level_information

Information can travel through multiple relays. At a positive level the installed key and every recorded input agree with the initial state.

[Lean source](../DistributedAlgorithms/NetworkRandomKnowledge.lean#L102)

```lean
/-- Positive levels certify a true threshold and all private inputs, including
ones learned through multi-hop relays. -/
theorem positive_level_information {n} (hn : 2 ≤ n) (k : Nat) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v : Fin n) (pos : 0 < (states k x m t v).level) :
    (states k x m t v).key = some k ∧ ∀ j, 0 < ((states k x m t v).table j).height ∧
      ((states k x m t v).table j).bit = x j := by
  have a := accurate_run hn k x m t v
  let o : Fin n := ⟨0, by omega⟩
  exact ⟨a.root o rfl (a.complete pos o), fun j => ⟨a.complete pos j,a.bits j (a.complete pos j)⟩⟩
```

#### decision_iff

At any positive threshold the local decision is one exactly when every private input is one and this node’s level meets the threshold.

[Lean source](../DistributedAlgorithms/NetworkRandomKnowledge.lean#L112)

```lean
/-- A decision computed by the real machine reduces to a threshold comparison
only after proving completeness, true bits and true key. -/
theorem decision_iff {n} (hn : 2 ≤ n) (k : Nat) (hk : 0 < k) (x : Fin n → Bool) (m : Omission.Mask n)
    (t : Nat) (v : Fin n) :
    decision (states k x m t v) = true ↔ (∀ j, x j = true) ∧ k ≤ (states k x m t v).level := by
  let s := states k x m t v
  have a := accurate_run hn k x m t v
  constructor
  · intro yes
    obtain ⟨bits,threshold⟩ := Bool.and_eq_true_iff.mp yes
    have known (j : Fin n) := List.all_eq_true.mp bits j (List.mem_finRange j)
    have allBits (j : Fin n) : x j = true := by
      have ⟨height,bit⟩ := Bool.and_eq_true_iff.mp (known j)
      exact (a.bits j (of_decide_eq_true height)).symm.trans bit
    rcases a.keys with missing|key
    · simp [missing] at threshold
    · exact ⟨allBits,by simpa [key] using threshold⟩
  · rintro ⟨allBits,le⟩
    have pos := positive_level_information hn k x m t v (Nat.lt_of_lt_of_le hk le)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr (fun j _ => ?_),by simp [pos.1,le]⟩
    simp [(pos.2 j).1,(pos.2 j).2,allBits j]
```

#### exact_counts

With all bits one the minimum final level counts keys yielding unanimous success. A key above the minimum and at most the maximum splits the votes.

[Lean source](../DistributedAlgorithms/NetworkRandomProbability.lean#L47)

```lean
theorem exact_counts {n} (hn : 2 ≤ n) (r : Nat) (x : Fin n → Bool) (m : Omission.Mask n) :
    let f := finishLevel m r
    jointCount r x m = (if allYes x then low hn f else 0) ∧
      disagreementCount r x m = (if allYes x then high hn f - low hn f else 0) := by
  let f := finishLevel m r
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,bounds⟩ := extremes hn f
  have cap : high hn f ≤ r := hv ▸ level_le_round hn 1 (fun _ => false) m r v
  have order : low hn f ≤ high hn f := hv ▸ (bounds v).1
  by_cases yes : allYes x = true
  · have each (c : Fin r) (j : Fin n) : vote x m c j = true ↔ c.val < f j := by
      simpa [yes,f] using vote_iff hn x m c j
    have all (c : Fin r) : allYes (vote x m c) = decide (c.val < low hn f) := by
      apply Bool.eq_iff_iff.mpr
      rw [all_yes,decide_eq_true_eq]
      exact ⟨fun h => hu ▸ (each c u).mp (h u), fun h j => (each c j).mpr (Nat.lt_of_lt_of_le h (bounds j).1)⟩
    have any (c : Fin r) : someYes (vote x m c) = decide (c.val < high hn f) := by
      apply Bool.eq_iff_iff.mpr
      rw [some_yes,decide_eq_true_eq]
      constructor
      · rintro ⟨j,hit⟩; exact Nat.lt_of_lt_of_le ((each c j).mp hit) (bounds j).2
      · intro h; exact ⟨v,(each c v).mpr (hv.symm ▸ h)⟩
    have gap (c : Fin r) : (someYes (vote x m c) && !allYes (vote x m c)) =
        decide (low hn f ≤ c.val ∧ c.val < high hn f) := by
      rw [all,any]; by_cases a : c.val < low hn f <;> by_cases b : c.val < high hn f <;> simp [a,b] <;> omega
    constructor
    · simp only [jointCount,all,yes,ite_true]
      exact RandomCoordination.count_below (Nat.le_trans order cap)
    · simp only [disagreementCount,gap,yes,ite_true]
      exact RandomCoordination.count_interval order cap
  · have no (c : Fin r) (v : Fin n) : vote x m c v = false :=
      Bool.eq_false_iff.mpr (fun hit => yes ((vote_iff hn x m c v).mp hit).1)
    have empty (c : Fin r) : someYes (vote x m c) = false := by simp [someYes,funext (no c)]
    have fail (c : Fin r) : allYes (vote x m c) = false := by
      apply Bool.eq_false_iff.mpr; intro h; simpa [no] using (all_yes _).mp h u
    simp [jointCount,disagreementCount,yes,fail,empty,List.filter_eq_nil_iff.mpr]
```

#### zero_input_veto

One zero private input forces all nodes to decide zero for every mask and every sampled threshold.

[Lean source](../DistributedAlgorithms/NetworkRandomProbability.lean#L105)

```lean
theorem zero_input_veto {n r} (hn : 2 ≤ n) (x : Fin n → Bool) (m : Omission.Mask n) (c : Fin r)
    (v w : Fin n) (zero : x w = false) : vote x m c v = false := by
  apply Bool.eq_false_iff.mpr; intro yes
  have h := (all_yes x).mp ((vote_iff hn x m c v).mp yes).1 w
  simp_all
```

#### reliable_joint_success

With all inputs one and every transmission delivered, every node reaches level r in r rounds. Every key yields unanimous success.

[Lean source](../DistributedAlgorithms/NetworkRandomProbability.lean#L97)

```lean
theorem reliable_joint_success {n r} (hn : 2 ≤ n) (c : Fin r) (v : Fin n) :
    vote (fun _ => true) Omission.allOpen c v = true := by
  apply (vote_iff hn _ _ _ _).mpr
  refine ⟨(all_yes _).mpr (by simp),?_⟩
  unfold finishLevel
  rw [full_round_levels hn _ _ _ r (by simp [Omission.allOpen])]
  exact c.isLt
```

#### disagreement_probability_le

For n ≥ 2 and r ≥ 1, fix the omission mask before sampling one of r uniform keys. The gap from the lowest to the highest level is at most one, giving probability at most 1/r.

[Lean source](../DistributedAlgorithms/NetworkRandomProbability.lean#L86)

```lean
theorem disagreement_probability_le {n} (hn : 2 ≤ n) (r : Nat) (hr : 0 < r) (x : Fin n → Bool)
    (m : Omission.Mask n) : disagreementProbability r hr x m ≤ 1/(r : Rat) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,_⟩ := extremes hn (finishLevel m r)
  have near := levels_spread hn 1 (fun _ => false) m r v u
  change finishLevel m r v ≤ finishLevel m r u + 1 at near
  rw [hu,hv] at near
  have small : disagreementCount r x m ≤ 1 := by rw [(exact_counts hn r x m).2]; split <;> omega
  apply Rat.mul_le_mul_of_nonneg_right
  · exact Rat.natCast_le_natCast.mpr small
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hr))
```

#### lastTo

Deliver every peer message for r−1 rounds, then deliver only to one preselected recipient. The choice is independent of the key.

[Lean source](../DistributedAlgorithms/NetworkRandomProbability.lean#L111)

```lean
/-- In the last round only the designated recipient still hears its peers. -/
def lastTo {n} (r : Nat) (dest : Fin n) : Omission.Mask n :=
  fun t _ v => decide (t+1 < r ∨ (t+1 = r ∧ v=dest))
```

#### tight_levels

The sole recipient rises to r. Every other node stays at r−1, including when there is just one round.

[Lean source](../DistributedAlgorithms/NetworkRandomProbability.lean#L115)

```lean
theorem tight_levels {n} (hn : 2 ≤ n) (d : Nat) (dest v : Fin n) :
    finishLevel (lastTo (d+1) dest) (d+1) v = if v = dest then d+1 else d := by
  let m := lastTo (d+1) dest
  let x := fun _ : Fin n => false
  have old (j : Fin n) : (states 1 x m d j).level = d := by
    apply full_round_levels hn
    intro t ht u w _; simp [m,lastTo,show t+1 < d+1 by omega]
  change (states 1 x m (d+1) v).level = _
  by_cases eq : v=dest
  · subst v; rw [ite_eq_left rfl]
    exact level_from_all hn _ _ _ _ _ old (fun j _ => by simp [m,lastTo])
  · rw [ite_eq_right eq]
    refine Nat.le_antisymm (missed_round_bound hn _ _ _ _ _ (fun j _ => by simp [m,lastTo,eq])) ?_
    exact Nat.le_trans (Nat.le_of_eq (old v).symm) (level_monotone_step n 1 x m d v)
```

#### tight_disagreement_probability

With all bits one and a sole last-round recipient, only key r splits the votes. The probability of disagreement is exactly 1/r.

[Lean source](../DistributedAlgorithms/NetworkRandomProbability.lean#L130)

```lean
theorem tight_disagreement_probability {n} (hn : 2 ≤ n) (r : Nat) (hr : 0 < r) (dest : Fin n) :
    disagreementProbability r hr (fun _ => true) (lastTo r dest) = 1/(r : Rat) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  let f := finishLevel (lastTo (d+1) dest) (d+1)
  obtain ⟨u,ne⟩ := other_exists hn dest
  obtain ⟨⟨l,hl⟩,⟨h,hh⟩,range⟩ := extremes hn f
  have low' : f u = d := by simpa [f,ne] using tight_levels hn d dest u
  have high' : f dest = d+1 := by simpa [f] using tight_levels hn d dest dest
  have hl' : d ≤ f l := by dsimp [f]; rw [tight_levels hn]; split <;> omega
  have hh' : f h ≤ d+1 := by dsimp [f]; rw [tight_levels hn]; split <;> omega
  have lo : low hn f = d := by have := (range u).1; omega
  have hi : high hn f = d+1 := by have := (range dest).2; omega
  have hits := (exact_counts hn (d+1) (fun _ => true) (lastTo (d+1) dest)).2
  have all : allYes (fun _ : Fin n => true) = true := (all_yes _).mpr (by simp)
  change disagreementCount _ _ _ = (if allYes _ then high hn f - low hn f else 0) at hits
  simp [all,lo,hi] at hits
  simp [disagreementProbability,hits]
```

<a id="coordination-lower"></a>

## §5.2.3 · Can another fixed-round protocol reduce the worst-case disagreement probability?

Couple local observations on the same tape, then remove one delivery round at a time. Weak validity and strong veto differ at the final blocked world.

#### Experiment

One tape selects a deterministic protocol and local output functions. Each node starts from its private input; all runs are observed after the same r rounds.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L11)

```lean
/-- The tape selects a deterministic protocol and a local terminal observation.
The private input remains the input argument of `Omission.run`. -/
structure Experiment (n W : Nat) (S M : Type) where
  protocol : Fin W → Protocol n Bool S M
  output : Fin W → Fin n → S → Bool
  horizon : Nat
```

#### badCount

Hold the inputs and mask fixed. Count the actual terminal executions in which two nodes return different bits over W equally likely tapes.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L30)

```lean
def badCount (e : Experiment n W S M) (input : Fin n → Bool)
    (mask : Mask n) : Nat :=
  ((List.finRange W).filter (bad e input mask)).length
```

#### marginal_le

When a votes one, b also votes one or that very tape yields disagreement. Comparing both nodes on the same execution bounds the difference in their one-vote counts.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L46)

```lean
theorem marginal_le (e : Experiment n W S M) (input : Fin n → Bool) (mask : Mask n)
    (a b : Fin n) : voteCount e input mask a ≤ voteCount e input mask b + badCount e input mask := by
  classical
  apply count_le_add
  intro coin _ ha
  by_cases hb : vote e input mask coin b = true
  · exact Or.inl hb
  · right
    simp only [bad, decide_eq_true_eq]
    refine ⟨a,b,?_⟩
    rw [ha]
    exact Ne.symm (Bool.eq_false_iff.mpr hb ▸ Bool.false_ne_true)
```

#### cut

Keep only deliveries to a in the boundary round. Its view agrees with the longer prefix, and b’s agrees with the shorter one. Crossing this round adds at most the midpoint disagreement count.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L79)

```lean
private theorem cut (e : Experiment n W S M) (h : Nat) (a b : Fin n) (hab : a ≠ b) :
    voteCount e (fun _ => true) (roundPrefix (h+1)) a ≤
      voteCount e (fun _ => true) (roundPrefix h) b +
        badCount e (fun _ => true) (midpoint h a) := by
  have h1 : voteCount e (fun _ => true) (roundPrefix (h+1)) a =
      voteCount e (fun _ => true) (midpoint h a) a := by
    apply voteCount_eq
    intro c
    simp only [vote, first_edit]
  have h2 : voteCount e (fun _ => true) (midpoint h a) b =
      voteCount e (fun _ => true) (roundPrefix h) b := by
    apply voteCount_eq
    intro c
    simp only [vote, second_edit _ _ _ _ _ hab]
  rw [h1, ← h2]
  exact marginal_le e _ _ _ _
```

#### base_weak

Under total blocking, a node with input one cannot detect a change to a mixed input. A different node with input zero sees its all-zero local history. Weak validity can charge positive votes here only to disagreement in that mixed world.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L110)

```lean
private theorem base_weak (e : Experiment n W S M) (hn : 2 ≤ n)
    (valid : WeakValid e) (E : Nat) (bound : ∀ input mask, badCount e input mask ≤ E)
    (a : Fin n) : voteCount e (fun _ => true) (roundPrefix 0) a ≤ E := by
  classical
  obtain ⟨b, hab⟩ := other hn a
  let mixed : Fin n → Bool := fun v => if v = a then true else false
  have va : voteCount e (fun _ => true) allBlocked a = voteCount e mixed allBlocked a := by
    apply voteCount_eq
    intro c
    simp only [vote]
    rw [Coordination.blocked_locality (e.protocol c) (fun _ => true) mixed a (by simp [mixed])]
  have vb : voteCount e mixed allBlocked b = 0 := by
    have h : ∀ c, vote e mixed allBlocked c b = false := by
      intro c
      have loc := Coordination.blocked_locality (e.protocol c) mixed (fun _ => false) b
        (by simp [mixed, Ne.symm hab]) e.horizon
      unfold vote
      rw [loc]
      exact valid allBlocked c b
    simp [voteCount, h]
  rw [blocked_eq, va]
  have hm := marginal_le e mixed allBlocked a b
  rw [vb, Nat.zero_add] at hm
  exact Nat.le_trans hm (bound mixed allBlocked)
```

#### base_veto

A zero input now forbids every positive vote in the mixed world. Locality then makes the blocked base count zero.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L135)

```lean
private theorem base_veto (e : Experiment n W S M) (hn : 2 ≤ n)
    (veto : Veto e) (a : Fin n) : voteCount e (fun _ => true) (roundPrefix 0) a = 0 := by
  classical
  obtain ⟨b, hab⟩ := other hn a
  let mixed : Fin n → Bool := fun v => if v = a then true else false
  have h : ∀ c, vote e (fun _ => true) allBlocked c a = false := by
    intro c
    have loc := Coordination.blocked_locality (e.protocol c) (fun _ => true) mixed a
      (by simp [mixed]) e.horizon
    unfold vote
    rw [loc]
    exact veto mixed allBlocked c a b (by simp [mixed, Ne.symm hab])
  simp [blocked_eq, voteCount, h]
```

#### weak_fixed_world

The number of bad tapes takes integer values between zero and W, so a maximum is attained over inputs and masks. One fixed world witnesses the lower bound.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L217)

```lean
/-- A single input and mask, selected independently of the coin, witnesses the weak bound. -/
theorem weak_fixed_world (e : Experiment n W S M) (hn : 2 ≤ n)
    (valid : WeakValid e) (success : Reliable e) :
    ∃ input mask, W ≤ (e.horizon + 1) * badCount e input mask := by
  let f : (Fin n → Bool) × Mask n → Nat := fun w => badCount e w.1 w.2
  obtain ⟨world, hw⟩ := attained_max f ((fun _ => false), allBlocked) W
    (fun w => badCount_le e w.1 w.2)
  exact ⟨world.1, world.2, weak_disagreement_lower e hn valid success (f world)
    (fun input mask => hw (input, mask))⟩
```

#### weak_probability_lower

All-zero inputs must always give zero; all-one inputs with reliable delivery must give one. Some fixed input and mask make disagreement at least 1/(r+1).

[Lean source](../DistributedAlgorithms/CoordinationOptimality.lean#L20)

```lean
/-- The existential input and mask are fixed outside the uniform tape experiment. -/
theorem weak_probability_lower (e : Experiment n W S M) (hn : 2 ≤ n) (hw : 0 < W)
    (valid : WeakValid e) (success : Reliable e) :
    ∃ input mask, 1 / ((e.horizon+1 : Nat) : Rat) ≤ (badCount e input mask : Rat) / W := by
  obtain ⟨x,m,h⟩ := weak_fixed_world e hn valid success
  exact ⟨x,m,fraction_lower hw (by omega) h⟩
```

#### veto_probability_lower

If one zero input vetoes every positive vote, and reliable all-one inputs succeed, worst-case disagreement at positive horizon r is at least 1/r.

[Lean source](../DistributedAlgorithms/CoordinationOptimality.lean#L27)

```lean
theorem veto_probability_lower (e : Experiment n W S M) (hn : 2 ≤ n) (hw : 0 < W) (hr : 0 < e.horizon)
    (veto : Veto e) (success : Reliable e) :
    ∃ input mask, 1 / (e.horizon : Rat) ≤ (badCount e input mask : Rat) / W := by
  obtain ⟨x,m,h⟩ := veto_fixed_world e hn veto success
  exact ⟨x,m,fraction_lower hw hr h⟩
```

#### network_threshold_optimal

For each n ≥ 2 the complete-network threshold protocol satisfies veto and reliable success, stays below or at 1/r in every world, and reaches equality in one. Every competitor with the same horizon, finite uniform tapes and both validity conditions has a fixed world with probability at least 1/r.

[Lean source](../DistributedAlgorithms/CoordinationOptimality.lean#L60)

```lean
/-- For each fixed network size, the complete-network threshold experiment
attains 1/r, and no finite-uniform competitor with veto and reliable success
can keep disagreement strictly below it on every fixed input and mask. -/
theorem network_threshold_optimal {n r} (hn : 2 ≤ n) (hr : 0 < r) (dest : Fin n) :
    let threshold := completeThreshold n r
    (Reliable threshold ∧ Veto threshold) ∧
    (∀ x m, (badCount threshold x m : Rat) / r ≤ 1/(r : Rat)) ∧
    ((badCount threshold (fun _ => true) (NetworkRandomCoordination.lastTo r dest) : Rat) / r = 1/(r : Rat)) ∧
    ∀ {W : Nat} {S M : Type} (e : Experiment n W S M), 0 < W → e.horizon = r → Reliable e → Veto e →
      ∃ x m, 1/(r : Rat) ≤ (badCount e x m : Rat)/W := by
  refine ⟨completeThreshold_valid hn, ?_, ?_, ?_⟩
  · intro x m
    rw [completeThreshold_cost]
    exact NetworkRandomCoordination.disagreement_probability_le hn r hr x m
  · rw [completeThreshold_cost]
    exact NetworkRandomCoordination.tight_disagreement_probability hn r hr dest
  · intro W S M e hw time reliable veto
    obtain ⟨x,m,h⟩ := veto_probability_lower e hn hw (by omega) veto reliable
    exact ⟨x,m,by simpa only [time] using h⟩
```

<a id="coordination-probability"></a>

## §5.2.3 · How does reliable success constrain disagreement on arbitrary random tapes?

Fix the inputs and omission mask before sampling a tape from a probability space. Compare actual terminal vote events under the same law. One last-round edit changes the bound by at most one world's disagreement probability.

#### weak_tradeoff

For n ≥ 2 under pointwise all-zero validity, the probability of unanimous true output on the reliable all-one run is at most (r + 1) times a uniform disagreement bound. The extra term comes from the mixed-input world with all deliveries blocked.

[Lean source](../DistributedAlgorithms/CoordinationProbability.lean#L340)

```lean
/-- Fixed-world tradeoff under pointwise all-zero validity for `n ≥ 2` nodes: the
probability of unanimous `true` output on the reliable all-one run is at most
`((e.horizon + 1 : Nat) : ℝ≥0∞) * ε`. -/
theorem weak_tradeoff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε) :
    allTrueProb μ e (fun _ => true) allOpen ≤ ((e.horizon + 1 : Nat) : ℝ≥0∞) * ε := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  exact weak_tradeoff_of_distinct μ e ⟨0, by omega⟩ ⟨1, by omega⟩ h01 valid ε bound
```

#### veto_tradeoff

One zero input rules out every true vote. This makes the fully blocked base probability zero, so only the r omitted rounds contribute.

[Lean source](../DistributedAlgorithms/CoordinationProbability.lean#L354)

```lean
/-- Fixed-world tradeoff under pointwise veto validity for `n ≥ 2` nodes: the
probability of unanimous `true` output on the reliable all-one run is at most
`(e.horizon : ℝ≥0∞) * ε`. -/
theorem veto_tradeoff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (veto : Veto e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε) :
    allTrueProb μ e (fun _ => true) allOpen ≤ (e.horizon : ℝ≥0∞) * ε := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
  exact veto_tradeoff_of_distinct μ e ⟨0, by omega⟩ ⟨1, by omega⟩ h01 veto ε bound
```

<a id="coordination-clipping"></a>

## §5.2.3 · Which inputs can affect a process's terminal vote?

Trace backwards from the process through open links and local state. Clip the world to this causal cone to preserve the process's execution and vote.

#### inCone

Work backwards from one process at the horizon. Each step includes waiting at a process and following enabled open links backwards from their recipients.

[Lean source](../DistributedAlgorithms/CausalClipping.lean#L18)

```lean
/-- Backwards causal cone of `(horizon, target)` at `(time, node)`.
False beyond the horizon, contains only `target` at the horizon, and includes earlier
nodes that can reach the cone by waiting or along an enabled and open edge. -/
def inCone {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (node : Fin n) : Bool :=
  if time ≤ horizon then
    inConeAux edge mask target time (horizon - time) node
  else
    false
```

#### inCone_clipMask

Keep open slots that enter the cone. Each backward step still yields the same set of predecessors.

[Lean source](../DistributedAlgorithms/CausalClipping.lean#L111)

```lean
/-- Clipping the omission mask to the causal cone leaves the causal cone unchanged. -/
theorem inCone_clipMask {n : Nat} (edge : Fin n → Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n) (time : Nat) (node : Fin n) :
    inCone edge (clipMask edge mask horizon target) horizon target time node =
      inCone edge mask horizon target time node := by
  by_cases hle : time ≤ horizon
  · have aux : ∀ rem t u, t ≤ horizon → horizon - t = rem →
        inCone edge (clipMask edge mask horizon target) horizon target t u =
          inCone edge mask horizon target t u := by
      intro rem
      induction rem with
      | zero =>
        intro t u ht hrem
        have hEq : t = horizon := by omega
        subst hEq
        rw [inCone_horizon, inCone_horizon]
      | succ r ih =>
        intro t u _ht hrem
        have hlt : t < horizon := by omega
        have ht1 : t + 1 ≤ horizon := by omega
        have hrem1 : horizon - (t + 1) = r := by omega
        rw [inCone_step edge (clipMask edge mask horizon target) horizon target t u hlt,
            inCone_step edge mask horizon target t u hlt]
        rw [ih (t + 1) u ht1 hrem1]
        apply congrArg (fun b => inCone edge mask horizon target (t + 1) u || b)
        apply congrArg (List.any (List.finRange n))
        funext v
        rw [ih (t + 1) v ht1 hrem1]
        simp only [clipMask]
        cases edge u v <;> cases mask t u v <;>
          cases inCone edge mask horizon target (t + 1) v <;> rfl
    exact aux (horizon - time) time node hle rfl
  · have hgt : horizon < time := by omega
    rw [inCone_beyond edge (clipMask edge mask horizon target) horizon target time node hgt,
        inCone_beyond edge mask horizon target time node hgt]
```

#### run_clip

At each point in the cone, the original and clipped runs agree on the local state and every delivered inbox slot. Inputs outside the cone can be reset to false.

[Lean source](../DistributedAlgorithms/CausalClipping.lean#L175)

```lean
/-- Causal-clipping invariance at `(horizon, target)` for any Boolean-input protocol. -/
theorem run_clip {n : Nat} {S M : Type} (p : Protocol n Bool S M)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) (target : Fin n) :
    Omission.run p (clipInput p.edge mask horizon target input)
      (clipMask p.edge mask horizon target) horizon target =
    Omission.run p input mask horizon target :=
  run_clip_inCone p input mask horizon target horizon target
    (inCone_target p.edge mask horizon target)
```

#### voteProb_eq_zero_of_no_signal

With a topology fixed across tapes, the same clipping works for every tape. If no true initial input is in the cone, the clipped input is all false and all-zero validity forces the target's vote to be false.

[Lean source](../DistributedAlgorithms/CoordinationProbability.lean#L382)

```lean
/-- If no true input belongs to the target's cone, all-zero validity forces its
true-vote probability to be zero. The topology and world are fixed across tapes. -/
theorem voteProb_eq_zero_of_no_signal (μ : Measure Ω) (e : Experiment n Ω S M)
    (edge : Fin n → Fin n → Bool) (fixedEdge : ∀ ω, (e.protocol ω).edge = edge)
    (valid : WeakValid e) (input : Fin n → Bool) (mask : Mask n) (target : Fin n)
    (noSignal : ∀ source, CausalClipping.inCone edge mask e.horizon target 0 source = true →
      input source = false) :
    voteProb μ e input mask target = 0 := by
  have clipped : CausalClipping.clipInput edge mask e.horizon target input = fun _ => false := by
    funext source
    cases h : CausalClipping.inCone edge mask e.horizon target 0 source with
    | false => simp [CausalClipping.clipInput, h]
    | true => simp [CausalClipping.clipInput, h, noSignal source h]
  have events := voteEvent_clip e edge fixedEdge input mask target
  rw [clipped] at events
  have empty : voteEvent e (fun _ => false)
      (CausalClipping.clipMask edge mask e.horizon target) target = ∅ := by
    ext ω
    simp [voteEvent, valid _ ω target]
  unfold voteProb
  rw [← events, empty, measure_empty]
```

<a id="coordination-modified-threshold"></a>

## §5.2.2 · How does a private cutoff turn causal knowledge into coordinated votes?

Count how much evidence each node has learned from delivered messages, then compare each node’s local count with the same private cutoff.

#### HasModHeight

A process reaches modified height one once both a true input and the designated root reach it through time-respecting communication.

[Lean source](../DistributedAlgorithms/CoordinationThreshold.lean#L93)

```lean
/-- Recursive modified information height with designated `root`:
* Height `0` is automatic.
* Height `1` requires both some initial `true` input and `(0, root)` in the causal cone.
* Height `h + 2` requires every distinct peer `peer ≠ node` to attain modified height
  `h + 1` at some time causally reaching `(time, node)`. -/
def HasModHeight {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) : Nat → Nat → Fin n → Prop
  | 0, _, _ => True
  | 1, time, node =>
      (∃ source : Fin n, inCone edge mask time node 0 source = true ∧ input source = true) ∧
      inCone edge mask time node 0 root = true
  | h + 2, time, node =>
      ∀ peer : Fin n, peer ≠ node →
        ∃ t : Nat, inCone edge mask time node t peer = true ∧
          HasModHeight edge input mask root (h + 1) t peer
```

#### modLevel_sandwich

Changing the base condition can lower the level by at most one. Evidence that the root itself heard a true input supplies both requirements at once.

[Lean source](../DistributedAlgorithms/CoordinationThreshold.lean#L451)

```lean
/-- Combined comparison: `modLevel ≤ informationLevel ≤ modLevel + 1`. -/
theorem modLevel_sandwich {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (root : Fin n) (time : Nat) (node : Fin n) :
    modLevel edge input mask root time node ≤
        informationLevel edge input mask time node ∧
      informationLevel edge input mask time node ≤
        modLevel edge input mask root time node + 1 :=
  ⟨modLevel_le_informationLevel hn edge input mask root time node,
   informationLevel_le_modLevel_succ hn edge input mask root time node⟩
```

#### thresholdVote_iff_lt_modLevel

The local machine forwards only threshold values learned from delivered messages. The vote tests the positive cutoff against the level computed at that process.

[Lean source](../DistributedAlgorithms/CoordinationThreshold.lean#L1336)

```lean
/-- Equivalent strict-inequality form on zero-based index `c : Fin W`. -/
theorem thresholdVote_iff_lt_modLevel {n W : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat)
    (c : Fin W) (v : Fin n) :
    thresholdVote edge root input mask horizon c v = true ↔
      c.val < modLevel edge input mask root horizon v := by
  rw [thresholdVote_eq_true_iff hn]
  omega
```

#### jointSuccessCount_eq

All nodes vote true exactly for cutoffs at or below the smallest modified level.

[Lean source](../DistributedAlgorithms/CoordinationThreshold.lean#L1421)

```lean
/-- Joint success occurs on exactly `min W (minModLevel ...)` keys in `Fin W`. -/
theorem jointSuccessCount_eq {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    jointSuccessCount W edge root input mask horizon =
      min W (minModLevel edge input mask root horizon (by omega)) := by
  unfold jointSuccessCount
  have hfun :
      (fun c : Fin W => allTrueVote (thresholdVote edge root input mask horizon c)) =
      (fun c : Fin W => decide (c.val < minModLevel edge input mask root horizon (by omega))) := by
    funext c
    exact allTrueVote_thresholdVote_eq hn edge root input mask horizon c
  rw [hfun]
  exact countBelow_eq_min W (minModLevel edge input mask root horizon (by omega))
```

#### disagreementCount_le_one

The largest and smallest modified levels differ by at most one. Only a cutoff between them can split the votes.

[Lean source](../DistributedAlgorithms/CoordinationThreshold.lean#L1475)

```lean
/-- At most one key in `Fin W` can cause disagreement. -/
theorem disagreementCount_le_one {n : Nat} (hn : 2 ≤ n) (W : Nat)
    (edge : Fin n → Fin n → Bool) (root : Fin n)
    (input : Fin n → Bool) (mask : Mask n) (horizon : Nat) :
    disagreementCount W edge root input mask horizon ≤ 1 := by
  rw [disagreementCount_eq_ite hn]
  split <;> omega
```

<a id="coordination-continuous-threshold"></a>

## §5.2.2 · What happens when the private cutoff is drawn from a real interval?

The integer level comparison preserves the real cutoff’s vote. The intervals of cutoffs then determine both probabilities.

#### vote_eq_true_iff

A real cutoff in a unit interval produces the same comparison against every integer level as the ceiling of that cutoff. Only the root initially holds the encoded key.

[Lean source](../DistributedAlgorithms/CoordinationContinuous.lean#L17)

```lean
theorem vote_eq_true_iff {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ)
    (cutoff : ℝ) (p : Fin n) :
    vote edge root input mask rounds cutoff p = true ↔
      0 < cutoff ∧ cutoff ≤ (modLevel edge input mask root rounds p : ℝ) := by
  unfold vote
  by_cases h : 0 < cutoff
  · simp only [h, ite_true, true_and]
    unfold localVote
    rw [execState_key, execState_height_eq_modLevel hn]
    cases heard : inCone edge mask rounds p 0 root with
    | false =>
      rw [modLevel_eq_zero_of_no_root hn edge input mask root rounds p heard]
      simp [not_le.mpr h]
    | true =>
      simp
  · simp [h]
```

#### successEvent_eq

Every cutoff in (0, m] gives unanimous true votes, where m is the smallest modified level. This interval is empty when m is zero.

[Lean source](../DistributedAlgorithms/CoordinationContinuous.lean#L58)

```lean
theorem successEvent_eq {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) :
    successEvent edge root input mask rounds =
      Ioc 0 (minModLevel edge input mask root rounds (by omega) : ℝ) := by
  ext x
  change (∀ p, vote edge root input mask rounds x p = true) ↔ _
  simp only [vote_eq_true_iff hn, mem_Ioc]
  constructor
  · intro h
    exact h (minModNode edge input mask root rounds (by omega))
  · rintro ⟨hx, hmin⟩ p
    have hp := minModLevel_le edge input mask root rounds (by omega) p
    exact ⟨hx, hmin.trans (by exact_mod_cast hp)⟩
```

#### disagreementEvent_eq

A cutoff strictly above the smallest level and at most the largest splits the votes.

[Lean source](../DistributedAlgorithms/CoordinationContinuous.lean#L72)

```lean
theorem disagreementEvent_eq {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) :
    disagreementEvent edge root input mask rounds =
      Ioc (minModLevel edge input mask root rounds (by omega) : ℝ)
          (maxModLevel edge input mask root rounds (by omega) : ℝ) := by
  ext x
  change ((∃ p, vote edge root input mask rounds x p = true) ∧
    (∃ p, vote edge root input mask rounds x p = false)) ↔ _
  simp only [vote_eq_true_iff hn, ← Bool.not_eq_true, mem_Ioc]
  constructor
  · rintro ⟨⟨p, hpos, hp⟩, q, hq⟩
    have hlo := minModLevel_le edge input mask root rounds (by omega) q
    have hhi := le_maxModLevel edge input mask root rounds (by omega) p
    exact ⟨(show _ ≤ (_ : ℝ) by exact_mod_cast hlo).trans_lt
      (lt_of_not_ge fun h => hq ⟨hpos, h⟩), hp.trans (by exact_mod_cast hhi)⟩
  · rintro ⟨hlo, hhi⟩
    have hpos : 0 < x := (Nat.cast_nonneg _).trans_lt hlo
    exact ⟨⟨maxModNode edge input mask root rounds (by omega), hpos, hhi⟩,
      minModNode edge input mask root rounds (by omega), fun h => (not_le_of_gt hlo) h.2⟩
```

#### success_probability

Intersect the unanimity interval with the sampling range and divide its length by the sampling width.

[Lean source](../DistributedAlgorithms/CoordinationContinuous.lean#L107)

```lean
theorem success_probability {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (B : ℝ) :
    cutoffLaw B (successEvent edge root input mask rounds) =
      ENNReal.ofReal (min B (minModLevel edge input mask root rounds (by omega) : ℝ)) /
        ENNReal.ofReal B := by
  rw [successEvent_eq hn, cutoffLaw_Ioc _ _ _ le_rfl, sub_zero]
```

#### disagreement_probability_le

The spread of the levels is at most one. Even when the sampling range clips the interval, the disagreement probability is at most the reciprocal of its width.

[Lean source](../DistributedAlgorithms/CoordinationContinuous.lean#L121)

```lean
theorem disagreement_probability_le {n : ℕ} (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (root : Fin n) (input : Fin n → Bool) (mask : Mask n) (rounds : ℕ) (B : ℝ) :
    cutoffLaw B (disagreementEvent edge root input mask rounds) ≤ (ENNReal.ofReal B)⁻¹ := by
  rw [disagreement_probability hn, ENNReal.div_eq_inv_mul]
  have hcast : (maxModLevel edge input mask root rounds (by omega) : ℝ) ≤
      (minModLevel edge input mask root rounds (by omega) : ℝ) + 1 := by
    exact_mod_cast maxModLevel_le_minModLevel_succ hn edge input mask root rounds
  have hwidth : min B (maxModLevel edge input mask root rounds (by omega) : ℝ) -
      (minModLevel edge input mask root rounds (by omega) : ℝ) ≤ 1 := by
    linarith [min_le_right B (maxModLevel edge input mask root rounds (by omega) : ℝ)]
  have hmass := ENNReal.ofReal_le_ofReal hwidth
  rw [ENNReal.ofReal_one] at hmass
  calc
    _ ≤ (ENNReal.ofReal B)⁻¹ * 1 := by gcongr
    _ = _ := mul_one _
```

<a id="coordination-information-bound"></a>

## §5.2.3 · How does causal information bound unanimous success?

In a fixed omission world, clip to the target’s causal past and compare its vote probability with that of a process at a lower information level.

#### informationLevel

Reach height one by hearing a true input. Each higher height requires evidence from every other process at the preceding height.

[Lean source](../DistributedAlgorithms/CoordinationInformation.lean#L638)

```lean
/-- The information level of `(time, node)` in a fixed world `(edge, input, mask)`:
the greatest attained information height, found over the tight range `0, ..., time + 1`. -/
def informationLevel {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Bool)
    (mask : Mask n) (time : Nat) (node : Fin n) : Nat :=
  findMaxTrue (fun h => hasHeightBool edge input mask h time node) (time + 1)
```

#### exists_laggard_in_clipped

If every other process still reached the target’s positive level in the clipped world, the target would hear that evidence and reach the next level.

[Lean source](../DistributedAlgorithms/CoordinationInformation.lean#L779)

```lean
/-- Core laggard lemma: with at least two processes, if `target` has positive
information level at `horizon`, then in the world clipped to `(horizon, target)` there
exists a distinct peer `laggard ≠ target` with strictly smaller information level. -/
theorem exists_laggard_in_clipped {n : Nat} (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool) (input : Fin n → Bool) (mask : Mask n)
    (horizon : Nat) (target : Fin n)
    (hpos : 0 < informationLevel edge input mask horizon target) :
    ∃ laggard : Fin n, laggard ≠ target ∧
      informationLevel edge (clipInput edge mask horizon target input)
        (clipMask edge mask horizon target) horizon laggard <
      informationLevel edge input mask horizon target := by
  let L := informationLevel edge input mask horizon target
  let input' := clipInput edge mask horizon target input
  let mask' := clipMask edge mask horizon target
  obtain ⟨k, hLk⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  by_contra hnone
  have hall : ∀ peer : Fin n, peer ≠ target →
      HasHeight edge input' mask' (k + 1) horizon peer := by
    intro peer hne
    have hge : L ≤ informationLevel edge input' mask' horizon peer := by
      by_contra hlt
      exact hnone ⟨peer, hne, Nat.lt_of_not_ge hlt⟩
    rw [hLk] at hge
    exact (hasHeight_iff_le_informationLevel hn edge input' mask' (k + 1) horizon peer).mpr hge
  have hsucc' : HasHeight edge input' mask' (k + 2) horizon target := by
    intro peer hne
    rcases exists_attaining_inCone_of_clipped hn edge input mask horizon target peer k
      (hall peer hne) with ⟨s, hs, hhs⟩
    refine ⟨s, ?_, hhs⟩
    simp only [mask', inCone_clipMask]
    exact hs
  have hsucc : HasHeight edge input mask (k + 2) horizon target :=
    (hasHeight_clip edge input mask horizon target (k + 2)).mp hsucc'
  have hle : k + 2 ≤ L := le_informationLevel hn edge input mask hsucc
  omega
```

#### voteProb_le_informationLevel_mul

All-zero validity gives a zero-probability base case. Each induction step uses the disagreement bound in one fixed clipped world.

[Lean source](../DistributedAlgorithms/CoordinationInformation.lean#L889)

```lean
/-- Fixed-world true-vote upper bound in terms of recursive information level.
Over an arbitrary measurable tape space `(Ω, μ)` (in particular any probability space)
with a common directed topology `edge` across tapes, pointwise all-zero validity
`WeakValid e`, and a fixed-world disagreement bound `disagreementProb μ e input mask ≤ ε`
for every fixed pair `(input, mask)`, every node's true-vote measure is at most
`(informationLevel edge input mask e.horizon target : ℝ≥0∞) * ε`. -/
theorem voteProb_le_informationLevel_mul (μ : Measure Ω)
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool)
    (fixedEdge : ∀ ω, (e.protocol ω).edge = edge)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε)
    (input : Fin n → Bool) (mask : Mask n) (target : Fin n) :
    voteProb μ e input mask target ≤
      (informationLevel edge input mask e.horizon target : ℝ≥0∞) * ε := by
  suffices hmain : ∀ level : Nat, ∀ (input : Fin n → Bool) (mask : Mask n) (target : Fin n),
      informationLevel edge input mask e.horizon target ≤ level →
      voteProb μ e input mask target ≤ (level : ℝ≥0∞) * ε by
    exact hmain (informationLevel edge input mask e.horizon target) input mask target le_rfl
  intro level
  induction level with
  | zero =>
    intro input mask target hlev
    have h0 : informationLevel edge input mask e.horizon target = 0 := by omega
    have hno : ∀ source : Fin n,
        inCone edge mask e.horizon target 0 source = true → input source = false :=
      (informationLevel_eq_zero_iff hn edge input mask e.horizon target).mp h0
    rw [voteProb_eq_zero_of_no_signal μ e edge fixedEdge valid input mask target hno]
    simp
  | succ k ih =>
    intro input mask target hlev
    have hstep : ((k + 1 : Nat) : ℝ≥0∞) * ε = (k : ℝ≥0∞) * ε + ε := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    by_cases hle : informationLevel edge input mask e.horizon target ≤ k
    · calc voteProb μ e input mask target
        _ ≤ (k : ℝ≥0∞) * ε := ih input mask target hle
        _ = (k : ℝ≥0∞) * ε + 0 := (add_zero _).symm
        _ ≤ (k : ℝ≥0∞) * ε + ε := add_le_add le_rfl (by simp)
        _ = ((k + 1 : Nat) : ℝ≥0∞) * ε := hstep.symm
    · have hpos : 0 < informationLevel edge input mask e.horizon target := by omega
      rcases exists_laggard_in_clipped hn edge input mask e.horizon target hpos with
        ⟨laggard, _, hlag⟩
      have hlag_le : informationLevel edge
          (clipInput edge mask e.horizon target input)
          (clipMask edge mask e.horizon target) e.horizon laggard ≤ k := by
        omega
      have hclip_prob :
          voteProb μ e input mask target =
            voteProb μ e (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) target := by
        unfold voteProb
        rw [voteEvent_clip e edge fixedEdge input mask target]
      calc voteProb μ e input mask target
        _ = voteProb μ e (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) target := hclip_prob
        _ ≤ voteProb μ e (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) laggard +
            disagreementProb μ e (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) :=
          marginal_le μ e (clipInput edge mask e.horizon target input)
            (clipMask edge mask e.horizon target) target laggard
        _ ≤ (k : ℝ≥0∞) * ε + ε :=
          add_le_add
            (ih (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target) laggard hlag_le)
            (bound (clipInput edge mask e.horizon target input)
              (clipMask edge mask e.horizon target))
        _ = ((k + 1 : Nat) : ℝ≥0∞) * ε := hstep.symm
```

#### allTrueProb_le_minInformationLevel_mul

Unanimity implies the target’s true vote for each target, so the bound holds at a process with minimum information level.

[Lean source](../DistributedAlgorithms/CoordinationInformation.lean#L971)

```lean
/-- Fixed-world unanimous-`true` upper bound at the minimum information level across
all processes. -/
theorem allTrueProb_le_minInformationLevel_mul (μ : Measure Ω)
    (e : Experiment n Ω S M) (hn : 2 ≤ n)
    (edge : Fin n → Fin n → Bool)
    (fixedEdge : ∀ ω, (e.protocol ω).edge = edge)
    (valid : WeakValid e) (ε : ℝ≥0∞)
    (bound : ∀ input mask, disagreementProb μ e input mask ≤ ε)
    (input : Fin n → Bool) (mask : Mask n) :
    allTrueProb μ e input mask ≤
      (minInformationLevel edge input mask e.horizon (by omega) : ℝ≥0∞) * ε :=
  allTrueProb_le_informationLevel_mul μ e hn edge fixedEdge valid ε bound input mask
    (minInformationNode edge input mask e.horizon (by omega))
```

## Supporting definitions and lemmas

#### cut_reliable_before

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L129)

```lean
theorem cut_reliable_before (T t : Nat) (ht : t < T) (u v : Fin 2) :
    cut (2*T) t u v = reliable t u v := by
  simp only [cut, reliable, slot]
  split <;> simp_all <;> omega
```

#### cut_zero

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L56)

```lean
theorem cut_zero : cut 0 = allBlocked := by
  funext t u v
  simp [cut, allBlocked]
```

#### cuts_after

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L88)

```lean
theorem cuts_after (k t : Nat) (ht : k/2 < t) (u v : Fin 2) :
    cut (k+1) t u v = false ∧ cut k t u v = false := by
  simp only [cut, slot, Bool.and_eq_false_iff]
  split <;> simp_all <;> omega
```

#### cuts_before

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L70)

```lean
theorem cuts_before (k t : Nat) (ht : t < k / 2) (u v : Fin 2) :
    cut (k+1) t u v = cut k t u v := by
  simp only [cut]
  congr 1
  simp only [slot]
  split <;> simp_all <;> omega
```

#### cuts_sender_round

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L77)

```lean
theorem cuts_sender_round (k : Nat) (u : Fin 2) :
    cut (k+1) (k/2) u (sender k) = cut k (k/2) u (sender k) := by
  have hu : u = 0 ∨ u = 1 := by
    have := u.isLt
    by_cases h : u.val = 0
    · left; apply Fin.ext; simpa using h
    · right; apply Fin.ext; simp; omega
  rcases hu with rfl | rfl <;>
    by_cases hk : k % 2 = 0 <;>
    simp [cut, sender, slot, hk] <;> omega
```

#### diagonal_delivery

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L17)

```lean
theorem diagonal_delivery {S M : Type} (p : Protocol 2 Bool S M)
    (h : TwoLinks p) (m : Mask 2) (t : Nat) (s : Fin 2 → S) (v : Fin 2) :
    Omission.delivery p m t s v v = none := by
  simp [Omission.delivery, Synchronous.delivery, h v v]
```

#### reliable

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L15)

```lean
def reliable : Mask 2 := fun _ u v => u != v
```

#### reliable_eq_allOpen

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L39)

```lean
theorem reliable_eq_allOpen {S M : Type} (p : Protocol 2 Bool S M)
    (h : TwoLinks p) (input : Fin 2 → Bool) (t : Nat) :
    Omission.run p input reliable t = Omission.run p input allOpen t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Omission.round p reliable t (Omission.run p input reliable t) = Omission.round p allOpen t (Omission.run p input allOpen t)
    rw [ih]
    funext v
    change p.update v _ _ = p.update v _ _
    congr 1
    funext u
    by_cases e : u = v
    · subst u
      simp [diagonal_delivery p h]
    · simp [Omission.delivery, reliable, allOpen, e]
```

#### sender

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L68)

```lean
def sender (k : Nat) : Fin 2 := if k % 2 = 0 then 0 else 1
```

#### slot

Two-process receive-omission model; follow the source and its dependencies.

[Lean source](../DistributedAlgorithms/Coordination.lean#L10)

```lean
/-- Directed slots are ordered first by round, then 0→1 before 1→0. -/
def slot (t : Nat) (u v : Fin 2) : Nat :=
  2*t + if u = 0 ∧ v = 1 then 0 else 1
```

#### of_two_solution

The original solution retains its two-link topology obligation.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L18)

```lean
theorem of_two_solution {S M : Type} {p : Protocol 2 Bool S M} {out : Fin 2 → S → Option Bool}
    (s : Coordination.Solution p out) : DecisionProperties p out :=
  ⟨s.persistent, s.terminates, s.agreement, s.zero_valid, s.one_valid⟩
```

#### singletonOutput

Observe the retained input.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L132)

```lean
def singletonOutput (_ : Fin 1) (s : Bool) : Option Bool := some s
```

#### singletonProtocol

The node immediately outputs and retains its own input.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L125)

```lean
/-- The singleton immediately observes its own input and retains it forever. -/
def singletonProtocol (edge : Fin 1 → Fin 1 → Bool) : Protocol 1 Bool Bool Unit where
  edge := edge
  init := fun _ x => x
  send := fun _ _ _ => none
  update := fun _ x _ => x
```

#### singleton_run

The state is the private input for every mask and time.

[Lean source](../DistributedAlgorithms/NetworkCoordination.lean#L134)

```lean
theorem singleton_run (edge : Fin 1 → Fin 1 → Bool) (input : Fin 1 → Bool)
    (mask : Mask 1) (t : Nat) (v : Fin 1) :
    Omission.run (singletonProtocol edge) input mask t v = input v := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [Omission.run, Omission.round, singletonProtocol] using ih
```

#### decision

Only local fields are read by the decision.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L107)

```lean
/-- The key is compared with the local level, never with a global schedule. -/
def decision (s : LocalState) : Bool :=
  s.own && (s.peer == some true) && (match s.key with
    | none => false
    | some k => decide (k ≤ s.level))
```

#### levels_bounds

After t rounds both levels are at most t and differ by at most one.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L54)

```lean
theorem levels_bounds (mask : Omission.Mask 2) (t : Nat) :
    (levels mask t).1 ≤ t ∧ (levels mask t).2 ≤ t ∧
    (levels mask t).1 ≤ (levels mask t).2 + 1 ∧
    (levels mask t).2 ≤ (levels mask t).1 + 1 := by
  induction t with
  | zero => simp [levels]
  | succ t ih =>
    cases h10 : mask t 1 0 <;> cases h01 : mask t 0 1 <;>
      simp only [levels, h10, h01, Bool.false_eq_true, ↓reduceIte] <;>
      omega
```

#### own_input

Each local state retains its own initial bit.

[Lean source](../DistributedAlgorithms/RandomCoordination.lean#L96)

```lean
theorem own_input (k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) (v : Fin 2) : (Omission.run (machine k) input mask t v).own = input v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have hv : v = 0 ∨ v = 1 := by omega
    rcases hv with rfl | rfl <;>
      simp only [machine, peer] at ih ⊢ <;>
      simp [Omission.run, Omission.round, Omission.delivery, Synchronous.delivery] <;>
      split <;> simp_all
```

#### threshold_optimal

The count is over actual runs on the same finite tape space; the mask is fixed before the tape.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L270)

```lean
/-- The threshold protocol has worst-case probability exactly `1/r`, while
any finite-uniform veto experiment with reliable all-one success has a fixed
world whose bad count satisfies the matching cross-multiplied lower bound. -/
theorem threshold_optimal (r : Nat) (hr : 0 < r) :
    (∀ {n W : Nat} {S M : Type} (e : Experiment n W S M),
      2 ≤ n → e.horizon = r → Veto e → Reliable e →
      ∃ input mask, W ≤ r * badCount e input mask) ∧
    (∀ input mask, RandomCoordination.disagreementProbability r hr input mask ≤ 1 / (r : Rat)) ∧
    RandomCoordination.disagreementProbability r hr (fun _ => true)
      (RandomCoordination.lastOneWay r) = 1 / (r : Rat) ∧
    Veto (thresholdExperiment r) ∧ Reliable (thresholdExperiment r) ∧
    (∀ input mask, badCount (thresholdExperiment r) input mask =
      RandomCoordination.disagreementCount r input mask) := by
  refine ⟨?_, RandomCoordination.disagreement_probability_le r hr,
    RandomCoordination.tight_disagreement_probability r hr, threshold_veto r, threshold_reliable r,
    threshold_badCount r⟩
  intro n W S M e hn he hv hs
  obtain ⟨input, mask, h⟩ := veto_fixed_world e hn hv hs
  exact ⟨input, mask, by simpa [he] using h⟩
```

#### veto_disagreement_lower

The count is over actual runs on the same finite tape space; the mask is fixed before the tape.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L187)

```lean
/-- A strong veto eliminates the extra mixed-world error term. -/
theorem veto_disagreement_lower (e : Experiment n W S M) (hn : 2 ≤ n)
    (veto : Veto e) (success : Reliable e) (E : Nat)
    (bound : ∀ input mask, badCount e input mask ≤ E) : W ≤ e.horizon * E := by
  let a : Fin n := ⟨0, by omega⟩
  have h := descend e hn E 0 bound (fun a => by simp [base_veto e hn veto a]) e.horizon a
  rw [full_count e success a] at h
  simpa using h
```

#### veto_fixed_world

The count is over actual runs on the same finite tape space; the mask is fixed before the tape.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L227)

```lean
/-- A single fixed world witnesses the stronger bound under veto. -/
theorem veto_fixed_world (e : Experiment n W S M) (hn : 2 ≤ n)
    (veto : Veto e) (success : Reliable e) :
    ∃ input mask, W ≤ e.horizon * badCount e input mask := by
  let f : (Fin n → Bool) × Mask n → Nat := fun w => badCount e w.1 w.2
  obtain ⟨world, hw⟩ := attained_max f ((fun _ => false), allBlocked) W
    (fun w => badCount_le e w.1 w.2)
  exact ⟨world.1, world.2, veto_disagreement_lower e hn veto success (f world)
    (fun input mask => hw (input, mask))⟩
```

#### weak_disagreement_lower

The count is over actual runs on the same finite tape space; the mask is fixed before the tape.

[Lean source](../DistributedAlgorithms/RandomCoordinationLower.lean#L178)

```lean
/-- Any uniform bound on every fixed world's bad-tape count obeys the weak bound. -/
theorem weak_disagreement_lower (e : Experiment n W S M) (hn : 2 ≤ n)
    (valid : WeakValid e) (success : Reliable e) (E : Nat)
    (bound : ∀ input mask, badCount e input mask ≤ E) : W ≤ (e.horizon + 1) * E := by
  let a : Fin n := ⟨0, by omega⟩
  have h := descend e hn E E bound (base_weak e hn valid E bound) e.horizon a
  rw [full_count e success a] at h
  simpa [Nat.add_mul, Nat.add_comm] using h
```
