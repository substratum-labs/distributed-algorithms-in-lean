# Chapter 3 · Electing a leader on a ring

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Local symmetry limits what can be elected. Identifiers change both the outcome and its communication cost.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/3"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 85 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[3.1 · The election task](#section-3-1) · [3.2 · Anonymous symmetry](#section-3-2) · [3.3 · Le Lann–Chang–Roberts](#section-3-3) · [3.4 · Hirschberg–Sinclair](#section-3-4) · [3.5.1 · TimeSlice with known ring size](#section-3-5) · [3.5.2 · Variable-speed election with unknown ring size](#section-3-6) · [3.5.2 · Variable startup](#section-3-7) · [3.6 · Comparison lower bound on power-of-two rings](#section-3-8) · [3.6 · Comparison lower bound for general ring sizes](#section-3-9) · [3.7 · Time-bounded election with unrestricted identifiers](#section-3-10) · [3.8 · Sources](#section-3-11) · [3.9 · Exercises](#section-3-12)

<a id="section-3-1"></a>

## 3.1 · The election task

A process announces by setting a local output. A successful execution has exactly one announcing process. The algorithm must work for every identifier assignment allowed by its model. Start by fixing the ring assumptions, including whether messages travel in one or both directions, whether processes know the ring size, when processes start, and what operations they may perform on identifiers. Round bounds measure elapsed synchronous rounds. Message bounds count actual sends on directed ports.

<a id="section-3-2"></a>

## 3.2 · Anonymous symmetry

On a ring with at least two processes, identical initial states and a common deterministic update keep every process in the same state at every round. The local update sees the two neighbor states in port order and its own state. Every process therefore has the same output, so exactly one cannot announce. Follow the [uniform-state proof](#model).

<a id="section-3-3"></a>

## 3.3 · Le Lann–Chang–Roberts

On a nonempty reliable clockwise ring with distinct identifiers and simultaneous startup, every process launches its own identifier. A larger identifier is forwarded and a smaller one is discarded. A process announces on receiving its own identifier. The maximum completes one lap and announces at boundary n. Every other token is stopped by a larger identifier. The ring sends nothing from boundary n onward. Every prefix uses at most n(n + 1)/2 sends, and a descending clockwise identifier order from the maximum attains the bound by boundary n. Follow the [election proof](#election) and the [message count](#cost).

<a id="section-3-4"></a>

## 3.4 · Hirschberg–Sinclair

Candidates start two probes and advance only after both replies. Outbound packets compare at the boundary; reply packets reverse direction. Port lists count individual hops even with coincident neighbors. For distinct IDs on any nonempty ring, every announcement in the execution belongs to a maximum ID. The maximum announces by round 5n, and each node announces at most once. Both probes travel in parallel, so a short phase costs at most twice its radius. The first covering phase returns the maximum ID within one lap. The total number of hop transmissions in every finite execution prefix is at most 4n + 8n ⌈log₂ n⌉. Starting another phase requires beating every ID within the previous radius in both directions. The rightward arcs of those launchers are disjoint, which bounds the total hop budget for that phase. See [Lynch lecture 1](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/77a61f8306aa20cbd64a022a08864526_MIT6_852JF09_lec01.pdf) and [Hirschberg–Sinclair 1980](https://doi.org/10.1145/359024.359029). Follow the [probe and message-count proofs](#hs-partial).

<a id="section-3-5"></a>

## 3.5.1 · TimeSlice with known ring size

All processes start together on a reliable clockwise ring of known size n with distinct positive integer IDs. Each ID k has a slot of n rounds, starting at boundary (k − 1)n. The first token carries the minimum ID. Each other process relays it once and gives up its own scheduled launch. The token returns to its origin at boundary kn, where that process alone becomes leader. The complete execution sends exactly n messages, even if the first phase to send starts late. See [Lynch lecture 1](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/77a61f8306aa20cbd64a022a08864526_MIT6_852JF09_lec01.pdf). [Lean election condition](../DistributedAlgorithms/NumericElection.lean#L507)

<a id="section-3-6"></a>

## 3.5.2 · Variable-speed election with unknown ring size

On a reliable clockwise ring, processes start together with distinct positive integer IDs and can run the local rules without the ring size. Each starts with its own token and waits 2^u rounds per hop for a token with ID u. A smaller incoming ID replaces any larger pending token, and each process remembers the smallest ID it has seen. The minimum token completes one lap and its owner alone announces at boundary n × 2^u. Each larger token has a longer period, which gives a geometric bound of fewer than 2n sends in every prefix. The ring is silent from the election boundary onward. See [Frederickson and Lynch (1987)](https://groups.csail.mit.edu/tds/papers/Lynch/jacm87.pdf). [Lean send bound](../DistributedAlgorithms/VariableSpeedElection.lean#L1380)

<a id="section-3-7"></a>

## 3.5.2 · Variable startup

Assume a reliable clockwise ring with distinct positive IDs and a schedule containing at least one external wake signal. Processes start their own fast token only when they wake before receiving an ordinary message. An incoming message takes priority at the same boundary. The fast token relays through newly awakened processes and switches to the slow rate at the next starter. Lean proves that each edge carries exactly one fast send, that the starter with the smallest ID is uniquely elected after its token returns, and that the ring is quiet from the return onward. The deadline after the first wake is at most n + n × 2^u rounds, where u is the winning starter ID. Every prefix uses fewer than 4n physical sends. See [Frederickson and Lynch (1987)](https://groups.csail.mit.edu/tds/papers/Lynch/jacm87.pdf). [Lean election and silence](../DistributedAlgorithms/VariableStartElection.lean#L3451)

<a id="section-3-8"></a>

## 3.6 · Comparison lower bound on power-of-two rings

On a reliable bidirectional ring of size n = 2^m with m ≥ 1 and simultaneous startup, place distinct natural-number identifiers in bit-reversed order. The local protocol can compare and copy identifiers, and can use arbitrary identifier-independent state and observe silence. In each round, a direction with at least one send in that round enlarges the corresponding side of the local window by one. Shifted windows with the same identifier order have matching send and election decisions. Before a unique election can occur, the sum of the two counts of active rounds must reach n/2. Early sends recur at many distinct processes. Counting actual sends for both ports, the prefix through the election costs at least (n/2)(m + 1). See [Frederickson and Lynch (1987), Theorem 8](https://groups.csail.mit.edu/tds/papers/Lynch/jacm87.pdf). [Lean message bound](../DistributedAlgorithms/ComparisonRingLowerBound.lean#L1653)

<a id="section-3-9"></a>

## 3.6 · Comparison lower bound for general ring sizes

For sufficiently large rings of any size, use two kinds of nested blocks to assign distinct integer identifiers. An identifier window short enough to meet at most two blocks has the same relative order at many other positions. This also holds for a window crossing from the last process back to the first. Before a unique election, these repetitions force many processes to use the same outgoing port in each active direction. Summing the charges over the growing windows gives a worst-case Ω(n log n) bound on actual directed sends. See [Frederickson and Lynch (1987), Theorem 16](https://groups.csail.mit.edu/tds/papers/Lynch/jacm87.pdf). [Lean message bound](../DistributedAlgorithms/GeneralComparisonRingLowerBound.lean#L471)

<a id="section-3-10"></a>

## 3.7 · Time-bounded election with unrestricted identifiers

Allow arbitrary deterministic computations on the identifiers of a reliable bidirectional ring with simultaneous startup. For each ring size and deadline, there is a finite identifier-pool threshold independent of the local state and message types. Ramsey's theorem supplies a large subset on which the bounded send and election observations depend on identifier order. Instantiating the cyclic identifier layout from §3.6 in that subset gives a worst-case lower bound of order n log n on actual directed sends through election. [Lean lower bound](../DistributedAlgorithms/TimeBoundedRingLowerBound.lean#L571). [Frederickson and Lynch, Theorem 19](https://groups.csail.mit.edu/tds/papers/Lynch/jacm87.pdf).

<a id="section-3-11"></a>

## 3.8 · Sources

Use [Lynch’s MIT lecture on ring election](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec01/) alongside the original papers. [Chang and Roberts](https://doi.org/10.1145/359104.359108) describe selective token extinction. [Hirschberg and Sinclair](https://doi.org/10.1145/359024.359029) use bidirectional probes. [Frederickson and Lynch](https://groups.csail.mit.edu/tds/papers/Lynch/jacm87.pdf) study linear-message algorithms and lower bounds in synchronous rings.

<a id="section-3-12"></a>

## 3.9 · Exercises

The guide tracks the core chapter results. The [sharp LCR send bound](#cost) also covers Exercise 3.2(a). Other standalone exercise formalizations are deferred.

<a id="model"></a>

## §3.2 · Why can’t identical processes elect a unique leader?

Start all processes alike and follow the same local update through a round.

#### run

Each process applies the same function to its left neighbor, itself, and its right neighbor. Its index is not an argument to that function.

[Lean source](../DistributedAlgorithms/Anonymous.lean#L6)

```lean
/-- An arbitrary common deterministic update, with distinct clockwise and counterclockwise
ports. Reading neighbor states subsumes messages computed from those states. -/
def run {n : Nat} [NeZero n] {S : Type} (update : S → S → S → S)
    (initial : Fin n → S) : Nat → Fin n → S
  | 0 => initial
  | t+1 => fun i => update (run update initial t (prev i)) (run update initial t i)
      (run update initial t (advance i 1))
```

#### uniform

Induct on rounds. Initially all states agree. Equal states supply identical triples to the common update function, so the next states agree too.

[Lean source](../DistributedAlgorithms/Anonymous.lean#L14)

```lean
theorem uniform {n : Nat} [NeZero n] {S : Type} (update : S → S → S → S)
    (initial : Fin n → S) (same : ∀ i j, initial i = initial j) (t : Nat) :
    ∀ i j, run update initial t i = run update initial t j := by
  induction t with
  | zero => exact same
  | succ t ih =>
    intro i j
    simp only [run]
    rw [ih (prev i) (prev j), ih i j, ih (advance i 1) (advance j 1)]
```

#### no_unique_leader

If one process announces, uniformity makes every process announce. With at least two processes this contradicts uniqueness.

[Lean source](../DistributedAlgorithms/Anonymous.lean#L24)

```lean
theorem no_unique_leader {n : Nat} [NeZero n] (hn : 2 ≤ n) {S : Type}
    (update : S → S → S → S) (initial : Fin n → S)
    (same : ∀ i j, initial i = initial j) (leader : S → Prop) (t : Nat) :
    ¬ ∃ i, leader (run update initial t i) ∧
      ∀ j, leader (run update initial t j) → j = i := by
  rintro ⟨i, elected, unique⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have every (j : Fin n) : leader (run update initial t j) :=
    uniform update initial same t i j ▸ elected
  have eq := (unique a (every a)).trans (unique b (every b)).symm
  have impossible : (0 : Nat) = 1 := congrArg Fin.val eq
  contradiction
```

<a id="election"></a>

## §3.3 · With distinct IDs, who wins and when?

Follow a candidate for one lap to see why the maximum returns in round n.

#### outgoing

Initially each process sends its own ID. In the next round it forwards the previous incoming ID exactly when that ID is larger than its own. Index zero denotes the first sending round.

[Lean source](../DistributedAlgorithms/LCR.lean#L8)

```lean
/-- The message actually sent on i's clockwise edge in round t+1.
A round delivers every nonempty edge slot exactly once. -/
def outgoing (uid : Fin n → Nat) : Nat → Fin n → Option Nat
  | 0 => fun i => some (uid i)
  | t+1 => fun i => (outgoing uid t (prev i)).bind fun v =>
      if uid i < v then some v else none
```

#### announces

A process declares itself leader upon receiving its own ID. This local event adds no transmission.

[Lean source](../DistributedAlgorithms/LCR.lean#L15)

```lean
/-- Announcement is a local event on receiving one's own identifier. -/
def announces (uid : Fin n → Nat) : Nat → Fin n → Prop
  | 0, _ => False
  | t+1, i => outgoing uid t (prev i) = some (uid i)
```

#### packet_path

After t hops a candidate can still be sent exactly when it carries its origin’s ID and every process it passed has a smaller ID. Each induction step adds one strict comparison.

[Lean source](../DistributedAlgorithms/LCR.lean#L22)

```lean
/-- A candidate survives precisely those hops on which it encounters smaller identifiers. -/
theorem packet_path (uid : Fin n → Nat) (origin : Fin n) (t v : Nat) :
    outgoing uid t (advance origin t) = some v ↔
      v = uid origin ∧ ∀ k, 0 < k → k ≤ t → uid (advance origin k) < v := by
  induction t generalizing v with
  | zero => simp [outgoing, eq_comm]; omega
  | succ t ih =>
    simp only [outgoing, prev_forward]
    constructor
    · intro h
      obtain ⟨w, hw, hforward⟩ := Option.bind_eq_some_iff.mp h
      split at hforward
      next hlt =>
        cases hforward
        obtain ⟨horig, hpath⟩ := (ih _).mp hw
        refine ⟨horig, fun k hk hbound => ?_⟩
        rcases Nat.lt_or_eq_of_le hbound with h | rfl
        · exact hpath k hk (by omega)
        · exact hlt
      next => contradiction
    · rintro ⟨horig, hpath⟩
      have hw := (ih v).mpr ⟨horig, fun k hk hbound => hpath k hk (by omega)⟩
      simp [hw, hpath (t+1) (by omega) (by omega)]
```

#### announces_iff

Distinct IDs identify the origin of a returning message. It cannot return early or survive an extra lap. Conversely, the maximum passes every other process and returns at the end of round n.

[Lean source](../DistributedAlgorithms/LCR.lean#L56)

```lean
/-- First and only announcement time, characterized for every process and every round. -/
theorem announces_iff (uid : Fin n → Nat) (distinct : ∀ ⦃i j⦄, uid i = uid j → i = j)
    (t : Nat) (j : Fin n) : announces uid t j ↔ t = n ∧ IsMaximum uid j := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  cases t with
  | zero => simp [announces, Nat.ne_of_lt hn]
  | succ t =>
    constructor
    · intro h
      change outgoing uid t (prev j) = some (uid j) at h
      have ht : t < n := by
        apply Nat.lt_of_not_ge
        intro hlate
        rw [quiet uid hlate] at h
        contradiction
      obtain ⟨i, hi⟩ := advance_onto j (t+1)
      have hsend : outgoing uid t (advance i t) = some (uid j) := by
        simpa only [← hi, prev_forward] using h
      obtain ⟨heq, path⟩ := (packet_path uid i t (uid j)).mp hsend
      have hij := distinct heq
      subst i
      have lap : t+1 = n := by
        apply Nat.le_antisymm (by omega)
        apply Nat.le_of_not_gt
        intro hshort
        exact before_lap_ne j (by omega) hshort hi
      refine ⟨lap, fun p => ?_⟩
      by_cases hp : p = j
      · simp [hp]
      · obtain ⟨k, hk, hkn, reaches⟩ := reaches_before_lap j p hp
        exact Nat.le_of_lt (reaches ▸ path k hk (by omega))
    · rintro ⟨lap, hmax⟩
      have returns : advance j (t+1) = j := lap ▸ advance_lap j
      have last : advance j t = prev j := by
        exact (prev_forward j t).symm.trans (congrArg prev returns)
      change outgoing uid t (prev j) = some (uid j)
      rw [← last, packet_path]
      refine ⟨rfl, fun k hk hkt => ?_⟩
      exact Nat.lt_of_le_of_ne (hmax _) (fun eq => before_lap_ne j hk (by omega) (distinct eq))
```

#### elects_maximum

Choose a process holding a maximum. One direction of announces_iff makes it announce in round n. The other makes every announcer a maximum at that round. Distinct IDs identify the same process.

[Lean source](../DistributedAlgorithms/LCR.lean#L104)

```lean
theorem elects_maximum (uid : Fin n → Nat) (distinct : ∀ ⦃i j⦄, uid i = uid j → i = j) :
    ∃ i, IsMaximum uid i ∧ announces uid n i ∧
      ∀ t j, announces uid t j → t = n ∧ j = i := by
  obtain ⟨i, maximal⟩ := maximum_exists uid
  refine ⟨i, maximal, (announces_iff uid distinct n i).mpr ⟨rfl, maximal⟩, ?_⟩
  intro t j h
  obtain ⟨ht, hj⟩ := (announces_iff uid distinct t j).mp h
  exact ⟨ht, distinct (Nat.le_antisymm (maximal j) (hj i))⟩
```

<a id="cost"></a>

## §3.3 · Exercise 3.2(a) · How many messages can one election send?

Count occupied edges, bound the total, then construct an input that attains it.

#### sends

Enumerate processes and count occupied outgoing slots. Each counts as one single-hop transmission.

[Lean source](../DistributedAlgorithms/LCR.lean#L113)

```lean
/-- Count one single-hop transmission for each occupied outgoing edge. -/
def sends (uid : Fin n → Nat) (t : Nat) : Nat :=
  ((List.finRange n).filter fun i => (outgoing uid t i).isSome).length
```

#### messages

The empty prefix costs zero. Extending a prefix by one round adds its actual send count.

[Lean source](../DistributedAlgorithms/LCR.lean#L117)

```lean
def messages (uid : Fin n → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => messages uid t + sends uid t
```

#### silent_after_maximum

Measure offsets clockwise from a maximum. A send at offset k<t in round t+1 would require its candidate to have passed the maximum, contradicting the forwarding rule.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L12)

```lean
/-- At offset k < t after a maximum, a packet would already have had to pass it. -/
private theorem silent_after_maximum (uid : Fin n → Nat) {first : Fin n}
    (hmax : IsMaximum uid first) {k t : Nat} (hkt : k < t) :
    outgoing uid t (advance first k) = none := by
  obtain ⟨origin, reaches⟩ := advance_onto first (t - k)
  have endpoint : advance origin t = advance first k := by
    rw [← reaches, advance_add, Nat.sub_add_cancel (by omega)]
  rw [← endpoint]
  cases h : outgoing uid t (advance origin t) with
  | none => rfl
  | some v =>
    obtain ⟨rfl, path⟩ := (packet_path uid origin t v).mp h
    have lt := path (t - k) (by omega) (by omega)
    rw [reaches] at lt
    exact False.elim (Nat.not_lt_of_ge (hmax origin) lt)
```

#### sends_le_remaining

Actual senders are distinct positions in the remaining interval. Round t+1 therefore contributes at most n−t sends, even when IDs repeat.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L36)

```lean
/-- In round t+1 at most n-t edges carry a message, even if IDs repeat. -/
theorem sends_le_remaining (uid : Fin n → Nat) (t : Nat) : sends uid t ≤ n - t := by
  obtain ⟨first, hmax⟩ := maximum_exists uid
  have sub : ((List.finRange n).filter fun i => (outgoing uid t i).isSome) ⊆
      possibleSenders first t := by
    intro j hj
    obtain ⟨k, hkn, rfl⟩ : ∃ k, k < n ∧ advance first k = j := by
      by_cases h : j = first
      · exact ⟨0, Nat.pos_of_ne_zero (NeZero.ne n), by simp [h]⟩
      · obtain ⟨k, _, hk, eq⟩ := reaches_before_lap first j h
        exact ⟨k, hk, eq⟩
    apply mem_possibleSenders.mpr
    refine ⟨k, ?_, hkn, rfl⟩
    have occupied := (List.mem_filter.mp hj).2
    apply Nat.le_of_not_gt
    intro smaller
    rw [silent_after_maximum uid hmax (by omega)] at occupied
    contradiction
  simpa [sends, possibleSenders] using
    List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _) sub
```

#### messages_le_triangular

Induction bounds the actual sends by the accumulated budget using sends_le_remaining. The unused part is nonnegative, so every prefix costs at most n(n+1)/2.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L112)

```lean
/-- Sharp upper bound on the actual single-hop sends in every finite prefix. -/
theorem messages_le_triangular (uid : Fin n → Nat) (t : Nat) :
    messages uid t ≤ n * (n+1) / 2 := by
  have bound : messages uid t ≤ roundBudget n t := by
    induction t with
    | zero => exact Nat.le_refl 0
    | succ t ih => exact Nat.add_le_add ih (sends_le_remaining uid t)
  have balance := budget_balance n t
  change messages uid t ≤ triangle n
  omega
```

#### sends_eq_remaining_of_descending

Suppose IDs strictly decrease along the sending direction from the chosen first process to the last before wraparound. For each offset k with t ≤ k < n, the candidate from k−t passes only smaller IDs, so it really sends at k. Distinct offsets count distinct edges.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L57)

```lean
/-- In descending order, every edge still permitted by the round bound is occupied. -/
theorem sends_eq_remaining_of_descending (uid : Fin n → Nat) {first : Fin n}
    (desc : DescendingFrom uid first) (t : Nat) : sends uid t = n - t := by
  apply Nat.le_antisymm (sends_le_remaining uid t)
  have nodup : (possibleSenders first t).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_lt_range' 1).imp_of_mem
    intro a b _ hb hab eq
    have hbn := List.mem_range'_1.mp hb
    have lt := desc a b hab (by omega)
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  have sub : possibleSenders first t ⊆
      ((List.finRange n).filter fun i => (outgoing uid t i).isSome) := by
    intro j hj
    obtain ⟨k, htk, hkn, rfl⟩ := mem_possibleSenders.mp hj
    let origin := advance first (k - t)
    have survives : outgoing uid t (advance origin t) = some (uid origin) := by
      apply (packet_path uid origin t _).mpr
      refine ⟨rfl, ?_⟩
      intro hop positive within
      dsimp [origin]
      rw [advance_add]
      exact desc _ _ (by omega) (by omega)
    rw [show advance origin t = advance first k by
      simp [origin, advance_add, Nat.sub_add_cancel htk]] at survives
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [survives]⟩
  simpa [sends, possibleSenders] using nodup.length_le_of_subset sub
```

#### messages_eq_triangular_of_descending

In decreasing order every round spends its full allowance. By round n the whole budget has been spent, so the count is n(n+1)/2 for that and every longer prefix.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L123)

```lean
/-- Every descending cyclic placement attains the upper bound by round n. -/
theorem messages_eq_triangular_of_descending (uid : Fin n → Nat) {first : Fin n}
    (desc : DescendingFrom uid first) (t : Nat) (complete : n ≤ t) :
    messages uid t = n * (n+1) / 2 := by
  have count (r : Nat) : messages uid r = roundBudget n r := by
    induction r with
    | zero => rfl
    | succ r ih => simp [messages, roundBudget, ih, sends_eq_remaining_of_descending uid desc]
  simpa [count, Nat.sub_eq_zero_of_le complete, triangle] using budget_balance n t
```

#### messages_descending_witness

Assign ID n−i to position i. The placement n, n−1, …, 1 satisfies the decreasing-order hypothesis for each nonempty ring.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L133)

```lean
/-- Exercise 3.2(a): the assignment n, n-1, ..., 1 realizes the worst case for every n > 0. -/
theorem messages_descending_witness (t : Nat) (complete : n ≤ t) :
    messages (fun i : Fin n => n - i.val) t = n * (n+1) / 2 := by
  let first : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  apply messages_eq_triangular_of_descending _ (first := first) _ t complete
  intro a b hab hbn
  have han : a < n := Nat.lt_trans hab hbn
  simp [first, advance, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbn]
  <;> omega
```

<a id="hs-partial"></a>

## §3.4 · Why do bidirectional probes eventually elect the maximum ID?

Assume a nonempty synchronous reliable ring with pairwise distinct IDs. Follow the actual packets from short-phase replies to an announcement by the maximum and then check uniqueness. The message count is at most 4n + 8n ⌈log₂ n⌉ in every finite execution prefix.

#### receive

Even at the boundary an outbound probe compares IDs. Replies travel back along the same path.

[Lean source](../DistributedAlgorithms/HS.lean#L35)

```lean
/-- Process one receipt. The outbox contains sends for the next round. -/
def receive (own : Nat) (s : Local) (p : Packet) : Local × Outbox :=
  match p with
  | .out id k side remaining =>
    if id = own then
      ({ s with elected := true, announced := !s.elected || s.announced }, [])
    else if id < own then (s, [])
    else if remaining = 0 then (s, [(side.reverse, .reply id k side)])
    else (s, [(side, .out id k side (remaining - 1))])
  | .reply id k side =>
    if id = own then
      if k = s.phase then
        (match side with
         | .left => { s with leftAck := true }
         | .right => { s with rightAck := true }, [])
      else (s, [])
    else (s, [(side.reverse, .reply id k side)])
```

#### step

Each list element travels one hop and is received next round. Both ports retain their own packets.

[Lean source](../DistributedAlgorithms/HS.lean#L95)

```lean
def step {n : Nat} [NeZero n] (ids : Fin n → Nat) (c : Config n) : Config n :=
  let run := fun i => localRound (ids i) (c.nodes i) (inbox c.flight i)
  ⟨fun i => (run i).1, (List.finRange n).flatMap fun i => send i (run i).2⟩
```

#### boundary_compares

A larger outbound ID triggers a reply at the node where its remaining budget reaches zero.

[Lean source](../DistributedAlgorithms/HS.lean#L107)

```lean
theorem boundary_compares (own id k : Nat) (s : Local) (side : Side)
    (h : own < id) : receive own s (.out id k side 0) =
      (s, [(side.reverse, .reply id k side)]) := by
  simp [receive, Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h)]
```

#### one_ack_does_not_start

A missing right acknowledgement prevents the end-of-round rule from starting a new phase.

[Lean source](../DistributedAlgorithms/HS.lean#L112)

```lean
theorem one_ack_does_not_start (own : Nat) (s : Local) (h : s.rightAck = false) :
    (finish own s).2 = [] := by
  simp [finish, h]
```

#### announcement_only_maximum

For distinct IDs on any nonempty ring and at every round, an announcer in the execution has a maximum ID. The proof inducts on actual in-flight probes using a larger-ID node as a blocker.

[Lean source](../DistributedAlgorithms/HS.lean#L345)

```lean
/-- Every announcement in the actual execution belongs to a maximum ID. -/
theorem announcement_only_maximum {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (t : Nat) (i : Fin n)
    (ha : ((execute ids t).nodes i).announced = true) : ∀ j, ids j ≤ ids i := by
  intro b
  by_cases h : ids b ≤ ids i
  · exact h
  have hb : ids i < ids b := by omega
  have hne : i ≠ b := by intro h; subst i; omega
  cases t with
  | zero => simp [execute, start, initial] at ha
  | succ t =>
    have hlocal : (localRound (ids i) ((execute ids t).nodes i) (inbox (execute ids t).flight i)).1.announced = true := by
      exact ha
    obtain ⟨k, side, rem, hm⟩ := localRound_announce (ids i) _ _ hlocal
    have hflight := inbox_mem (execute ids t).flight i _ hm
    rcases execute_inv ids inj i b hb t i k rem side hflight with heq | hlt
    · exact False.elim (hne heq)
    · omega
```

#### receiveAll_emits_of_mem

A state-independent send from one receipt persists through the entire inbox.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L6)

```lean
/-- A state-independent send caused by one receipt survives the entire batch. -/
theorem receiveAll_emits_of_mem (own : Nat) (s : Local) (ps : List Packet)
    (p : Packet) (out : Side × Packet) (hp : p ∈ ps)
    (hemits : ∀ s, out ∈ (receive own s p).2) :
    out ∈ (receiveAll own s ps).2 := by
  induction ps generalizing s with
  | nil => simp at hp
  | cons q qs ih =>
    simp only [List.mem_cons] at hp
    simp only [receiveAll, List.mem_append]
    rcases hp with rfl | hp
    · exact Or.inl (hemits s)
    · exact Or.inr (ih _ hp)
```

#### step_contains_reaction

A state-independent reaction to an in-flight packet appears in the next configuration.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L42)

```lean
/-- Any state-independent reaction to an actual packet is sent next round. -/
theorem step_contains_reaction {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (p : Packet) (port : Side) (q : Packet)
    (hp : Transit.mk i p ∈ c.flight)
    (hemits : ∀ s, (port, q) ∈ (receive (ids i) s p).2) :
    Transit.mk (route i port) q ∈ (step ids c).flight := by
  apply step_contains_send
  exact localRound_emits_of_mem _ _ _ _ _ (inbox_contains _ _ _ hp) hemits
```

#### maximum_out_right_path

Given an actual launch, the maximum’s right-going probe is present at every pre-return hop while its budget lasts.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L81)

```lean
/-- An actual right-going maximum probe persists for each pre-return hop. -/
theorem maximum_out_right_path {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (t k budget : Nat)
    (launch : Transit.mk (Ring.advance m 1) (.out (ids m) k .right budget) ∈
      (execute ids t).flight) :
    ∀ d, d < n → d ≤ budget →
      Transit.mk (Ring.advance m (d + 1)) (.out (ids m) k .right (budget - d)) ∈
        (execute ids (t + d)).flight := by
  intro d
  induction d with
  | zero =>
    intro _ _
    simpa using launch
  | succ d ih =>
    intro hdn hdb
    have hprev : d < n := by omega
    have hbudget : d ≤ budget := by omega
    have hp := ih hprev hbudget
    have hne : Ring.advance m (d + 1) ≠ m :=
      Ring.before_lap_ne m (by omega) (by omega)
    have hlt : ids (Ring.advance m (d + 1)) < ids m := by
      have hle := maximum (Ring.advance m (d + 1))
      have hid : ids (Ring.advance m (d + 1)) ≠ ids m := fun h => hne (inj h)
      omega
    have hp' : Transit.mk (Ring.advance m (d + 1))
        (.out (ids m) k .right ((budget - (d + 1)) + 1)) ∈
        (execute ids (t + d)).flight := by
      simpa [show budget - d = (budget - (d + 1)) + 1 by omega] using hp
    have hf := step_forwards_out ids (execute ids (t + d)) _ (ids m) k
      (budget - (d + 1)) .right hlt hp'
    simpa [execute, route, Ring.advance_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf
```

#### maximum_out_right_returns

A right-going maximum probe already in flight with at least n−1 remaining hops reaches its origin after n−1 more transitions.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L114)

```lean
/-- A sufficiently long actual maximum probe reaches its origin after one lap. -/
theorem maximum_out_right_returns {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (t k budget : Nat) (hbudget : n - 1 ≤ budget)
    (launch : Transit.mk (Ring.advance m 1) (.out (ids m) k .right budget) ∈
      (execute ids t).flight) :
    Transit.mk m (.out (ids m) k .right (budget - (n - 1))) ∈
      (execute ids (t + (n - 1))).flight := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have h := maximum_out_right_path ids inj m maximum t k budget launch (n - 1) (by omega) hbudget
  simpa [show n - 1 + 1 = n by omega] using h
```

#### maximum_short_phase_replies

For radius r = 2^k smaller than the ring, both probes in flight at configuration t yield replies at the origin in configuration t+2r−1. The next round processes them.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L249)

```lean
/-- Both freshly emitted short phase probes yield their replies simultaneously. -/
theorem maximum_short_phase_replies {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (t k : Nat) (short : 2 ^ k < n)
    (leftLaunch : Transit.mk (route m .left) (.out (ids m) k .left (2 ^ k - 1)) ∈
      (execute ids t).flight)
    (rightLaunch : Transit.mk (route m .right) (.out (ids m) k .right (2 ^ k - 1)) ∈
      (execute ids t).flight) :
    Transit.mk m (.reply (ids m) k .left) ∈ (execute ids (t + 2 * (2 ^ k) - 1)).flight ∧
    Transit.mk m (.reply (ids m) k .right) ∈ (execute ids (t + 2 * (2 ^ k) - 1)).flight := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
  constructor
  · apply maximum_short_probe_reply ids inj m maximum t k (2 ^ k) .left hp short
    simpa [directedOffset, route, Ring.prev] using leftLaunch
  · apply maximum_short_probe_reply ids inj m maximum t k (2 ^ k) .right hp short
    simpa [directedOffset, route] using rightLaunch
```

#### launched

The origin is in phase k and both new probes occur in flight at their respective destinations.

[Lean source](../DistributedAlgorithms/HSElection.lean#L161)

```lean
/-- Actual launch of both oriented probes for the indicated phase. -/
def launched {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n) (t k : Nat) : Prop :=
  ((execute ids t).nodes m).phase = k ∧ ∀ d,
    Transit.mk (route m d) (.out (ids m) k d (2^k-1)) ∈ (execute ids t).flight
```

#### step_phase_cases

The local phase stays fixed or rises by one and both new probes occur in flight.

[Lean source](../DistributedAlgorithms/HSElection.lean#L175)

```lean
/-- Each real local phase either stays fixed or increases by one and sends both probes. -/
theorem step_phase_cases {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n) (t : Nat) :
    ((execute ids (t+1)).nodes m).phase = ((execute ids t).nodes m).phase ∨
    launched ids m (t+1) (((execute ids t).nodes m).phase+1) := by
  let c := execute ids t
  let old := c.nodes m
  let ps := inbox c.flight m
  let s := { old with announced := false }
  let v := (receiveAll (ids m) s ps).1
  have phase : v.phase = old.phase := batch_phase _ s ps
  by_cases go : (v.leftAck && v.rightAck && !v.elected) = true
  · right
    constructor
    · change (finish (ids m) v).1.phase = old.phase+1
      simp [finish, go, phase]
    · intro d
      apply step_contains_send ids c m
      change _ ∈ (receiveAll (ids m) s ps).2 ++ (finish (ids m) v).2
      apply List.mem_append_right
      simpa [finish, go, phase] using mem_probes (ids m) (old.phase+1) d
  · left
    change (finish (ids m) v).1.phase = old.phase
    simpa [finish, go] using phase
```

#### progress_of_two_replies

If the local phase is at least k and both tagged phase-k replies are at the origin, by the next round the origin has announced or has launched the two phase-(k+1) probes.

[Lean source](../DistributedAlgorithms/HSElection.lean#L229)

```lean
/-- Two actual matching replies force a phase change unless the owner is already elected
or elects itself while processing other traffic in the same round. -/
theorem progress_of_two_replies {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n)
    (t k : Nat) (hk : k ≤ ((execute ids t).nodes m).phase)
    (replies : ∀ d, Transit.mk m (.reply (ids m) k d) ∈ (execute ids t).flight) :
    (∃ u ≤ t+1, ((execute ids u).nodes m).announced = true) ∨
    (∃ u ≤ t+1, launched ids m u (k+1)) := by
  let c := execute ids t
  let old := c.nodes m
  let ps := inbox c.flight m
  let s := { old with announced := false }
  let v := (receiveAll (ids m) s ps).1
  by_cases passed : k+1 ≤ old.phase
  · obtain ⟨u, hu, h⟩ := launched_by_of_phase_le ids m t (k+1) passed
    exact .inr ⟨u, by omega, h⟩
  have heq : old.phase = k := by change k ≤ old.phase at hk; omega
  by_cases won : v.elected = true
  · left
    apply announced_by_of_elected
    change (finish (ids m) v).1.elected = true
    exact (finish_flags _ _).1.trans won
  have bits (d : Side) : ack v d = true := by
    apply batch_ack (ids m) s ps d
    right
    change Packet.reply (ids m) old.phase d ∈ ps
    rw [heq]
    exact inbox_contains _ _ _ (replies d)
  have leftBit : v.leftAck = true := bits .left
  have rightBit : v.rightAck = true := bits .right
  have go : (v.leftAck && v.rightAck && !v.elected) = true := by simp [leftBit, rightBit, Bool.eq_false_iff.mpr won]
  have phase : v.phase = k := (batch_phase _ s ps).trans heq
  have hnew : ((execute ids (t+1)).nodes m).phase = k+1 := by
    change (finish (ids m) v).1.phase = k+1
    simp [finish, go, phase]
  exact .inr (launched_by_of_phase_le ids m (t+1) (k+1) (by omega))
```

#### announced_by_of_own_out

An own-ID outbound at the origin in configuration t implies that the origin has announced by round t+1.

[Lean source](../DistributedAlgorithms/HSElection.lean#L148)

```lean
/-- Returning own-ID outbound traffic witnesses an actual announcement by the processing round. -/
theorem announced_by_of_own_out {n : Nat} [NeZero n] (ids : Fin n → Nat) (m : Fin n)
    (t k r : Nat) (d : Side)
    (h : Transit.mk m (.out (ids m) k d r) ∈ (execute ids t).flight) :
    ∃ u ≤ t+1, ((execute ids u).nodes m).announced = true := by
  apply announced_by_of_elected
  let c := execute ids t
  let s := { c.nodes m with announced := false }
  let v := (receiveAll (ids m) s (inbox c.flight m)).1
  change (finish (ids m) v).1.elected = true
  rw [(finish_flags _ _).1]
  exact batch_elected_of_out _ s _ k r d (.inr (inbox_contains _ _ _ h))
```

#### maximum_elected_eventually

In any nonempty synchronous reliable ring with pairwise distinct IDs, start with the actual phase-zero probes. Both short-phase replies force progress. A probe with sufficient range circles back and causes the maximum to announce, unless it has already announced.

[Lean source](../DistributedAlgorithms/HSElection.lean#L331)

```lean
/-- In a finite reliable ring a maximum eventually announces in the actual execution. -/
theorem maximum_elected_eventually {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m) :
    ∃ t, ((execute ids t).nodes m).announced = true := by
  obtain ⟨t, _, ha⟩ := maximum_announces_by_linear_deadline ids inj m maximum
  exact ⟨t, ha⟩
```

#### no_later_announcement

After an announcement the elected bit persists. The node cannot announce in any strictly later round.

[Lean source](../DistributedAlgorithms/HSElection.lean#L117)

```lean
/-- A node that has announced stays elected and cannot announce in a later round. -/
theorem no_later_announcement {n : Nat} [NeZero n] (ids : Fin n → Nat) (i : Fin n)
    (t u : Nat) (ha : ((execute ids t).nodes i).announced = true) (hu : t < u) :
    ((execute ids u).nodes i).announced = false := by
  have elected_of_announcement : ((execute ids t).nodes i).elected = true := by
    cases t with
    | zero => contradiction
    | succ t =>
      let c := execute ids t
      let old := c.nodes i
      let s := { old with announced := false }
      let ps := inbox c.flight i
      let v := (receiveAll (ids i) s ps).1
      change (finish (ids i) v).1.announced = true at ha
      rw [(finish_flags _ _).2] at ha
      change (finish (ids i) v).1.elected = true
      rw [(finish_flags _ _).1]
      exact (batch_election (ids i) s ps old.elected (by simp [s])).mpr (.inr ha)
  have later (v : Nat) (hw : ((execute ids v).nodes i).elected = true) :
      ((execute ids (v+1)).nodes i).elected = true ∧ ((execute ids (v+1)).nodes i).announced = false := by
    let c := execute ids v
    let s := { c.nodes i with announced := false }
    let ps := inbox c.flight i
    let b := (receiveAll (ids i) s ps).1
    have ⟨he, hf⟩ := batch_after_election (ids i) s ps hw rfl
    exact ⟨(finish_flags (ids i) b).1.trans he, (finish_flags (ids i) b).2.trans hf⟩
  suffices h : ((execute ids u).nodes i).elected = true ∧ ((execute ids u).nodes i).announced = false from h.2
  induction hu with
  | refl => exact later t elected_of_announcement
  | step _ ih => exact later _ ih.1
```

#### elects_unique_maximum

A finite nonempty ring has a maximum ID. Its owner eventually announces, and every announcer in every round is that same node. The message bound remains open.

[Lean source](../DistributedAlgorithms/HSElection.lean#L338)

```lean
/-- Some node announces, it has maximum ID, and every announcer in every round is that node. -/
theorem elects_unique_maximum {n : Nat} [NeZero n] (ids : Fin n → Nat) (inj : Function.Injective ids) :
    ∃ m, (∀ i, ids i ≤ ids m) ∧ (∃ t, ((execute ids t).nodes m).announced = true) ∧
      ∀ t i, ((execute ids t).nodes i).announced = true → i = m := by
  obtain ⟨m, maximum⟩ := LCR.maximum_exists ids
  refine ⟨m, maximum, maximum_elected_eventually ids inj m maximum, ?_⟩
  intro t i ha
  exact inj (Nat.le_antisymm (maximum i) (announcement_only_maximum ids inj t i ha m))
```

#### maximum_announces_by_covering_phase

Each shorter phase costs at most twice its radius, since both probes travel in parallel. The geometric sum bounds the rounds before a covering phase, and a probe then returns in at most one lap.

[Lean source](../DistributedAlgorithms/HSElection.lean#L279)

```lean
/-- For any covering phase `k` (`n ≤ 2 ^ k`), a maximum node announces by round
`2 * (2 ^ k - 1) + n` in the actual execution. -/
theorem maximum_announces_by_covering_phase {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m)
    (k : Nat) (cover : n ≤ 2 ^ k) :
    ∃ t ≤ 2 * (2 ^ k - 1) + n, ((execute ids t).nodes m).announced = true := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have long (t j : Nat) (ht : t ≤ 2 * (2 ^ j - 1)) (launch : launched ids m t j)
      (hcov : n ≤ 2 ^ j) :
      ∃ u ≤ 2 * (2 ^ j - 1) + n, ((execute ids u).nodes m).announced = true := by
    have hp := maximum_out_right_returns ids inj m maximum t j (2 ^ j - 1)
      (by omega) (launch.2 .right)
    obtain ⟨u, hu, ha⟩ := announced_by_of_own_out ids m _ _ _ _ hp
    exact ⟨u, by omega, ha⟩
  have reach (j : Nat) :
      (∃ u ≤ 2 * (2 ^ j - 1) + n, ((execute ids u).nodes m).announced = true) ∨
      (∃ t ≤ 2 * (2 ^ j - 1), launched ids m t j) := by
    induction j with
    | zero =>
      exact .inr ⟨0, Nat.zero_le _, launched_initial ids m⟩
    | succ j ih =>
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ j := Nat.pow_pos (by decide)
      rcases ih with ⟨u, hu, ha⟩ | ⟨t, ht, launch⟩
      · exact .inl ⟨u, by omega, ha⟩
      · by_cases short : 2 ^ j < n
        · obtain ⟨hl, hr⟩ := maximum_short_phase_replies ids inj m maximum t j short
            (launch.2 .left) (launch.2 .right)
          let u := t + 2 * (2 ^ j) - 1
          have htime : t ≤ u := by dsimp [u]; omega
          have hu1 : u + 1 = t + 2 * (2 ^ j) := by dsimp [u]; omega
          have hk := phase_mono ids m t u htime
          rw [launch.1] at hk
          rcases progress_of_two_replies ids m u j hk (fun d => by cases d <;> assumption) with
            ⟨v, hv, ha⟩ | ⟨v, hv, next⟩
          · exact .inl ⟨v, by omega, ha⟩
          · exact .inr ⟨v, by omega, next⟩
        · obtain ⟨u, hu, ha⟩ := long t j ht launch (by omega)
          exact .inl ⟨u, by omega, ha⟩
  rcases reach k with ha | ⟨t, ht, launch⟩
  · exact ha
  · exact long t k ht launch cover
```

#### maximum_announces_by_linear_deadline

The least covering power of two is below twice the ring size. Substituting it in the geometric bound gives an actual announcement by round 5n.

[Lean source](../DistributedAlgorithms/HSElection.lean#L322)

```lean
/-- In a finite reliable ring, a maximum node announces by round `5 * n` in the actual execution. -/
theorem maximum_announces_by_linear_deadline {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m) :
    ∃ t ≤ 5 * n, ((execute ids t).nodes m).announced = true := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨k, hcov, hlt⟩ := exists_covering_pow n hn
  obtain ⟨t, ht, ha⟩ := maximum_announces_by_covering_phase ids inj m maximum k hcov
  exact ⟨t, by omega, ha⟩
```

#### messageCount_le_logarithmic

Every finite execution prefix uses at most 4n + 8n ⌈log₂ n⌉ transmissions. Count each packet in the flight list, including both packets when two ports reach the same neighbor.

[Lean source](../DistributedAlgorithms/HSMessages.lean#L798)

```lean
/-- Main bound: for any initialized synchronous HS execution prefix through boundary `T`
(counting `(execute ids t).flight.length` for every `t ∈ {0, ..., T}`, including `start`),
at most `4 * n + 8 * n * Nat.clog 2 n` single-hop transmissions occur. -/
theorem messageCount_le_logarithmic {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (T : Nat) :
    messageCount ids T ≤ 4 * n + 8 * n * Nat.clog 2 n := by
  rw [messageCount_eq_prefixMessages_succ]
  exact prefixMessages_le_logarithmic ids inj (T + 1)
```

## Supporting definitions and lemmas

#### powerOfTwo_message_lower_bound

With bit-reversed integer identifiers on a bidirectional ring of size 2^m and m ≥ 1, the actual execution uses at least (n/2)(m + 1) sends before a boundary with exactly one elected process.

[Lean source](../DistributedAlgorithms/ComparisonRingLowerBound.lean#L1653)

```lean
/-- Frederickson–Lynch comparison-only message lower bound on synchronous bidirectional rings
of size `2 ^ (k + 1)` with explicit distinct bit-reversed IDs: every deterministic
comparison-only protocol whose finite run has a unique elected process at boundary `T`
performs at least `2 ^ k * (k + 2)` actual message sends before boundary `T`. -/
theorem powerOfTwo_message_lower_bound {S : Type u} {M : Type v}
    (P : Protocol S M) (k T : Nat)
    (huniq : UniqueElected P (revId (k + 1)) T) :
    2 ^ k * (k + 2) ≤ totalSends P (revId (k + 1)) T := by
  have hact : 2 ^ k ≤ activityCount P (revId (k + 1)) T :=
    activity_ge_half_of_uniqueElected P k T huniq
  have hmono : sumNat (2 ^ k) (bandWeight k) ≤
      sumNat (activityCount P (revId (k + 1)) T) (bandWeight k) :=
    sumNat_mono_bound hact (bandWeight k)
  have hpot : sumNat (activityCount P (revId (k + 1)) T) (bandWeight k) ≤
      totalSends P (revId (k + 1)) T :=
    potential_le_totalSends P k T
  rw [← sumNat_bandWeight_full k]
  exact Nat.le_trans hmono hpot
```

#### revId_window_order_equiv_shift

For a window of length at most 2^j, shifts by multiples of 2^j retain the order of all its identifiers, even when the window wraps around the ring.

[Lean source](../DistributedAlgorithms/ComparisonRingLowerBound.lean#L1273)

```lean
/-- Shifts by multiples of `2 ^ j` preserve all ID comparisons in any cyclic window of length `≤ 2 ^ j`,
including wrap-around. -/
theorem revId_window_order_equiv_shift {j m : Nat} (hjm : j ≤ m)
    (i : Fin (2 ^ m)) (a b r : Nat) (hlen : a + b + 1 ≤ 2 ^ j) :
    ∀ u < a + b + 1, ∀ v < a + b + 1,
      revId m (windowPos i a u) < revId m (windowPos i a v) ↔
        revId m (windowPos (advance i (r * 2 ^ j)) a u) <
          revId m (windowPos (advance i (r * 2 ^ j)) a v) := by
  intro u hu v hv
  let x : Fin (2 ^ m) := retreat i a
  have h1 : windowPos i a u = advance x u := rfl
  have h2 : windowPos i a v = advance x v := rfl
  have h3 : windowPos (advance i (r * 2 ^ j)) a u = advance (advance x (r * 2 ^ j)) u := by
    unfold windowPos
    rw [retreat_advance_comm]
  have h4 : windowPos (advance i (r * 2 ^ j)) a v = advance (advance x (r * 2 ^ j)) v := by
    unfold windowPos
    rw [retreat_advance_comm]
  rw [h1, h2, h3, h4]
  by_cases huv : u = v
  · subst huv
    simp
  · have hmod_ne : (advance x u).val % 2 ^ j ≠ (advance x v).val % 2 ^ j := by
      rw [revId_advance_mod_eq hjm, revId_advance_mod_eq hjm]
      exact add_mod_ne_of_lt (by omega) (by omega) huv
    have hrev_ne : bitRev j (advance x u).val ≠ bitRev j (advance x v).val := by
      intro heq
      exact hmod_ne (bitRev_inj_mod j _ _ heq)
    have hshift_u : bitRev j (advance (advance x (r * 2 ^ j)) u).val =
        bitRev j (advance x u).val := by
      rw [← bitRev_mod j (advance (advance x (r * 2 ^ j)) u).val,
          ← bitRev_mod j (advance x u).val,
          revId_advance_shift_mod_eq hjm x r u]
    have hshift_v : bitRev j (advance (advance x (r * 2 ^ j)) v).val =
        bitRev j (advance x v).val := by
      rw [← bitRev_mod j (advance (advance x (r * 2 ^ j)) v).val,
          ← bitRev_mod j (advance x v).val,
          revId_advance_shift_mod_eq hjm x r v]
    have hrev_ne' : bitRev j (advance (advance x (r * 2 ^ j)) u).val ≠
        bitRev j (advance (advance x (r * 2 ^ j)) v).val := by
      rw [hshift_u, hshift_v]
      exact hrev_ne
    unfold revId
    rw [bitRev_lt_iff_of_ne hjm hrev_ne, bitRev_lt_iff_of_ne hjm hrev_ne', hshift_u, hshift_v]
```

#### round_charge_le_roundSends

Each active direction contributes one increase to the activity count. The charge covers a round with both directions active without counting any slot twice.

[Lean source](../DistributedAlgorithms/ComparisonRingLowerBound.lean#L1600)

```lean
theorem round_charge_le_roundSends {S : Type u} {M : Type v}
    (P : Protocol S M) (k t : Nat) :
    sumNat (activityCount P (revId (k + 1)) (t + 1)) (bandWeight k) ≤
      sumNat (activityCount P (revId (k + 1)) t) (bandWeight k) +
        roundSends P (revId (k + 1)) t := by
  let q := activityCount P (revId (k + 1)) t
  have hact_eq : activityCount P (revId (k + 1)) (t + 1) =
      q + (if 0 < countRight P (revId (k + 1)) t then 1 else 0) +
        (if 0 < countLeft P (revId (k + 1)) t then 1 else 0) := by
    dsimp only [q, activityCount, activeRightCount, activeLeftCount]
    omega
  rw [hact_eq]
  change sumNat (q + (if 0 < countRight P (revId (k + 1)) t then 1 else 0) +
      (if 0 < countLeft P (revId (k + 1)) t then 1 else 0)) (bandWeight k) ≤
    sumNat q (bandWeight k) + (countRight P (revId (k + 1)) t + countLeft P (revId (k + 1)) t)
  by_cases hr : 0 < countRight P (revId (k + 1)) t
  · by_cases hl : 0 < countLeft P (revId (k + 1)) t
    · rw [ite_eq_left hr, ite_eq_left hl]
      simp only [sumNat]
      have hcr : bandWeight k q ≤ countRight P (revId (k + 1)) t :=
        bandWeight_le_countRight P k t hr
      have hcl : bandWeight k q ≤ countLeft P (revId (k + 1)) t :=
        bandWeight_le_countLeft P k t hl
      have hmono : bandWeight k (q + 1) ≤ bandWeight k q :=
        bandWeight_antitone k (Nat.le_succ q)
      omega
    · rw [ite_eq_left hr, ite_eq_right hl, Nat.add_zero]
      simp only [sumNat]
      have hcr : bandWeight k q ≤ countRight P (revId (k + 1)) t :=
        bandWeight_le_countRight P k t hr
      omega
  · by_cases hl : 0 < countLeft P (revId (k + 1)) t
    · rw [ite_eq_right hr, ite_eq_left hl, Nat.add_zero]
      simp only [sumNat]
      have hcl : bandWeight k q ≤ countLeft P (revId (k + 1)) t :=
        bandWeight_le_countLeft P k t hl
      omega
    · rw [ite_eq_right hr, ite_eq_right hl, Nat.add_zero, Nat.add_zero]
      omega
```

#### stateAt_window_equiv

Earlier rounds with any clockwise or counterclockwise sends delimit the window. Matching identifier order gives matching control state and a consistent renaming of stored identifiers.

[Lean source](../DistributedAlgorithms/ComparisonRingLowerBound.lean#L776)

```lean
/-- Derived run symmetry: any order-preserving renaming mapping the relevant window at `i`
to the relevant window at `j` maps process `i`'s local state to process `j`'s local state. -/
theorem stateAt_window_equiv (P : Protocol S M) (idOf : Fin n → Nat) :
    ∀ t (i j : Fin n) (ρ : Nat → Nat),
      (∀ u < activeRightCount P idOf t + activeLeftCount P idOf t + 1,
        ρ (idOf (windowPos i (activeRightCount P idOf t) u)) =
          idOf (windowPos j (activeRightCount P idOf t) u)) →
      OrderPreservingOn (windowIds idOf i (activeRightCount P idOf t) (activeLeftCount P idOf t)) ρ →
      stateAt P idOf t j = (stateAt P idOf t i).mapIds ρ := by
  intro t
  induction t with
  | zero =>
    intro i j ρ hmap hop
    have hij : ρ (idOf i) = idOf j := by
      have h0 := hmap 0 (by simp [activeRightCount, activeLeftCount])
      change ρ (idOf (windowPos i 0 0)) = idOf (windowPos j 0 0) at h0
      rw [windowPos_self, windowPos_self] at h0
      exact h0
    have hop0 : OrderPreservingOn [idOf i] ρ := by
      apply hop.mono
      intro x hx
      cases hx with
      | head => exact self_mem_windowIds idOf i 0 0
      | tail _ hnil => cases hnil
    simp only [stateAt]
    rw [← hij]
    exact P.init_equiv n (idOf i) ρ hop0
  | succ t ih =>
    intro i j ρ hmap' hop'
    let a := activeRightCount P idOf t
    let b := activeLeftCount P idOf t
    let a' := activeRightCount P idOf (t + 1)
    let b' := activeLeftCount P idOf (t + 1)
    have ha : a ≤ a' := by
      dsimp only [a, a', activeRightCount]; split <;> omega
    have hb : b ≤ b' := by
      dsimp only [b, b', activeLeftCount]; split <;> omega
    let d := a' - a
    have hda : a' = a + d := by omega
    have hij : ρ (idOf i) = idOf j := by
      have h := hmap' a' (by change a' < a' + b' + 1; omega)
      change ρ (idOf (windowPos i a' a')) = idOf (windowPos j a' a') at h
      rw [windowPos_self, windowPos_self] at h
      exact h
    have hmap_self : ∀ u < a + b + 1,
        ρ (idOf (windowPos i a u)) = idOf (windowPos j a u) := by
      intro u hu
      have h := hmap' (u + d) (by change u + d < a' + b' + 1; omega)
      change ρ (idOf (windowPos i a' (u + d))) = idOf (windowPos j a' (u + d)) at h
      rw [hda, windowPos_add_a, windowPos_add_a] at h
      exact h
    have hop_self : OrderPreservingOn (windowIds idOf i a b) ρ :=
      hop'.mono (fun x hx => windowIds_mono ha hb hx)
    have hst : stateAt P idOf t j = (stateAt P idOf t i).mapIds ρ :=
      ih i j ρ hmap_self hop_self
    have hinL : sentRight P idOf t (prev j) = mapOptMsg ρ (sentRight P idOf t (prev i)) := by
      by_cases hpos : 0 < countRight P idOf t
      · have ha' : a' = a + 1 := by
          dsimp only [a, a', activeRightCount]; rw [ite_eq_left hpos]
        have hmap_prev : ∀ u < a + b + 1,
            ρ (idOf (windowPos (prev i) a u)) = idOf (windowPos (prev j) a u) := by
          intro u hu
          have h := hmap' u (by change u < a' + b' + 1; omega)
          change ρ (idOf (windowPos i a' u)) = idOf (windowPos j a' u) at h
          rw [ha', ← windowPos_prev, ← windowPos_prev] at h
          exact h
        have hop_prev : OrderPreservingOn (windowIds idOf (prev i) a b) ρ := by
          apply hop'.mono
          intro x hx
          change x ∈ windowIds idOf i a' b'
          rw [ha']
          exact windowIds_prev_subset hb hx
        have hst_prev : stateAt P idOf t (prev j) = (stateAt P idOf t (prev i)).mapIds ρ :=
          ih (prev i) (prev j) ρ hmap_prev hop_prev
        have hid_prev : ρ (idOf (prev i)) = idOf (prev j) := by
          have h := hmap_prev a (by omega)
          rw [windowPos_self, windowPos_self] at h
          exact h
        have hop_sr : OrderPreservingOn (idOf (prev i) :: (stateAt P idOf t (prev i)).ids) ρ := by
          apply hop_prev.mono
          intro x hx
          cases hx with
          | head => exact self_mem_windowIds idOf (prev i) a b
          | tail _ hx' => exact stateAt_ids_in_window P idOf t (prev i) x hx'
        unfold sentRight
        rw [← hid_prev, hst_prev]
        exact P.sendRight_equiv n t (idOf (prev i)) (stateAt P idOf t (prev i)) ρ hop_sr
      · have hzero : countRight P idOf t = 0 := by omega
        rw [sentRight_eq_none_of_countRight_eq_zero P idOf t hzero (prev j),
            sentRight_eq_none_of_countRight_eq_zero P idOf t hzero (prev i)]
        rfl
    have hinR : sentLeft P idOf t (advance j 1) = mapOptMsg ρ (sentLeft P idOf t (advance i 1)) := by
      by_cases hpos : 0 < countLeft P idOf t
      · have hb' : b' = b + 1 := by
          dsimp only [b, b', activeLeftCount]; rw [ite_eq_left hpos]
        have hmap_next : ∀ u < a + b + 1,
            ρ (idOf (windowPos (advance i 1) a u)) = idOf (windowPos (advance j 1) a u) := by
          intro u hu
          have h := hmap' (u + 1 + d) (by change u + 1 + d < a' + b' + 1; omega)
          change ρ (idOf (windowPos i a' (u + 1 + d))) =
            idOf (windowPos j a' (u + 1 + d)) at h
          rw [hda, windowPos_add_a, windowPos_add_a, ← windowPos_next, ← windowPos_next] at h
          exact h
        have hop_next : OrderPreservingOn (windowIds idOf (advance i 1) a b) ρ := by
          apply hop'.mono
          intro x hx
          change x ∈ windowIds idOf i a' b'
          rw [hb']
          exact windowIds_next_subset ha hx
        have hst_next : stateAt P idOf t (advance j 1) = (stateAt P idOf t (advance i 1)).mapIds ρ :=
          ih (advance i 1) (advance j 1) ρ hmap_next hop_next
        have hid_next : ρ (idOf (advance i 1)) = idOf (advance j 1) := by
          have h := hmap_next a (by omega)
          rw [windowPos_self, windowPos_self] at h
          exact h
        have hop_sl : OrderPreservingOn (idOf (advance i 1) :: (stateAt P idOf t (advance i 1)).ids) ρ := by
          apply hop_next.mono
          intro x hx
          cases hx with
          | head => exact self_mem_windowIds idOf (advance i 1) a b
          | tail _ hx' => exact stateAt_ids_in_window P idOf t (advance i 1) x hx'
        unfold sentLeft
        rw [← hid_next, hst_next]
        exact P.sendLeft_equiv n t (idOf (advance i 1)) (stateAt P idOf t (advance i 1)) ρ hop_sl
      · have hzero : countLeft P idOf t = 0 := by omega
        rw [sentLeft_eq_none_of_countLeft_eq_zero P idOf t hzero (advance j 1),
            sentLeft_eq_none_of_countLeft_eq_zero P idOf t hzero (advance i 1)]
        rfl
    have hop_step : OrderPreservingOn
        (idOf i :: ((stateAt P idOf t i).ids ++
          (optMsgIds (sentRight P idOf t (prev i)) ++
            optMsgIds (sentLeft P idOf t (advance i 1))))) ρ := by
      apply hop'.mono
      intro x hx
      change x ∈ windowIds idOf i a' b'
      cases hx with
      | head => exact self_mem_windowIds idOf i a' b'
      | tail _ hrest =>
        rcases List.mem_append.mp hrest with hst_x | hmsgs
        · exact windowIds_mono ha hb (stateAt_ids_in_window P idOf t i x hst_x)
        · rcases List.mem_append.mp hmsgs with hinL_x | hinR_x
          · cases hsr : sentRight P idOf t (prev i) with
            | none => rw [hsr] at hinL_x; cases hinL_x
            | some m =>
              rw [hsr] at hinL_x
              have hpos : 0 < countRight P idOf t := countRight_pos_of_some P idOf t (prev i) hsr
              have ha' : a' = a + 1 := by dsimp only [a, a', activeRightCount]; rw [ite_eq_left hpos]
              rw [ha']
              have hsub := sendRight_ids_subset P n t (idOf (prev i)) (stateAt P idOf t (prev i)) hsr x hinL_x
              cases hsub with
              | head => exact windowIds_prev_subset hb (self_mem_windowIds idOf (prev i) a b)
              | tail _ hprev => exact windowIds_prev_subset hb (stateAt_ids_in_window P idOf t (prev i) x hprev)
          · cases hsl : sentLeft P idOf t (advance i 1) with
            | none => rw [hsl] at hinR_x; cases hinR_x
            | some m =>
              rw [hsl] at hinR_x
              have hpos : 0 < countLeft P idOf t := countLeft_pos_of_some P idOf t (advance i 1) hsl
              have hb' : b' = b + 1 := by dsimp only [b, b', activeLeftCount]; rw [ite_eq_left hpos]
              rw [hb']
              have hsub := sendLeft_ids_subset P n t (idOf (advance i 1)) (stateAt P idOf t (advance i 1)) hsl x hinR_x
              cases hsub with
              | head => exact windowIds_next_subset ha (self_mem_windowIds idOf (advance i 1) a b)
              | tail _ hnext => exact windowIds_next_subset ha (stateAt_ids_in_window P idOf t (advance i 1) x hnext)
    rw [stateAt_succ, stateAt_succ, ← hij, hst, hinL, hinR]
    exact P.step_equiv n t (idOf i) (stateAt P idOf t i)
      (sentRight P idOf t (prev i)) (sentLeft P idOf t (advance i 1)) ρ hop_step
```

#### generalId_log_injective

Two terminal block sizes make the hierarchy fit exactly, including odd ring sizes and sizes that are not powers of nine. The identifier records the order of the block and the position within it.

[Lean source](../DistributedAlgorithms/GeneralComparisonRingLowerBound.lean#L437)

```lean
/-- Injectivity of the log-instantiated ID assignment for every ring size `n ≥ 9 ^ 4`. -/
theorem generalId_log_injective {n : Nat} (hn : 9 ^ 4 ≤ n) :
    Function.Injective (generalId n (Nat.log 9 n / 2)) := by
  have hlog4 : 4 ≤ Nat.log 9 n := by
    by_cases h : 4 ≤ Nat.log 9 n
    · exact h
    · exfalso
      have hle : 9 ^ (Nat.log 9 n + 1) ≤ 9 ^ 4 := nine_pow_le_nine_pow (by omega)
      have hlt : n < 9 ^ (Nat.log 9 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
      omega
  have hd : 2 ≤ Nat.log 9 n / 2 := by omega
  have hn' : 9 ^ (2 * (Nat.log 9 n / 2)) ≤ n :=
    Nat.le_trans (nine_pow_le_nine_pow (by omega)) (Nat.pow_log_le_self 9 (by omega))
  exact generalId_injective hd hn'
```

#### general_message_lower_bound_log_explicit

On a reliable synchronous bidirectional ring of size n ≥ 9⁴, the constructed identifiers force 162 times the send count to be at least n(⌊log₉ n⌋ − 5), with subtraction truncated at zero. The count covers both directed ports and ends at a boundary with exactly one elected process.

[Lean source](../DistributedAlgorithms/GeneralComparisonRingLowerBound.lean#L471)

```lean
/-- Division-free explicit `Ω(n log n)` form of `general_message_lower_bound_log`. -/
theorem general_message_lower_bound_log_explicit {S : Type u} {M : Type v}
    (P : Protocol S M) (n T : Nat) [NeZero n]
    (hn : 9 ^ 4 ≤ n)
    (huniq : UniqueElected P (generalId n (Nat.log 9 n / 2)) T) :
    n * (Nat.log 9 n - 5) ≤ 162 * totalSends P (generalId n (Nat.log 9 n / 2)) T := by
  have hbase := general_message_lower_bound_log P n T hn huniq
  have h1 : n * (Nat.log 9 n - 5) ≤ n * (2 * (Nat.log 9 n / 2 - 2)) :=
    Nat.mul_le_mul_left n (by omega)
  have h2 : n * (2 * (Nat.log 9 n / 2 - 2)) = 2 * (n * (Nat.log 9 n / 2 - 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc]
  omega
```

#### round_charge_le_roundSends_of_peers

Equivalent windows give the same send decision on each port. When both ports are active, their occupied slots pay for two increases, even across a window-size threshold.

[Lean source](../DistributedAlgorithms/GeneralComparisonRingLowerBound.lean#L91)

```lean
theorem round_charge_le_roundSends_of_peers {S : Type u} {M : Type v} {n : Nat} [NeZero n]
    (P : Protocol S M) (idOf : Fin n → Nat) (w : Nat → Nat)
    (hw_anti : ∀ q₁ q₂, q₁ ≤ q₂ → w q₂ ≤ w q₁)
    (hw_peers : ∀ q, HasWindowPeers idOf (q + 1) (w q)) (t : Nat) :
    sumNat (activityCount P idOf (t + 1)) w ≤
      sumNat (activityCount P idOf t) w + roundSends P idOf t := by
  let q := activityCount P idOf t
  have hact_eq : activityCount P idOf (t + 1) =
      q + (if 0 < countRight P idOf t then 1 else 0) +
        (if 0 < countLeft P idOf t then 1 else 0) := by
    dsimp only [q, activityCount, activeRightCount, activeLeftCount]
    omega
  rw [hact_eq]
  change sumNat (q + (if 0 < countRight P idOf t then 1 else 0) +
      (if 0 < countLeft P idOf t then 1 else 0)) w ≤
    sumNat q w + (countRight P idOf t + countLeft P idOf t)
  by_cases hr : 0 < countRight P idOf t
  · by_cases hl : 0 < countLeft P idOf t
    · rw [ite_eq_left hr, ite_eq_left hl]
      simp only [sumNat]
      have hcr : w q ≤ countRight P idOf t :=
        countRight_ge_of_peers P idOf t (hw_peers q) hr (Nat.le_refl _)
      have hcl : w q ≤ countLeft P idOf t :=
        countLeft_ge_of_peers P idOf t (hw_peers q) hl (Nat.le_refl _)
      have hmono : w (q + 1) ≤ w q := hw_anti q (q + 1) (Nat.le_succ q)
      omega
    · rw [ite_eq_left hr, ite_eq_right hl, Nat.add_zero]
      simp only [sumNat]
      have hcr : w q ≤ countRight P idOf t :=
        countRight_ge_of_peers P idOf t (hw_peers q) hr (Nat.le_refl _)
      omega
  · by_cases hl : 0 < countLeft P idOf t
    · rw [ite_eq_right hr, ite_eq_left hl, Nat.add_zero]
      simp only [sumNat]
      have hcl : w q ≤ countLeft P idOf t :=
        countLeft_ge_of_peers P idOf t (hw_peers q) hl (Nat.le_refl _)
      omega
    · simp only [ite_eq_right hr, ite_eq_right hl, Nat.add_zero]
      omega
```

#### inbox_contains

A packet in flight appears in its destination’s inbox.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L28)

```lean
/-- A packet in flight appears in its destination's inbox. -/
theorem inbox_contains {n : Nat} (flight : List (Transit n)) (i : Fin n) (p : Packet)
    (h : Transit.mk i p ∈ flight) : p ∈ inbox flight i := by
  simp only [inbox, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨⟨i, p⟩, ⟨h, rfl⟩, rfl⟩
```

#### localRound_emits_of_mem

Finishing the round retains a send produced by receipt.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L20)

```lean
/-- A batch send is retained when the round finishes. -/
theorem localRound_emits_of_mem (own : Nat) (s : Local) (ps : List Packet)
    (p : Packet) (out : Side × Packet) (hp : p ∈ ps)
    (hemits : ∀ s, out ∈ (receive own s p).2) :
    out ∈ (localRound own s ps).2 := by
  simp only [localRound, List.mem_append]
  exact Or.inl (receiveAll_emits_of_mem own _ ps p out hp hemits)
```

#### step_contains_send

A node’s outbox send appears in the next configuration.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L34)

```lean
/-- A send in one node's round is present in the next configuration. -/
theorem step_contains_send {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (port : Side) (p : Packet)
    (h : (port, p) ∈ (localRound (ids i) (c.nodes i) (inbox c.flight i)).2) :
    Transit.mk (route i port) p ∈ (step ids c).flight := by
  simp only [step, List.mem_flatMap, List.mem_finRange, true_and, send, List.mem_map]
  exact ⟨i, (port, p), h, rfl⟩
```

#### step_forwards_out

A larger probe with remaining budget is forwarded in the next configuration.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L51)

```lean
/-- A larger outgoing probe advances one hop, despite all other receipts. -/
theorem step_forwards_out {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (id k rem : Nat) (side : Side)
    (hlt : ids i < id)
    (hp : Transit.mk i (.out id k side (rem + 1)) ∈ c.flight) :
    Transit.mk (route i side) (.out id k side rem) ∈ (step ids c).flight := by
  apply step_contains_reaction ids c i _ side _ hp
  intro s
  simp [receive, Nat.ne_of_gt hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]
```

#### step_forwards_reply

A reply is forwarded by a node with a different ID.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L71)

```lean
/-- A reply is forwarded independently of the intermediate node's state. -/
theorem step_forwards_reply {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (id k : Nat) (side : Side)
    (hne : id ≠ ids i)
    (hp : Transit.mk i (.reply id k side) ∈ c.flight) :
    Transit.mk (route i side.reverse) (.reply id k side) ∈ (step ids c).flight := by
  apply step_contains_reaction ids c i _ side.reverse _ hp
  intro s
  simp [receive, hne]
```

#### step_replies_at_boundary

A larger probe at its boundary produces a reply in the next configuration.

[Lean source](../DistributedAlgorithms/HSLiveness.lean#L61)

```lean
/-- A larger probe at its boundary sends a reply towards its origin. -/
theorem step_replies_at_boundary {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (c : Config n) (i : Fin n) (id k : Nat) (side : Side)
    (hlt : ids i < id)
    (hp : Transit.mk i (.out id k side 0) ∈ c.flight) :
    Transit.mk (route i side.reverse) (.reply id k side) ∈ (step ids c).flight := by
  apply step_contains_reaction ids c i _ side.reverse _ hp
  intro s
  simp [receive, Nat.ne_of_gt hlt, Nat.not_lt_of_ge (Nat.le_of_lt hlt)]
```

#### DescendingFrom

Number the offsets from the chosen first process through n−1. Larger offsets have strictly smaller IDs. The closing edge leads back to the maximum.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L8)

```lean
/-- Starting at `first`, the IDs strictly decrease at offsets 0 through n-1. -/
def DescendingFrom (uid : Fin n → Nat) (first : Fin n) : Prop :=
  ∀ a b : Nat, a < b → b < n → uid (advance first b) < uid (advance first a)
```

#### IsMaximum

The specification asks that every ID be at most the ID at this process.

[Lean source](../DistributedAlgorithms/LCR.lean#L20)

```lean
def IsMaximum (uid : Fin n → Nat) (i : Fin n) := ∀ j, uid j ≤ uid i
```

#### budget_balance

The budget already accumulated plus the triangular number for the remaining rounds equals the original triangular number.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L99)

```lean
private theorem budget_balance (n t : Nat) :
    roundBudget n t + triangle (n-t) = triangle n := by
  induction t with
  | zero => simp [roundBudget]
  | succ t ih =>
    rw [roundBudget]
    by_cases ht : t < n
    · have step := triangle_succ (n-(t+1))
      rw [show n-(t+1)+1 = n-t by omega] at step
      omega
    · simp_all [Nat.sub_eq_zero_of_le (show n ≤ t by omega),
        Nat.sub_eq_zero_of_le (show n ≤ t+1 by omega)]
```

#### maximum_exists

The IDs form a nonempty finite list of natural numbers. Some process holds its largest entry.

[Lean source](../DistributedAlgorithms/LCR.lean#L96)

```lean
theorem maximum_exists (uid : Fin n → Nat) : ∃ i, IsMaximum uid i := by
  let values := (List.finRange n).map uid
  have mem (j : Fin n) : uid j ∈ values := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  let first : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have nonempty := List.ne_nil_of_mem (mem first)
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (List.max_mem (l := values) nonempty)
  exact ⟨i, fun j => hi ▸ List.le_max_of_mem (mem j)⟩
```

#### mem_possibleSenders

Membership is equivalent to having an offset k such that t ≤ k < n.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L31)

```lean
private theorem mem_possibleSenders {first j : Fin n} {t : Nat} :
    j ∈ possibleSenders first t ↔ ∃ k, t ≤ k ∧ k < n ∧ advance first k = j := by
  simp only [possibleSenders, List.mem_map, List.mem_range'_1]
  constructor <;> rintro ⟨k, hk, rest⟩ <;> exact ⟨k, by grind⟩
```

#### messages_le_rounds

Adding the per-round bound over t rounds gives at most t times n sends.

[Lean source](../DistributedAlgorithms/LCR.lean#L125)

```lean
theorem messages_le_rounds (uid : Fin n → Nat) (t : Nat) : messages uid t ≤ t * n := by
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    simpa [messages, Nat.succ_mul] using Nat.add_le_add ih (sends_le uid t)
```

#### messages_le_square

At most n sends occur in each of the first n rounds. Silence thereafter bounds every prefix by n².

[Lean source](../DistributedAlgorithms/LCR.lean#L131)

```lean
/-- Bound for every prefix, including unboundedly many rounds after election. -/
theorem messages_le_square (uid : Fin n → Nat) (t : Nat) : messages uid t ≤ n ^ 2 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    by_cases ht : n ≤ t
    · have empty : ((List.finRange n).filter fun i => (outgoing uid t i).isSome) = [] := by
        apply List.filter_eq_nil_iff.mpr
        simp [quiet uid ht]
      simpa [messages, sends, empty] using ih
    · simpa [Nat.pow_two] using
        Nat.le_trans (messages_le_rounds uid (t+1)) (Nat.mul_le_mul_right n (by omega : t+1 ≤ n))
```

#### possibleSenders

List positions at offsets t through n−1 after the maximum. The list is empty once t reaches n.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L28)

```lean
private def possibleSenders (first : Fin n) (t : Nat) :=
  (List.range' t (n - t)).map (advance first)
```

#### quiet

A candidate forwarded after a whole lap would have passed its own origin, where its ID cannot be strictly larger than itself. All later outgoing slots are empty.

[Lean source](../DistributedAlgorithms/LCR.lean#L46)

```lean
theorem quiet (uid : Fin n → Nat) {t : Nat} (ht : n ≤ t) (j : Fin n) :
    outgoing uid t j = none := by
  obtain ⟨i, rfl⟩ := advance_onto j t
  cases h : outgoing uid t (advance i t) with
  | none => rfl
  | some v =>
    obtain ⟨rfl, path⟩ := (packet_path uid i t v).mp h
    have impossible := path n (Nat.pos_of_ne_zero (NeZero.ne n)) ht
    simp at impossible
```

#### roundBudget

Accumulate the per-round allowances. Natural-number subtraction bottoms out at zero, so nothing is added after n rounds.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L86)

```lean
private def roundBudget (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => roundBudget n t + (n-t)
```

#### sends_le

Each process has at most one outgoing slot, giving at most n sends in a round.

[Lean source](../DistributedAlgorithms/LCR.lean#L121)

```lean
theorem sends_le (uid : Fin n → Nat) (t : Nat) : sends uid t ≤ n := by
  simpa [sends] using
    (List.length_filter_le (fun i => (outgoing uid t i).isSome) (List.finRange n))
```

#### triangle

The total allowance for a ring of size n is the natural number n(n+1)/2.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L90)

```lean
private def triangle (n : Nat) := n * (n+1) / 2
```

#### triangle_succ

Increasing k to k+1 increases the triangular number by exactly k+1.

[Lean source](../DistributedAlgorithms/LCRComplexity.lean#L92)

```lean
private theorem triangle_succ (k : Nat) : triangle (k+1) = triangle k + (k+1) := by
  unfold triangle
  have eq : (k+1) * (k+1+1) = k * (k+1) + 2*(k+1) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.two_mul]
    <;> omega
  omega
```

#### elected_iff

At boundary n times the minimum ID, its origin receives its own token and remains the only elected process.

[Lean source](../DistributedAlgorithms/NumericElection.lean#L507)

```lean
/-- Exact election characterization at every round boundary `t`: process `j`'s persistent
`elected` flag is `true` iff `uid m * n ≤ t` and `j = m`. -/
theorem elected_iff {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) (t : Nat) (j : Fin n) :
    (state cfg t j).elected = true ↔ cfg.uid m * n ≤ t ∧ j = m := by
  have hEnd : cfg.uid m * n = phaseStart cfg m + n := phaseEnd_eq_phaseStart_add cfg m
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases h1 : t ≤ phaseStart cfg m
  · rw [state_before_start hm h1 j]
    constructor
    · intro h
      cases h
    · intro ⟨hge, _⟩
      omega
  · by_cases h2 : t < phaseEnd cfg m
    · have hd1 : 1 ≤ t - phaseStart cfg m := by omega
      have hdlt : t - phaseStart cfg m < n := by
        unfold phaseEnd at h2
        omega
      have heq : phaseStart cfg m + (t - phaseStart cfg m) = t := by omega
      have ⟨helec, _, _⟩ := state_in_phase hm (t - phaseStart cfg m) hd1 hdlt j
      rw [heq] at helec
      rw [helec]
      constructor
      · intro h
        cases h
      · intro ⟨hge, _⟩
        unfold phaseEnd at h2
        omega
    · have hge : phaseEnd cfg m ≤ t := by omega
      rw [state_at_or_after_phaseEnd hm hge j]
      unfold quietState
      by_cases hjm : j = m
      · rw [ite_eq_left hjm]
        exact ⟨fun _ => ⟨hge, hjm⟩, fun _ => rfl⟩
      · rw [ite_eq_right hjm]
        constructor
        · intro h
          cases h
        · intro ⟨_, heq⟩
          exact absurd heq hjm
```

#### localSend

A queued token takes the next clockwise send slot. An eligible process can originate only at the start of its own phase.

[Lean source](../DistributedAlgorithms/NumericElection.lean#L30)

```lean
/-- Local message-generation handler producing a process's clockwise outgoing slot for round `r`.
Depends only on the known ring size `n`, the process's own UID `myUid`, the common round index `r`,
and its boundary-`r` local state `st`. -/
def localSend (n myUid r : Nat) (st : LocalState) : Option Nat :=
  match st.pending, st.active with
  | some v, _ => some v
  | none, true => if r = (myUid - 1) * n then some myUid else none
  | none, false => none
```

#### outSlot_during_phase

In the minimum ID’s phase, exactly one clockwise slot is occupied per round. Its source advances one edge each round.

[Lean source](../DistributedAlgorithms/NumericElection.lean#L429)

```lean
/-- During the `n` rounds of `m`'s dedicated phase, the unique occupied clockwise outgoing slot
at round `(uid m - 1) * n + d` (`d < n`) is `advance m d`, carrying `uid m`. -/
theorem outSlot_during_phase {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) {d : Nat} (hd : d < n) (j : Fin n) :
    outSlot cfg (phaseStart cfg m + d) j =
      if j = advance m d then some (cfg.uid m) else none := by
  cases d with
  | zero =>
      rw [Nat.add_zero, advance_zero]
      exact outSlot_at_start_eq hm j
  | succ d' =>
      exact outSlot_of_inPhaseShape hm (by omega) hd (state_in_phase hm (d' + 1) (by omega) hd) j
```

#### prefixSends_eq

No sends occur before the winning phase. Each of its n rounds adds one send, and all later phases stay quiet.

[Lean source](../DistributedAlgorithms/NumericElection.lean#L651)

```lean
/-- Exact occupied outgoing-slot count across any finite prefix of `t` rounds. -/
theorem prefixSends_eq {n : Nat} [NeZero n] {cfg : RingConfig n} {m : Fin n}
    (hm : IsMinUid cfg m) (t : Nat) :
    prefixSends cfg t = min n (t - phaseStart cfg m) := by
  have hEnd : phaseEnd cfg m = phaseStart cfg m + n := phaseEnd_eq_phaseStart_add cfg m
  induction t with
  | zero =>
      have h0 : 0 - phaseStart cfg m = 0 := by omega
      rw [prefixSends, h0, nat_min_eq_right (by omega)]
  | succ t ih =>
      rw [prefixSends, ih]
      by_cases h1 : t < phaseStart cfg m
      · rw [roundSends_before_start hm h1]
        have ha : t - phaseStart cfg m = 0 := by omega
        have hb : t + 1 - phaseStart cfg m = 0 := by omega
        rw [ha, hb, nat_min_eq_right (by omega)]
      · by_cases h2 : t < phaseEnd cfg m
        · have hd : t - phaseStart cfg m < n := by omega
          have heq : phaseStart cfg m + (t - phaseStart cfg m) = t := by omega
          have hr : roundSends cfg t = 1 := by
            rw [← heq]
            exact roundSends_during_phase hm hd
          rw [hr, nat_min_eq_right (by omega), nat_min_eq_right (by omega)]
          omega
        · have hge : phaseEnd cfg m ≤ t := by omega
          rw [roundSends_at_or_after_phaseEnd hm hge,
              nat_min_eq_left (by omega), nat_min_eq_left (by omega)]
          rfl
```

#### advance

Moving k steps adds k to the starting position modulo n. The protocol does not read this global coordinate.

[Lean source](../DistributedAlgorithms/Ring.lean#L7)

```lean
/-- Positions are available to the network semantics. Protocol messages carry only IDs. -/
def advance (i : Fin n) (k : Nat) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
```

#### advance_add

Walking a steps and then b steps reaches the same process as walking a+b steps at once.

[Lean source](../DistributedAlgorithms/Ring.lean#L15)

```lean
theorem advance_add (i : Fin n) (a b : Nat) :
    advance (advance i a) b = advance i (a + b) := by
  apply Fin.ext
  simp [advance, Nat.mod_add_mod, Nat.add_assoc]
```

#### advance_lap

Walking n steps clockwise returns to the starting process.

[Lean source](../DistributedAlgorithms/Ring.lean#L20)

```lean
@[simp] theorem advance_lap (i : Fin n) : advance i n = i := by
  apply Fin.ext
  simp [advance, Nat.mod_eq_of_lt i.isLt]
```

#### advance_onto

For a fixed destination and hop count there is a starting position that reaches that destination. This lets a proof reason backward from a send.

[Lean source](../DistributedAlgorithms/Ring.lean#L31)

```lean
theorem advance_onto (j : Fin n) (t : Nat) : ∃ i, advance i t = j := by
  induction t generalizing j with
  | zero => exact ⟨j, advance_zero _⟩
  | succ t ih =>
    obtain ⟨i, hi⟩ := ih (prev j)
    refine ⟨i, ?_⟩
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [← advance_add, hi, prev, advance_add, show n - 1 + 1 = n by omega, advance_lap]
```

#### advance_zero

Taking zero steps leaves the process at its starting position.

[Lean source](../DistributedAlgorithms/Ring.lean#L11)

```lean
@[simp] theorem advance_zero (i : Fin n) : advance i 0 = i := by
  apply Fin.ext
  simp [advance, Nat.mod_eq_of_lt i.isLt]
```

#### before_lap_ne

A positive walk shorter than one lap cannot reach its own starting process.

[Lean source](../DistributedAlgorithms/Ring.lean#L40)

```lean
theorem before_lap_ne (i : Fin n) {k : Nat} (hk : 0 < k) (hlt : k < n) :
    advance i k ≠ i := by
  intro eq
  have h := congrArg Fin.val eq
  change (i.val + k) % n = i.val at h
  by_cases hs : i.val + k < n
  · rw [Nat.mod_eq_of_lt hs] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := i.isLt; omega)] at h
    omega
```

#### prev

Messages arrive from the predecessor. A step backward is n−1 steps clockwise.

[Lean source](../DistributedAlgorithms/Ring.lean#L24)

```lean
def prev (i : Fin n) := advance i (n - 1)
```

#### prev_forward

The predecessor of the position at step t+1 is the position at step t.

[Lean source](../DistributedAlgorithms/Ring.lean#L26)

```lean
@[simp] theorem prev_forward (i : Fin n) (t : Nat) :
    prev (advance i (t+1)) = advance i t := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [prev, advance_add, show t + 1 + (n - 1) = t + n by omega, ← advance_add, advance_lap]
```

#### reaches_before_lap

Every other process lies at a positive offset less than n from the starting position.

[Lean source](../DistributedAlgorithms/Ring.lean#L51)

```lean
theorem reaches_before_lap (i j : Fin n) (hne : j ≠ i) :
    ∃ k, 0 < k ∧ k < n ∧ advance i k = j := by
  have hi := i.isLt
  have hj := j.isLt
  have hval : j.val ≠ i.val := fun h => hne (Fin.ext h)
  by_cases h : i.val < j.val
  · refine ⟨j.val - i.val, by omega, by omega, Fin.ext ?_⟩
    simp [advance, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · refine ⟨n - i.val + j.val, by omega, by omega, Fin.ext ?_⟩
    simp [advance, show i.val + (n - i.val + j.val) = j.val + n by omega, Nat.mod_eq_of_lt hj]
```

#### generalId_level_peers

A short window lies in two consecutive blocks, including across the end of the ring. Every parent contains a pair with the same block types and relative order, yielding distinct matching positions.

[Lean source](../DistributedAlgorithms/RingReplication.lean#L1011)

```lean
/-- Level-`i` replication theorem: for any `1 ≤ i ≤ d`, any position `x`, and any cyclic window
`[-a, b]` of length `a + b + 1 ≤ 9 ^ (d - i) * paramMin n d + 1`, there are `9 ^ (i - 1)` distinct
ring positions whose `[-a, b]` windows have the exact same pairwise strict ID order as `x`. -/
theorem generalId_level_peers {n d i : Nat} [NeZero n]
    (hd : 2 ≤ d) (hn : 9 ^ (2 * d) ≤ n) (hi1 : 1 ≤ i) (hid : i ≤ d)
    (x : Fin n) (a b : Nat) (hlen : a + b + 1 ≤ 9 ^ (d - i) * paramMin n d + 1) :
    ∃ g : Fin (9 ^ (i - 1)) → Fin n, Function.Injective g ∧
      ∀ r : Fin (9 ^ (i - 1)), ∀ u < a + b + 1, ∀ v < a + b + 1,
        generalId n d (windowPos x a u) < generalId n d (windowPos x a v) ↔
          generalId n d (windowPos (g r) a u) < generalId n d (windowPos (g r) a v) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  let start : Fin n := retreat x a
  let fBlk : Nat → Nat := fun w => blockLen n d (d - (j + 1)) (blockType (j + 1) w)
  have hstart_lt : start.val < sumNat (9 ^ (j + 1)) fBlk := by
    rw [← blockStart_eq_sumNat hid (9 ^ (j + 1)), blockStart_full hd hn hid]
    exact start.isLt
  obtain ⟨hw₁, hlo, hhi⟩ := findBlock_spec fBlk (9 ^ (j + 1)) start.val hstart_lt
  let w₁ := findBlock fBlk (9 ^ (j + 1)) start.val
  change w₁ < 9 ^ (j + 1) at hw₁
  rw [← blockStart_eq_sumNat hid] at hlo
  rw [← blockStart_eq_sumNat hid, blockStart_succ hid] at hhi
  let len₁ := blockLen n d (d - (j + 1)) (blockType (j + 1) w₁)
  let δ := start.val - blockStart n d (j + 1) w₁
  have hδ_lt : δ < len₁ := by dsimp only [δ, len₁, w₁]; omega
  let s₁ : Fin n := ⟨blockStart n d (j + 1) w₁, blockStart_lt_n hd hn hid hw₁⟩
  have hstart_eq : start = advance s₁ δ := by
    apply Fin.ext
    change start.val = (blockStart n d (j + 1) w₁ + δ) % n
    have hadd : blockStart n d (j + 1) w₁ + δ = start.val := by dsimp only [δ, w₁]; omega
    rw [hadd]
    exact (Nat.mod_eq_of_lt start.isLt).symm
  have hwin_x : ∀ u, windowPos x a u = advance s₁ (δ + u) := by
    intro u
    change advance start u = advance s₁ (δ + u)
    rw [hstart_eq, advance_add]
  let w₂ := (w₁ + 1) % 9 ^ (j + 1)
  let ty₁ := blockType (j + 1) w₁
  let ty₂ := blockType (j + 1) w₂
  let lt := decide (pathRank (j + 1) w₁ < pathRank (j + 1) w₂)
  let kOf : Fin (9 ^ j) → Nat := fun r => matchChildIdx (blockType j r.val) ty₁ ty₂ lt
  let w₁' : Fin (9 ^ j) → Nat := fun r => r.val * 9 + kOf r
  have hk_lt : ∀ r : Fin (9 ^ j), kOf r < 8 := fun r =>
    (matchChildIdx_spec (blockType j r.val) ty₁ ty₂ lt).1
  have hw₁'_succ_lt : ∀ r : Fin (9 ^ j), w₁' r + 1 < 9 ^ (j + 1) := by
    intro r
    have hk := hk_lt r
    have hr := r.isLt
    rw [Nat.pow_succ]
    dsimp only [w₁']
    omega
  have hw₁'_lt : ∀ r : Fin (9 ^ j), w₁' r < 9 ^ (j + 1) := fun r =>
    Nat.lt_of_succ_lt (hw₁'_succ_lt r)
  let s₁' : Fin (9 ^ j) → Fin n :=
    fun r => ⟨blockStart n d (j + 1) (w₁' r), blockStart_lt_n hd hn hid (hw₁'_lt r)⟩
  let g : Fin (9 ^ j) → Fin n := fun r => advance (s₁' r) (δ + a)
  refine ⟨g, ?_, ?_⟩
  · intro r₁ r₂ hEq
    have hs : s₁' r₁ = s₁' r₂ := advance_injective (δ + a) hEq
    have hbs : blockStart n d (j + 1) (w₁' r₁) = blockStart n d (j + 1) (w₁' r₂) :=
      congrArg Fin.val hs
    have hw : w₁' r₁ = w₁' r₂ := blockStart_injective hd hn hid hbs
    have hk₁ := hk_lt r₁
    have hk₂ := hk_lt r₂
    dsimp only [w₁'] at hw
    exact Fin.ext (by omega)
  · intro r u hu v hv
    obtain ⟨hk8, htyL, htyR, hlt_spec⟩ := matchChildIdx_spec (blockType j r.val) ty₁ ty₂ lt
    change kOf r < 8 at hk8
    have hk9 : kOf r < 9 := Nat.lt_trans hk8 (by decide)
    have hks9 : kOf r + 1 < 9 := Nat.succ_lt_succ hk8
    have hw₂'_eq : (w₁' r + 1) % 9 ^ (j + 1) = r.val * 9 + (kOf r + 1) := by
      rw [Nat.mod_eq_of_lt (hw₁'_succ_lt r)]
      dsimp only [w₁']
      omega
    have hty₁' : blockType (j + 1) (w₁' r) = ty₁ := by
      dsimp only [w₁']
      rw [blockType_child j r.val (kOf r) hk9]
      exact htyL
    have hty₂' : blockType (j + 1) ((w₁' r + 1) % 9 ^ (j + 1)) = ty₂ := by
      rw [hw₂'_eq, blockType_child j r.val (kOf r + 1) hks9]
      exact htyR
    have hord' : pathRank (j + 1) w₁ < pathRank (j + 1) w₂ ↔
        pathRank (j + 1) (w₁' r) < pathRank (j + 1) ((w₁' r + 1) % 9 ^ (j + 1)) := by
      rw [hw₂'_eq]
      dsimp only [w₁']
      rw [pathRank_child j r.val (kOf r) hk9,
          pathRank_child j r.val (kOf r + 1) hks9]
      have hiff : childRank (kOf r) < childRank (kOf r + 1) ↔
          pathRank (j + 1) w₁ < pathRank (j + 1) w₂ := by
        change decide (childRank (kOf r) < childRank (kOf r + 1)) =
          decide (pathRank (j + 1) w₁ < pathRank (j + 1) w₂) at hlt_spec
        exact decide_eq_decide.mp hlt_spec
      omega
    have hlen₂ : 9 ^ (d - (j + 1)) * paramMin n d ≤ blockLen n d (d - (j + 1)) ty₂ :=
      blockLen_ge_nine_pow_mul_paramMin n d (d - (j + 1)) ty₂
    have hdu : δ + u < len₁ + blockLen n d (d - (j + 1)) ty₂ := by omega
    have hdv : δ + v < len₁ + blockLen n d (d - (j + 1)) ty₂ := by omega
    rw [hwin_x u, hwin_x v, windowPos_advance_add (s₁' r) δ a u,
        windowPos_advance_add (s₁' r) δ a v]
    exact generalId_pair_order_equiv hd hn hi1 hid hw₁ (hw₁'_lt r) hty₁' hty₂' hord' hdu hdv
```

#### time_bounded_message_lower_bound

For each ring size and round deadline there is a finite identifier-pool threshold. If the protocol elects within the deadline for every distinct assignment from a sufficiently large pool, one assignment forces the general comparison lower bound on actual port sends.

[Lean source](../DistributedAlgorithms/TimeBoundedRingLowerBound.lean#L571)

```lean
/-- With a sufficiently large finite identifier pool, arbitrary deterministic ID operations
still require a large number of actual port sends on a synchronous bidirectional ring.
The threshold depends on ring size and deadline alone. The hard assignment satisfies the
bound at every uniquely elected boundary up to the stated deadline. -/
theorem time_bounded_message_lower_bound (n T : Nat) [NeZero n] (hn : 9 ^ 4 ≤ n) :
    ∃ bound, ∀ (pool : Finset Nat), bound ≤ pool.card →
      ∀ {S M : Type*} (P : Protocol S M),
        ∃ ids : Fin n → Nat, Function.Injective ids ∧ (∀ i, ids i ∈ pool) ∧
          ∀ cut ≤ T, UniqueElected P ids cut →
            n * (Nat.log 9 n - 5) ≤ 162 * totalSends P ids cut := by
  classical
  let : Fintype (Fin n → Bool × Bool × Bool) := inferInstance
  let : Fintype (Fin (T + 1) → Fin n → Bool × Bool × Bool) := inferInstance
  let : DecidableEq (Fin (T + 1) → Bool × Bool) := Classical.decEq _
  let : DecidableEq (Fin n → Fin n) := Classical.decEq _
  let : Fintype ((Fin (T + 1) → Bool × Bool) → Fin (T + 1) → Fin n →
      Bool × Bool × Bool) := inferInstance
  let : Fintype (Color n T) := inferInstance
  obtain ⟨bound, hRamsey⟩ := FiniteRamsey.exists_threshold (Color n T) n (n + n)
  refine ⟨bound, fun pool hPool S M P => ?_⟩
  obtain ⟨middle, middleSub, middleCard, value, hom⟩ :=
    hRamsey pool hPool (decisionColor P n T)
  obtain ⟨low, lowSub, high, highSub, lowSize, highSize, separated⟩ := split_pool middle middleCard
  let code := generalId n (Nat.log 9 n / 2)
  let domain := Finset.univ.image code
  have codeInj : Function.Injective code := generalId_log_injective hn
  have codeCard : domain.card = n := by
    rw [Finset.card_image_of_injective _ codeInj, Finset.card_fin]
  let rename (x : Nat) := if hx : x ∈ domain then
    low.orderEmbOfFin lowSize ((domain.orderIsoOfFin codeCard).symm ⟨x, hx⟩)
    else 0
  let ids := fun i => rename (code i)
  have domainMem (i : Fin n) : code i ∈ domain := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have order (i j : Fin n) : ids i < ids j ↔ code i < code j := by
    change rename (code i) < rename (code j) ↔ _
    simp only [rename, dite_eq_left (domainMem i), dite_eq_left (domainMem j)]
    rw [(low.orderEmbOfFin lowSize).strictMono.lt_iff_lt,
      (domain.orderIsoOfFin codeCard).symm.lt_iff_lt]
    rfl
  have idsLow (i : Fin n) : ids i ∈ low := by
    change rename (code i) ∈ low
    simp only [rename, dite_eq_left (domainMem i), Finset.orderEmbOfFin_mem]
  have idsInj : Function.Injective ids := by
    intro i j eq
    apply codeInj
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun strict => (Nat.ne_of_lt ((order j i).mpr strict)) eq.symm)
    · exact Nat.le_of_not_gt (fun strict => (Nat.ne_of_lt ((order i j).mpr strict)) eq)
  have observations : WindowOrderObservations P ids T := by
    intro t ht i j
    exact actual_window_order P middle low high lowSub highSub highSize separated hom
      ids idsInj idsLow t ht i j
  refine ⟨ids, idsInj, fun i => middleSub (lowSub (idsLow i)), fun cut ht elected => ?_⟩
  exact explicit_bound_of_window_order P code rename ht hn rfl order observations elected
```

#### elected_iff

Only the minimum-ID owner announces, at boundary n times its token period. Its elected bit persists.

[Lean source](../DistributedAlgorithms/VariableSpeedElection.lean#L1175)

```lean
/-- Exact election characterization across all boundaries and processes. -/
theorem elected_iff {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    (t : Nat) (i : Fin n) :
    (run uid t i).elected = true ↔ i = iMin ∧ n * period (uid iMin) ≤ t := by
  constructor
  · intro he
    by_cases hi : i = iMin
    · subst i
      refine ⟨rfl, ?_⟩
      by_cases ht : n * period (uid iMin) ≤ t
      · exact ht
      · exfalso
        have hfalse := min_owner_not_elected_before hinj hmin t (by omega)
        rw [hfalse] at he
        cases he
    · exfalso
      have hfalse := non_min_never_elected hinj hmin hi t
      rw [hfalse] at he
      cases he
  · rintro ⟨rfl, ht⟩
    exact min_owner_elected_from hinj hmin t ht
```

#### localStep

Each hop waits 2 to the power of the token ID in rounds. A newly received lower ID replaces a pending larger token.

[Lean source](../DistributedAlgorithms/VariableSpeedElection.lean#L80)

```lean
/-- One local synchronous round transition: send first, then process the inbox. -/
def localStep (st : NodeState) (inbox : Option Nat) : NodeState :=
  receiveMsg (afterSend st) inbox
```

#### min_token_sent_iff

The winning token alone occupies its scheduled slot at each of its n successive hops.

[Lean source](../DistributedAlgorithms/VariableSpeedElection.lean#L1057)

```lean
/-- Exact characterization of all sends of the minimum token: periodic, once per link, never repeated. -/
theorem min_token_sent_iff {n : Nat} [NeZero n] {uid : Fin n → Nat}
    (hinj : Function.Injective uid)
    {iMin : Fin n} (hmin : ∀ j, uid iMin ≤ uid j)
    (r : Nat) (i : Fin n) :
    sentAt uid r i = some (uid iMin) ↔
      ∃ k < n, r + 1 = (k + 1) * period (uid iMin) ∧ i = advance iMin k := by
  constructor
  · intro hs
    obtain ⟨j, hj, hloc, htime, hklt⟩ := sentAt_provenance uid hs
    have hji : j = iMin := hinj hj
    subst j
    exact ⟨r / period (uid iMin), hklt, htime, hloc⟩
  · rintro ⟨k, hk, hr, hi⟩
    have hr_eq : r = (k + 1) * period (uid iMin) - 1 := by omega
    rw [hr_eq, hi]
    exact min_token_sent_at_hop hinj hmin hk
```

#### prefixMessageCount_lt_two_mul

Every finite prefix contains fewer than 2n occupied send slots. A larger token has at most half the rate of the next smaller one.

[Lean source](../DistributedAlgorithms/VariableSpeedElection.lean#L1380)

```lean
/-- For every finite round prefix `T`, the total number of occupied slots is strictly less than `2 * n`. -/
theorem prefixMessageCount_lt_two_mul {n : Nat} [NeZero n]
    {uid : Fin n → Nat} (hinj : Function.Injective uid) (T : Nat) :
    prefixMessageCount uid T < 2 * n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨iMin, hmin⟩ := exists_min_owner uid
  let E := n * period (uid iMin)
  let d : Fin n → Nat := fun j => uid j - uid iMin
  have hT_le : prefixMessageCount uid T ≤ prefixMessageCount uid E :=
    prefixMessageCount_le_at_election hinj hmin T
  have hdecomp : prefixMessageCount uid E = ∑ j : Fin n, uidSendCount uid E (uid j) :=
    prefixMessageCount_eq_sum_uidSendCount hinj E
  have hper_uid :
      ∑ j : Fin n, uidSendCount uid E (uid j) ≤ ∑ j : Fin n, n / 2 ^ (d j) := by
    apply nat_sum_le_sum
    intro j _
    have h1 : uidSendCount uid E (uid j) ≤ E / period (uid j) :=
      uidSendCount_le_div hinj E j
    have h2 : E / period (uid j) = n / 2 ^ (d j) :=
      div_period_eq (hmin j)
    omega
  have hd_inj : Function.Injective d := by
    intro j₁ j₂ heq
    have h1 := hmin j₁
    have h2 := hmin j₂
    have : uid j₁ = uid j₂ := by
      dsimp [d] at heq
      omega
    exact hinj this
  let M : Nat := 1 + ∑ j : Fin n, d j
  have hd_mem : ∀ j ∈ (Finset.univ : Finset (Fin n)), d j ∈ Finset.range M := by
    intro j hj
    rw [Finset.mem_range]
    have hle : d j ≤ ∑ k : Fin n, d k := nat_le_sum hj
    omega
  have hgeom_inj :
      ∑ j : Fin n, n / 2 ^ (d j) ≤ ∑ k ∈ Finset.range M, n / 2 ^ k :=
    nat_sum_le_sum_of_inj_mapsTo Finset.univ (Finset.range M) d (fun k => n / 2 ^ k)
      hd_inj hd_mem
  have hgeom : ∑ k ∈ Finset.range M, n / 2 ^ k < 2 * n :=
    geometric_div_two_pow_lt hn M
  calc
    prefixMessageCount uid T
        ≤ prefixMessageCount uid E := hT_le
    _ = ∑ j : Fin n, uidSendCount uid E (uid j) := hdecomp
    _ ≤ ∑ j : Fin n, n / 2 ^ (d j) := hper_uid
    _ ≤ ∑ k ∈ Finset.range M, n / 2 ^ k := hgeom_inj
    _ < 2 * n := hgeom
```

#### election_unique_persistent_quiet

Only the smallest ID among actual starters is elected. Its token completes one lap by the proved deadline, and all sends cease when it returns.

[Lean source](../DistributedAlgorithms/VariableStartElection.lean#L3451)

```lean
/-- Main election, uniqueness, persistence, full-lap, deadline, and quietness theorem. -/
theorem election_unique_persistent_quiet (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (hw : ∃ t i, wake t i = true) :
    let sMin := minStarter uid wake hw
    let w0 := firstWake wake hw
    ∃ t_arr,
      actTime uid wake hw sMin + n ≤ t_arr ∧
      t_arr + 1 ≤ w0 + n + n * period (uid sMin) ∧
      (∀ t ≤ t_arr, ∀ i, ((runState uid wake t).nodes i).elected = false) ∧
      (∀ t ≥ t_arr + 1,
        ((runState uid wake t).nodes sMin).elected = true ∧
        ∀ j ≠ sMin, ((runState uid wake t).nodes j).elected = false) ∧
      (∀ t ≥ t_arr, ∀ i, sentMsg uid wake t i = none) := by
  obtain ⟨t_arr, hlapTime, hw0n, hdead, _, hlap, hnotEl⟩ :=
    minStarter_reaches_lap uid wake hpos hinj hw
  obtain ⟨hel, hquiet⟩ := minStarter_elected_and_quiet uid wake hw hw0n hlap
  refine ⟨t_arr, hlapTime, hdead, hnotEl, ?_, hquiet⟩
  intro t ht
  exact ⟨hel t ht, fun j hj => nonmin_never_elected uid wake hpos hinj hw hj t⟩
```

#### exact_fast_sends_by_firstWake_add_n

The fast tokens wake the ring within n rounds of the first wake signal. Each edge carries exactly one fast transmission.

[Lean source](../DistributedAlgorithms/VariableStartElection.lean#L1604)

```lean
/-- Exact fast total `n` by `firstWake + n` (and for every prefix `T ≥ firstWake + n`). -/
theorem exact_fast_sends_by_firstWake_add_n (hw : ∃ t i, wake t i = true)
    {T : Nat} (hT : firstWake wake hw + n ≤ T) :
    fastSendCount uid wake T = n := by
  unfold fastSendCount
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      (Finset.range T).sum
        (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0) = 1 := by
    intro i
    have hcongr : (Finset.range T).sum
        (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0) =
        (Finset.range T).sum (fun t => if t = actTime uid wake hw i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      simp [isFastOpt_sentMsg_iff_actTime uid wake hw t i]
    rw [hcongr, finset_sum_ite_eq]
    have hmem : actTime uid wake hw i ∈ Finset.range T := by
      simp only [Finset.mem_range]
      have hlt := actTime_lt_firstWake_add_n uid wake hw i
      omega
    simp [hmem]
  calc
    (Finset.univ : Finset (Fin n)).sum
        (fun i => (Finset.range T).sum
          (fun t => if isFastOpt (sentMsg uid wake t i) = true then 1 else 0))
      = (Finset.univ : Finset (Fin n)).sum (fun _ => (1 : Nat)) :=
        Finset.sum_congr rfl (fun i _ => hinner i)
    _ = n := by simp; rfl
```

#### totalSendCount_lt_four_mul_n

Every finite prefix contains fewer than 4n actual transmissions. The bound includes fast and slow sends and arbitrary late wake signals.

[Lean source](../DistributedAlgorithms/VariableStartElection.lean#L3641)

```lean
/-- Main message complexity theorem: over every finite prefix `T` and every
    arbitrary wake schedule (even without assuming termination), the total
    number of physical fast and slow sends is strictly less than `4 * n`. -/
theorem totalSendCount_lt_four_mul_n (hpos : ∀ i, 0 < uid i) (hinj : Function.Injective uid)
    (T : Nat) :
    totalSendCount uid wake T < 4 * n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hw : ∃ t i, wake t i = true
  · set sMin := minStarter uid wake hw
    set m := uid sMin
    set w0 := firstWake wake hw
    obtain ⟨t_arr, _, hw0n, _, hdiff, hlap, _⟩ :=
      minStarter_reaches_lap uid wake hpos hinj hw
    obtain ⟨_, hquiet⟩ := minStarter_elected_and_quiet uid wake hw hw0n hlap
    change t_arr - w0 ≤ n + n * period m at hdiff
    have hfast : fastSendCount uid wake T ≤ n := fastSendCount_le_n uid wake T
    have hslowEq := slowSendCount_eq_sum_starters uid wake hinj hw T
    have hsMinMem : sMin ∈ starters uid wake hw :=
      (mem_starters_iff uid wake hw sMin).mpr (minStarter_isStarter uid wake hw)
    have hsplit : slowSendCount uid wake T =
        slowCount uid wake m T +
          ((starters uid wake hw).erase sMin).sum (fun s => slowCount uid wake (uid s) T) := by
      rw [hslowEq]
      exact (Finset.add_sum_erase _ (fun s => slowCount uid wake (uid s) T) hsMinMem).symm
    have hwinSlow : slowCount uid wake m T ≤ n :=
      (slowCount_bound uid wake hpos hinj hw hquiet (minStarter_isStarter uid wake hw) T).1
    have hpM : 0 < period m := period_pos m
    have hpM2 : 2 ≤ period m := period_ge_two (hpos sMin)
    have hdiffBound : t_arr - w0 ≤ 2 * n * period m := by
      have h1 : n ≤ n * period m := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * period m := Nat.mul_le_mul_left n (by omega)
      have h2 : n + n * period m ≤ 2 * n * period m := by
        rw [Nat.mul_assoc, Nat.two_mul]; omega
      omega
    -- Bound each non-minimum starter `s` by `⌊(2 * n) / 2^(uid s - m)⌋`.
    have htermLe : ∀ s ∈ (starters uid wake hw).erase sMin,
        slowCount uid wake (uid s) T ≤ (2 * n) / 2 ^ (uid s - m) := by
      intro s hs
      simp only [Finset.mem_erase, mem_starters_iff] at hs
      obtain ⟨hne, hsStarter⟩ := hs
      have hmLe : m ≤ uid s := minStarter_le_starter uid wake hw hsStarter
      have hneUid : uid s ≠ m := fun hEq => hne (hinj hEq)
      have hmLt : m < uid s := by omega
      have hsc := (slowCount_bound uid wake hpos hinj hw hquiet hsStarter T).2
      have hper : period (uid s) = period m * 2 ^ (uid s - m) := by
        rw [← period_add m (uid s - m), show m + (uid s - m) = uid s by omega]
      have hmul : period m * (slowCount uid wake (uid s) T * 2 ^ (uid s - m)) ≤
          period m * (2 * n) := by
        have h1 : slowCount uid wake (uid s) T * period (uid s) ≤ 2 * n * period m :=
          Nat.le_trans hsc hdiffBound
        rw [hper] at h1
        have hL : period m * (slowCount uid wake (uid s) T * 2 ^ (uid s - m)) =
            slowCount uid wake (uid s) T * (period m * 2 ^ (uid s - m)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (period m), Nat.mul_assoc]
        have hR : period m * (2 * n) = 2 * n * period m := Nat.mul_comm _ _
        omega
      have hcancel : slowCount uid wake (uid s) T * 2 ^ (uid s - m) ≤ 2 * n :=
        Nat.le_of_mul_le_mul_left hmul hpM
      exact (Nat.le_div_iff_mul_le (period_pos (uid s - m))).mpr hcancel
    -- Map distinct non-minimum starters injectively to positive gaps `k = uid s - m`.
    let others := (starters uid wake hw).erase sMin
    let K : Finset Nat := others.image (fun s => uid s - m)
    have hKpos : ∀ k ∈ K, 1 ≤ k := by
      intro k hk
      simp only [K, others, Finset.mem_image, Finset.mem_erase, mem_starters_iff] at hk
      obtain ⟨s, ⟨hne, hsStarter⟩, rfl⟩ := hk
      have hmLe : m ≤ uid s := minStarter_le_starter uid wake hw hsStarter
      have hneUid : uid s ≠ m := fun hEq => hne (hinj hEq)
      omega
    have hsumLe : others.sum (fun s => slowCount uid wake (uid s) T) ≤
        K.sum (fun k => (2 * n) / 2 ^ k) := by
      calc others.sum (fun s => slowCount uid wake (uid s) T)
          ≤ others.sum (fun s => (2 * n) / 2 ^ (uid s - m)) :=
            Finset.sum_le_sum htermLe
        _ = K.sum (fun k => (2 * n) / 2 ^ k) := by
            dsimp only [K]
            rw [Finset.sum_image]
            intro x hx y hy hxy
            change x ∈ others at hx
            change y ∈ others at hy
            simp only [others, Finset.mem_erase, mem_starters_iff] at hx hy
            have hxLe : m ≤ uid x := minStarter_le_starter uid wake hw hx.2
            have hyLe : m ≤ uid y := minStarter_le_starter uid wake hw hy.2
            change uid x - m = uid y - m at hxy
            exact hinj (by omega)
    have hKlt : K.sum (fun k => (2 * n) / 2 ^ k) < 2 * n :=
      finset_sum_div_two_pow_lt K hKpos (2 * n) (by omega)
    have htot := totalSendCount_eq_fast_add_slow uid wake T
    change ((starters uid wake hw).erase sMin).sum (fun s => slowCount uid wake (uid s) T) ≤ _ at hsumLe
    omega
  · -- No wake signal ever occurs: total sends = 0 < 4 * n.
    have hno : ∀ t i, wake t i = false := by
      intro t i
      cases h : wake t i
      · rfl
      · exact absurd ⟨t, i, h⟩ hw
    have hz : totalSendCount uid wake T = 0 := by
      unfold totalSendCount
      apply Finset.sum_eq_zero
      intro t _
      apply Finset.sum_eq_zero
      intro i _
      have := (silence_of_no_wake uid wake hno t i).2
      simp [this]
    omega
```

#### same_boundary_msg_overrides_wake

An inactive process that receives a message at the same boundary as its external wake becomes a relay. Once active it cannot become a starter.

[Lean source](../DistributedAlgorithms/VariableStartElection.lean#L1353)

```lean
/-- Same-boundary incoming message takes strict precedence over an external wake
    signal at an inactive node: the node becomes a non-starter (persistently). -/
theorem same_boundary_msg_overrides_wake (t : Nat) (i : Fin n) {m : Msg}
    (hasleep : ((runState uid wake t).nodes i).active = false)
    (hin : (runState uid wake t).inMsg i = some m) :
    ((runState uid wake (t + 1)).nodes i).active = true ∧
    ((runState uid wake (t + 1)).nodes i).isStarter = false := by
  have hnotT : ¬ ((runState uid wake t).nodes i).active = true := by simp [hasleep]
  rw [runState_succ_nodes, stepNode.eq_def, ite_eq_right hnotT, hin]
  rcases m with ⟨ml, mu⟩
  cases ml <;> simp
```
