# Chapter 3 · Electing a leader on a ring

[Book outline](README.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Local symmetry limits what can be elected. Identifiers change both the outcome and its communication cost.

<a href="https://github.com/substratum-labs/distributed-algorithms-in-lean/archive/refs/heads/main.zip"><img src="stars.svg" alt="Download the interactive proof atlas" width="180"></a>

This chapter contributes 61 declarations to the shared atlas. [Open the downloaded reader](README.en.md#interactive)

[3.4 · Hirschberg–Sinclair](#section-3-1)

<a id="section-3-1"></a>

## 3.4 · Hirschberg–Sinclair

Candidates start two probes and advance only after both replies. Outbound packets compare at the boundary; reply packets reverse direction. Port lists count individual hops even with coincident neighbors. For distinct IDs on any nonempty ring, every announcement in the execution belongs to a maximum ID. The maximum eventually announces, and each node announces at most once. Upper bounds on total rounds and messages remain open. See [Lynch lecture 1](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/77a61f8306aa20cbd64a022a08864526_MIT6_852JF09_lec01.pdf) and [Hirschberg–Sinclair 1980](https://doi.org/10.1145/359024.359029).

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

Assume a nonempty synchronous reliable ring with pairwise distinct IDs. Follow the actual packets from short-phase replies to an announcement by the maximum and then check uniqueness. The message bound remains open.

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

[Lean source](../DistributedAlgorithms/HSElection.lean#L265)

```lean
/-- In a finite reliable ring a maximum eventually announces in the actual execution. -/
theorem maximum_elected_eventually {n : Nat} [NeZero n] (ids : Fin n → Nat)
    (inj : Function.Injective ids) (m : Fin n) (maximum : ∀ i, ids i ≤ ids m) :
    ∃ t, ((execute ids t).nodes m).announced = true := by
  let win := ∃ t, ((execute ids t).nodes m).announced = true
  have long (t k : Nat) (launch : launched ids m t k) (cover : n ≤ 2^k) : win := by
    have hp := maximum_out_right_returns ids inj m maximum t k (2^k-1) (by omega) (launch.2 .right)
    obtain ⟨u, _, ha⟩ := announced_by_of_own_out ids m _ _ _ _ hp
    exact ⟨u, ha⟩
  have reach (k : Nat) : win ∨ ∃ t, launched ids m t k := by
    induction k with
    | zero => exact .inr ⟨0, launched_initial _ _⟩
    | succ k ih =>
      rcases ih with ha | ⟨t, launch⟩
      · exact .inl ha
      by_cases short : 2^k < n
      · obtain ⟨hl, hr⟩ := maximum_short_phase_replies ids inj m maximum t k short
          (launch.2 .left) (launch.2 .right)
        let u := t + 2 * (2^k) - 1
        have hpow : 0 < 2^k := Nat.pow_pos (by decide)
        have htime : t ≤ u := by dsimp [u]; omega
        have hk := phase_mono ids m t u htime
        rw [launch.1] at hk
        rcases progress_of_two_replies ids m u k hk (fun d => by cases d <;> assumption) with
          ⟨v, _, ha⟩ | ⟨v, _, next⟩
        · exact .inl ⟨v, ha⟩
        · exact .inr ⟨v, next⟩
      · exact .inl (long t k launch (by omega))
  rcases reach n with ha | ⟨t, launch⟩
  · exact ha
  · exact long t n launch (Nat.le_of_lt (Nat.lt_two_pow_self))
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

[Lean source](../DistributedAlgorithms/HSElection.lean#L297)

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

## Supporting definitions and lemmas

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
