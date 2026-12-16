# Chapter 22 · Building a data link

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Retransmission and acknowledgments support ordered delivery. Reusing a bounded tag raises a separate question.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/22"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 55 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[22.1 · Reliable FIFO over unreliable channels](#section-22-1) · [22.2 · Stenning’s protocol](#section-22-2) · [22.3 · Alternating Bit](#section-22-3) · [22.4.1 · Reordering with duplication](#section-22-4) · [22.4.2 · Reordering without duplication](#section-22-5) · [22.4.3 · Best-case recovery lower bound](#section-22-6) · [22.5.1 · The elementary crash obstruction](#section-22-7) · [22.5.2 · The general crash obstruction](#section-22-8) · [22.5.3 · The five-packet handshake](#section-22-9) · [22.6 · Bibliographic notes](#section-22-10)

<a id="section-22-1"></a>

## 22.1 · Reliable FIFO over unreliable channels

Two endpoints communicate over independent forward and return channels. The physical medium may drop packets, deliver them out of order, or retain a copy and deliver it again. A receive is caused by a specific earlier physical send. The cause index belongs to the model and does not occupy packet header space. [Read the physical receive rule](../DistributedAlgorithms/IOA/DataLink.lean#L10) [Check the distinct-send fairness condition](../DistributedAlgorithms/IOA/DataLink.lean#L42)

The application sees submissions and deliveries. At every cut, delivered payloads form a prefix of submitted payloads. The position identifies a submission even when two messages carry identical data. In a fair run every position submitted by a finite cut eventually appears at the output. [Read the FIFO contract](../DistributedAlgorithms/IOA/DataLink.lean#L47)

<a id="section-22-2"></a>

## 22.2 · Stenning’s protocol

The sender retries the head of its queue with an unbounded sequence number. The receiver accepts only its next sequence number, repeatedly acknowledges its accepted count, and delivers from a separate queue. A fresh matching acknowledgement advances the sender. [Read the protocol transitions](../DistributedAlgorithms/IOA/Stenning.lean#L34) [Check the abstract queue refinement](../DistributedAlgorithms/IOA/Stenning.lean#L457)

Queue safety holds on every legal run. Progress uses weak fairness for sending when a submission is pending and for delivery while the receiver has buffered messages. Acknowledgement sends are always enabled and occur cofinally. The physical fairness condition holds in both directions. If the sender is behind the receiver, fairly transmitted acknowledgements let it catch up. If the next packet is pending, sufficiently late retransmissions let the receiver accept it. [Check acknowledgement catch-up](../DistributedAlgorithms/IOA/Stenning.lean#L322) [Check eventual application delivery](../DistributedAlgorithms/IOA/Stenning.lean#L400) [Read the FIFO implementation theorem](../DistributedAlgorithms/IOA/Stenning.lean#L421)

The construction follows [Lynch’s Lecture 26, pp. 375–382](https://fmfi-uk.hq.sk/Informatika/Uvod%20Do%20Distribuovanych%20Algoritmov/prednasky/lynch.pdf). Bounded sequence numbers and endpoint resets require separate treatment.

<a id="section-22-3"></a>

## 22.3 · Alternating Bit

The sender retries the pending payload with one bit and advances on an acknowledgement with the same bit. The receiver accepts the expected bit and then expects its complement. The two wires allow loss and repeated delivery while preserving order. Receiving from a position discards the earlier prefix and leaves the received occurrence at the head. [Read the ordered channel and endpoint steps](../DistributedAlgorithms/IOA/AlternatingBit.lean#L37)

For the proof, each physical send receives the unbounded position of its original transmission. After the receiver accepts a frame, the remaining forward wire contains positions at least as new. The return wire has the corresponding property after the sender advances. Each endpoint therefore has only two adjacent positions to distinguish. The Boolean guard makes the same decision as the unbounded comparison. The simulation preserves visible actions and the send indices used in fair-loss progress. [Read the queue refinement](../DistributedAlgorithms/IOA/AlternatingBit.lean#L376) [Check the fairness premises](../DistributedAlgorithms/IOA/AlternatingBit.lean#L71) [Read the fair FIFO guarantee](../DistributedAlgorithms/IOA/AlternatingBit.lean#L361)

An old copy would match again after two rounds if it could overtake a newer one. The executable controls exercise that bit collision on both wires. The construction follows [Lynch’s Alternating Bit lecture, p. 383](https://fmfi-uk.hq.sk/Informatika/Uvod%20Do%20Distribuovanych%20Algoritmov/prednasky/lynch.pdf).

<a id="section-22-4"></a>

## 22.4.1 · Reordering with duplication

Fix a finite application alphabet. With bounded headers the complete forward packet alphabet is finite. The two endpoints have separate local state and may use nondeterminism or inspect the entire packet. The model records the set of previously sent packets. On the physical wire, a reception can choose an old occurrence and retain a copy. [Check the physical wire realization](../DistributedAlgorithms/IOA/BoundedHeader.lean#L106)

Choose a reachable prefix with the largest set of forward packets seen. Every packet in a continuation of that prefix was already seen. Now supply one more message and follow a live execution until all submissions have corresponding outputs. Freeze the sender at the chosen prefix, omit the new submission, and replay the receiver’s actions using copies of earlier packets. The receiver reaches the same state and produces the same number of outputs. At least one output has no corresponding submission. [Check saturation](../DistributedAlgorithms/IOA/BoundedHeader.lean#L156) [Check receiver replay](../DistributedAlgorithms/IOA/BoundedHeader.lean#L171)

The contradiction needs only eventual delivery and the requirement that outputs never outnumber submissions. If safety is specified only on fair runs, take a fair continuation of the forged prefix with no new input. The proof uses exact packet values and needs no message-independence or uniform bound on packets per submission. [Read the fair-run impossibility](../DistributedAlgorithms/IOA/BoundedHeader.lean#L250)

The lossless case needs a fair continuation of the replay. Keep each send occurrence from the finite prefix, even if copies of it have already been received. Then serve the oldest pending occurrence on each wire and schedule continuously enabled endpoint tasks. Every send reaches its destination, and after the cut each occurrence is received at most once. The finitely many earlier events therefore contribute only finitely many copies. Theorem 22.8 follows even when both wires deliver every physical send. [Check the lossless continuation](../DistributedAlgorithms/IOA/BoundedHeaderConcrete.lean#L1458) [Read the lossless impossibility theorem](../DistributedAlgorithms/IOA/BoundedHeaderConcrete.lean#L1557)

The argument follows [Lynch’s lecture, pp. 393–394](https://fmfi-uk.hq.sk/Informatika/Uvod%20Do%20Distribuovanych%20Algoritmov/prednasky/lynch.pdf#page=394), which presents the obstruction from [Wang and Zuck](https://doi.org/10.1145/72981.72986).

<a id="section-22-5"></a>

## 22.4.2 · Reordering without duplication

The receiver repeatedly sends queries. The sender answers each received query once, using the most recent value its client submitted to the link. The receiver remembers how many queries were unanswered when it last delivered a value. It can deliver again when replies for one value exceed that snapshot. At least one of those replies used a query sent since the last delivery. This version delivers immediately on a threshold-crossing reply. [Read the receiver rule](../DistributedAlgorithms/IOA/BoundedReorderingAdapter.lean#L295) Because replies contain the value current when the sender answered, the selected virtual send positions never decrease. [Check the fresh-query witness](../DistributedAlgorithms/IOA/BoundedReorderingAdapter.lean#L970) [Check ordered reception](../DistributedAlgorithms/IOA/BoundedReorderingAdapter.lean#L1054)

The construction uses this channel in both directions for Alternating Bit. Packet tags are bounded. The query and response counts can grow without bound. Progress uses fair loss for each of the two kinds of traffic sharing a physical direction. With finitely many possible response values, infinitely many received replies eventually take one value over any fixed threshold. [Check the virtual channel fairness](../DistributedAlgorithms/IOA/BoundedReorderingAdapter.lean#L1248) [Read the queue refinement](../DistributedAlgorithms/IOA/BoundedReordering.lean#L603) [Read fair FIFO delivery](../DistributedAlgorithms/IOA/BoundedReordering.lean#L767)

The algorithm follows [Afek et al., Reliable Communication over Unreliable Channels](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94.pdf).

<a id="section-22-6"></a>

## 22.4.3 · Best-case recovery lower bound

Start after the application has received every submitted message. A candidate continuation submits one message and delivers it. Each forward packet received in the continuation must have been sent after the cut. Older return packets can still arrive. The budget counts forward receptions, including multiple receptions of equal values from distinct sends. [Read the bounded extension](../DistributedAlgorithms/IOA/ReorderingEfficiency.lean#L237)

If the receiver needs only old packet values and multiplicities already pending at a complete cut, replay its actions while freezing the sender. This produces an output with no submission to match. A cheap valid continuation must therefore need a packet value with fewer than the budgeted number of copies pending. Stop the continuation once a fresh copy is available. Keep that copy and the previously retained packets while draining outstanding work. The sum of the pending counts capped separately at the budget strictly grows, but a finite forward alphabet bounds that sum. [Check receiver replay](../DistributedAlgorithms/IOA/ReorderingEfficiency.lean#L150) [Find a complete cut that defeats every cheap continuation](../DistributedAlgorithms/IOA/ReorderingEfficiency.lean#L320)

After any reachable finite cut, stop new submissions and leave all pending forward copies undelivered. A recurrent schedule visits endpoint tasks and each wire's packet values. It consumes a copy of the scheduled value when one is available. If a value is sent infinitely often, every tail contains a new send and a later reception of that value. The schedule also runs every continuously enabled endpoint task. This supplies the continuation used in Lynch's Theorem 22.11. The lower bound needs only the count consequence of FIFO correctness. [Read the strong-loss lower bound](../DistributedAlgorithms/IOA/ReorderingEfficiencySLL.lean#L841) [Related recovery measure in Afek et al., §6](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94.pdf#page=26)

<a id="section-22-7"></a>

## 22.5.1 · The elementary crash obstruction

Allow a single receiver crash with immediate recovery to a start state. The reset erases the entire receiver state while leaving the sender and both reliable FIFO queues intact. The receiver delivers to a passive application in a separate local action. The application supplies no feedback. Each queued occurrence reaches its destination under weak fairness of its wire task. [Check forward FIFO service](../DistributedAlgorithms/IOA/CrashResetLink.lean#L452) [Check return FIFO service](../DistributedAlgorithms/IOA/CrashResetLink.lean#L459) [Read the transitions](../DistributedAlgorithms/IOA/CrashResetLink.lean#L58)

Start with one submission and find its delivery in a fair run without crashes. In one execution reset just before that delivery. In the other deliver first, then reset to the same start state. The two configurations after recovery are identical. Choose a fair suffix without new submissions or resets and use it in both executions. Progress requires a delivery in that suffix for the first execution. The same output is a duplicate in the second. Safety and progress are required only on fair runs. [Construct the fair suffix](../DistributedAlgorithms/IOA/CrashResetLink.lean#L114) [Check the shared reset state](../DistributedAlgorithms/IOA/CrashResetLink.lean#L146) [Read the impossibility theorem](../DistributedAlgorithms/IOA/CrashResetLink.lean#L212)

This is the argument of Lynch, Theorem 22.13, pp. 716–717. The atomic reset represents the adjacent crash and recovery allowed by the source. A service may use unbounded packet headers, nondeterministic transitions and arbitrarily large endpoint state. The argument uses only inputs for one message, so it already contradicts the corresponding one-message consequence of reliable FIFO.

<a id="section-22-8"></a>

## 22.5.2 · The general crash obstruction

Allow both endpoints to lose all local memory on recovery. The physical wires can lose packets while preserving the order of surviving occurrences. The application contract permits reordering, and requires delivery only for submissions made after the final recovery at either endpoint. Delivery counts can never exceed submissions. The proof works for any packet alphabet and for nondeterministic endpoints. [Read the wire transitions](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L53) [Check the weak service](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L507) [Check fair wire service](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L645)

Begin with a crash-free reference run in which one submission is delivered. A recovery can replay an endpoint's whole local history if the other wire holds the required receive sequence. FIFO loss selects this sequence in order. An induction constructs the full send sequence of either side in a pending wire, which makes the next replay possible. [Check reference packet accounting](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L302) [Read local replay](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L367) [Read the reachability induction](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L399)

One last sender recovery and replay reconstructs both reference endpoint states, with a submission after the last recovery and no delivery after that submission. Empty the two wires by finite losses, and take a fair suffix with no further submissions, losses or recoveries. The service must deliver in this suffix. Attach the same suffix to the clean reference configuration, where the one submission has already been delivered. The resulting second delivery violates count safety. [Check the reconstruction](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L432) [Read the impossibility theorem](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L537)

This follows Lynch's Theorem 22.14 and Claim 22.15, pp. 718–721, using adjacent crash and recovery as a single action. The closely related [Lynch, Mansour and Fekete paper](https://groups.csail.mit.edu/tds/papers/Lynch/podc88-datalink.pdf#page=14) uses message independence and fresh message values. The textbook model replays exact packet values and permits repeated application payloads. A protocol that keeps state across crashes falls outside the volatile recovery model.

<a id="section-22-9"></a>

## 22.5.3 · The five-packet handshake

The requester sends a fresh sender identifier. The receiver pairs it with a fresh receiver identifier. The sender then transmits the head of its queue under that receiver identifier. Delivery enables acknowledgement, and cleanup releases the receiver to accept another session. Both endpoints keep their identifier allocators across recovery and clear their volatile queues. [Read the endpoint transitions](../DistributedAlgorithms/IOA/FivePacketHandshake.lean#L111) [Check channel fairness](../DistributedAlgorithms/IOA/FivePacketHandshake.lean#L155)

Every visible delivery has an earlier submission with the same payload. Its origin is an actual FIFO occurrence, so identical payloads still have distinct submission indices. Pending submissions can be lost during recovery. Every submission after the final recovery at either endpoint reaches the receiver. [Check ordered origins](../DistributedAlgorithms/IOA/FivePacketSafety.lean#L389) [Read the service theorem](../DistributedAlgorithms/IOA/FivePacketProgress.lean#L1782)

Once the sender parks on a request, copies of earlier requests and data drain. Fair accept and cleanup actions dislodge an old receiver session. A fresh allocation protects its first delivery from stale acknowledgements and cleanups. During data retransmission the proof accounts for queued old ACKs separately from the receiver's persistent ACK, since weak fairness schedules the task across packet values. [Check fresh allocation](../DistributedAlgorithms/IOA/FivePacketProgress.lean#L857) [Check data progress](../DistributedAlgorithms/IOA/FivePacketProgress.lean#L675)

This is the service of Lynch's Theorem 22.16, pp. 721–728. The model uses unbounded counters for fresh identifiers. The source also discusses eventual quiescence and reuse of finite identifiers after all copies with the reused identifier have drained. Those properties are outside the service theorem stated here.

<a id="section-22-10"></a>

## 22.6 · Bibliographic notes

Lynch's chapter follows two independent directions of a data link, from reliable FIFO delivery over unreliable physical channels to recovery after endpoint state loss. Its layered approach separates the application service from the properties of the individual wires. [Lynch's chapter outline](https://www.educate.elsevier.com/book/details/9781558603486)

Stenning's original protocol uses sequence numbers, windows and retransmission. The chapter's version uses unbounded tags. The Lean proof derives fair delivery under explicit endpoint and channel assumptions. Bartlett, Scantlebury and Wilkinson's Alternating Bit protocol reuses a one-bit tag and the chapter's construction relies on the order of physical receptions. [Stenning (1976)](https://www.sciencedirect.com/science/article/pii/0376507576900155) · [Bartlett, Scantlebury and Wilkinson (1969)](https://doi.org/10.1145/362946.362970)

Wang and Zuck's sequence-transmission result is the basis for the bounded-tag obstruction with duplication. Afek and colleagues give the modular Probe protocol for nonduplicating channels and a lower bound on recovery cost. In Lean the Probe adapter delivers on the threshold-crossing transition. The lower bound uses the textbook measure, which counts fresh forward receptions after a completed cut. [Wang and Zuck (1989)](https://doi.org/10.1145/72981.72986) · [Afek et al. (1994)](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94.pdf)

The volatility obstruction draws on independent work by Lynch, Mansour and Fekete and by Spinelli. Their combined journal paper treats impossibility under endpoint crashes. The Lean proof follows the chapter's exact-packet replay argument, which also handles repeated application payloads. Belsnes's five-packet handshake preserves fresh identifier allocation across recovery. Søgaard-Andersen, Lynch and Lampson analyze a generalized protocol and a timed variant. [Lynch, Mansour and Fekete (1988)](https://groups.csail.mit.edu/tds/papers/Lynch/podc88-datalink.pdf) · [Fekete, Lynch, Mansour and Spinelli (1993)](https://groups.csail.mit.edu/tds/papers/Lynch/jacm93.pdf) · [Søgaard-Andersen, Lynch and Lampson (1993)](https://groups.csail.mit.edu/tds/papers/Andersen/TR-589.pdf)

The standalone exercises in §22.7 are deferred.

## Supporting definitions and lemmas

#### Fair

A receive names an earlier send with the same packet value. Every send has a receive, and each send has a finite last receive index.

[Lean source](../DistributedAlgorithms/IOA/BoundedHeaderConcrete.lean#L174)

```lean
/-- Concrete weak fairness for all countable endpoint tasks and both physical
wire slots, together with explicit send-occurrence causality, losslessness
(every send received at least once), and finite duplication (only finitely many
receives per send) on both channels. -/
structure ConcreteRun.Fair {P : ConcreteProtocol S R M F B} (e : ConcreteRun P) : Prop where
  taskFair : ∀ t k, (∀ n ≥ k, ConcreteEnabled P t (e.state n)) →
    ∃ n ≥ k, P.task (e.action n) = some t
  forwardCausal : ∀ t occ, e.action t = .receiveForward occ →
    occ.sentAt < t ∧ e.action occ.sentAt = .sendForward occ.body
  backCausal : ∀ t occ, e.action t = .receiveBack occ →
    occ.sentAt < t ∧ e.action occ.sentAt = .sendBack occ.body
  forwardLossless : ∀ t p, e.action t = .sendForward p →
    ∃ u, t < u ∧ e.action u = .receiveForward ⟨t, p⟩
  backLossless : ∀ t p, e.action t = .sendBack p →
    ∃ u, t < u ∧ e.action u = .receiveBack ⟨t, p⟩
  forwardFinitelyDuplicated : ∀ occ, ∃ bound, ∀ u,
    e.action u = .receiveForward occ → u ≤ bound
  backFinitelyDuplicated : ∀ occ, ∃ bound, ∀ u,
    e.action u = .receiveBack occ → u ≤ bound
```

#### realize_wires

Each transmission appends a list occurrence. A receive uses a copy of a prior occurrence in the same direction.

[Lean source](../DistributedAlgorithms/IOA/BoundedHeader.lean#L106)

```lean
/-- Realize either wire of a finite prefix by keeping one list position per
prior send and receiving without deleting that position. The witnesses
compose step by step from two empty lists, with no bound on copy lifetime. -/
theorem Step.realize_wires {c d : Config S R F B} {a} (h : Step P c a d)
    {forward : List F} {back : List B}
    (hf : forward.toFinset = c.forward) (hb : back.toFinset = c.back) :
    ∃ forward' back', forward'.toFinset = d.forward ∧ back'.toFinset = d.back ∧
      WireMove Action.sendForward Action.receiveForward a forward forward' ∧
      WireMove Action.sendBack Action.receiveBack a back back' := by
  cases h with
  | sendForward p s step =>
    exact ⟨forward ++ [p], back, by ext x; simp [hf], hb,
      .sendPacket p forward, .unchanged _ _ (by simp) (by simp)⟩
  | receiveForward p r allowed step =>
    exact ⟨forward, back, hf, hb, retain_on_wire (hf.symm ▸ allowed),
      .unchanged _ _ (by simp) (by simp)⟩
  | sendBack p r step =>
    exact ⟨forward, back ++ [p], hf, by ext x; simp [hb],
      .unchanged _ _ (by simp) (by simp), .sendPacket p back⟩
  | receiveBack p s allowed step =>
    exact ⟨forward, back, hf, hb, .unchanged _ _ (by simp) (by simp),
      retain_on_wire (hb.symm ▸ allowed)⟩
  | submit | emit | senderLocal | receiverLocal | idle =>
    exact ⟨forward, back, hf, hb, .unchanged _ _ (by simp) (by simp),
      .unchanged _ _ (by simp) (by simp)⟩
```

#### duplicating_reordering_impossible_on_fair_runs

Live delivery gives a receiver schedule with one additional output. Replaying it without the additional input violates count safety even if safety is required only on fair runs.

[Lean source](../DistributedAlgorithms/IOA/BoundedHeader.lean#L250)

```lean
/-- The textbook live-run argument. The fairness predicate can describe endpoint
tasks and the two physical channels. The environment must admit a fair
continuation with zero or one more submission from every legal finite prefix.
The service properties are only assumed on fair runs. -/
theorem duplicating_reordering_impossible_on_fair_runs [Fintype F]
    (Fair : ∀ {c}, RunFrom P c → Prop)
    (continueLive : ∀ c, Reachable P c → ∀ added : Fin 2,
      ∃ r : RunFrom P c, Fair r ∧
        (∀ t, (r.state t).submitted ≤ c.submitted + added.val) ∧
        ∃ t, (r.state t).submitted = c.submitted + added.val)
    (liveDelivery : ∀ c, Reachable P c → ∀ r : RunFrom P c, Fair r →
      ∀ t, ∃ u ≥ t, (r.state t).submitted ≤ (r.state u).delivered)
    (liveSafety : ∀ c, Reachable P c → ∀ r : RunFrom P c, Fair r →
      ∀ t, (r.state t).delivered ≤ (r.state t).submitted) : False := by
  have progress : SingleSubmissionProgress P := by
    intro c hc
    obtain ⟨r, fair, limit, t, submitted⟩ := continueLive c hc 1
    obtain ⟨u, later, delivered⟩ := liveDelivery c hc r fair t
    have increasing : (r.state t).submitted ≤ (r.state u).submitted :=
      r.submitted_mono P later
    have bounded := limit u
    change (r.state t).submitted = c.submitted + 1 at submitted
    change (r.state u).submitted ≤ c.submitted + 1 at bounded
    exact ⟨r.state u, r.steps P u, by omega, by omega⟩
  apply duplicating_reordering_impossible P progress
  intro c hc
  obtain ⟨r, fair, _, _⟩ := continueLive c hc 0
  simpa only [r.start] using liveSafety c hc r fair 0
```

#### exists_saturated_prefix

The finite forward alphabet bounds the size of every support. No continuation of a maximum prefix can introduce a new packet value.

[Lean source](../DistributedAlgorithms/IOA/BoundedHeader.lean#L156)

```lean
/-- Some reachable prefix has sent every forward packet that can appear
along any of its continuations. This uses finiteness only at the wire. -/
theorem exists_saturated_prefix [Fintype F] :
    ∃ c, Reachable P c ∧ ∀ d, Steps P c d → d.forward = c.forward := by
  let possible (n : Nat) := ∃ c, Reachable P c ∧ c.forward.card = n
  classical
  have atZero : possible 0 := ⟨P.initial, .nil, rfl⟩
  obtain ⟨c, hc, hcard⟩ :=
    Nat.findGreatest_spec (P := possible) (Nat.zero_le (Fintype.card F)) atZero
  refine ⟨c, hc, fun d hcd => ?_⟩
  apply (Finset.eq_of_subset_of_card_le (hcd.forward_subset P) ?_).symm
  rw [hcard]
  exact Nat.le_findGreatest (P := possible) (Finset.card_le_univ _)
    ⟨d, hc.trans P hcd, rfl⟩
```

#### lossless_bounded_header_impossible

Concrete fair continuations realize both the live reference and the excess output. No bound on the reverse alphabet or local state is needed.

[Lean source](../DistributedAlgorithms/IOA/BoundedHeaderConcrete.lean#L1557)

```lean
/-- Lossless finitely-duplicating concrete fair-continuation corollary of
`duplicating_reordering_impossible_on_fair_runs`: no protocol with finite
forward alphabet, arbitrary reverse alphabet, nondeterministic independent
input-enabled endpoints, and countably many local tasks can satisfy delivery
liveness and count safety on all concrete weakly fair, causal, lossless,
finitely duplicating executions. -/
theorem lossless_bounded_header_impossible [Fintype F] [hm : Nonempty M]
    (P : ConcreteProtocol S R M F B)
    (liveDelivery : ∀ e : ConcreteRun P, e.Fair →
      ∀ t, ∃ u ≥ t, (e.state t).submitted ≤ (e.state u).delivered)
    (liveSafety : ∀ e : ConcreteRun P, e.Fair →
      ∀ t, (e.state t).delivered ≤ (e.state t).submitted) : False := by
  classical
  obtain ⟨m₀⟩ := hm
  let Fair : ∀ {c : Config S R F B}, RunFrom P.toProtocol c → Prop :=
    fun r => ∃ (e : ConcreteRun P) (L : Nat),
      e.Fair ∧ ∀ t, r.state t = e.toAbstractConfig (L + t)
  refine duplicating_reordering_impossible_on_fair_runs P.toProtocol Fair ?_ ?_ ?_
  · intro c hc added
    obtain ⟨e, L, hfair, hstart, hle, t, heq⟩ := lossless_finitely_duplicating_fair_extension P m₀ hc added
    refine ⟨e.toRunFrom L hstart, ⟨e, L, hfair, fun _ => rfl⟩, ?_, ?_⟩
    · intro u
      exact hle u
    · exact ⟨t, heq⟩
  · intro c _ r ⟨e, L, hfair, hproj⟩ t
    obtain ⟨u', hu', hdel⟩ := liveDelivery e hfair (L + t)
    refine ⟨u' - L, by omega, ?_⟩
    have hadd : L + (u' - L) = u' := by omega
    rw [hproj t, hproj (u' - L), hadd]
    exact hdel
  · intro c _ r ⟨e, L, hfair, hproj⟩ t
    rw [hproj t]
    exact liveSafety e hfair (L + t)
```

#### lossless_finitely_duplicating_fair_extension

Keep all finite-prefix send occurrences, then consume wire heads under a diagonal schedule that also serves continuously enabled endpoint tasks.

[Lean source](../DistributedAlgorithms/IOA/BoundedHeaderConcrete.lean#L1458)

```lean
/-- Concrete fair-continuation theorem: every abstract reachable configuration
`c` occurs at some cut `L` of a full concrete fair execution (weakly fair on all
countable endpoint tasks and both physical wires, causal, lossless, and finitely
duplicating) that adds either `0` or `1` submissions from `L` onward. -/
theorem lossless_finitely_duplicating_fair_extension [DecidableEq F] [DecidableEq B]
    (P : ConcreteProtocol S R M F B) (m₀ : M)
    {c : Config S R F B} (hc : Reachable P.toProtocol c) (added : Fin 2) :
    ∃ (e : ConcreteRun P) (L : Nat),
      e.Fair ∧
      e.toAbstractConfig L = c ∧
      (∀ t, (e.state (L + t)).submitted ≤ c.submitted + added.val) ∧
      ∃ t, (e.state (L + t)).submitted = c.submitted + added.val := by
  obtain ⟨pref, hret, hsender, hrecv, _, _, hfwSup, hbkSup, hsub, hdel⟩ :=
    realize_prefix P hc
  rcases added with ⟨k, hk⟩
  cases k with
  | zero =>
    let e := extendFair P pref
    refine ⟨e, pref.len, extendFair_fair P pref hret, ?_, ?_, ?_⟩
    · cases c with
      | mk cs cr cf cb csub cdel =>
        simp only [ConcreteRun.toAbstractConfig, Config.mk.injEq]
        have hst : e.state pref.len = pref.state pref.len :=
          ite_eq_left (Nat.le_refl _)
        have hfwE : actionForwardSupport e.action pref.len =
            actionForwardSupport pref.action pref.len :=
          actionForwardSupport_congr fun t ht => ite_eq_left ht
        have hbkE : actionBackSupport e.action pref.len =
            actionBackSupport pref.action pref.len :=
          actionBackSupport_congr fun t ht => ite_eq_left ht
        rw [hst, hfwE, hbkE]
        exact ⟨hsender, hrecv, hfwSup, hbkSup, hsub, hdel⟩
    · intro t
      have hsubEq : (e.state (pref.len + t)).submitted = (pref.state pref.len).submitted :=
        extendFair_submitted_suffix P pref t
      dsimp only
      omega
    · refine ⟨0, ?_⟩
      have hsubEq : (e.state (pref.len + 0)).submitted = (pref.state pref.len).submitted :=
        extendFair_submitted_suffix P pref 0
      dsimp only
      omega
  | succ k =>
    cases k with
    | zero =>
      let st := pref.state pref.len
      obtain ⟨s', hs'⟩ := P.submitEnabled st.sender m₀
      let d₁ : ConcreteConfig S R F B :=
        { st with sender := s', clock := st.clock + 1, submitted := st.submitted + 1 }
      have hstep₁ : ConcreteStep P st (.submit m₀) d₁ := .submit st m₀ s' hs'
      let pref₁ := pref.snoc (.submit m₀) d₁ hstep₁
      have hret₁ : pref₁.Retaining :=
        pref.snoc_retaining hret (.submit m₀) d₁ hstep₁ (fun _ h => h) (fun _ h => h)
      let e := extendFair P pref₁
      have hstL : e.state pref.len = st := by
        have h1 : e.state pref.len = pref₁.state pref.len :=
          ite_eq_left (Nat.le_succ pref.len)
        have h2 : pref₁.state pref.len = st := ite_eq_left (Nat.le_refl pref.len)
        rw [h1, h2]
      refine ⟨e, pref.len, extendFair_fair P pref₁ hret₁, ?_, ?_, ?_⟩
      · cases c with
        | mk cs cr cf cb csub cdel =>
          simp only [ConcreteRun.toAbstractConfig, Config.mk.injEq]
          have hfwE : actionForwardSupport e.action pref.len =
              actionForwardSupport pref.action pref.len :=
            actionForwardSupport_congr fun t ht => by
              have h1 : e.action t = pref₁.action t := ite_eq_left (Nat.lt_succ_of_lt ht)
              have h2 : pref₁.action t = pref.action t := ite_eq_left ht
              rw [h1, h2]
          have hbkE : actionBackSupport e.action pref.len =
              actionBackSupport pref.action pref.len :=
            actionBackSupport_congr fun t ht => by
              have h1 : e.action t = pref₁.action t := ite_eq_left (Nat.lt_succ_of_lt ht)
              have h2 : pref₁.action t = pref.action t := ite_eq_left ht
              rw [h1, h2]
          rw [hstL, hfwE, hbkE]
          exact ⟨hsender, hrecv, hfwSup, hbkSup, hsub, hdel⟩
      · intro t
        cases t with
        | zero =>
          rw [Nat.add_zero, hstL]
          dsimp only [st]
          omega
        | succ t =>
          have hidx : pref.len + (t + 1) = pref₁.len + t := by
            change pref.len + (t + 1) = (pref.len + 1) + t
            omega
          rw [hidx, extendFair_submitted_suffix P pref₁ t, pref.snoc_last]
          dsimp only [d₁, st]
          omega
      · refine ⟨1, ?_⟩
        have hidx : pref.len + 1 = pref₁.len + 0 := by
          change pref.len + 1 = (pref.len + 1) + 0
          omega
        rw [hidx, extendFair_submitted_suffix P pref₁ 0, pref.snoc_last]
        dsimp only [d₁, st]
        omega
    | succ _ => omega
```

#### replay_receiver

The receiver uses identical packets and local transitions, while the original submissions and sender state stay fixed.

[Lean source](../DistributedAlgorithms/IOA/BoundedHeader.lean#L171)

```lean
/-- Keep the sender frozen and replay exactly the receiver's actions. A forward
delivery can use a duplicate because its packet type was already present.
Reverse sends still occur, without requiring any sender step to consume them. -/
theorem replay_receiver {c d : Config S R F B} (run : Steps P c d)
    (saturated : ∀ e, Steps P c e → e.forward = c.forward) :
    ∃ replay, Steps P c replay ∧ replay.sender = c.sender ∧
      replay.submitted = c.submitted ∧ replay.receiver = d.receiver ∧
      replay.delivered = d.delivered ∧ replay.forward = c.forward := by
  induction run with
  | nil => exact ⟨c, .nil, rfl, rfl, rfl, rfl, rfl⟩
  | @snoc d e a prior last ih =>
    obtain ⟨q, hq, hsender, hsubmitted, hreceiver, hdelivered, hforward⟩ := ih
    cases last with
    | submit | sendForward | receiveBack | senderLocal | idle =>
      exact ⟨q, hq, hsender, hsubmitted, hreceiver, hdelivered, hforward⟩
    | emit m r step =>
      exact ⟨_, .snoc hq (.emit q m r (hreceiver.symm ▸ step)),
        hsender, hsubmitted, rfl, congrArg (· + 1) hdelivered, hforward⟩
    | receiveForward p r available step =>
      have inQ : p ∈ q.forward := by simpa [hforward, saturated d prior] using available
      exact ⟨_, .snoc hq (.receiveForward q p r inQ (hreceiver.symm ▸ step)),
        hsender, hsubmitted, rfl, hdelivered, hforward⟩
    | sendBack p r step =>
      exact ⟨_, .snoc hq (.sendBack q p r (hreceiver.symm ▸ step)),
        hsender, hsubmitted, rfl, hdelivered, hforward⟩
    | receiverLocal r step =>
      exact ⟨_, .snoc hq (.receiverLocal q r (hreceiver.symm ▸ step)),
        hsender, hsubmitted, rfl, hdelivered, hforward⟩
```

#### eventually_receive_back

The independent return wire has its own fair service task and the same position-indexed guarantee.

[Lean source](../DistributedAlgorithms/IOA/CrashResetLink.lean#L459)

```lean
/-- The independent return wire has the same per-occurrence delivery guarantee. -/
theorem Run.eventually_receive_back (e : Run P) (fair : e.Fair P) (k : Nat)
    {pos : Nat} {p : B} (queued : (e.state k).back[pos]? = some p) :
    ∃ offset, e.action (k + offset) = .receiveBack p ∧ e.serviceCount P 1 k offset = pos :=
  (backWire P).eventually_receive e fair k queued
```

#### eventually_receive_forward

The theorem counts earlier receptions on the physical wire, so an equal payload at another position has a separate delivery.

[Lean source](../DistributedAlgorithms/IOA/CrashResetLink.lean#L452)

```lean
/-- The forward occurrence at position `pos` is served after exactly `pos`
forward receptions from the cut, including when earlier payloads are equal. -/
theorem Run.eventually_receive_forward (e : Run P) (fair : e.Fair P) (k : Nat)
    {pos : Nat} {p : F} (queued : (e.state k).forward[pos]? = some p) :
    ∃ offset, e.action (k + offset) = .receiveForward p ∧ e.serviceCount P 0 k offset = pos :=
  (forwardWire P).eventually_receive e fair k queued
```

#### Step

Each physical send appends to its own queue. A physical reception consumes its head. Receiver reset leaves both wires and the sender intact.

[Lean source](../DistributedAlgorithms/IOA/CrashResetLink.lean#L58)

```lean
/-- Application delivery changes only receiver memory. Each wire appends at
its tail and consumes at its head. No transition loses or duplicates a packet. -/
inductive Step : Config S R F B → Action M F B → Config S R F B → Prop
  | submit (c m s) : P.submit c.sender m s →
      Step c (.submit m) { c with sender := s }
  | emit (c m r) : P.emit c.receiver m r →
      Step c (.emit m) { c with receiver := r }
  | sendForward (c p s) : P.sendForward c.sender p s →
      Step c (.sendForward p) { c with sender := s, forward := c.forward ++ [p] }
  | receiveForward (c p r tail) : c.forward = p :: tail → P.receiveForward c.receiver p r →
      Step c (.receiveForward p) { c with receiver := r, forward := tail }
  | sendBack (c p r) : P.sendBack c.receiver p r →
      Step c (.sendBack p) { c with receiver := r, back := c.back ++ [p] }
  | receiveBack (c p s tail) : c.back = p :: tail → P.receiveBack c.sender p s →
      Step c (.receiveBack p) { c with sender := s, back := tail }
  | senderLocal (c event s) : P.senderLocal c.sender event s →
      Step c (.senderLocal event) { c with sender := s }
  | receiverLocal (c event r) : P.receiverLocal c.receiver event r →
      Step c (.receiverLocal event) { c with receiver := r }
  | resetReceiver (c r) : P.receiverStart r →
      Step c .resetReceiver { c with receiver := r }
  | idle (c) : Step c .idle c
```

#### fair_suffix

The scheduler revisits every task index and chooses a legal transition whenever that task is enabled. It adds neither submissions nor resets.

[Lean source](../DistributedAlgorithms/IOA/CrashResetLink.lean#L114)

```lean
theorem fair_suffix (c : Config S R F B) :
    ∃ e : Run P, e.state 0 = c ∧ e.Fair P ∧ e.NoInput P := by
  classical
  let next : Nat → Config S R F B → Action M F B × Config S R F B := fun n d =>
    if h : Enabled P n.unpair.1 d then
      (h.choose, h.choose_spec.choose)
    else (.idle, d)
  have valid (n d) : Step P d (next n d).1 (next n d).2 := by
    unfold next
    split
    next h => exact h.choose_spec.choose_spec.2
    next => exact .idle _
  let states : Nat → Config S R F B := Nat.rec c (fun n d => (next n d).2)
  refine ⟨⟨states, fun n => (next n (states n)).1, fun n => valid n (states n)⟩, rfl, ?_, ?_⟩
  · intro t k enabled
    let n := Nat.pair t k
    have bound : k ≤ n := Nat.right_le_pair _ _
    have selected : n.unpair.1 = t := by simp [n]
    have ready : Enabled P n.unpair.1 (states n) := selected.symm ▸ enabled n bound
    refine ⟨n, bound, ?_⟩
    simpa only [next, dite_eq_left ready, selected] using ready.choose_spec.choose_spec.1
  · intro n
    change ¬(next n (states n)).1.IsSubmission ∧ (next n (states n)).1 ≠ .resetReceiver
    unfold next
    split
    next h =>
      have selected := h.choose_spec.choose_spec.1
      change ¬h.choose.IsSubmission ∧ h.choose ≠ .resetReceiver
      generalize h.choose = event at selected ⊢
      cases event <;> simp_all [task, Action.IsSubmission]
    next => simp [Action.IsSubmission]
```

#### no_reliable_fifo

A common fair suffix must produce a delivery after the early reset. After the late reset it produces a second delivery for the same submission.

[Lean source](../DistributedAlgorithms/IOA/CrashResetLink.lean#L212)

```lean
theorem no_reliable_fifo (m : M) : ¬ OneSubmissionService P := by
  classical
  intro service
  obtain ⟨r, hr⟩ := P.recoveryAvailable
  let c : Config S R F B := initial P r
  obtain ⟨s, hs⟩ := P.submitEnabled c.sender m
  obtain ⟨q, hq, qfair, qclosed⟩ := fair_suffix P { c with sender := s }
  let p : Run P :=
    { state := fun n => match n with | 0 => c | n+1 => q.state n
      action := fun n => match n with | 0 => .submit m | n+1 => q.action n
      legal := by
        intro n
        cases n with
        | zero =>
          change Step P c (.submit m) (q.state 0)
          rw [hq]
          exact .submit c m s hs
        | succ n => exact q.legal n }
  have pclosed (n : Nat) (hn : 0 < n) : ¬(p.action n).IsSubmission := by
    cases n with
    | zero => omega
    | succ n => exact (qclosed n).1
  have pfair : p.Fair P := by
    intro t k continuous
    obtain ⟨n, hn, occurs⟩ := qfair t k fun n hn => continuous (n + 1) (by omega)
    exact ⟨n + 1, by omega, occurs⟩
  have pNoReset (n : Nat) : p.action n ≠ .resetReceiver := by
    cases n with
    | zero => simp [p]
    | succ n => exact (qclosed n).2
  obtain ⟨i, hi, unique⟩ := service p m r hr rfl rfl pclosed
    (fun n _ hn _ => (pNoReset n hn).elim) pfair
  have ipos : 0 < i := by
    cases i with
    | zero => simp [p] at hi
    | succ => omega
  have delivery : Step P (p.state i) (.emit m) (p.state (i + 1)) := hi ▸ p.legal i
  let reset := { p.state i with receiver := r }
  obtain ⟨left, right⟩ := reset_after_emit P delivery hr
  obtain ⟨suffix, start, fair, closed⟩ := fair_suffix P reset
  let before := splice P p suffix i .resetReceiver (start.symm ▸ left)
  let after := splice P p suffix (i + 1) .resetReceiver (start.symm ▸ right)
  have zero (k : Nat) (hk : 0 < k) (link : Step P (p.state k) .resetReceiver (suffix.state 0)) :
      (splice P p suffix k .resetReceiver link).state 0 = initial P r ∧
      (splice P p suffix k .resetReceiver link).action 0 = .submit m := by
    simp [splice, hk, p, c]
  have one (k : Nat) (link : Step P (p.state k) .resetReceiver (suffix.state 0))
      (n : Nat) (hn : 0 < n) :
      ¬((splice P p suffix k .resetReceiver link).action n).IsSubmission := by
    by_cases lt : n < k
    · simpa [splice, lt] using pclosed n hn
    by_cases eq : n = k
    · simp [splice, eq, Action.IsSubmission]
    simpa [splice, lt, eq] using (closed (n - (k + 1))).1
  obtain ⟨j, hj, _⟩ :=
    service before m r hr (zero i ipos _).1 (zero i ipos _).2 (one i _)
      (splice_only_reset P p suffix i _ (fun n _ => pNoReset n) closed)
      (splice_fair P p suffix i _ _ fair)
  have late : i < j := by
    by_contra! h
    rcases lt_or_eq_of_le h with lt | eq
    · have old : p.action j = .emit m := by simpa [before, splice, lt] using hj
      have same := unique j (by simp [old, Action.IsDelivery])
      omega
    · subst j
      simp [before, splice] at hj
  let j' := i + 2 + (j - (i + 1))
  have fromSuffix : suffix.action (j - (i + 1)) = .emit m := by
    simpa [before, splice, show ¬j < i by omega, show j ≠ i by omega] using hj
  have later : after.action j' = .emit m := by
    simpa only [after, j', splice_past] using fromSuffix
  have earlier : after.action i = .emit m := by simpa [after, splice] using hi
  obtain ⟨first, _, only⟩ := service after m r hr
    (zero (i + 1) (by omega) _).1 (zero (i + 1) (by omega) _).2 (one (i + 1) _)
    (splice_only_reset P p suffix (i + 1) _ (fun n _ => pNoReset n) closed)
    (splice_fair P p suffix (i + 1) _ _ fair)
  have firstEq := only i (by simp [earlier, Action.IsDelivery])
  have laterEq := only j' (by simp [later, Action.IsDelivery])
  dsimp [j'] at laterEq
  omega
```

#### reset_after_emit

The same receiver recovery state makes the configurations on the two sides of a delivery identical.

[Lean source](../DistributedAlgorithms/IOA/CrashResetLink.lean#L146)

```lean
/-- The same recovery choice erases the only state changed by the delivery.
In particular, neither physical FIFO loses any of its contents. -/
theorem reset_after_emit {c d : Config S R F B} {m : M} {r : R}
    (delivery : Step P c (.emit m) d) (start : P.receiverStart r) :
    Step P c .resetReceiver { c with receiver := r } ∧
      Step P d .resetReceiver { c with receiver := r } := by
  cases delivery
  exact ⟨.resetReceiver _ _ start, .resetReceiver _ _ start⟩
```

#### Fair

The pending sender and receiver tasks and the unconditional acknowledgement task have separate fairness requirements. Both channels deliver packets from arbitrarily late sends when sends continue.

[Lean source](../DistributedAlgorithms/IOA/AlternatingBit.lean#L71)

```lean
structure Fair (r : Run M) : Prop where
  sender : ∀ start, (∀ t ≥ start, (r.state t).acknowledged < (r.state t).inputs.length) →
    ∃ t ≥ start, ∃ p, r.action t = .sendData p
  receiver : ∀ start, (∀ t ≥ start, (r.state t).outputs.length < (r.state t).accepted.length) →
    ∃ t ≥ start, ∃ m, r.action t = .deliver m
  acknowledgements : Cofinal (fun t => ∃ bit, r.action t = .sendAck bit)
  dataLoss : FairLoss (fun t => ∃ p, r.action t = .sendData p)
    (fun t p => r.action t = .receiveData p)
  ackLoss : FairLoss (fun t => ∃ bit, r.action t = .sendAck bit)
    (fun t p => r.action t = .receiveAck p)
```

#### fifo_safety

At every cut the application output history is a prefix of the input history.

[Lean source](../DistributedAlgorithms/IOA/AlternatingBit.lean#L356)

```lean
/-- No run repeats an application delivery or delivers a later occurrence
ahead of an earlier one. This also holds on unfair runs. -/
theorem Run.fifo_safety (r : Run M) (t : Nat) : (r.state t).outputs <+: (r.state t).inputs :=
  r.shadow.fifo_safety t
```

#### queue_refinement

The simulation matches submission and delivery at each cut and hides physical channel events.

[Lean source](../DistributedAlgorithms/IOA/AlternatingBit.lean#L376)

```lean
/-- The simulation preserves every visible action and its queue state at
the same cut, including when a physical reception discards a prefix. -/
theorem Run.queue_refinement (r : Run M) :
    (r.state 0).queue = [] ∧
      ∀ t, QueueStep (r.state t).queue (r.action t).visible (r.state (t + 1)).queue := by
  have h := r.shadow.queue_refinement
  refine ⟨h.1, fun t => ?_⟩
  have visible : (shadowAction r t).visible = (r.action t).visible := by
    cases ha : r.action t <;> simp [shadowAction, relabel, Stenning.Action.visible, Action.visible, ha]
  exact visible ▸ h.2 t
```

#### reliable_fifo

The fair unbounded-tag simulation preserves the original send index of every receive, so the occurrence-level liveness result applies.

[Lean source](../DistributedAlgorithms/IOA/AlternatingBit.lean#L361)

```lean
/-- Under endpoint and distinct-send fairness every submission is delivered
at its original FIFO position, including repeated equal payloads. -/
theorem Run.reliable_fifo (r : Run M) (fair : Fair r) :
    ReliableFIFO (fun t => (r.state t).inputs) (fun t => (r.state t).outputs) :=
  r.shadow.reliable_fifo fair.shadow
```

#### Step

A reception keeps an ordered suffix of its wire. The delivered head remains available for a duplicate receive.

[Lean source](../DistributedAlgorithms/IOA/AlternatingBit.lean#L37)

```lean
/-- A reception may skip a prefix (loss) and leaves the delivered occurrence
at the head (allowing duplication). The endpoints examine packet bodies only. -/
inductive Step (t : Nat) (s : State M) : Action M → State M → Prop
  | submit (m : M) : Step t s (.submit m) {s with inputs := s.inputs ++ [m]}
  | deliver (m : M) (ready : s.accepted[s.outputs.length]? = some m) :
      Step t s (.deliver m) {s with outputs := s.outputs ++ [m]}
  | sendData (m : M) (ready : s.inputs[s.acknowledged]? = some m) :
      Step t s (.sendData (tag (s.acknowledged + 1), m))
        {s with dataWire := s.dataWire ++ [⟨t, (tag (s.acknowledged + 1), m)⟩]}
  | receiveData (p : Occurrence (Packet M)) (i : Nat)
      (atIndex : s.dataWire[i]? = some p) :
      Step t s (.receiveData p) {s with
        dataWire := s.dataWire.drop i
        accepted := if p.body.1 = tag (s.accepted.length + 1)
                    then s.accepted ++ [p.body.2] else s.accepted}
  | sendAck : Step t s (.sendAck (tag s.accepted.length))
      {s with ackWire := s.ackWire ++ [⟨t, tag s.accepted.length⟩]}
  | receiveAck (p : Occurrence Bool) (i : Nat) (atIndex : s.ackWire[i]? = some p) :
      Step t s (.receiveAck p) {s with
        ackWire := s.ackWire.drop i
        acknowledged := if p.body = tag (s.acknowledged + 1)
                        then s.acknowledged + 1 else s.acknowledged}
  | loseData {wire : List (Occurrence (Packet M))} (loss : wire.Sublist s.dataWire) :
      Step t s .loseData {s with dataWire := wire}
  | loseAck {wire : List (Occurrence Bool)} (loss : wire.Sublist s.ackWire) :
      Step t s .loseAck {s with ackWire := wire}
  | idle : Step t s .idle s
```

#### queue_refinement

The two query adapters supply ordered virtual wires to Alternating Bit.

[Lean source](../DistributedAlgorithms/IOA/BoundedReordering.lean#L603)

```lean
/-- **Queue refinement on all runs**: visible submit/deliver actions match the
abstract FIFO message queue step-for-step at every cut. -/
theorem Run.queue_refinement {M : Type} [DecidableEq M] (r : Run M) :
    (r.state 0).queue = [] ∧
      ∀ t, QueueStep (r.state t).queue (r.action t).visible (r.state (t + 1)).queue := by
  have h := r.toAlternatingBit.queue_refinement
  refine ⟨h.1, fun t => ?_⟩
  have hvis : (abAction r t).visible = (r.action t).visible := by
    cases ha : r.action t <;> simp [abAction, AlternatingBit.Action.visible, Action.visible, ha]
    · cases r.dataRun.deliveredOcc t <;> rfl
    · cases r.ackRun.deliveredOcc t <;> rfl
  exact hvis ▸ h.2 t
```

#### reliable_fifo

Each physical direction carries two distinguished traffic classes. Fair loss in each class and endpoint fairness imply the virtual fairness required by Alternating Bit.

[Lean source](../DistributedAlgorithms/IOA/BoundedReordering.lean#L767)

```lean
/-- **End-to-end reliable FIFO delivery**: for finite `M`, any fair run of the
composed protocol over two lossy, reordering, non-duplicating physical channels
delivers every submitted message at its exact FIFO position. -/
theorem Run.reliable_fifo {M : Type} [DecidableEq M] [Fintype M]
    (r : Run M) (fair : Fair r) :
    ReliableFIFO (fun t => (r.state t).inputs) (fun t => (r.state t).outputs) :=
  r.toAlternatingBit.reliable_fifo fair.toAlternatingBit
```

#### exists_fresh_witness

Old queries cannot be counted twice. More replies for one value than the outstanding snapshot guarantee a query sent since the last delivery.

[Lean source](../DistributedAlgorithms/IOA/BoundedReorderingAdapter.lean#L970)

```lean
/-- **Fresh-query witness theorem (safety on all runs)**: whenever the receiver
delivers `resp.body` at step `t`, among the responses counted for `resp.body`
since the previous delivery boundary, at least one spent a distinct query sent
at or after `boundary r t`, and therefore witnesses a real virtual send sampled
strictly after `boundary r t`. -/
theorem Run.exists_fresh_witness {B : Type} [DecidableEq B] (r : Run B) (t : Nat)
    (resp : ResponseOcc B) (hdel : r.action t = .deliverResponse resp) :
    ∃ w : ResponseOcc B,
      w.body = resp.body ∧
      boundary r t ≤ w.queryAt ∧
      ResponseValid r w ∧
      w.sentAt < t := by
  have inv := r.invariant t
  obtain ⟨hmem_wire, hexceeds⟩ := deliver_step_props (r.step t) hdel
  let L := (resp :: counted r t).filter (fun x => decide (x.body = resp.body))
  have hL_len : L.length = (r.state t).count resp.body + 1 := by
    have hce := inv.count_eq resp.body
    dsimp only [L, List.filter]
    simp [hce]
  have hresp_live : resp.queryAt ∈ liveQids (r.state t) := by
    simp only [liveQids, List.mem_append, List.mem_map]
    exact Or.inr ⟨resp, hmem_wire, rfl⟩
  have hcons_nd : (resp.queryAt :: (counted r t).map (·.queryAt)).Nodup := by
    obtain ⟨_, hcnt_nd, hcross⟩ := List.pairwise_append.mp inv.active_nodup
    refine List.pairwise_cons.mpr ⟨?_, hcnt_nd⟩
    intro q hq
    exact hcross resp.queryAt hresp_live q hq
  have hQ_sub : (L.map (·.queryAt)).Sublist (resp.queryAt :: (counted r t).map (·.queryAt)) := by
    have hfl := List.filter_sublist (p := fun x => decide (x.body = resp.body))
      (l := resp :: counted r t)
    simpa [L] using List.Sublist.map (·.queryAt) hfl
  have hQ_nd : (L.map (·.queryAt)).Nodup := hcons_nd.sublist hQ_sub
  have hexists : ∃ w ∈ L, boundary r t ≤ w.queryAt := by
    by_contra hnone
    have hall_lt : ∀ w ∈ L, w.queryAt < boundary r t := by
      intro w hw
      by_contra hge
      exact hnone ⟨w, hw, Nat.le_of_not_lt hge⟩
    have hsub_old : ∀ q ∈ L.map (·.queryAt),
        q ∈ (activeQids r t).filter (fun q => decide (q < boundary r t)) := by
      intro q hq
      obtain ⟨w, hwL, rfl⟩ := List.mem_map.mp hq
      have hw_mem : w ∈ resp :: counted r t := List.filter_sublist.subset hwL
      have hq_act : w.queryAt ∈ activeQids r t := by
        rcases List.mem_cons.mp hw_mem with rfl | hwc
        · exact List.mem_append.mpr (Or.inl hresp_live)
        · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w, hwc, rfl⟩))
      simp [List.mem_filter, hq_act, hall_lt w hwL]
    have hle := List.Nodup.length_le_of_subset hQ_nd hsub_old
    have hob := inv.old_bound
    simp only [List.length_map] at hle
    omega
  obtain ⟨w, hwL, hfresh⟩ := hexists
  have hw_parts : w ∈ resp :: counted r t ∧ w.body = resp.body := by
    exact ⟨(List.mem_filter.mp hwL).1, of_decide_eq_true (List.mem_filter.mp hwL).2⟩
  have hw_valid : ResponseValid r w ∧ w.sentAt < t := by
    rcases List.mem_cons.mp hw_parts.1 with rfl | hwc
    · exact inv.respWire_valid w hmem_wire
    · exact inv.counted_valid w hwc
  exact ⟨w, hw_parts.2, hfresh, hw_valid.1, hw_valid.2⟩
```

#### ordering

Deliveries in execution order have nondecreasing witnessed virtual-send times.

[Lean source](../DistributedAlgorithms/IOA/BoundedReorderingAdapter.lean#L1054)

```lean
/-- **Monotonic virtual-send ordering**: for any two deliveries at `t₁ < t₂`,
the witnessed virtual-send timestamp at `t₁` is `≤` that at `t₂`. -/
theorem Run.ordering {B : Type} [DecidableEq B] (r : Run B)
    {t₁ t₂ : Nat} {resp₁ resp₂ : ResponseOcc B}
    (h₁ : r.action t₁ = .deliverResponse resp₁)
    (h₂ : r.action t₂ = .deliverResponse resp₂)
    (hlt : t₁ < t₂) :
    (r.witness t₁ resp₁ h₁).virtualAt ≤ (r.witness t₂ resp₂ h₂).virtualAt := by
  obtain ⟨_, _, hv₁, hs₁⟩ := r.witness_spec t₁ resp₁ h₁
  have hbnd : t₁ + 1 ≤ boundary r t₂ := boundary_after_deliver r h₁ hlt
  have hv_lt : (r.witness t₁ resp₁ h₁).virtualAt < boundary r t₂ := by
    have := hv₁.virtual_lt_sent
    omega
  exact r.no_earlier_than_boundary h₂ hv_lt hv₁.virtual_send
```

#### virtual_fairLoss

Fair query and response traffic forces repeated deliveries over a finite alphabet. A second delivery after any new virtual send must use an occurrence at least as recent.

[Lean source](../DistributedAlgorithms/IOA/BoundedReorderingAdapter.lean#L1248)

```lean
/-- **Derived virtual FairLoss**: if virtual sends occur cofinally on a fair
query adapter over a finite body alphabet, then virtual deliveries occur for
arbitrarily late virtual-send timestamps. -/
theorem Run.virtual_fairLoss {B : Type} [DecidableEq B] [Fintype B]
    (r : Run B) (fair : Fair r) :
    FairLoss (fun t => ∃ b, r.action t = .virtualSend b)
      (fun t p => r.deliveredOcc t = some p) := by
  intro hvs_cof start
  obtain ⟨t_vs, ht_vs, b, hvs⟩ := hvs_cof start
  have hdel_cof := r.cofinal_deliveries fair ⟨t_vs, b, hvs⟩
  obtain ⟨t₁, ht₁, resp₁, hdel₁⟩ := hdel_cof (t_vs + 1)
  obtain ⟨t₂, ht₂, resp₂, hdel₂⟩ := hdel_cof (t₁ + 1)
  have hbnd : t₁ + 1 ≤ boundary r t₂ := boundary_after_deliver r hdel₁ (by omega)
  have hv_lt : t_vs < boundary r t₂ := by omega
  have hw_ge : t_vs ≤ (r.witness t₂ resp₂ hdel₂).virtualAt :=
    r.no_earlier_than_boundary hdel₂ hv_lt hvs
  exact ⟨t₂, ⟨(r.witness t₂ resp₂ hdel₂).virtualAt, resp₂.body⟩,
    by omega, ht_vs.trans hw_ge, r.deliveredOcc_eq_some hdel₂⟩
```

#### Step

Specifies the endpoint and channel transitions for a discrete query-adapter step.

[Lean source](../DistributedAlgorithms/IOA/BoundedReorderingAdapter.lean#L295)

```lean
/-- Transition relation of the query adapter. All endpoint guards and emitted
packet bodies depend strictly on physical fields (`credits.length > 0`,
`latest.isSome`, `body`, `pending`, `old`, `count`), never on ghost timestamps. -/
inductive Step {B : Type} [DecidableEq B] (t : Nat) (s : State B) :
    Action B → State B → Prop
  | virtualSend (b : B) :
      Step t s (.virtualSend b) { s with latest := some ⟨t, b⟩ }
  | sendQuery :
      Step t s .sendQuery
        { s with
          pending := s.pending + 1
          queryWire := s.queryWire ++ [⟨t, ()⟩] }
  | loseQuery {wire : List (Occurrence Unit)} (loss : wire.Sublist s.queryWire) :
      Step t s .loseQuery { s with queryWire := wire }
  | receiveQuery (q : Occurrence Unit) {nextWire : List (Occurrence Unit)}
      (recv : Remove q s.queryWire nextWire) :
      Step t s (.receiveQuery q)
        { s with
          credits := q.sentAt :: s.credits
          queryWire := nextWire }
  | sendResponse (qid : Nat) (v : Occurrence B) {nextCredits : List Nat}
      (takeCredit : Remove qid s.credits nextCredits)
      (hasLatest : s.latest = some v) :
      Step t s (.sendResponse ⟨t, qid, v.sentAt, v.body⟩)
        { s with
          credits := nextCredits
          respWire := s.respWire ++ [⟨t, qid, v.sentAt, v.body⟩] }
  | loseResponse {wire : List (ResponseOcc B)} (loss : wire.Sublist s.respWire) :
      Step t s .loseResponse { s with respWire := wire }
  | receiveResponse (r : ResponseOcc B) {nextWire : List (ResponseOcc B)}
      (recv : Remove r s.respWire nextWire)
      (below : s.count r.body + 1 ≤ s.old) :
      Step t s (.receiveResponse r)
        { s with
          pending := s.pending - 1
          count := updateCount s.count r.body
          respWire := nextWire }
  | deliverResponse (r : ResponseOcc B) {nextWire : List (ResponseOcc B)}
      (recv : Remove r s.respWire nextWire)
      (exceeds : s.old < s.count r.body + 1) :
      Step t s (.deliverResponse r)
        { s with
          pending := s.pending - 1
          old := s.pending - 1
          count := fun _ => 0
          respWire := nextWire }
  | idle : Step t s .idle s
```

#### FairLoss

Cofinal sends require deliveries of packets whose original send indices are cofinal.

[Lean source](../DistributedAlgorithms/IOA/DataLink.lean#L42)

```lean
/-- Infinitely many physical sends imply deliveries caused by arbitrarily
late sends. Replaying one old copy forever cannot fulfill this condition. -/
def FairLoss (sent : Nat → Prop) (received : Nat → Occurrence M → Prop) : Prop :=
  Cofinal sent → ∀ start, ∃ t p, start ≤ t ∧ start ≤ p.sentAt ∧ received t p
```

#### ChannelFair

Infinitely many sends of the same packet value force repeated reception. All copies of any finite prefix of sends eventually drain.

[Lean source](../DistributedAlgorithms/IOA/FivePacketHandshake.lean#L155)

```lean
/-- Per-value strong loss limitation and finite duplication of physical
sends. The latter can be stated as draining every finite prefix of sends. -/
structure ChannelFair (r : Run M) : Prop where
  forwardLoss : ∀ p, Cofinal (fun t => r.action t = .sendForward p) →
    Cofinal (fun t => ∃ k, r.action t = .receiveForward ⟨k, p⟩)
  backwardLoss : ∀ p, Cofinal (fun t => r.action t = .sendBackward p) →
    Cofinal (fun t => ∃ k, r.action t = .receiveBackward ⟨k, p⟩)
  forwardDrain : ∀ cut, ∃ bound, ∀ t p, bound ≤ t →
    r.action t = .receiveForward p → cut ≤ p.sentAt
  backwardDrain : ∀ cut, ∃ bound, ∀ t p, bound ≤ t →
    r.action t = .receiveBackward p → cut ≤ p.sentAt
```

#### allocates_on_parked_need

Under endpoint and channel fairness, a persistent parked need and a receiver that stays up yield an idle receiver that accepts with its fresh identifier.

[Lean source](../DistributedAlgorithms/IOA/FivePacketProgress.lean#L857)

```lean
/-- Beyond drainage, some actual idle-to-accept step allocates a fresh
receiver UID for the parked request. -/
theorem Run.allocates_on_parked_need (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start v} (up : ∀ t ≥ start, (r.state t).receiver ≠ .crashed)
    (park : ∀ t ≥ start, (r.state t).sender = .need v) :
    ∃ t ≥ start, (r.state t).receiver = .idle ∧
      (r.state (t + 1)).receiver = .accept (r.state t).receiverUID v := by
  obtain ⟨bound, drained⟩ := r.foreign_need_drained channel park
  obtain ⟨t, ht, idle⟩ := r.idle_on_parked_need endpoint channel up park (max start bound)
  by_contra! never
  have stays : ∀ j ≥ t, (r.state j).receiver = .idle := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact idle
    | succ j hj ih =>
      rcases idle_next (r.step j) ih (up (j + 1) (by omega)) with unchanged | ⟨k, w, rx, accepted⟩
      · exact unchanged
      · have eq := drained j (by omega) k w rx
        exact (never j (by omega) ih (eq ▸ accepted)).elim
  obtain ⟨j, hj, k, rx⟩ := r.need_parked endpoint channel park t
  have step := r.step j
  rw [rx] at step
  have effect : ∀ {s s' : State M}, Step j s (.receiveForward ⟨k, .need v⟩) s' →
      s.receiver = .idle → s'.receiver = .accept s.receiverUID v := by
    intro s s' step idle
    cases step
    simp [State.onForward, State.onNeed, idle]
  exact never j (by omega) (stays j hj) (effect step (stays j hj))
```

#### cleanup_served

An enqueued cleanup stays ahead of later arrivals. Weak fairness of the cleanup task eventually sends it.

[Lean source](../DistributedAlgorithms/IOA/FivePacketFairness.lean#L316)

```lean
/-- A queued cleanup is sent on an up suffix. Later arrivals cannot move
ahead of it in the cleanup queue. -/
theorem Run.cleanup_served (r : Run M) (fair : EndpointFair r) {start u}
    (up : ∀ t ≥ start, (r.state t).sender ≠ .crashed)
    (queued : u ∈ (r.state start).cleanups) :
    ∃ t ≥ start, r.action t = .sendForward (.cleanup u) := by
  classical
  obtain ⟨front, tail, cut⟩ := List.append_of_mem queued
  suffices aux : ∀ n t, start ≤ t → ∀ (front : List Nat), front.length = n →
      front ++ [u] <+: (r.state t).cleanups →
      ∃ j ≥ t, r.action j = .sendForward (.cleanup u) by
    obtain ⟨j, hj, send⟩ := aux front.length start le_rfl front rfl
      ⟨tail, by simpa [List.append_assoc] using cut.symm⟩
    exact ⟨j, hj, send⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht front size pref
    have wait : ∀ d, (∀ i, t ≤ i → i < t + d →
          ∀ v, r.action i ≠ .sendForward (.cleanup v)) →
        front ++ [u] <+: (r.state (t + d)).cleanups := by
      intro d
      induction d with
      | zero => exact fun _ => pref
      | succ d hd =>
        intro quiet
        have prefix' := hd fun i hi hlt => quiet i hi (by omega)
        rcases cleanup_delta (r.step (t + d)) (up _ (by omega)) with h | ⟨v, _, _, hv, _⟩
        · exact prefix'.trans h
        · exact (quiet (t + d) (by omega) (by omega) v hv).elim
    have scheduled : ∃ j ≥ t, ∃ v, r.action j = .sendForward (.cleanup v) := by
      by_contra! never
      have enabled : ∀ j ≥ t, (r.state j).sender ≠ .crashed ∧ (r.state j).cleanups ≠ [] := by
        intro j hj
        refine ⟨up j (ht.trans hj), ?_⟩
        have p := wait (j - t) fun i hi _ => never i hi
        rw [Nat.add_sub_of_le hj] at p
        intro nil
        simp [nil] at p
      obtain ⟨j, hj, v, send⟩ := fair.cleanup ⟨t, enabled⟩ t
      exact never j hj v send
    have existsOffset : ∃ d, ∃ v, r.action (t + d) = .sendForward (.cleanup v) := by
      obtain ⟨j, hj, v, send⟩ := scheduled
      exact ⟨j - t, v, by simpa [Nat.add_sub_of_le hj] using send⟩
    let d := Nat.find existsOffset
    have first : ∃ v, r.action (t + d) = .sendForward (.cleanup v) :=
      Nat.find_spec existsOffset
    obtain ⟨v, send⟩ := first
    have p := wait d (fun i hi hlt w hw => by
      have witness : ∃ w, r.action (t + (i - t)) = .sendForward (.cleanup w) :=
        ⟨w, by simpa [Nat.add_sub_of_le hi] using hw⟩
      exact (not_lt_of_ge (Nat.find_min' existsOffset witness)) (by omega))
    have step := r.step (t + d)
    rw [send] at step
    obtain ⟨rest, current, after⟩ := cleanup_receipt step
    rw [current] at p
    cases front with
    | nil =>
      have same : u = v := by simpa using p
      exact ⟨t + d, by omega, same ▸ send⟩
    | cons h front =>
      have restPrefix : front ++ [u] <+: rest := (List.cons_prefix_cons.mp p).2
      have next : front ++ [u] <+: (r.state (t + d + 1)).cleanups := by rwa [after]
      obtain ⟨j, hj, event⟩ := ih front.length (by simp at size; omega)
        (t + d + 1) (by omega) front rfl next
      exact ⟨j, by omega, event⟩
```

#### cleanup_uid_lt

An identifier in a cleanup packet was already allocated by the receiver. Delayed copies cannot name a newly allocated session in advance.

[Lean source](../DistributedAlgorithms/IOA/FivePacketProgress.lean#L169)

```lean
theorem Run.cleanup_uid_lt (r : Run M) {t u} (send : r.action t = .sendForward (.cleanup u)) :
    u < (r.state t).receiverUID := by
  have step := r.step t
  rw [send] at step
  have queued : ∀ {s s' : State M}, Step t s (.sendForward (.cleanup u)) s' → u ∈ s.cleanups := by
    intro s s' step
    cases step with
    | sendCleanup _ _ head => cases hs : s.cleanups <;> simp_all
  exact r.cleanup_queue_uid_lt (queued step)
```

#### deliveryOrigin_ordered

The origin function traces a visible delivery to an earlier application submission with the same payload. Origins are strictly increasing even for repeated values.

[Lean source](../DistributedAlgorithms/IOA/FivePacketSafety.lean#L389)

```lean
/-- The delivery origins are earlier submissions with the same payload and
are strictly ordered, even across crashes and repeated values. -/
theorem Run.deliveryOrigin_ordered (r : Run M) :
    (∀ t m, r.action t = .deliver m →
      r.deliveryOrigin t < t ∧ r.action (r.deliveryOrigin t) = .submit m) ∧
    (∀ i j m n, i < j → r.action i = .deliver m → r.action j = .deliver n →
      r.deliveryOrigin i < r.deliveryOrigin j) := by
  classical
  constructor
  · intro t m hd
    let h : ∃ m, r.action t = .deliver m := ⟨m, hd⟩
    have hm : Classical.choose h = m :=
      Action.deliver.inj ((Classical.choose_spec h).symm.trans hd)
    have src := r.pending_origin (r.chooseDeliveryWitness t h).sendAt (mem_of_head (r.chooseDeliveryWitness t h).head)
    have msg := (r.chooseDeliveryWitness t h).message.trans hm
    rw [show r.deliveryOrigin t = (r.chooseDeliveryWitness t h).item.submittedAt by simp [Run.deliveryOrigin, h]]
    exact ⟨src.1.trans (r.chooseDeliveryWitness t h).before, by simpa [msg] using src.2⟩
  · intro i j m n hij hi hj
    let oi : ∃ m, r.action i = .deliver m := ⟨m, hi⟩
    let oj : ∃ m, r.action j = .deliver m := ⟨n, hj⟩
    simpa only [Run.deliveryOrigin, dite_eq_left oi, dite_eq_left oj] using
      r.ordered_witness hij (r.chooseDeliveryWitness i oi) (r.chooseDeliveryWitness j oj)
```

#### dislodge_data

If a sender keeps issuing the same data, a receiver either serves it or acknowledges the old identifier. An unrelated persistent ACK is eventually cleaned up.

[Lean source](../DistributedAlgorithms/IOA/FivePacketProgress.lean#L675)

```lean
/-- A sender cannot keep the same head in data mode forever, even if the
receiver has already forgotten that session. -/
theorem Run.dislodge_data (r : Run M) (endpoint : EndpointFair r) (channel : ChannelFair r)
    {start u} {item : Submission M} (receiverUp : ∀ t ≥ start, (r.state t).receiver ≠ .crashed)
    (park : ∀ t ≥ start, (r.state t).sender = .data u ∧ (r.state t).pending.head? = some item) :
    False := by
  classical
  obtain ⟨bound, drain⟩ := channel.forwardDrain start
  let stableStart := max start bound
  have noNeed : ∀ t ≥ stableStart, ∀ k v, r.action t ≠ .receiveForward ⟨k, .need v⟩ := by
    intro t ht k v rx
    have step := r.step k
    rw [(r.forwardCause t _ rx).2] at step
    have mode : ∀ {s s' : State M}, Step k s (.sendForward (.need v)) s' →
        s.sender = .need v := by
      intro s s' tx
      cases tx with | sendNeed _ h => exact h
    have h := (mode step).symm.trans (park k (drain t _ (by omega) rx)).1
    contradiction
  have only : ∀ t ≥ stableStart, ∀ k v m,
      r.action t = .receiveForward ⟨k, .data v m⟩ → v = u := by
    intro t ht k v m rx
    have step := r.step k
    rw [(r.forwardCause t _ rx).2] at step
    have mode : ∀ {s s' : State M}, Step k s (.sendForward (.data v m)) s' →
        s.sender = .data v := by
      intro s s' tx
      cases tx with | sendData _ _ h _ => exact h
    exact Sender.data.inj ((mode step).symm.trans (park k (drain t _ (by omega) rx)).1)
  obtain ⟨cut, cutGe, stable⟩ := r.receiver_settles_without_needs
    (fun t ht => receiverUp t (by omega)) noNeed
  have noMatchingAck : ∀ t ≥ start, ∀ k, r.action t ≠ .receiveBackward ⟨k, .ack u⟩ := by
    intro t ht k rx
    have idle : ∀ {s s' : State M}, Step t s (.receiveBackward ⟨k, .ack u⟩) s' →
        s.sender = .data u → s'.sender = .idle := by
      intro s s' step mode
      cases step
      simp [State.onBackward, State.onAck, mode]
    have step := r.step t
    rw [rx] at step
    have impossible := ((park (t + 1) (by omega)).1).symm.trans (idle step (park t ht).1)
    contradiction
  have notCofinal : ¬ Cofinal (fun t => r.action t = .sendBackward (.ack u)) := by
    intro sent
    obtain ⟨t, ht, k, rx⟩ := channel.backwardLoss _ sent start
    exact noMatchingAck t ht k rx
  unfold Cofinal at notCofinal
  push Not at notCofinal
  obtain ⟨stop, stopped⟩ := notCofinal
  let finalCut := max cut stop
  have nextData := r.data_parked endpoint channel park
  obtain ⟨t, ht, k, rx⟩ := nextData finalCut
  have noReady : ∀ v m, (r.state cut).receiver ≠ .ready v m := by
    intro v m ready
    obtain ⟨j, hj, delivers⟩ := r.deliver_parked endpoint (start := cut) (fun j hj => (stable j hj).trans ready)
    have after : ∀ {s s' : State M}, Step j s (.deliver m) s' → ∃ v, s'.receiver = .ack v := by
      intro s s' step
      cases step
      exact ⟨_, rfl⟩
    have step := r.step j
    rw [delivers] at step
    obtain ⟨v', ack⟩ := after step
    have impossible := (ready.symm.trans (stable (j + 1) (by omega)).symm).trans ack
    contradiction
  have noAccept : ∀ v, (r.state cut).receiver ≠ .accept u v := by
    intro v accepted
    have step := r.step t
    rw [rx] at step
    have ready := accept_takes_data step ((stable t (by omega)).trans accepted)
    exact noReady u item.message ((stable (t + 1) (by omega)).symm.trans ready)
  have schedule : Cofinal (fun t => ∃ v, r.action t = .sendBackward (.ack v)) := by
    apply endpoint.ack
    refine ⟨t + 1, fun j hj => ⟨receiverUp j (by omega), ?_⟩⟩
    by_cases ack : (r.state cut).receiver = .ack u
    · exact Or.inl ⟨u, (stable j (by omega)).trans ack⟩
    · right
      have step := r.step t
      rw [rx] at step
      have same := stable t (by omega)
      have queued := queues_unmatched_data step (receiverUp t (by omega))
        (fun v m eq => noReady v m (same.symm.trans eq))
        (fun v eq => noAccept v (same.symm.trans eq))
        (fun eq => ack (same.symm.trans eq))
      have mem : u ∈ (r.state j).oldAcks := by
        induction j, hj using Nat.le_induction with
        | base => exact queued
        | succ j hj ih =>
          exact old_ack_holds (r.step j) ih (stopped j (by omega)) (receiverUp j (by omega))
      intro nil
      simp [nil] at mem
  have direct := cofinal_current_or_direct_ack r only schedule
  obtain ⟨j, hj, v, send, kind⟩ := direct finalCut
  have vNe : v ≠ u := fun eq => stopped j (by omega) (eq ▸ send)
  have sameAck := (stable j (by omega)).symm.trans (kind.resolve_left vNe)
  have replies : Cofinal fun t => ∃ k, r.action t = .receiveBackward ⟨k, .ack v⟩ := by
    apply channel.backwardLoss
    intro lower
    obtain ⟨i, hi, w, event, wKind⟩ := direct (max finalCut lower)
    have wNe : w ≠ u := fun eq => stopped i (by omega) (eq ▸ event)
    have eq := Receiver.ack.inj (((stable i (by omega)).trans sameAck).symm.trans
      (wKind.resolve_left wNe))
    exact ⟨i, by omega, eq.symm ▸ event⟩
  exact dislodge_ack_with_replies r endpoint channel
    (start := cut) (fun i hi => by rw [(park i (by omega)).1]; simp)
    (fun i hi => (stable i hi).trans sameAck) replies
```

#### five_packet_service

The same ordered origin function covers every visible delivery and every submission after the final recovery at either endpoint.

[Lean source](../DistributedAlgorithms/IOA/FivePacketProgress.lean#L1782)

```lean
/-- Theorem 22.16. The same ordered, payload-preserving origin function
accounts for every visible delivery and covers all post-recovery submissions. -/
theorem Run.five_packet_service (r : Run M)
    (endpoint : EndpointFair r) (channel : ChannelFair r) :
    (∀ t m, r.action t = .deliver m →
      r.deliveryOrigin t < t ∧ r.action (r.deliveryOrigin t) = .submit m) ∧
    (∀ i j m n, i < j → r.action i = .deliver m → r.action j = .deliver n →
      r.deliveryOrigin i < r.deliveryOrigin j) ∧
    (∀ start,
      (∀ t ≥ start, r.action t ≠ .recoverSender) →
      (∀ t ≥ start, r.action t ≠ .recoverReceiver) →
      ∀ s m, start ≤ s → r.action s = .submit m →
        ∃ t, r.action t = .deliver m ∧ r.deliveryOrigin t = s) := by
  refine ⟨r.deliveryOrigin_ordered.1, r.deliveryOrigin_ordered.2, ?_⟩
  intro start noSender noReceiver s m hs submit
  obtain ⟨t, u, delivered, ready, unique⟩ :=
    r.post_recovery_submit_delivers endpoint channel hs noSender noReceiver submit
  exact ⟨t, delivered, r.deliveryOrigin_of_head delivered ready unique⟩
```

#### Step

Relates a local action and its timestamp to the next five-packet handshake state.

[Lean source](../DistributedAlgorithms/IOA/FivePacketHandshake.lean#L111)

```lean
/-- The counters are the only live protocol state carried across recovery.
The receiver emits application delivery separately from accepting data. -/
inductive Step (time : Nat) (s : State M) : Action M → State M → Prop
  | submit (m : M) : Step time s (.submit m)
      (if s.sender = .crashed then s else {s with pending := s.pending ++ [⟨time, m⟩]})
  | choose (idle : s.sender = .idle) (head : s.pending ≠ []) :
      Step time s .choose {s with sender := .need s.senderUID, senderUID := s.senderUID + 1}
  | sendNeed (v : Nat) (mode : s.sender = .need v) :
      Step time s (.sendForward (.need v)) s
  | sendData (u : Nat) (item : Submission M) (mode : s.sender = .data u)
      (head : s.pending.head? = some item) :
      Step time s (.sendForward (.data u item.message)) s
  | sendCleanup (u : Nat) (up : s.sender ≠ .crashed) (head : s.cleanups.head? = some u) :
      Step time s (.sendForward (.cleanup u)) {s with cleanups := s.cleanups.drop 1}
  | sendAccept (u v : Nat) (mode : s.receiver = .accept u v) :
      Step time s (.sendBackward (.accept u v)) s
  | sendAck (u : Nat) (up : s.receiver ≠ .crashed)
      (enabled : s.receiver = .ack u ∨ s.oldAcks.head? = some u) :
      Step time s (.sendBackward (.ack u))
        (if s.oldAcks.head? = some u then {s with oldAcks := s.oldAcks.drop 1} else s)
  | receiveForward (p : Occurrence (Forward M)) : Step time s (.receiveForward p) (s.onForward p.body)
  | receiveBackward (p : Occurrence Backward) : Step time s (.receiveBackward p) (s.onBackward p.body)
  | deliver (u : Nat) (m : M) (mode : s.receiver = .ready u m) :
      Step time s (.deliver m) {s with receiver := .ack u}
  | crashSender : Step time s .crashSender {s with sender := .crashed}
  | recoverSender (crashed : s.sender = .crashed) :
      Step time s .recoverSender {s with sender := .idle, pending := [], cleanups := []}
  | crashReceiver : Step time s .crashReceiver {s with receiver := .crashed}
  | recoverReceiver (crashed : s.receiver = .crashed) :
      Step time s .recoverReceiver {s with receiver := .idle, oldAcks := []}
  | idle : Step time s .idle s
```

#### ReliableFIFO

The output history is a prefix at every cut. Every submitted position eventually appears in the output history.

[Lean source](../DistributedAlgorithms/IOA/DataLink.lean#L47)

```lean
/-- Sends and deliveries are histories up to each cut. Prefix safety matches
occurrences positionally, even when several sends carry equal payloads.
Progress quantifies over all inputs already submitted at a cut. -/
structure ReliableFIFO (inputs outputs : Nat → List M) : Prop where
  safety : ∀ t, outputs t <+: inputs t
  progress : ∀ start i, i < (inputs start).length →
    ∃ t, start ≤ t ∧ i < (outputs t).length
```

#### ack_catches_up

If sender progress stalled, the accepted count would remain fixed, and a fresh acknowledgement would reach the sender and advance it.

[Lean source](../DistributedAlgorithms/IOA/Stenning.lean#L322)

```lean
/-- A receiver's accepted prefix is eventually known to the sender, even
if all earlier copies of the acknowledgement have been lost. -/
theorem Run.ack_catches_up (r : Run M) (fair : Fair r) {start k : Nat}
    (known : k ≤ (r.state start).accepted.length) :
    ∃ t ≥ start, k ≤ (r.state t).acknowledged := by
  by_contra failure
  have lag : ∀ t ≥ start, (r.state t).acknowledged < k := by
    intro t ht
    exact Nat.lt_of_not_ge (fun h => failure ⟨t, ht, h⟩)
  have stable : ∀ t ≥ start, (r.state t).accepted.length = k ∧
      (r.state t).acknowledged + 1 = k := by
    intro t ht
    have lower : k ≤ (r.state t).accepted.length := known.trans (r.accepted ht)
    have upper := (r.invariant t).ackUpper
    have behind := lag t ht
    omega
  obtain ⟨t, packet, ht, fresh, received⟩ := fair.ackLoss fair.acknowledgements start
  have count := r.sendAck_count (r.receiveAck_origin received).2
  have receivedCount : packet.body = k := count.trans (stable packet.sentAt fresh).1
  have next := r.ack_next received (receivedCount.trans (stable t ht).2.symm)
  exact failure ⟨t + 1, Nat.le_succ_of_le ht, by omega⟩
```

#### eventually_deliver

First establish acceptance using fresh physical sends, then apply weak fairness of application delivery to the buffered prefix.

[Lean source](../DistributedAlgorithms/IOA/Stenning.lean#L400)

```lean
/-- Input occurrence k is eventually delivered, including when multiple
submitted occurrences carry equal payloads. -/
theorem Run.eventually_deliver (r : Run M) (fair : Fair r) (start k : Nat)
    (pending : k < (r.state start).inputs.length) :
    ∃ t ≥ start, k < (r.state t).outputs.length := by
  obtain ⟨t, ht, accepted⟩ := r.eventually_accept fair start k pending
  suffices ∀ i ≤ k, ∃ u ≥ t, i < (r.state u).outputs.length by
    obtain ⟨u, hu, delivered⟩ := this k le_rfl
    exact ⟨u, ht.trans hu, delivered⟩
  intro i
  induction i with
  | zero =>
      intro _
      exact r.output_advances fair (Nat.zero_lt_of_lt accepted) (Nat.zero_le _)
  | succ i ih =>
      intro hik
      obtain ⟨u, hu, earlier⟩ := ih (by omega)
      have acceptedNow := accepted.trans_le (r.accepted hu)
      obtain ⟨v, hv, output⟩ := r.output_advances fair (hik.trans_lt acceptedNow) earlier
      exact ⟨v, hu.trans hv, output⟩
```

#### queue_refinement

Only application submission and delivery change the abstract pending queue.

[Lean source](../DistributedAlgorithms/IOA/Stenning.lean#L457)

```lean
/-- Every legal run projects to a legal abstract FIFO queue run, from
the empty queue, at all cuts. -/
theorem Run.queue_refinement (r : Run M) :
    (r.state 0).queue = [] ∧
      ∀ t, QueueStep (r.state t).queue (r.action t).visible (r.state (t + 1)).queue :=
  ⟨by rw [r.start]; rfl, fun t => (r.step t).queue (r.invariant t)⟩
```

#### reliable_fifo

The transition invariant establishes prefix safety, and fair endpoint and channel service establish eventual delivery.

[Lean source](../DistributedAlgorithms/IOA/Stenning.lean#L421)

```lean
/-- Stenning implements the reliable FIFO service on every fair run. -/
theorem Run.reliable_fifo (r : Run M) (fair : Fair r) :
    ReliableFIFO (fun t => (r.state t).inputs) (fun t => (r.state t).outputs) :=
  ⟨r.fifo_safety, r.eventually_deliver fair⟩
```

#### Step

The sender retries its current unacknowledged sequence number. The receiver acknowledges the accepted prefix and exposes a separate application delivery.

[Lean source](../DistributedAlgorithms/IOA/Stenning.lean#L34)

```lean
/-- A sender retransmits the first unacknowledged input. A receiver only
accepts its next sequence number, and acknowledges the length of its accepted
prefix. Application delivery is a separate receiver action. -/
inductive Step (time : Nat) (s : State M) : Action M → State M → Prop
  | submit (m : M) : Step time s (.submit m) {s with inputs := s.inputs ++ [m]}
  | deliver (m : M) (ready : s.accepted[s.outputs.length]? = some m) :
      Step time s (.deliver m) {s with outputs := s.outputs ++ [m]}
  | sendData (m : M) (ready : s.inputs[s.acknowledged]? = some m) :
      Step time s (.sendData (s.acknowledged + 1, m))
        {s with dataWire := ⟨time, (s.acknowledged + 1, m)⟩ :: s.dataWire}
  | receiveData (packet : Occurrence (Packet M)) {wire : List (Occurrence (Packet M))}
      (take : Take packet s.dataWire wire) :
      Step time s (.receiveData packet) {s with
        dataWire := wire
        accepted := if packet.body.1 = s.accepted.length + 1 then s.accepted ++ [packet.body.2]
                    else s.accepted}
  | sendAck : Step time s (.sendAck s.accepted.length)
      {s with ackWire := ⟨time, s.accepted.length⟩ :: s.ackWire}
  | receiveAck (packet : Occurrence Nat) {wire : List (Occurrence Nat)} (take : Take packet s.ackWire wire) :
      Step time s (.receiveAck packet) {s with
        ackWire := wire
        acknowledged := if packet.body = s.acknowledged + 1 then packet.body else s.acknowledged}
  | loseData {packet : Occurrence (Packet M)} (before after : List (Occurrence (Packet M)))
      (split : s.dataWire = before ++ packet :: after) :
      Step time s .loseData {s with dataWire := before ++ after}
  | loseAck {packet : Occurrence Nat} (before after : List (Occurrence Nat))
      (split : s.ackWire = before ++ packet :: after) :
      Step time s .loseAck {s with ackWire := before ++ after}
  | idle : Step time s .idle s
```

#### Take

A reception may consume its in-flight packet or leave it in place for a duplicate delivery.

[Lean source](../DistributedAlgorithms/IOA/DataLink.lean#L10)

```lean
/-- Receive an arbitrary in-flight packet, either consuming the copy or
retaining it for another delivery. Loss can consume the same occurrence
without a receive event. -/
inductive Take (m : M) : List M → List M → Prop
  | remove (before after : List M) :
      Take m (before ++ m :: after) (before ++ after)
  | retain (before after : List M) :
      Take m (before ++ m :: after) (before ++ m :: after)
```

#### MessageExtension

Count forward receptions from new sends. An older acknowledgement may still arrive on the return wire.

[Lean source](../DistributedAlgorithms/IOA/ReorderingEfficiency.lean#L237)

```lean
def MessageExtension (c : Config S R F B) (k : Nat) (m : M) : Prop :=
  ∃ as d, Path P c.withoutForward as d ∧ forwardCost as ≤ k ∧
    visible as = [.submit m, .deliver m]
```

#### pasteSLL

The prefix preserves the original actions. Eventual scheduling and packet-wise loss limitation survive the finite shift.

[Lean source](../DistributedAlgorithms/IOA/ReorderingEfficiencySLL.lean#L815)

```lean
/-- A fair labelled suffix remains fair after any legal finite prefix.
The state at each shifted index still agrees with the original suffix. -/
theorem Path.pasteSLL {P : ConcreteProtocol S R M F B} {c d : Config S R F B}
    {events : List (Action M F B)} (path : Path P.toProtocol c events d)
    (tail : LabelledRunFrom P d) (fair : tail.IsFair) :
    ∃ r : LabelledRunFrom P c, r.IsFair ∧
      (∀ t, r.state (events.length + t) = tail.state t) ∧
      (∀ t, (r.event (events.length + t)).toAbstract = (tail.event t).toAbstract) ∧
      (∀ t (ht : t < events.length), (r.event t).toAbstract = events[t]) := by
  induction path with
  | nil => exact ⟨tail, fair, by simp, by simp, by simp⟩
  | @cons _ _ _ a events step _ ih =>
      obtain ⟨label, hl, labelled⟩ := step.label
      obtain ⟨r, hr, hs, he, hp⟩ := ih tail fair
      refine ⟨r.prepend labelled, LabelledRunFrom.prepend_fair hr labelled, ?_, ?_, ?_⟩
      · intro t
        rw [show (a :: events).length + t = (events.length + t) + 1 by simp; omega]
        exact hs t
      · intro t
        rw [show (a :: events).length + t = (events.length + t) + 1 by simp; omega]
        exact he t
      · intro t ht
        cases t with
        | zero => exact hl
        | succ t => exact hp t (by simpa using ht)
```

#### replay

Replay preserves receiver state and outputs while the sender and the submission count stay fixed.

[Lean source](../DistributedAlgorithms/IOA/ReorderingEfficiency.lean#L150)

```lean
/-- Replay the receiver, using one preexisting occurrence for every forward
receive and freezing the sender and the number of application submissions. -/
theorem Path.replay {c d : Config S R F B} {as} (h : Path P c as d)
    (x : Config S R F B) (receiver : x.receiver = c.receiver)
    (delivered : x.delivered = c.delivered) (enough : ∀ p, demand p as ≤ x.forward p) :
    ∃ bs y, Path P x bs y ∧ y.submitted = x.submitted ∧
      y.receiver = d.receiver ∧ y.delivered = d.delivered := by
  induction h generalizing x with
  | nil => exact ⟨[], x, .nil _, rfl, receiver, delivered⟩
  | @cons c c' d a as step rest ih =>
      cases step with
      | submit m s hs => exact ih x receiver delivered (by simpa [demand] using enough)
      | sendForward p s hs => exact ih x receiver delivered (by simpa [demand] using enough)
      | receiveBack p s hp hs => exact ih x receiver delivered (by simpa [demand] using enough)
      | senderLocal s hs => exact ih x receiver delivered (by simpa [demand] using enough)
      | idle => exact ih x receiver delivered (by simpa [demand] using enough)
      | emit m r hs =>
          let x' := { x with receiver := r, delivered := x.delivered + 1 }
          obtain ⟨bs, y, tail, hs', hr, hd⟩ :=
            ih x' rfl (congrArg (· + 1) delivered) (by simpa [x', demand] using enough)
          exact ⟨.emit m :: bs, y, .cons (.emit x m r (receiver.symm ▸ hs)) tail, hs', hr, hd⟩
      | sendBack p r hs =>
          let x' := { x with receiver := r, back := Function.update x.back p (x.back p + 1) }
          obtain ⟨bs, y, tail, hs', hr, hd⟩ :=
            ih x' rfl delivered (by simpa [x', demand] using enough)
          exact ⟨.sendBack p :: bs, y,
            .cons (.sendBack x p r (receiver.symm ▸ hs)) tail, hs', hr, hd⟩
      | receiverLocal r hs =>
          let x' := { x with receiver := r }
          obtain ⟨bs, y, tail, hs', hr, hd⟩ :=
            ih x' rfl delivered (by simpa [x', demand] using enough)
          exact ⟨.receiverLocal :: bs, y,
            .cons (.receiverLocal x r (receiver.symm ▸ hs)) tail, hs', hr, hd⟩
      | receiveForward p r hav hs =>
          let x' := { x with
            receiver := r
            forward := Function.update x.forward p (x.forward p - 1) }
          have pos : 0 < x.forward p := by
            have hp := enough p
            simp [demand] at hp
            omega
          have enough' (q : F) : demand q as ≤ x'.forward q := by
            have hq := enough q
            by_cases eq : q = p
            · subst q
              simp [demand] at hq
              simp [x']
              omega
            · simpa [demand, x', Function.update_of_ne eq, eq] using hq
          obtain ⟨bs, y, tail, hs', hr, hd⟩ := ih x' rfl delivered enough'
          exact ⟨.receiveForward p :: bs, y,
            .cons (.receiveForward x p r pos (receiver.symm ▸ hs)) tail, hs', hr, hd⟩
```

#### continueAfterLoss

The schedule revisits each endpoint task and each packet value on both wires. It makes no new application submissions.

[Lean source](../DistributedAlgorithms/IOA/ReorderingEfficiencySLL.lean#L718)

```lean
/-- Finite-loss continuation for arbitrary cuts with finite wire alphabets,
derived unconditionally without assuming reachability, safety, or progress. -/
theorem continueAfterLoss [Fintype F] [Fintype B]
    (P : ConcreteProtocol S R M F B) (c : Config S R F B) :
    ∃ r : RunFrom P.toProtocol c.withoutForward,
      SLLFair P (r.retain P.toProtocol c.forward) ∧
      ∀ t, (r.state t).submitted = c.submitted :=
  continueAfterLoss_of_enum P (exists_enum_of_fintype F) (exists_enum_of_fintype B) c
```

#### exists_hard_complete

At a maximum of the capped pending-packet sum, a low-cost fresh delivery would either permit a forged output or supply a new copy that increases the sum.

[Lean source](../DistributedAlgorithms/IOA/ReorderingEfficiency.lean#L320)

```lean
/-- Every proposed cap has a reachable complete cut from which all fresh
continuations that deliver something exceed the cap. -/
theorem exists_hard_complete [Fintype F] (safe : CountSafe P) (drain : FreshDrain P)
    (k : Nat) : ∃ c, Reachable P c ∧ c.complete ∧ ¬ Recovery P c k := by
  classical
  let possible (n : Nat) := ∃ c, Reachable P c ∧ potential k c = n
  have zero : possible 0 := ⟨initial P, ⟨[], .nil _⟩, by simp [potential, initial]⟩
  obtain ⟨c, hc, cap⟩ := Nat.findGreatest_spec
    (P := possible) (Nat.zero_le (Fintype.card F * k)) zero
  obtain ⟨as, d, path, complete⟩ := drain c hc
  let e := d.retain c.forward
  have path' := path.retain P c.forward
  rw [Config.retain_withoutForward] at path'
  have he : Reachable P e := hc.extend P path'
  refine ⟨e, he, complete, fun cheap => ?_⟩
  have mono : potential k c ≤ potential k e := potential_mono k (by
    intro p
    change c.forward p ≤ d.forward p + c.forward p
    omega)
  obtain ⟨g, hg, growth⟩ := recovery_grows P safe he complete cheap
  have leCap := Nat.le_findGreatest (P := possible) (potential_le k g) ⟨g, hg, rfl⟩
  omega
```

#### textbook_no_uniform_recovery_from_initial_on_sll_runs

Fair executions from the initial state suffice. The continuation loses old forward copies and uses the same forward-reception measure as the finite replay argument.

[Lean source](../DistributedAlgorithms/IOA/ReorderingEfficiencySLL.lean#L841)

```lean
/-- Lynch Theorem 22.11 with correctness required only for fair executions
from the initial state. Finite prefixes paste onto the fair continuation, so
no theorem premise imposes a separate service guarantee on arbitrary cuts. -/
theorem textbook_no_uniform_recovery_from_initial_on_sll_runs
    [Fintype F] [Fintype B] [Nonempty M] (P : ConcreteProtocol S R M F B)
    (safety : ∀ r : RunFrom P.toProtocol (initial P.toProtocol),
      SLLFair P r → ∀ t, (r.state t).delivered ≤ (r.state t).submitted)
    (progress : ∀ r : RunFrom P.toProtocol (initial P.toProtocol),
      SLLFair P r → ∀ n, ∃ t ≥ n, (r.state n).submitted ≤ (r.state t).delivered) :
    ¬ ∃ k, ∀ c, Reachable P.toProtocol c → c.complete →
      ∀ m, MessageExtension P.toProtocol c k m := by
  apply textbook_no_uniform_recovery_on_sll_runs P
  · intro c hc r hr t
    obtain ⟨events, path⟩ := hc
    obtain ⟨tail, rfl, htail⟩ := hr
    obtain ⟨full, hfull, hs, _⟩ := path.pasteSLL tail htail
    have h := safety full.toRunFrom ⟨full, rfl, hfull⟩ (events.length + t)
    change (full.state (events.length + t)).delivered ≤
      (full.state (events.length + t)).submitted at h
    change (tail.state t).delivered ≤ (tail.state t).submitted
    simpa only [hs] using h
  · intro c hc r hr
    obtain ⟨events, path⟩ := hc
    obtain ⟨tail, rfl, htail⟩ := hr
    obtain ⟨full, hfull, hs, _⟩ := path.pasteSLL tail htail
    obtain ⟨t, ht, hh⟩ := progress full.toRunFrom ⟨full, rfl, hfull⟩ (events.length + 0)
    refine ⟨t - events.length, ?_⟩
    have ht' : events.length + (t - events.length) = t := by omega
    change (full.state (events.length + 0)).submitted ≤ (full.state t).delivered at hh
    rw [← ht', hs, hs, tail.start] at hh
    exact hh
```

#### textbook_no_uniform_recovery_on_fair_runs

Fair extension after finite forward losses turns fair-run safety and progress into the prefix properties used by the lower bound.

[Lean source](../DistributedAlgorithms/IOA/ReorderingEfficiency.lean#L407)

```lean
/-- No fixed forward-reception budget works for each message after every
completed prefix, even if FIFO safety is only required on fair executions. -/
theorem textbook_no_uniform_recovery_on_fair_runs [Fintype F] [Nonempty M]
    {fair} (service : FairService P fair) :
    ¬ ∃ k, ∀ c, Reachable P c → c.complete → ∀ m, MessageExtension P c k m :=
  textbook_no_uniform_recovery P (service.countSafe P) (service.freshDrain P)
```

#### recover_replay

With the required incoming subsequence available, the endpoint repeats its local history and rebuilds its outbound tape.

[Lean source](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L367)

```lean
/-- Reset and replay after selecting a subsequence of the peer's queued sends. -/
theorem LocalPath.recover_replay {side : Bool} {t : S side} {acts : List (Action M P)}
    (localPath : LocalPath A side (A.awakeStart side) acts t) {c : Config S P}
    (available : List.Sublist (incoming acts) (c.wire (!side))) :
    ∃ d, Path A c ([.lose (!side) (incoming acts), .reset side] ++
      acts.map (Event.local side)) d ∧ d.localState side = t ∧
      d.localState (!side) = c.localState (!side) ∧ d.wire side = outgoing acts := by
  let trimmed : Config S P := { c with wire := updateWire c.wire (!side) (incoming acts) }
  let reset : Config S P := ⟨Function.update c.localState side (A.awakeStart side),
    updateWire trimmed.wire side []⟩
  have distinct : (!side) ≠ side := by cases side <;> decide
  obtain ⟨d, hd, hlocal, hpeer, hwire⟩ := localPath.replay (c := reset)
    (by simp [reset]) (by simp [reset, trimmed, updateWire, distinct])
  refine ⟨d, .cons (.lose _ _ _ available) (.cons (.reset trimmed side) hd),
    hlocal, ?_, ?_⟩
  · simpa [reset, distinct] using hpeer
  · simpa [reset, updateWire] using hwire
```

#### reachable_tape

An induction maintains a reachable witness for each endpoint's state and complete sequence of sent packets.

[Lean source](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L399)

```lean
/-- For each end of a crash-free reference execution, there is a reachable
configuration with that end's reference state and its complete outgoing tape.
The two witnesses are separate executions. When a new step changes one end,
rebuild it from the other witness by retaining just its reference inputs. -/
theorem Reference.reachable_tape {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) :
    ∀ side, ∃ trace c, Path A (initial A) trace c ∧
      c.localState side = d.localState side ∧ c.wire side = outgoing (localActions side as) := by
  induction r with
  | nil => exact fun side => ⟨[], initial A, .nil _, rfl, rfl⟩
  | @snoc as before event after r step ordinary ih =>
    intro side
    by_cases quiet : event.atEndpoint side = none
    · obtain ⟨trace, c, hc, hstate, hwire⟩ := ih side
      have projection := step.endpoint_update ordinary side
      rw [quiet] at projection
      have unchanged := projection.end_eq_start
      exact ⟨trace, c, hc, hstate.trans unchanged.symm, by simpa [localActions_snoc, quiet] using hwire⟩
    · have whole : Reference A (as ++ [event]) after := .snoc r step ordinary
      have otherQuiet : event.atEndpoint (!side) = none := by
        cases side <;> cases event <;> (try cases ‹Bool›) <;>
          simp_all [Event.atEndpoint]
      have sameTape : localActions (!side) (as ++ [event]) = localActions (!side) as := by
        simp [localActions_snoc, otherQuiet]
      obtain ⟨trace, c, hc, _, hwire⟩ := ih (!side)
      have available : List.Sublist (incoming (localActions side (as ++ [event])))
          (c.wire (!side)) := by
        rw [hwire, ← sameTape]
        exact whole.incoming_sublist side
      obtain ⟨target, ht, hstate, _, hout⟩ :=
        (whole.projection side).recover_replay available
      exact ⟨_, target, hc.trans ht, hstate, hout⟩
```

#### replay_sender

Replay a sender history after a final reset while leaving the reconstructed receiver state fixed.

[Lean source](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L432)

```lean
/-- Replay just the sender from a recovered receiver tape to reconstruct
both local states. The appended sender history contains no receiver deliveries. -/
theorem Reference.replay_sender {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) :
    ∃ trace c, Path A (initial A)
      (trace ++ [.lose true (incoming (localActions false as)), .reset false] ++
        (localActions false as).map (Event.local false)) c ∧ c.localState = d.localState := by
  obtain ⟨trace, c, hc, receiver, wire⟩ := r.reachable_tape true
  have available : List.Sublist (incoming (localActions false as)) (c.wire true) := by
    rw [wire]
    exact r.incoming_sublist false
  obtain ⟨target, ht, sender, peer, _⟩ := (r.projection false).recover_replay available
  refine ⟨trace, target, by simpa [List.append_assoc] using hc.trans ht, ?_⟩
  funext side
  cases side
  · exact sender
  · exact peer.trans receiver
```

#### wire_accounting

The received packets followed by those still queued give exactly the sequence of sends on that wire.

[Lean source](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L302)

```lean
theorem Reference.wire_accounting {as : List (Event M P)} {d : Config S P}
    (r : Reference A as d) (side : Bool) :
    incoming (localActions (!side) as) ++ d.wire side =
      outgoing (localActions side as) := by
  induction r with
  | nil => rfl
  | snoc _ step ordinary ih =>
    cases side <;> cases step <;> (try cases ‹Bool›) <;>
      simp_all [Event.Ordinary, localActions, Event.atEndpoint, incoming, outgoing,
        List.filterMap_append, List.filterMap_cons, Action.incoming, Action.outgoing,
        updateWire, ← List.append_assoc]
    all_goals simpa only [List.append_assoc, List.singleton_append] using ih
```

#### eventually_receive_queue

A fair suffix with no further losses performs the pending receptions in queue order, even for repeated packet values.

[Lean source](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L645)

```lean
/-- Every queued position is serviced in a fair suffix without further loss. -/
theorem Run.eventually_receive_queue (e : Run A) (fair : e.Fair) (quiet : e.Closed)
    (side : Bool) (pending : List P) (k : Nat)
    (queued : ∃ extra, (e.state k).wire side = pending ++ extra) :
    e.ReceivesInOrder side k pending := by
  induction pending generalizing k with
  | nil => exact .nil _
  | cons p tail ih =>
    obtain ⟨extra, eq⟩ := queued
    obtain ⟨n, bound, hit, remain, first⟩ := e.first_receive fair quiet side k eq
    refine .cons bound hit first (ih _ ?_)
    obtain ⟨new, h⟩ := remain
    exact ⟨extra ++ new, by simpa [List.append_assoc] using h⟩
```

#### Step

A reset restarts the endpoint and can discard its outgoing traffic. The incoming wire can retain an ordered subsequence for replay.

[Lean source](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L53)

```lean
/-- Each queue position represents one send occurrence. Loss selects a
subsequence, and reception consumes the oldest surviving occurrence. A reset
may empty the outgoing wire and keeps the incoming wire. -/
inductive Step (A : Protocol S M P) : Config S P → Event M P → Config S P → Prop
  | submit (c m t) : A.step false (c.localState false) (.submit m) t →
      Step A c (.local false (.submit m))
        { c with localState := Function.update c.localState false t }
  | emit (c m t) : A.step true (c.localState true) (.emit m) t →
      Step A c (.local true (.emit m))
        { c with localState := Function.update c.localState true t }
  | send (c side p t) : A.step side (c.localState side) (.send p) t →
      Step A c (.local side (.send p))
        ⟨Function.update c.localState side t,
          updateWire c.wire side (c.wire side ++ [p])⟩
  | receive (c side p t tail) : c.wire (!side) = p :: tail →
      A.step side (c.localState side) (.receive p) t →
      Step A c (.local side (.receive p))
        ⟨Function.update c.localState side t, updateWire c.wire (!side) tail⟩
  | internal (c side i t) : A.step side (c.localState side) (.internal i) t →
      Step A c (.local side (.internal i))
        { c with localState := Function.update c.localState side t }
  | reset (c side) : Step A c (.reset side)
        ⟨Function.update c.localState side (A.awakeStart side),
          updateWire c.wire side []⟩
  | lose (c side retained) : List.Sublist retained (c.wire side) →
      Step A c (.lose side retained) { c with wire := updateWire c.wire side retained }
  | idle (c) : Step A c .idle c
```

#### WeakService

Prefix delivery counts respect submissions. Liveness concerns a submission followed by no further recovery at either endpoint.

[Lean source](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L507)

```lean
/-- The weak service can lose submissions preceding either endpoint's last
recovery and can reorder. It never produces more deliveries than submissions,
and it must deliver a submission followed by no resets. Repeated payloads
are permitted; the split identifies the application submission occurrence.
Only legal prefixes followed by fair, input-free nonlossy tails are used. -/
def WeakService (A : Protocol S M P) : Prop :=
  ∀ (pre : List (Event M P)) (e : Run A),
    Path A (initial A) pre (e.state 0) → e.Fair → e.Closed →
    (∀ n, (pre ++ e.front n).countP Event.delivery ≤
      (pre ++ e.front n).countP Event.submission) ∧
    (∀ (before after : List (Event M P)) (m : M),
      pre = before ++ .local false (.submit m) :: after →
      (∀ side, .reset side ∉ after) →
      .local true (.emit m) ∈ after ∨ ∃ n, e.action n = .local true (.emit m))
```

#### no_weak_service

A late submission forces an output. From the already completed one-submission reference history, the same suffix produces an extra output.

[Lean source](../DistributedAlgorithms/IOA/VolatileCrashReplay.lean#L537)

```lean
theorem no_weak_service (A : Protocol S M P) (m : M) : ¬ WeakService A := by
  intro service
  obtain ⟨s, hs⟩ := A.submitEnabled (A.awakeStart false) m
  let start : Config S P := { initial A with
    localState := Function.update (A.awakeStart) false s }
  have startStep : Step A (initial A) (.local false (.submit m)) start :=
    .submit _ _ _ hs
  obtain ⟨ref, refStart, refFair, refClosed⟩ := fair_suffix A start
  have one : Reference A [.local false (.submit m)] (ref.state 0) := by
    rw [refStart]
    exact .snoc .nil startStep trivial
  obtain ⟨n, output⟩ := ((service _ ref one.path refFair refClosed).2 [] [] m rfl
    (by simp)).resolve_left (by simp)
  let reference := [.local false (.submit m)] ++ ref.front (n+1)
  let d := ref.state (n+1)
  have r : Reference A reference d := ref.reference_front refClosed one _
  have oneSubmit : reference.countP Event.submission = 1 := by
    simp [reference, List.countP_cons, Event.submission,
      ref.closed_count_submissions refClosed]
  have refDelivery : 0 < reference.countP Event.delivery := by
    simpa [reference, List.countP_append, List.countP_cons, Event.delivery] using
      ref.closed_front_delivery output
  obtain ⟨trace, c, replay, sameState⟩ := r.replay_sender
  let cleaning : List (Event M P) := [.lose false [], .lose true []]
  let alternative := trace ++ [.lose true (incoming (localActions false reference)), .reset false] ++
    (localActions false reference).map (Event.local false) ++ cleaning
  have beforeAlternative : Path A (initial A) alternative c.clean :=
    replay.trans (Path.clean c)
  obtain ⟨suffix, suffixStart, suffixFair, suffixClosed⟩ := fair_suffix A c.clean
  have afterAlternative : Path A (initial A) alternative (suffix.state 0) := by
    rwa [suffixStart]
  obtain ⟨left, right, split, noReset, noDelivery⟩ :=
    localActions_sender_submit (M := M) (P := P) (as := reference) (m := m) (by simp [reference])
  have splitAlt : alternative =
      (trace ++ [.lose true (incoming (localActions false reference)), .reset false] ++ left) ++
        .local false (.submit m) :: (right ++ cleaning) := by
    simp [alternative, split, List.append_assoc]
  obtain ⟨j, extraDelivery⟩ :=
    ((service _ suffix afterAlternative suffixFair suffixClosed).2 _ _ m splitAlt
      (by intro side; simp [cleaning, noReset side])).resolve_left
      (by simp [cleaning, noDelivery])
  have sameClean : suffix.state 0 = d.clean := by
    rw [suffixStart]
    simp [Config.clean, sameState]
  have shared : Path A d.clean (suffix.front (j+1)) (suffix.state (j+1)) := by
    rw [← sameClean]
    exact suffix.path_front _
  let bad := reference ++ cleaning ++ suffix.front (j+1)
  have badPath : Path A (initial A) bad (suffix.state (j+1)) :=
    (r.path.trans (Path.clean d)).trans shared
  obtain ⟨finish, finishStart, finishFair, finishClosed⟩ :=
    fair_suffix A (suffix.state (j+1))
  have badPath' : Path A (initial A) bad (finish.state 0) := by rwa [finishStart]
  have count := (service _ finish badPath' finishFair finishClosed).1 0
  have positive := suffix.closed_front_delivery extraDelivery
  change (bad ++ []).countP Event.delivery ≤ (bad ++ []).countP Event.submission at count
  simp [bad, cleaning, List.countP_append, Event.delivery,
    Event.submission, oneSubmit, suffix.closed_count_submissions suffixClosed] at count
  omega
```
