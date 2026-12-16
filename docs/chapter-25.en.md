# Chapter 25 · Agreement using timing bounds

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Compare timed crash consensus, one-stop impossibility with only one timing bound, and consensus under eventual timing bounds.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/25"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 40 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[§25.1 · Timing and stopping failures](#section-25-1) · [§25.2 · A heartbeat failure detector](#section-25-2) · [§25.3.1 · Timed emulation of crash consensus](#section-25-3) · [§25.3.2 · A basic time lower bound](#section-25-4) · [§25.4.1–25.4.2 · Alternating-value consensus](#section-25-5) · [§25.4.3 · Termination and decision time](#section-25-6) · [§25.5 · A timing-uncertainty lower bound](#section-25-7) · [§25.6.1 · Synchronous processes and asynchronous channels](#section-25-8) · [§25.6.2 · Asynchronous processes and bounded channels](#section-25-9) · [§25.6.3 · Consensus with eventual round delivery](#section-25-10) · [§25.7 · Comparing timing assumptions](#section-25-11) · [§25.8 · Sources](#section-25-12) · [§25.9 · Exercises](#section-25-13)

<a id="section-25-1"></a>

## §25.1 · Timing and stopping failures

A timed network orders events and assigns them nondecreasing real timestamps. A process may stop permanently. A live process takes local ticks with minimum spacing a and maximum gap b. Directed FIFO channels deliver each heartbeat within d time units, even if the sender stops after sending it. A delivery to a stopped receiver does not update that receiver. Chapter 25 uses this always-bounded model for the detector and the first consensus algorithms. Later sections consider timing bounds that hold only under additional conditions.

The algorithms use a complete directed network. Agreement compares all observed decisions, including decisions made before a later stop, where the theorem states uniform agreement. The lower bounds identify which agreement and validity assumptions suffice for the contradiction. Termination applies to surviving processes and is stated with the failure budget for each construction.

<a id="section-25-2"></a>

## §25.2 · A heartbeat failure detector

Each process broadcasts a heartbeat on every local tick. A live observer counts its own ticks since the last heartbeat from each peer, starting at zero. A new receipt resets that peer’s counter. At threshold m the observer reports the peer as stopped, and the report persists. For m ≥ 2, the Lean accuracy theorem uses d + 2b < (m − 1)a. By the time m observer ticks could have elapsed without a reset, a peer that is still alive must have sent a heartbeat that already arrived. After a crash at time c, every surviving observer reports the crashed peer by c + d + (m + 1)b. Late deliveries from before the crash are included in the bound. The exported history satisfies strong accuracy and strong completeness. [Lynch’s lecture on timed consensus](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec25/)

<a id="section-25-3"></a>

## §25.3.1 · Timed emulation of crash consensus

In a timed emulation of synchronous rounds, a process waits for a message tagged with the current round or a report that the sender has stopped. Here each directed round packet travels in the heartbeat emitted by the same sender tick. Under the safe timeout inequality, a report certifies that all packets already sent to the observer arrived before the report in the event order. The event order distinguishes cuts even when timestamps coincide. If each peer has sent its packet or stopped by a common cut, a correct observer has an eligible local tick within d + (m + 3)b of that cut. This result provides the waiting rule for round emulation. [Attiya, Dwork, Lynch, and Stockmeyer, §4](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94-bounds.pdf)

A process sends its current round state in its heartbeat packets on one local tick. A crash during that broadcast can leave round data in only a subset of the peer packets. On a later eligible tick it combines its old state with the round packets it received. The first round a process fails to finish becomes its crash round in the synchronous execution. Any packets sent by a process that crashes before it finishes still contribute to that round. The two executions have the same local state at every completed round. Within the physical failure budget, all decisions after round f + 1 agree, including decisions of processes that later crash. Every decided bit is some process’s input, and each correct process eventually decides.

The end-to-end bound is (f + 1)(d + 5b) + f(m + 1)b for this heartbeat and event-cut model. A round normally budgets time to send, deliver and cross the barrier. It adds a timeout allowance only if a crash occurred since the previous round's send cutoff. Previously reported crashes need no further wait. At most f rounds can incur that extra charge, since the checked prefixes are nested and each charge requires a new physical crash. The bound applies at the actual final advance tick of each correct process. The constants count the local ticks and strict cut crossings in this model. A safe threshold can be chosen so the extra allowance is at most (b/a)(d + 2b) + 4b. The ratio b/a captures timing uncertainty.

<a id="section-25-4"></a>

## §25.3.2 · A basic time lower bound

With at most f stopping failures and at least f + 2 processes, a consensus protocol cannot guarantee that every surviving process decides strictly before (f + 1)d. The lower bound applies even when the adversary schedules every process at the same legal step spacing. A process can take multiple steps between consecutive deliveries, and the step spacing need not divide d.

The adversary delivers the directed messages sent in each half-open interval from rd to (r + 1)d at the right endpoint, before any local steps at that time. This schedule preserves per-channel FIFO order and the delivery deadline. A crash can interrupt the ordered sends of a local step. Moving the crash cut across one send changes at most one recipient's delivered messages. Using that fact, the proof builds a chain between the two unanimous inputs. Every edge has a surviving process whose view is identical on both sides. If all survivors decided before the next delivery boundary, agreement would force the same value along the whole chain, contradicting unanimity. The Lean theorem assumes agreement among survivors and validity on failure-free unanimous inputs. [Attiya, Dwork, Lynch, and Stockmeyer, §4](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94-bounds.pdf)

<a id="section-25-5"></a>

## §25.4.1–25.4.2 · Alternating-value consensus

Each phase can decide only the bit given by its parity. A process with input zero attempts to decide zero in phase zero. A process with input one sends tag zero and moves to phase one. In a later phase, a matching tag triggers the receiver to relay it and advance. Without a matching tag, the receiver can decide once it has received the preceding tag from each peer it has yet to report stopped. A completed decision broadcasts the next phase's tag, then stops. An interrupted broadcast can deliver its tag to a subset of peers without producing a decision.

A process that decides in phase r never sends tag r. A peer waiting for that missing tag can proceed only after it reports the decider stopped. Under the safe timeout inequality from §25.2, the report guarantees that the decider's tag r + 1 has reached that peer, forcing a relay instead of an opposite decision. Every positive tag originates in a decision attempt in the preceding phase, so no tag r + 2 is sent and no process can advance beyond phase r + 2. Phases r and r + 2 decide the same bit. Lean proves agreement for all completed decisions and that each decided bit occurs among the initial inputs.

<a id="section-25-6"></a>

## §25.4.3 · Termination and decision time

A phase is quiet when some process is sent no tag for that phase. An uninterrupted relay would send the tag to that process, and the process itself would need an incoming tag to relay. In either case, quietness rules out the relay. Sustaining consecutive nonquiet phases requires interrupted decision attempts by distinct processes. With at most f physical failures, every surviving process therefore decides by phase f + 2. A graceful stop after a committed decision does not count against f.

The real-time proof charges each extra relay hop to an actual interrupted broadcast. An earlier completed broadcast reaches every peer directly, so it can shorten the chain. Only the quiet phase can incur the worst-case heartbeat timeout. When a physical failure forces that timeout, the wait is measured from the relevant failure. Write A = d + 2b and T = d + (m + 3)b, including cut and tick allowances in this heartbeat model. For f > 0, the decision tick occurs by 2b + max((2f + 2)A, (2f − 1)A + T) from time zero. With no physical failures, the deadline is 2b + 2A, with no timeout charge. [Attiya, Dwork, Lynch, and Stockmeyer, §5](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94-bounds.pdf)

<a id="section-25-7"></a>

## §25.5 · A timing-uncertainty lower bound

When all processes start together, with at most f stopping failures and 1 ≤ f < n, no deterministic protocol can guarantee that every survivor decides strictly before (f − 1)d + (b/a)d. Here a and b are the minimum and maximum local step gaps, and d is the directed FIFO message delivery bound, with 0 < a ≤ min(b, d). The construction uses an adversarial schedule with synchronized computation ticks. Processes observe their own input and messages without access to the global tick time.

The first part joins opposite unanimous inputs by a chain of timed prefixes, using at most f − 1 failures. A single changed delivery or interrupted send affects only one local observer at a chain edge. If those prefixes do not already have opposite fast outcomes along an edge, a bivalent prefix must exist. One fast computation tick at a time, extend it to a last bivalent prefix. Mixing the next tick's delivery choices one receiver at a time then finds adjacent prefixes with opposite outcomes.

The remaining failure makes the two executions look the same to a shared surviving process. That process's slow steps may take b time units each. Compress the suffix to fast steps spaced by a, keeping the original delivery order. A decision strictly before the slow timeout would then occur before any additional packet sent at the cut must be delivered. Both fast continuations would contain the same decision, contradicting their opposite outcomes. This is the timing-uncertainty term in the lower bound of [Attiya, Dwork, Lynch, and Stockmeyer, §6](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94-bounds.pdf).

<a id="section-25-8"></a>

## §25.6.1 · Synchronous processes and asynchronous channels

A fixed process cadence does not make a quiet channel reveal whether a sender has stopped. Every directed FIFO channel eventually delivers its messages, but a delivery may be delayed for any finite time. Even with all inputs present at startup, deterministic binary consensus cannot guarantee a decision at every surviving process when one process may stop.

The logical-time simulation counts local steps. An asynchronous receiver can obtain a packet before the virtual sender’s step could have occurred on the common clock. The simulator holds the contents until a later virtual tick and preserves the packet order within each directed channel. This makes the asynchronous execution look like an execution with fixed process steps. A timed algorithm that solved consensus would then solve asynchronous crash consensus, which the Chapter 21 FLP result rules out.

The result is Theorem 25.23. See [Simulating Synchronous Processors](https://groups.csail.mit.edu/tds/papers/Welch/TM-359.pdf) for the logical-clock simulation and [On the Minimal Synchronism Needed for Distributed Consensus](https://courses.csail.mit.edu/6.897/fall04/papers/Dolev/min-synch.pdf) for the underlying impossibility result.

<a id="section-25-9"></a>

## §25.6.2 · Asynchronous processes and bounded channels

Suppose every channel delivers within a fixed positive real time `d`, while a correct process need only keep taking steps. Each process sees its ordered messages and its own steps. It has no access to elapsed real time. Even if all binary inputs arrive at startup, no deterministic protocol guarantees uniform agreement, unanimous validity, and a decision at every correct process when one process may stop.

The proof gives each untimed execution a new clock. Divide its steps into finite blocks so that by the end of each block, all messages sent before that block have arrived. Such a cut exists because each finite prefix has only finitely many sends and every sent message eventually arrives, including messages whose receivers stop. Assign consecutive blocks intervals of length `d/2`. Each message arrives in its sending block or the next one, so it meets the bound. Time grows without bound as the execution crosses these cuts. The new clock keeps the process steps, message order, and decisions unchanged.

This is Theorem 25.24. The proof uses the one-stop impossibility from the preceding section to obtain untimed execution witnesses. The deadline alone gives a process no bound on when another process will take its next step.

<a id="section-25-10"></a>

## §25.6.3 · Consensus with eventual round delivery

The four-round algorithm in Lemma 25.26 uses a rotating owner. In each stage the owner collects acceptable values, proposes one value, and waits for acknowledgments. Each process can lock a value with that stage's tag after receiving the proposal. The final round exchanges locks. A process drops an old lock only after hearing about a newer lock on the opposite bit.

A decision needs f + 1 distinct acknowledgments. Those locks leave too few approvals for an opposite proposal, which would need n − f approvals. This argument works despite directed message losses before stabilization and includes decisions by processes that later stop.

Once all surviving peers can exchange round messages, their newest lock removes the opposing older locks. The next surviving owner can obtain approvals and acknowledgments from the entire surviving population. With n > 2f, every survivor eventually owns such a stage. This is the round algorithm used in the proof of Theorem 25.25. It assumes eventual reliable rounds. The timed implementation must derive those rounds from eventual local-step and message-delivery bounds.

The textbook's timed theorem uses bounds that hold after an unknown stabilization time. Dwork, Lynch and Stockmeyer also consider fixed bounds that hold from startup and are unknown to the processes. [Consensus in the Presence of Partial Synchrony](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf)

The clock below exchanges local readings at service steps. A process remembers the highest reading it has received from each sender. A single reading can catch a process up to that value. Advancing beyond an observed value requires support from at least n − f distinct senders. If n > 2f, at least one of those senders survives. Eventual bounds on service and delivery then limit the lag between a survivor and the global maximum.

This construction uses discrete physical-time cuts. A surviving service broadcasts its previous clock value, and the recipient processes the advertisement at its first service after arrival or at the arrival cut itself. The proof allows arbitrary delay before stabilization and old advertisements arriving afterward. It formalizes the clock properties used by Theorem 25.25. For the distributed-clock method, see [Dwork, Lynch, and Stockmeyer, §5](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf).

The real-time model orders process services and assigns each a timestamp. Different processes can service simultaneously. Positive spacing between successive services of the same process bounds the number of cuts in any real interval after stabilization. A receive deadline together with a receiver service bound therefore gives an index deadline without counting arbitrary intervening message deliveries.

Each service uses its prior local clock to visit any newly crossed round boundaries. It sends tagged round payloads and closes earlier rounds using only packets that have arrived. Buffers distinguish round numbers and sender identities. A packet sent at the same service that closes a round cannot be consumed at that service. The extracted mask admits exactly the eligible occurrences from the physical trace, and the local state agrees with Algorithm A at each completed round. A process that later stops still keeps the decision it reached.

The clock's eventual skew and rate bounds imply timely exchange once a window is sufficiently wide. Fixed widths calculated from known timing bounds give Theorem 25.25 without using the stabilization time. Growing widths recover termination when the bounds are unknown. The proof concerns crash-stop binary consensus and does not require pre-stabilization timing for safety.

The real-time theorem assumes bounded service gaps for survivors and positive same-process service spacing after stabilization. For both clock and round packets sent after stabilization to survivors, real arrival meets the delivery bound, and every cut strictly after arrival can see the packet. Decisions are read from persistent local registers at service cuts. The safety argument includes register decisions made before a later stop.

<a id="section-25-11"></a>

## §25.7 · Comparing timing assumptions

With known timing bounds throughout an execution, a heartbeat timeout can certify that a peer stopped. A bound on only processing or only communication still permits the one-stop impossibilities. With both bounds in force eventually, a distributed clock can align the surviving processes well enough to finish rounds. Quorum intersection keeps decisions consistent even when those rounds lose messages during the earlier prefix.

<a id="section-25-12"></a>

## §25.8 · Sources

[Lynch’s MIT lecture on timing-based systems](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/mit6_852jf09_lec25/) surveys the models. [Attiya, Dwork, Lynch, and Stockmeyer](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94-bounds.pdf) give the bounds under timing uncertainty. The Lean upper bounds above state their constants for the heartbeat and service-cut models. [Dolev, Dwork, and Stockmeyer](https://courses.csail.mit.edu/6.897/fall04/papers/Dolev/min-synch.pdf) and [Welch](https://groups.csail.mit.edu/tds/papers/Welch/TM-359.pdf) give the synchronism distinctions and simulation behind the impossibility results. [Dwork, Lynch, and Stockmeyer](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf) develop the eventual-synchrony algorithm and distributed clock.

<a id="section-25-13"></a>

## §25.9 · Exercises

Standalone exercises are deferred.

<a id="timed-consensus-bounds"></a>

## §§25.2–25.5 · Where does timing uncertainty enter the decision deadline?

Follow the heartbeat timeout into the basic emulation, then compare the alternating-value deadline with the time lower bound.

#### crash_detection_deadline

After the last possible delivery of a pre-crash heartbeat, a surviving observer takes enough ticks to report. The deadline is measured from the actual crash cut.

[Lean source](../DistributedAlgorithms/IOA/TimedHeartbeatDetector.lean#L720)

```lean
/-- Quantitative crash-detection deadline from the actual crash cut `c`: every correct
    peer `q ≠ p` permanently reports `p` by a cut `w` with `time w ≤ time c + d + (m + 1) * b`. -/
theorem crash_detection_deadline (E : Execution n P) {c : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (hcrash : E.event c = Event.crash p) (hq : ∀ k, E.alive k q) :
    ∃ w,
      E.time w ≤ E.time c + P.d + ((P.m : ℝ) + 1) * P.b ∧
      ∀ t ≥ w, E.reported t q p = true := by
  rcases E.exists_tick_after_deadline c hq with ⟨t₁, ht₁_gt, ht₁_tick, ht₁_le⟩
  rcases E.iterated_ticks_from_first hqp hcrash hq ht₁_gt ht₁_tick (P.m - 1) with
    ⟨w, _, hwtick, hwage, hwtime⟩
  have hm1 : 1 ≤ P.m := by
    have := P.hm_ge_two
    omega
  have hwage_m : P.m ≤ E.age w q p := by omega
  have hrep_w : E.reported w q p = true :=
    (E.reported_eq_true_iff w q p).mpr ⟨w, le_rfl, hqp, hq w, hwtick, hwage_m⟩
  have hcast : ((P.m - 1 : ℕ) : ℝ) = (P.m : ℝ) - 1 := cast_sub_one_eq hm1
  rw [hcast] at hwtime
  have halg : 2 * P.b + ((P.m : ℝ) - 1) * P.b = ((P.m : ℝ) + 1) * P.b := by ring
  refine ⟨w, by linarith, ?_⟩
  intro t htw
  exact E.reported_mono htw hrep_w
```

#### correct_decides_by

Each round pays for broadcast, delivery and an advance tick. A round pays an additional timeout allowance only when it encounters a crash absent from the previously checked prefix.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundConsensusDeadline.lean#L547)

```lean
/-- Quantitative decision deadline under at most `f` physical crashes:
    every physically correct process `q` finishes round `f` at an actual cut `c` with
    `time c ≤ (f + 1) * (d + 5 * b) + f * (m + 1) * b` and observes its decision at `c`
    and every subsequent cut `k ≥ c`. -/
theorem correct_decides_by {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (f : ℕ) (hcrash : crashedCount E ≤ f)
    {q : Fin n} (hq : Correct E q) :
    ∃ c b,
      proto.finish f q = some c ∧
      E.time c ≤
        ((f : ℝ) + 1) * (P.d + 5 * P.b) + (f : ℝ) * ((P.m : ℝ) + 1) * P.b ∧
      ∀ k, c ≤ k → observedDecision proto input f k q = some b := by
  rcases correct_finish_deadline proto f hcrash hq with ⟨c, hfin, htime⟩
  exact ⟨c, _, hfin, htime, fun _ hck => observedDecision_of_finish proto input hfin hck⟩
```

#### sharp_termination_and_deadline

Earlier phases make progress through real directed tags. A failed broadcast can lengthen one tag path, and the final quiet phase can wait for the heartbeat detector.

[Lean source](../DistributedAlgorithms/IOA/TimedAlternatingConsensusProgress.lean#L1849)

```lean
/-- Unified sharp termination and real-time deadline theorem for all `f : ℕ`:
    under `P.SafeTimeout` and at most `f` physical crash-stop faults, every physically
    correct process `p` has a genuine `CompletedDecision` tick in phase at most `f + 2`
    with timestamp at most `sharpDeadline P f`. -/
theorem sharp_termination_and_deadline (tr : Trace E)
    (hsafe : P.SafeTimeout) {f : ℕ} (hf : AtMostPhysicalFaults tr f)
    {p : Fin n} (hp : PhysicallyCorrect tr p) :
    ∃ k r, r ≤ f + 2 ∧ tr.CompletedDecision k p r ∧ E.time k ≤ sharpDeadline P f := by
  by_cases hf0 : f = 0
  · subst hf0
    rw [sharpDeadline_zero]
    exact termination_and_deadline_zero_faults tr hsafe hf p
  · rw [sharpDeadline_pos P (by omega)]
    exact sharp_termination_and_deadline_pos tr hsafe (by omega) hf hp
```

#### no_strict_deadline

A last bivalent prefix yields two adjacent fast continuations with distinct decision values. The remaining stopping failure and real-time compression contradict a deadline strictly before the sum of the long prefix and one timeout.

[Lean source](../DistributedAlgorithms/IOA/TimedConsensusUncertainty.lean#L2818)

```lean
/-- **Main Impossibility Theorem (ADLS JACM 1994, §6)**:
    For any arbitrary deterministic `LocalProgram`, finite `n`, `1 ≤ f < n`, and timing uncertainty
    parameters `0 < a ≤ min(b, d)`, no protocol solves `f`-crash consensus with strict decision
    deadline `(f - 1) * d + (b / a) * d`. -/
theorem no_strict_deadline {n f : ℕ} {S : Type u} {M : Type v}
    (P : LocalProgram n S M) (U : UncertaintyParams)
    (hf1 : 1 ≤ f) (hfn : f < n) :
    ¬ Solves P U f := by
  intro hSolves
  obtain ⟨m, hm1, hm_lt, hm_ge⟩ := exists_block_ticks U
  let A0 := cleanBlockIter P U m (fun _ => false) (f - 1)
  let A1 := cleanBlockIter P U m (fun _ => true) (f - 1)
  have hChain := block_chain P U hm1 hm_lt (f - 1)
  have hBT0 := cleanBlockIter_blockTrace P U hm1 hm_lt (fun _ => false) (f - 1)
  have hBT1 := cleanBlockIter_blockTrace P U hm1 hm_lt (fun _ => true) (f - 1)
  have hA0_not1 : ¬ HasValence P U A0 true := by
    intro h
    have heq := valence_eq_of_uniform hSolves hBT0.legal
      (fun i => by rw [cleanBlockIter_input])
      (cleanBlockIter_alive P U hm1 hm_lt (fun _ => false) (f - 1)) h
    cases heq
  have hA1_not0 : ¬ HasValence P U A1 false := by
    intro h
    have heq := valence_eq_of_uniform hSolves hBT1.legal
      (fun i => by rw [cleanBlockIter_input])
      (cleanBlockIter_alive P U hm1 hm_lt (fun _ => true) (f - 1)) h
    cases heq
  obtain ⟨Z, hLZ, hcardZ, hgeZ, hbivZ⟩ :=
    exists_bivalent_of_blockChain hSolves hf1 hfn hm_ge hChain hA0_not1 hA1_not0
  obtain ⟨Q, hLQ, hcardQ, hgeQ, hbivQ, hmaxQ⟩ :=
    exists_maximal_bivalent hSolves hfn hLZ hcardZ hgeZ hbivZ
  -- Peel one fast tick from both a `false`-deciding and a `true`-deciding extension of `Q`
  have peel : ∀ v : Bool, HasValence P U Q v →
      ∃ tk : TickSpec n,
        tk.time = Q.lastTime + U.a ∧
        (∀ i, tk.act i = .step) ∧
        LegalTickBody P U (Q.config P) tk ∧
        HasValence P U (.snoc Q tk) v := by
    intro v ⟨ext, hext, i, d, halive, hlat, hv⟩
    rcases hext.eq_or_first_step with rfl | ⟨tk, ht, ha, hb, hext'⟩
    · exact False.elim (not_bivalent_of_latched hSolves hLQ (by omega) halive hlat hbivQ)
    · exact ⟨tk, ht, ha, hb, ext, hext', i, d, halive, hlat, hv⟩
  obtain ⟨tk₀, ht0, ha0, hb0, hv0⟩ := peel false hbivQ.1
  obtain ⟨tk₁, ht1, ha1, hb1, hv1⟩ := peel true hbivQ.2
  have hteq : tk₁.time = tk₀.time := ht1.trans ht0.symm
  have hmix0 : mixTick tk₀ tk₁ 0 = tk₀ := by
    cases tk₀ with
    | mk t d a =>
      simp only [mixTick]
      congr 1
      funext i
      exact (ha0 i).symm
  have hmixn : mixTick tk₀ tk₁ n = tk₁ := by
    cases tk₁ with
    | mk t d a =>
      simp only [mixTick] at hteq ⊢
      congr 1
      · exact hteq.symm
      · funext u q
        simp [q.isLt]
      · funext i
        exact (ha1 i).symm
  have hM0_not1 : ¬ HasValence P U (.snoc Q (mixTick tk₀ tk₁ 0)) true := by
    rw [hmix0]
    intro h1
    exact hmaxQ tk₀ ht0 ha0 hb0 ⟨hv0, h1⟩
  have hMn_not0 : ¬ HasValence P U (.snoc Q (mixTick tk₀ tk₁ n)) false := by
    rw [hmixn]
    intro h0
    exact hmaxQ tk₁ ht1 ha1 hb1 ⟨h0, hv1⟩
  have hMn_has1 : HasValence P U (.snoc Q (mixTick tk₀ tk₁ n)) true := by
    rw [hmixn]; exact hv1
  obtain ⟨j, hj, hnot1_j, hhas1_j1⟩ :=
    discrete_ivt (N := n)
      (P := fun k => ¬ HasValence P U (.snoc Q (mixTick tk₀ tk₁ k)) true)
      hM0_not1 (not_not.mpr hMn_has1)
  have hhas1_j1' : HasValence P U (.snoc Q (mixTick tk₀ tk₁ (j + 1))) true :=
    not_not.mp hhas1_j1
  have hnot0_j1 : ¬ HasValence P U (.snoc Q (mixTick tk₀ tk₁ (j + 1))) false := by
    intro h0
    exact hmaxQ (mixTick tk₀ tk₁ (j + 1)) (by simp [mixTick, ht0]) (fun _ => rfl)
      (mixTick_legal hteq hb0 hb1 (j + 1)) ⟨h0, hhas1_j1'⟩
  have hcut := mixTick_cutIndist hf1 hLQ hcardQ ht0 ht1 hb0 hb1 hj
  have hcut_ge : ((f - 1 : ℕ) : ℝ) * U.d ≤ (Trace.snoc Q (mixTick tk₀ tk₁ j)).lastTime := by
    change _ ≤ tk₀.time
    rw [ht0]
    linarith [U.ha]
  exact not_opposite_univalent_of_cutIndist hSolves hfn hcut hcut_ge hnot1_j hnot0_j1
```

<a id="one-timing-bound"></a>

## §§25.6.1–25.6.2 · Why is one timing bound insufficient?

Compare the two simulations that preserve process views under a single timing bound.

#### no_one_stop_consensus

A logical-clock simulation with cumulative per-wire logs transfers the fixed-cadence specification to asynchronous FLP, preserving uniform agreement, unanimity and termination for survivors.

[Lean source](../DistributedAlgorithms/IOA/SynchronousStepsAsyncConsensus.lean#L1959)

```lean
/-- **Impossibility of 1-stop binary consensus with synchronous process steps and
reliable asynchronous directed FIFO channels** (Dolev–Dwork–Stockmeyer,
Theorem 10; via Jennifer Lundelius Welch, *Simulating Synchronous Processors*,
and unordered `CrashFLP.Protocol.asynchronous_crash_flp`). -/
theorem no_one_stop_consensus {n : Nat} {M S : Type} (hn : 2 ≤ n)
    (P : SyncProtocol n M S) :
    ¬ SolvesSyncFIFOConsensus P := by
  intro hsol
  obtain ⟨E, hnodec⟩ :=
    sync_fifo_one_stop_no_decision hn P hsol.agreement hsol.unanimity hsol.termination
  obtain ⟨p, hp⟩ := exists_correct_of_oneStop hn E.oneStop
  obtain ⟨k, b, hb⟩ := hsol.termination E p hp
  exact hnodec p k b hb
```

#### no_one_stop_bounded_fifo_consensus

Theorem 25.24. For two or more processes and any positive FIFO delivery bound, a deterministic protocol that can observe its own step count still cannot guarantee binary consensus under one stopping failure.

[Lean source](../DistributedAlgorithms/IOA/AsyncStepsBoundedConsensus.lean#L775)

```lean
/-- **Theorem 25.24 (local-step-indexed time-oblivious form)**: for any `2 ≤ n` and
any real channel delay bound `d > 0`, no deterministic time-oblivious protocol solves
1-stop uniform binary consensus with unanimous validity and correct-process termination
over asynchronous processes and reliable directed FIFO channels bounded by `d`. -/
theorem no_one_stop_bounded_fifo_consensus {n : Nat} {M S : Type}
    (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (P : SyncProtocol n M S) :
    ¬ SolvesBoundedFIFOConsensus P d :=
  fun hsol => no_one_stop_consensus hn P (solvesSync_of_solvesBounded hd hsol)
```

<a id="eventual-timed-consensus"></a>

## §25.6.3 · How do local clocks recover reliable rounds?

Follow bounded clock skew through the round simulator to the fixed-window and growing-window consensus results.

#### eventual_skew_globalMax

Once service and delivery have stabilized, one end-to-end advertisement window plus one clock unit bounds how far the global maximum can lead a survivor. The maximum includes clocks of processes that stopped.

[Lean source](../DistributedAlgorithms/IOA/EventualDistributedClock.lean#L861)

```lean
/-- Eventual additive skew relative to `globalMax` (for every survivor after `gst + roundBound`). -/
theorem eventual_skew_globalMax {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) {t : Nat} {q : Fin n}
    (ht : T.gst + T.roundBound ≤ t) (hq : E.survives q) :
    E.globalMax t ≤ E.clock t q + (T.roundBound + 1) := by
  let t0 := t - T.roundBound
  have ht0_gst : T.gst ≤ t0 := by omega
  have ht_eq : t0 + T.roundBound = t := by omega
  obtain ⟨s, hs_surv, hs_clk⟩ := E.globalMax_survivor_support_uncond hQuorum t0
  have hobs : E.clock t0 s ≤ E.clock (t0 + T.roundBound) q :=
    (survivor_observes_survivor T ht0_gst hs_surv hq).2
  have hslope : E.globalMax (t0 + T.roundBound) ≤ E.globalMax t0 + T.roundBound :=
    E.globalMax_add_le t0 T.roundBound
  rw [ht_eq] at hobs hslope
  omega
```

#### eventual_round_delivery

Once the clock skew and timing bounds hold, a sufficiently wide window gives every survivor enough time to enter the round, send, and process arrivals before any survivor closes it.

[Lean source](../DistributedAlgorithms/IOA/EventualTimedRoundSimulation.lean#L1214)

```lean
/-- Main timing theorem: from physical service and transport timing (`EventualTiming` and
    `TaggedTiming`), any strictly increasing boundary schedule whose widths are eventually
    at least `minRoundWidth T` (from `rW` onward) yields eventual all-to-all survivor round
    delivery from cutoff `max rW (postGstRoundCutoff E T B)`. -/
theorem eventual_round_delivery {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo)
    (T : EventualDistributedClock.EventualTiming E)
    (TT : TaggedTiming X T)
    (hQuorum : 2 * f < n)
    (hB : StrictlyIncreasing B)
    (rW : Nat)
    (hWidth : ∀ r, rW ≤ r → minRoundWidth T ≤ B (r + 1) - B r) :
    let r₀ := max rW (postGstRoundCutoff E T B)
    ∀ r, r₀ ≤ r →
      ∀ p q : Fin n, E.survives p → E.survives q →
        inducedMask X r p q = true := by
  intro r₀ r hr p q hp hq
  have hPost : E.globalMax (T.gst + T.roundBound) < B r :=
    postGstRoundCutoff_spec E T hB (le_trans (le_max_right rW _) hr)
  have hW : minRoundWidth T ≤ B (r + 1) - B r :=
    hWidth r (le_trans (le_max_left rW _) hr)
  obtain ⟨t_s, t_d, t_recv, t_c, hfirst_s, hfirst_c, hdel, _, _, htd_recv, hrecv_lt⟩ :=
    round_delivery_of_post_gst_and_width X T TT hQuorum hPost hW hp hq
  exact (inducedMask_eq_true X r p q).mpr ⟨t_s, t_d, t_c, hfirst_s, hfirst_c, hdel, by omega⟩
```

#### real_consensus_fixed_width

The width depends on the timing bounds. The processes do not need the stabilization time. Uniform agreement and binary validity hold through the unrestricted prefix, and every survivor eventually decides.

[Lean source](../DistributedAlgorithms/IOA/EventualTimedRoundSimulation.lean#L2082)

```lean
/-- Theorem 25.25 under known real timing bounds with unknown stabilization time.
The chosen round width uses the real timing bounds via their cut budgets and
does not depend on the stabilization time or any future execution event. -/
theorem real_consensus_fixed_width {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {offset width : Nat} (hn : 0 < n) (input : Fin n → Bool)
    (X : TaggedExecution E (fixedBoundaries offset width) (algARoundAlgo f hn input))
    (R : EventualRealTimeCuts.RealTiming E) (hReal : RealTaggedDelivery X R)
    (hres : 2 * f < n) (hwidth : minRoundWidth R.toClockTiming ≤ width) :
    ConsensusSpec E input (fun t p => (simState X t p).algoState.decided) := by
  have hpos : 0 < width := by
    unfold minRoundWidth at hwidth
    omega
  apply algA_real_consensus hn input X (fixedBoundaries_strictlyIncreasing offset width hpos) hres
  exact algA_sim_termination hn input X R.toClockTiming (taggedTiming_of_real hReal) hres
    (fixedBoundaries_strictlyIncreasing offset width hpos) 0
    (fun r _ => by rw [fixedBoundaries_width]; exact hwidth)
```

#### real_consensus_growing

Growing widths eventually exceed the required timing budget without configuring the actual bounds. The resulting simulator preserves the same agreement, validity and termination conditions.

[Lean source](../DistributedAlgorithms/IOA/EventualTimedRoundSimulation.lean#L2099)

```lean
/-- Theorem 25.25 with unknown fixed real timing bounds. The algorithm chooses
growing windows independently of the actual service and delivery bounds. -/
theorem real_consensus_growing {n f : Nat} {E : EventualDistributedClock.Execution n f}
    {offset : Nat} (hn : 0 < n) (input : Fin n → Bool)
    (X : TaggedExecution E (growingBoundaries offset) (algARoundAlgo f hn input))
    (R : EventualRealTimeCuts.RealTiming E) (hReal : RealTaggedDelivery X R) (hres : 2 * f < n) :
    ConsensusSpec E input (fun t p => (simState X t p).algoState.decided) :=
  algA_real_consensus hn input X (growingBoundaries_strictlyIncreasing offset) hres
    (algA_sim_termination_growing hn input X R.toClockTiming (taggedTiming_of_real hReal) hres)
```

## Supporting definitions and lemmas

#### BoundedFIFOExecution

Each process has its own step times. Every sent occurrence has a physical delivery on its FIFO wire within the real deadline, including messages addressed to a process that has stopped.

[Lean source](../DistributedAlgorithms/IOA/AsyncStepsBoundedConsensus.lean#L145)

```lean
/-- An admissible execution of a deterministic time-oblivious protocol `P` with
asynchronous processes (independent per-process real schedules `stepTime`, unbounded
for correct processes, with no bounded step-rate assumption), at most one permanent
stop, and reliable directed FIFO channels with real message delay bound `d > 0`.

Process transitions never observe `stepTime`; `k` is solely process `p`'s local step
index. Receive may occur at or before the consuming local step (`recvTime ≤ stepTime p r`,
ordered receive-before-compute on equality), while every channel transmission takes
strictly positive real time (`stepTime q sendStep < recvTime ≤ stepTime q sendStep + d`).
Deliveries at stopped recipients continue physically with `consumedAt = none`. -/
structure BoundedFIFOExecution {n : Nat} {M S : Type}
    (P : SyncProtocol n M S) (d : ℝ) where
  delayPos : 0 < d
  inputs : Fin n → Bool
  stopAfter : Fin n → Option Nat
  arrivals : Fin n → Nat → List (Fin n × M)
  stepTime : Fin n → Nat → ℝ
  wireDelivery : Fin n → Fin n → Nat → Option (WireDelivery M)
  oneStop : SyncOneStop stopAfter
  stepTime_strictMono : ∀ p k,
    Live stopAfter p (k + 1) → stepTime p k < stepTime p (k + 1)
  stepTime_unbounded : ∀ p, stopAfter p = none →
    ∀ T : ℝ, ∃ k : Nat, T < stepTime p k
  reliable_bounded_delivery : ∀ q p t i sendStep payload,
    (sentOnWirePrefix P inputs stopAfter arrivals q p t)[i]? = some (sendStep, payload) →
    ∃ del : WireDelivery M,
      wireDelivery q p i = some del ∧
      del.payload = payload ∧
      stepTime q sendStep < del.recvTime ∧
      del.recvTime - stepTime q sendStep ≤ d ∧
      (stopAfter p = none → del.consumedAt.isSome) ∧
      (∀ r, del.consumedAt = some r →
        Live stopAfter p r ∧
        del.recvTime ≤ stepTime p r ∧
        (deliveredOnWirePrefix arrivals q p r).length ≤ i ∧
        i < (deliveredOnWirePrefix arrivals q p (r + 1)).length ∧
        (deliveredOnWirePrefix arrivals q p (r + 1))[i]? = some payload)
  inbox_provenance : ∀ q p r i payload,
    Live stopAfter p r →
    (deliveredOnWirePrefix arrivals q p r).length ≤ i →
    i < (deliveredOnWirePrefix arrivals q p (r + 1)).length →
    (deliveredOnWirePrefix arrivals q p (r + 1))[i]? = some payload →
    ∃ t sendStep del,
      (sentOnWirePrefix P inputs stopAfter arrivals q p t)[i]? = some (sendStep, payload) ∧
      wireDelivery q p i = some del ∧
      del.payload = payload ∧
      del.consumedAt = some r ∧
      stepTime q sendStep < del.recvTime ∧
      del.recvTime ≤ stepTime p r
  wire_provenance : ∀ q p i del,
    wireDelivery q p i = some del →
    ∃ t sendStep, (sentOnWirePrefix P inputs stopAfter arrivals q p t)[i]? =
      some (sendStep, del.payload)
  wire_fifo_time : ∀ q p i₁ i₂ del₁ del₂,
    i₁ < i₂ →
    wireDelivery q p i₁ = some del₁ →
    wireDelivery q p i₂ = some del₂ →
    del₁.recvTime ≤ del₂.recvTime
```

#### retimeExecution

Retiming preserves the original ordered arrivals, local step numbers and stop boundaries. Its strictly increasing clock diverges, and each occurrence reaches its destination within the chosen bound.

[Lean source](../DistributedAlgorithms/IOA/AsyncStepsBoundedConsensus.lean#L679)

```lean
/-- **Trace-transfer construction**: every `SyncExecution E` can be retimed for any
real delay bound `d > 0` and arbitrary starting real clock offset `t₀ : ℝ` into a valid
`BoundedFIFOExecution P d` with identical inputs, stop boundary, ordered arrivals,
local states, sends, and decisions. -/
noncomputable def retimeExecution {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) {d : ℝ} (hd : 0 < d) (t₀ : ℝ) :
    BoundedFIFOExecution P d where
  delayPos := hd
  inputs := E.inputs
  stopAfter := E.stopAfter
  arrivals := E.arrivals
  stepTime := fun _ k => retime E d t₀ k
  wireDelivery := retimeWireDelivery E d t₀
  oneStop := E.oneStop
  stepTime_strictMono := fun _ k _ => retime_strictMono E hd t₀ (Nat.lt_succ_self k)
  stepTime_unbounded := fun _ _ T => retime_unbounded E hd t₀ T
  reliable_bounded_delivery := by
    intro q p t i sendStep payload hi
    obtain ⟨deliverStep, hd_le, hd_lt, _, hlt_step, hget⟩ :=
      E.occurrence_schedule q p t hi
    have hw := retimeWireDelivery_eq_of_tick E d t₀ hd_le hd_lt hget
    refine ⟨_, hw, rfl, retime_strictMono E hd t₀ hlt_step,
      le_of_lt (retime_delay_lt E hd t₀ hi hd_le), ?_, ?_⟩
    · intro hcorr
      have hLive : Live E.stopAfter p deliverStep := by
        simp [Live, hcorr]
      rw [ite_eq_left hLive]
      rfl
    · intro r hr
      by_cases hLive : Live E.stopAfter p deliverStep
      · rw [ite_eq_left hLive] at hr
        injection hr with hEq
        subst hEq
        exact ⟨hLive, le_refl _, hd_le, hd_lt, hget⟩
      · rw [ite_eq_right hLive] at hr
        cases hr
  inbox_provenance := by
    intro q p r i payload hLive hr_le hr_lt hget
    obtain ⟨sendStep, hsent⟩ := sent_of_delivered E hr_lt hget
    obtain ⟨deliverStep, _, _, huniq, hlt_step, _⟩ :=
      E.occurrence_schedule q p r hsent
    have hreq : r = deliverStep := huniq r hr_le hr_lt
    rw [← hreq] at hlt_step
    have hw := retimeWireDelivery_eq_of_tick E d t₀ hr_le hr_lt hget
    rw [ite_eq_left hLive] at hw
    exact ⟨r, sendStep,
      { payload := payload, recvTime := retime E d t₀ r, consumedAt := some r },
      hsent, hw, rfl, rfl, retime_strictMono E hd t₀ hlt_step, le_refl _⟩
  wire_provenance := by
    intro q p i del hdel
    obtain ⟨r, _, hr_lt, _, hget⟩ := retimeWireDelivery_some_spec E d t₀ hdel
    obtain ⟨sendStep, hsent⟩ := sent_of_delivered E hr_lt hget
    exact ⟨r, sendStep, hsent⟩
  wire_fifo_time := by
    intro q p i₁ i₂ del₁ del₂ hlt h₁ h₂
    obtain ⟨d₁, hd₁_le, _, hrecv₁, _⟩ := retimeWireDelivery_some_spec E d t₀ h₁
    obtain ⟨d₂, _, hd₂_lt, hrecv₂, _⟩ := retimeWireDelivery_some_spec E d t₀ h₂
    rw [hrecv₁, hrecv₂]
    exact retime_mono E hd t₀ (E.fifo_order q p hlt hd₁_le hd₂_lt)
```

#### globalMax_survivor_support

Any positive global maximum is at most one greater than some survivor's local clock. At the first cut that reaches a value, a quorum has to support the previous value. With n > 2f, that quorum contains a survivor.

[Lean source](../DistributedAlgorithms/IOA/EventualDistributedClock.lean#L718)

```lean
/-- All-cut support: whenever `globalMax t > 0`, some survivor has clock at least `globalMax t - 1`. -/
theorem Execution.globalMax_survivor_support {n f : Nat} (E : Execution n f)
    (hQuorum : 2 * f < n) (t : Nat) (hpos : 0 < E.globalMax t) :
    ∃ s, E.survives s ∧ E.globalMax t - 1 ≤ E.clock t s := by
  have h : (E.globalMax t - 1) + 1 ≤ E.globalMax t := by omega
  exact E.globalMax_survivor_support_succ hQuorum t (E.globalMax t - 1) h
```

#### eventual_clock

Local clocks are monotone, the global maximum grows by at most one per cut, and after stabilization it advances by at least one per three advertisement windows. Every survivor's clock is unbounded.

[Lean source](../DistributedAlgorithms/IOA/EventualDistributedClock.lean#L974)

```lean
/-- Main theorem for the crash-stop eventual distributed clock protocol. -/
theorem eventual_clock {n f : Nat} {E : Execution n f}
    (T : EventualTiming E) (hQuorum : 2 * f < n) :
    EventualClockSpec E
      (T.gst + T.roundBound)
      (T.roundBound + 1)
      (3 * T.roundBound) where
  slowPeriod_pos := by
    have hrb := T.roundBound_pos
    omega
  clock_mono := fun p _ _ h => E.clock_mono p h
  clock_le_globalMax := fun t p => E.clock_le_globalMax t p
  globalMax_upper_rate := fun _ _ h => E.globalMax_upper_rate h
  globalMax_survivor_support := fun t hpos => E.globalMax_survivor_support hQuorum t hpos
  eventual_skew_globalMax := fun _ _ ht hq => eventual_skew_globalMax T hQuorum ht hq
  eventual_skew_all := fun _ _ _ ht hq => eventual_skew_all_clocks T hQuorum ht hq
  eventual_globalMax_lower_rate := fun _ _ ht hle =>
    globalMax_lower_rate T hQuorum (by omega) hle
  eventual_globalMax_lower_rate_mul := fun _ _ ht hle =>
    globalMax_lower_rate_mul T hQuorum (by omega) hle
  clocks_unbounded := fun C => clocks_unbounded T hQuorum C
```

#### toClockTiming

Different processes can take a step at the same real time. Positive spacing for each process bounds the number of service cuts in a bounded real interval, regardless of how many messages arrive between steps.

[Lean source](../DistributedAlgorithms/IOA/EventualRealTimeCuts.lean#L138)

```lean
/-- Convert real stabilization, timing and spacing to the clock's cut assumptions.
No bound on the number of delivery events is required. -/
noncomputable def RealTiming.toClockTiming {n f : ℕ} {E : Execution n f}
    (R : RealTiming E) : EventualTiming E where
  gst := R.gstCut
  procBound := R.procBound
  msgBound := R.msgBound
  procBound_pos := by dsimp [RealTiming.procBound]; omega
  msgBound_pos := by dsimp [RealTiming.msgBound]; omega
  survivor_service := by
    intro i p hi hp
    obtain ⟨j, ht, hu, hs⟩ := R.service_window (R.order.time i) p (R.gst_le_time hi) hp
    have hij : i ≤ j := by
      by_contra! h
      exact (not_lt_of_ge (R.order.time_mono h.le)) ht
    have hgap := R.order.cutGap_lt (R.gst_le_time hi) hij hu
    exact ⟨j, hij, by dsimp [RealTiming.procBound]; omega, hs⟩
  post_gst_delivery := by
    intro i p q hi hsend hq
    obtain ⟨d, a, hdel, ha, hd, hprojection⟩ :=
      R.delivered_in_time i p q (R.gst_le_time hi) hsend hq
    obtain ⟨j, hj, hjbound, _⟩ := R.index_after_arrival hi hq ha hd
    exact ⟨d, (E.delivered_valid i d p q hdel).2, (hprojection j hj).trans hjbound, hdel⟩
```

#### decided_is_first_completion

Once the owner decides, its output persists while the protocol continues. A later crash does not erase the decision.

[Lean source](../DistributedAlgorithms/IOA/EventualRoundLocking.lean#L829)

```lean
/-- Explicit first-output characterization: if `s` is the earliest stage owned by `p`
that completes a decision attempt with `v`, then `p`'s one-shot output is `none`
through stage `s` and `some v` at every later stage. -/
theorem decided_is_first_completion {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) {p : Fin n} {s : Nat} {v : Bool}
    (ho : owner hn s = p)
    (hdec : stageDecisionAt f hn init sched s = some v)
    (hfirst : ∀ s' : Nat, s' < s → owner hn s' = p →
      stageDecisionAt f hn init sched s' = none) :
    (∀ t : Nat, t ≤ s → (runState f hn init sched t).decided p = none) ∧
    (∀ t : Nat, s < t → (runState f hn init sched t).decided p = some v) := by
  constructor
  · intro t ht
    cases hd : (runState f hn init sched t).decided p with
    | none => rfl
    | some w =>
      rcases decided_implies_stageDecision hd with ⟨s', hs't, ho', hdec'⟩
      have hnone := hfirst s' (by omega) ho'
      rw [hnone] at hdec'
      cases hdec'
  · intro t ht
    have hstep : (runState f hn init sched (s + 1)).decided p = some v := by
      rw [← ho]
      exact stageDecision_implies_decided hdec
    exact decided_mono hstep (by omega)
```

#### eventual_delivery_consensus

The delivery cutoff can precede the last crash. Finiteness and permanent stopping supply a later cut with reliable rounds and exactly the surviving processes.

[Lean source](../DistributedAlgorithms/IOA/EventualRoundLocking.lean#L1036)

```lean
/-- Lemma 25.26 at the external output. The crash cutoff required by the
clean-stage proof exists for every finite crash-stop schedule. The given
delivery cutoff can be earlier than the final crash. -/
theorem eventual_delivery_consensus {n : Nat} (f : Nat) (hn : 0 < n)
    (init : Fin n → Bool) (sched : Schedule n) (deliveryCutoff : Nat)
    (hres : 2 * f < n) (hperm : CrashPermanent sched)
    (hbound : n - f ≤ (@Finset.filter (Fin n) (IsSurvivor sched) (fun _ => Classical.propDecidable _) Finset.univ).card)
    (hdeliv : EventualDelivery sched deliveryCutoff)
    (p : Fin n) (hp : IsSurvivor sched p) :
    ∃ t : Nat, ∃ v : Bool, (runState f hn init sched t).decided p = some v := by
  classical
  have cutoff (q : Fin n) : ∃ r, sched.alive r q = true → IsSurvivor sched q := by
    by_cases hq : IsSurvivor sched q
    · exact ⟨0, fun _ => hq⟩
    · obtain ⟨r, hr⟩ := not_forall.mp hq
      exact ⟨r, fun alive => (hr alive).elim⟩
  choose first hfirst using cutoff
  let stable := max deliveryCutoff (Finset.univ.sup first)
  have survivors (q : Fin n) (hq : sched.alive (4 * stable) q = true) :
      IsSurvivor sched q := by
    apply hfirst q
    apply hperm _ _ q _ hq
    have hle : first q ≤ stable :=
      (Finset.le_sup (f := first) (Finset.mem_univ q)).trans (le_max_right _ _)
    omega
  have hs : NoCrashesFrom sched stable := fun q hq r _ => survivors q hq r
  have hcard : SurvivorBound f sched stable := by
    have hsets : aliveAt sched (4 * stable) = Finset.univ.filter (IsSurvivor sched) := by
      ext q
      simp only [aliveAt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨survivors q, fun hq => hq _⟩
    simpa [SurvivorBound, hsets] using hbound
  exact termination_decided f hn init sched stable hres hperm hs hcard
    (fun s hs => hdeliv s ((le_max_left _ _).trans hs)) p hp
```

#### termination

Lemma 25.26. A reliable gossip round removes opposing older locks from the surviving processes. With n > 2f, the next surviving owner can collect n − f approvals and f + 1 acknowledgments.

[Lean source](../DistributedAlgorithms/IOA/EventualRoundLocking.lean#L984)

```lean
/-- Termination (Lemma 25.26): with `2 * f < n`, at most `f` crashes, crash
permanence, and eventual full survivor delivery from stage `s_stab`, every
surviving process `p` owns a stage `s > s_stab` in which it completes a decision. -/
theorem termination {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) (s_stab : Nat)
    (hres : 2 * f < n)
    (hperm : CrashPermanent sched)
    (hnc : NoCrashesFrom sched s_stab)
    (hbound : SurvivorBound f sched s_stab)
    (hdeliv : EventualDelivery sched s_stab)
    (p : Fin n) (hp : IsSurvivor sched p) :
    ∃ s : Nat, ∃ v : Bool,
      s_stab < s ∧
      owner hn s = p ∧
      stageDecisionAt f hn init sched s = some v := by
  have hmul : s_stab + 2 ≤ n * (s_stab + 2) := Nat.le_mul_of_pos_left (s_stab + 2) hn
  set t := n * (s_stab + 2) + p.val - 1 with ht_def
  have ht_gt : s_stab < t := by omega
  have hs_ge : s_stab ≤ t - 1 := by omega
  have hs_succ : (t - 1) + 1 = t := by omega
  have howner : owner hn t = p := by
    apply Fin.ext
    unfold owner
    dsimp only
    have ht1 : t + 1 = n * (s_stab + 2) + p.val := by omega
    rw [ht1, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
  have ho_surv : IsSurvivor sched (owner hn ((t - 1) + 1)) := by
    rw [hs_succ, howner]
    exact hp
  rcases stable_stage_decides f hn init sched hs_ge hres hperm hnc hbound hdeliv ho_surv with
    ⟨v, hdec⟩
  rw [hs_succ] at hdec
  exact ⟨t, v, ht_gt, howner, hdec⟩
```

#### unanimous_validity

Before any opposite proposal, each reporter that could approve the opposite bit also approves the common input in the same message. The owner's tie-break preserves the unanimous value.

[Lean source](../DistributedAlgorithms/IOA/EventualRoundLocking.lean#L746)

```lean
/-- Unanimous validity: if all processes start with `v₀`, every decision equals `v₀`. -/
theorem unanimous_validity {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {s : Nat} {v₀ v : Bool}
    (huniv : ∀ p : Fin n, init p = v₀)
    (hdec : stageDecisionAt f hn init sched s = some v) :
    v = v₀ := by
  have hprop : stageProposalAt f hn init sched s = some v :=
    (stageDecision_eq_some hdec).1
  have hno := (no_opp_lock_of_unanimous f hn init sched huniv s).2
  rw [hprop] at hno
  cases v <;> cases v₀ <;> simp_all
```

#### uniform_agreement

Uniform agreement covers the entire execution, including stages before stabilization and decisions by processes that later stop.

[Lean source](../DistributedAlgorithms/IOA/EventualRoundLocking.lean#L673)

```lean
/-- Uniform agreement across all stage completions (regardless of subsequent crashes,
stabilization, or `n > 2 * f`). -/
theorem uniform_agreement {n : Nat} (f : Nat) (hn : 0 < n) (init : Fin n → Bool)
    (sched : Schedule n) {s₁ s₂ : Nat} {v₁ v₂ : Bool}
    (h₁ : stageDecisionAt f hn init sched s₁ = some v₁)
    (h₂ : stageDecisionAt f hn init sched s₂ = some v₂) :
    v₁ = v₂ := by
  by_cases heq : s₁ = s₂
  · subst heq
    rw [h₁] at h₂
    exact Option.some.inj h₂
  · by_cases hlt : s₁ < s₂
    · have hprop₂ : stageProposalAt f hn init sched s₂ = some v₂ :=
        (stageDecision_eq_some h₂).1
      have hno := (decision_persistence_and_no_opp f hn init sched h₁ (s₂ - s₁)).2
        (s₂ - s₁ - 1) (by omega)
      have hs₂ : s₁ + 1 + (s₂ - s₁ - 1) = s₂ := by omega
      rw [hs₂, hprop₂] at hno
      cases v₁ <;> cases v₂ <;> simp_all
    · have hgt : s₂ < s₁ := by omega
      have hprop₁ : stageProposalAt f hn init sched s₁ = some v₁ :=
        (stageDecision_eq_some h₁).1
      have hno := (decision_persistence_and_no_opp f hn init sched h₂ (s₁ - s₂)).2
        (s₁ - s₂ - 1) (by omega)
      have hs₁ : s₂ + 1 + (s₁ - s₂ - 1) = s₁ := by omega
      rw [hs₁, hprop₁] at hno
      cases v₁ <;> cases v₂ <;> simp_all
```

#### simState_equiv_abstractRun

The simulator uses its own clock and buffers authenticated packets by round number and sender. A late packet cannot affect a round that has closed. The delivery mask records the actual sends that arrive before or at the receiver's closing service.

[Lean source](../DistributedAlgorithms/IOA/EventualTimedRoundSimulation.lean#L1000)

```lean
/-- Abstract local round-machine equivalence: at every physical cut `t` and every process `p`,
    the clock-driven simulator's local algorithm state equals the abstract round machine at
    `completedRounds X t p` driven by the clock-induced mask `inducedMask X`. -/
theorem simState_equiv_abstractRun {n f : Nat}
    {E : EventualDistributedClock.Execution n f} {B : Nat → Nat}
    {σ M : Type} {algo : RoundAlgo n σ M}
    (X : TaggedExecution E B algo) (hB : StrictlyIncreasing B)
    (t : Nat) (p : Fin n) :
    (simState X t p).algoState =
      abstractRun algo (inducedMask X) (completedRounds X t p) p :=
  (simInv_holds X hB t).2.2.1 p
```

#### SyncExecution

The delivered list on each wire must be a prefix of earlier sends. Each sent occurrence has a finite delivery tick, including when its receiver has already stopped.

[Lean source](../DistributedAlgorithms/IOA/SynchronousStepsAsyncConsensus.lean#L145)

```lean
/-- An independent admissible execution of `P` with synchronous process steps,
at most one permanent stop at a tick boundary, and reliable asynchronous directed
FIFO channels. Step `k` of every live process occurs at real time `k + 1`. -/
structure SyncExecution {n : Nat} {M S : Type} (P : SyncProtocol n M S) where
  inputs : Fin n → Bool
  stopAfter : Fin n → Option Nat
  arrivals : Fin n → Nat → List (Fin n × M)
  oneStop : SyncOneStop stopAfter
  /-- Directed FIFO + strict causality: everything delivered on wire `q → p` by
  real time `k + 1` is a prefix of what was sent on `q → p` strictly before real
  time `k + 1` (steps `< k`). -/
  causalFIFO : ∀ q p k,
    deliveredOnWirePrefix arrivals q p (k + 1) <+:
      (sentOnWirePrefix P inputs stopAfter arrivals q p k).map Prod.snd
  /-- Reliability: every message sent on directed wire `q → p` is eventually
  delivered, including after a stopped target ceases taking local steps. -/
  eventualDelivery : ∀ q p t,
    ∃ u, (sentOnWirePrefix P inputs stopAfter arrivals q p t).length ≤
      (deliveredOnWirePrefix arrivals q p u).length
```

#### occurrence_schedule

The occurrence index identifies a unique delivery tick strictly after the sending tick and pins down its delivered payload.

[Lean source](../DistributedAlgorithms/IOA/SynchronousStepsAsyncConsensus.lean#L459)

```lean
/-- Every sent occurrence on directed wire `q → p` in any `SyncExecution` has a
unique delivery tick `deliverStep` strictly after its sender step
(`sendStep < deliverStep`, i.e., real time `sendStep + 1 < deliverStep + 1`),
and preserves its payload verbatim. -/
theorem SyncExecution.occurrence_schedule {n : Nat} {M S : Type} {P : SyncProtocol n M S}
    (E : SyncExecution P) (q p : Fin n) (t : Nat) {i : Nat} {sendStep : Nat} {payload : M}
    (hi : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t)[i]? =
      some (sendStep, payload)) :
    ∃ deliverStep : Nat,
      (deliveredOnWirePrefix E.arrivals q p deliverStep).length ≤ i ∧
      i < (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1)).length ∧
      (∀ d, (deliveredOnWirePrefix E.arrivals q p d).length ≤ i →
        i < (deliveredOnWirePrefix E.arrivals q p (d + 1)).length → d = deliverStep) ∧
      sendStep < deliverStep ∧
      (deliveredOnWirePrefix E.arrivals q p (deliverStep + 1))[i]? = some payload := by
  have hlen_t : i < (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p t).length :=
    (List.getElem?_eq_some_iff.mp hi).choose
  obtain ⟨u, hu⟩ := E.eventualDelivery q p t
  obtain ⟨d, hd_le, hd_lt⟩ :=
    exists_crossing_tick (f := fun k => (deliveredOnWirePrefix E.arrivals q p k).length)
      rfl (Nat.lt_of_lt_of_le hlen_t hu)
  have hcf := E.causalFIFO q p d
  have hlen_d : i < (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d).length := by
    have h1 := prefix_length_le hcf
    simp only [List.length_map] at h1
    omega
  have heq_td : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d)[i]? =
      some (sendStep, payload) := by
    rcases Nat.le_total d t with hdt | htd
    · rw [← prefix_getElem?_eq (sentOnWirePrefix_mono P E.inputs E.stopAfter E.arrivals q p hdt) hlen_d]
      exact hi
    · rw [prefix_getElem?_eq (sentOnWirePrefix_mono P E.inputs E.stopAfter E.arrivals q p htd) hlen_t]
      exact hi
  refine ⟨d, hd_le, hd_lt, ?_, ?_, ?_⟩
  · intro d' hd'_le hd'_lt
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm := deliveredOnWirePrefix_len_mono E.arrivals q p (show d' + 1 ≤ d by omega)
      omega
    · have hm := deliveredOnWirePrefix_len_mono E.arrivals q p (show d + 1 ≤ d' by omega)
      omega
  · have hmem : (sendStep, payload) ∈ sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d := by
      have hget : (sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d)[i] =
          (sendStep, payload) := by
        have hsome := List.getElem?_eq_getElem hlen_d
        rw [heq_td] at hsome
        simpa using hsome.symm
      rw [← hget]
      exact List.getElem_mem hlen_d
    exact sentOnWirePrefix_tag_lt P E.inputs E.stopAfter E.arrivals q p d hmem
  · have hmap_get : ((sentOnWirePrefix P E.inputs E.stopAfter E.arrivals q p d).map Prod.snd)[i]? =
        some payload := by
      simp [heq_td]
    exact (prefix_getElem?_eq hcf hd_lt).symm.trans hmap_get
```

#### SyncProtocol

A process starts from its binary input, receives an ordered inbox at each local tick, and may send a finite list of messages or decide.

[Lean source](../DistributedAlgorithms/IOA/SynchronousStepsAsyncConsensus.lean#L59)

```lean
/-- An arbitrary deterministic local protocol with accessible logical tick
(0-based step count `k`, executing at real time `k + 1`), ordered delivered
inbox, local state, finite outgoing list, and optional binary decision. -/
structure SyncProtocol (n : Nat) (M S : Type) where
  init : Fin n → Bool → S
  transition : Fin n → Nat → S → List (Fin n × M) → SyncResult n M S
```

#### binary_validity

Unanimous zero inputs keep every process in phase zero until stopping. Unanimous one inputs provide no source for tag one, so any decision occurs in phase one.

[Lean source](../DistributedAlgorithms/IOA/TimedAlternatingConsensus.lean#L1189)

```lean
/-- Binary Input Validity: every committed decision value equals some process's initial input
    (holds unconditionally without requiring `P.SafeTimeout` or any failure bound). -/
theorem binary_validity (tr : Trace E) {k : ℕ} {p : Fin n} {v : Bool}
    (hdec : (tr.state k p).decision = some v) :
    ∃ q : Fin n, tr.input q = v := by
  by_cases hex : ∃ q : Fin n, tr.input q = v
  · exact hex
  · exfalso
    cases hv : v with
    | false =>
      subst hv
      have hall : ∀ q : Fin n, tr.input q = true := by
        intro q
        cases hi : tr.input q with
        | false => exact (hex ⟨q, hi⟩).elim
        | true => rfl
      have hcontra := validity_all_true tr hall hdec
      cases hcontra
    | true =>
      subst hv
      have hall : ∀ q : Fin n, tr.input q = false := by
        intro q
        cases hi : tr.input q with
        | false => rfl
        | true => exact (hex ⟨q, hi⟩).elim
      have hcontra := validity_all_false tr hall hdec
      cases hcontra
```

#### uniform_agreement_decision

After a completed decision, the next phase cannot attempt an opposite decision. With no attempt to seed its message tag, the following phase cannot be relayed.

[Lean source](../DistributedAlgorithms/IOA/TimedAlternatingConsensus.lean#L1032)

```lean
/-- Uniform Agreement (`LocalState.decision` form): under `P.SafeTimeout`, any two
    committed output values observed at any cuts are equal. -/
theorem uniform_agreement_decision (tr : Trace E)
    (hsafe : P.SafeTimeout) {k₁ k₂ : ℕ} {p₁ p₂ : Fin n} {v₁ v₂ : Bool}
    (h₁ : (tr.state k₁ p₁).decision = some v₁)
    (h₂ : (tr.state k₂ p₂).decision = some v₂) :
    v₁ = v₂ := by
  rcases LocalState.decision_eq_some_iff.mp h₁ with ⟨r₁, hs₁, hv₁⟩
  rcases LocalState.decision_eq_some_iff.mp h₂ with ⟨r₂, hs₂, hv₂⟩
  rw [← hv₁, ← hv₂]
  exact uniform_agreement tr hsafe hs₁ hs₂
```

#### exists_quietPhase_le

A long run without a quiet phase requires distinct interrupted decision attempts. An uninterrupted relay would send its tag to every peer and is impossible in a quiet phase.

[Lean source](../DistributedAlgorithms/IOA/TimedAlternatingConsensusProgress.lean#L524)

```lean
/-- Under `P.SafeTimeout` and at most `f` physical faults, there exists a quiet phase `h`
    with `1 ≤ h ≤ f + 2`. -/
theorem exists_quietPhase_le (tr : Trace E) [Nonempty (Fin n)]
    (hsafe : P.SafeTimeout) {f : ℕ} (hf : AtMostPhysicalFaults tr f) :
    ∃ h, 1 ≤ h ∧ h ≤ f + 2 ∧ QuietPhase tr h := by
  by_contra hnone
  have hnotq : ∀ r, 1 ≤ r → r ≤ f + 2 → ¬ QuietPhase tr r := by
    intro r hr1 hr2 hqr
    exact hnone ⟨r, hr1, hr2, hqr⟩
  have hex : ∀ i : Fin (f + 1),
      ∃ p : Fin n, ∃ k, tr.AttemptedDecision k p i.1 ∧ tr.interrupted k = true := by
    intro i
    have h1 : ¬ QuietPhase tr (i.1 + 1) := hnotq (i.1 + 1) (by omega) (by omega)
    have h2 : ¬ QuietPhase tr (i.1 + 2) := hnotq (i.1 + 2) (by omega) (by omega)
    rcases interrupted_decision_attempt_of_nonquiet_pair tr hsafe h1 h2 with ⟨k, p, hdec, hint⟩
    exact ⟨p, k, hdec, hint⟩
  let g : Fin (f + 1) → Fin n := fun i => Classical.choose (hex i)
  have hg_spec : ∀ i : Fin (f + 1),
      ∃ k, tr.AttemptedDecision k (g i) i.1 ∧ tr.interrupted k = true :=
    fun i => Classical.choose_spec (hex i)
  have hg_inj : Function.Injective g := by
    intro i j hij
    rcases hg_spec i with ⟨ki, hdi, _⟩
    rcases hg_spec j with ⟨kj, hdj, _⟩
    rw [hij] at hdi
    have hval := (attemptedDecision_unique_cut tr hdi hdj).2
    exact Fin.ext hval
  have hg_mem : ∀ i : Fin (f + 1), g i ∈ physicalFaultSet tr := by
    intro i
    rcases hg_spec i with ⟨k, hdec, hint⟩
    rcases interrupted_implies_physicalFault tr hdec.1 hint with ⟨c, _, hpf, _⟩
    exact (mem_physicalFaultSet tr).mpr ⟨c, hpf⟩
  have hcard : f + 1 ≤ (physicalFaultSet tr).card :=
    card_ge_of_inj_into g hg_inj hg_mem
  unfold AtMostPhysicalFaults at hf
  omega
```

#### no_strict_deadline_before_f_plus_one_d

A schedule with fixed local step spacing and batched delivery admits a crash chain. At each edge, at least one surviving process has the same view in both executions.

[Lean source](../DistributedAlgorithms/IOA/TimedConsensusLowerBound.lean#L1634)

```lean
/-- Strict-deadline impossibility: no deterministic local step program can guarantee every
    permanent survivor decides strictly before `(f + 1) * d`. -/
theorem no_strict_deadline_before_f_plus_one_d
    (P : LocalProgram n S M) (T : TimingParams) (C : Cadence T) {f : ℕ}
    (hn : f + 2 ≤ n) (solves : Solves P T C f) :
    ¬ (∀ (e : Execution n), (stopped e.stop).length ≤ f →
        ∀ i, e.stop i = none →
          ∃ d, DecisionEvent P T C e i d ∧ d.time < ((f + 1 : ℕ) : ℝ) * T.d) := by
  intro hdead
  obtain ⟨e, i, _, hb, hi, hge, _⟩ := timed_consensus_lower_bound P T C hn solves
  obtain ⟨d, hd, hlt⟩ := hdead e hb i hi
  linarith [hge d hd]
```

#### synchronized_cut_replay

The same survivor sees the same deliveries across two fast suffixes. Restored senders append messages on their original directed FIFO queues, and those new messages can remain queued strictly before the delivery horizon.

[Lean source](../DistributedAlgorithms/IOA/TimedConsensusUncertainty.lean#L1271)

```lean
/-- Critical synchronized-cut replay theorem: given two legal traces `A, B` at a common cut
    `≥ (f - 1) * d` satisfying `CutIndist` away from `F` (`|F| ≤ f`), construct legal
    failure-free fast extensions of both `A` and `B` in which a shared outsider `w ∉ F`
    decides the same Boolean value. -/
theorem synchronized_cut_replay {P : LocalProgram n S M} {U : UncertaintyParams} {f : ℕ}
    (hSolves : Solves P U f) (hfn : f < n)
    {A B : Trace n} {F : Finset (Fin n)}
    (hCut : CutIndist P U f A B F)
    (hcut_ge : ((f - 1 : ℕ) : ℝ) * U.d ≤ A.lastTime) :
    ∃ extA extB : Trace n, ∃ w : Fin n, ∃ v : Bool,
      w ∉ F ∧
      FastFFExt P U A extA ∧
      FastFFExt P U B extB ∧
      (extA.config P).alive w = true ∧
      (extB.config P).alive w = true ∧
      (∃ dA, ((extA.config P).loc w).latched = some dA ∧ dA.value = v) ∧
      (∃ dB, ((extB.config P).loc w).latched = some dB ∧ dB.value = v) := by
  obtain ⟨w, hwF⟩ := exists_outsider (lt_of_le_of_lt hCut.card_le hfn)
  let S0 := crashFAtLast F A
  have hLS0 : LegalTrace P U S0 := legalTrace_crashFAtLast hCut.legalA F
  have hInvA0 : ReplayInv P U F S0.lastTime S0 A := by simpa [S0] using replayInv_base_left hCut
  have hInvB0 : ReplayInv P U F S0.lastTime S0 B := by simpa [S0] using replayInv_base_right hCut
  have hS0time : S0.lastTime = A.lastTime := crashFAtLast_time A F
  cases hlat0 : ((S0.config P).loc w).latched with
  | some dec =>
    have hA_lat : ((A.config P).loc w).latched = some dec := by
      simpa [S0, crashFAtLast_loc_outsider P A hwF] using hlat0
    have hB_lat : ((B.config P).loc w).latched = some dec := by
      rw [← hCut.loc_eq w hwF]
      exact hA_lat
    exact ⟨A, B, w, dec.value, hwF, .refl A, .refl B,
      hInvA0.aliveOut_R w hwF, hInvB0.aliveOut_R w hwF,
      ⟨dec, hA_lat, rfl⟩, ⟨dec, hB_lat, rfl⟩⟩
  | none =>
    obtain ⟨N, hN⟩ := exists_nat_mul_ge U.hb S0.lastTime (strictDeadline U f)
    let SN := iterSlowDrain P U S0 N
    have hLSN : LegalTrace P U SN := iterSlowDrain_legal hLS0 N
    have hcardSN : (crashedSet (SN.config P)).card ≤ f := by
      rw [iterSlowDrain_crashedSet, crashFAtLast_crashedSet hCut.crashedA_sub]
      exact hCut.card_le
    have htimeSN : strictDeadline U f ≤ SN.lastTime := by
      rw [iterSlowDrain_lastTime]
      exact hN
    have haliveSN : (SN.config P).alive w = true := by
      rw [iterSlowDrain_alive]
      exact hInvA0.aliveOut_S w hwF
    obtain ⟨dec, hdec_lat, hdec_lt⟩ :=
      hSolves.termination SN hLSN hcardSN htimeSN w haliveSN
    obtain ⟨j, _, _, hj_lat, hj_time⟩ := first_latched_step hlat0 hdec_lat
    -- Elapsed time in slow continuation is `< (b / a) * d`, so compressed fast time is `< cut + d`
    have hjb_lt : (j : ℝ) * U.b < (U.b / U.a) * U.d := by
      have h1 : A.lastTime + (j : ℝ) * U.b < ((f - 1 : ℕ) : ℝ) * U.d + (U.b / U.a) * U.d := by
        simpa [strictDeadline, hS0time, hj_time] using hdec_lt
      linarith
    have hja_lt : (j : ℝ) * U.a < U.d := by
      have hmul : (j : ℝ) * U.b * U.a < (U.b / U.a) * U.d * U.a :=
        mul_lt_mul_of_pos_right hjb_lt U.ha
      have hrhs : (U.b / U.a) * U.d * U.a = U.b * U.d := by
        have hne : U.a ≠ 0 := ne_of_gt U.ha
        field_simp
      rw [hrhs] at hmul
      have hmul' : U.b * ((j : ℝ) * U.a) < U.b * U.d := by linarith
      exact lt_of_mul_lt_mul_left hmul' (le_of_lt U.hb)
    have hbefore : S0.lastTime + (j : ℝ) * U.a < S0.lastTime + U.d := by linarith
    obtain ⟨extA, hextA, _, hInvAj⟩ :=
      replayIterSlowDrain hInvA0 hLS0 hCut.legalA hS0time j hbefore
    obtain ⟨extB, hextB, _, hInvBj⟩ :=
      replayIterSlowDrain hInvB0 hLS0 hCut.legalB (hS0time.trans hCut.sameTime) j hbefore
    have hmapA := hInvAj.latched_eq w hwF
    have hmapB := hInvBj.latched_eq w hwF
    rw [hj_lat, Option.map_some] at hmapA hmapB
    cases hAopt : ((extA.config P).loc w).latched with
    | none => simp [hAopt] at hmapA
    | some dA =>
      cases hBopt : ((extB.config P).loc w).latched with
      | none => simp [hBopt] at hmapB
      | some dB =>
        simp only [hAopt, Option.map_some, Option.some.injEq] at hmapA
        simp only [hBopt, Option.map_some, Option.some.injEq] at hmapB
        exact ⟨extA, extB, w, dec.value, hwF, hextA, hextB,
          hInvAj.aliveOut_R w hwF, hInvBj.aliveOut_R w hwF,
          ⟨dA, hAopt, hmapA⟩, ⟨dB, hBopt, hmapB⟩⟩
```

#### strong_accuracy_all_observers

A bounded sender tick and a bounded FIFO transit supply a receipt strictly before the timeout. This also rules out a report left behind by an observer that later stops.

[Lean source](../DistributedAlgorithms/IOA/TimedHeartbeatDetector.lean#L574)

```lean
/-- Strong accuracy for all observers, including observers that have crashed by cut `k`. -/
theorem strong_accuracy_all_observers (E : Execution n P) {k : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout) (halive_p : E.alive k p) : E.reported k q p = false := by
  cases h : E.reported k q p with
  | false => rfl
  | true =>
    rcases (E.reported_eq_true_iff k q p).mp h with ⟨t, htk, hqp, halive_q, _, hage⟩
    have halive_pt : E.alive t p := E.alive_mono htk halive_p
    exact (E.no_false_timeout hsafe hqp halive_q halive_pt hage).elim
```

#### timeout_window_and_elapsed

The counter is the number of own ticks since an initial or receipt reset. At least m such ticks force (m − 1)a elapsed units.

[Lean source](../DistributedAlgorithms/IOA/TimedHeartbeatDetector.lean#L498)

```lean
/-- At any live cut `t` where `m ≤ age t q p`, there is a receipt-free provenance window
    `(u, t]` from a reset cut `u` whose ticks span at least `(m - 1) * a` time. -/
theorem timeout_window_and_elapsed (E : Execution n P) {t : ℕ} {q p : Fin n}
    (hqp : q ≠ p) (halive : E.alive t q) (hage : P.m ≤ E.age t q p) :
    ∃ u ≤ t,
      E.isReset u q p ∧
      (∀ w, u < w → w ≤ t → ∀ s, E.event w ≠ Event.recv q p s) ∧
      ∃ (hne : (E.ticksIn q u t).Nonempty),
        E.time ((E.ticksIn q u t).min' hne) + ((P.m : ℝ) - 1) * P.a ≤
          E.time ((E.ticksIn q u t).max' hne) ∧
        E.time u + ((P.m : ℝ) - 1) * P.a ≤ E.time t := by
  rcases E.age_provenance_window hqp halive with ⟨u, hut, hreset, hnorecv, hcard⟩
  have hge : P.m ≤ (E.ticksIn q u t).card := by omega
  have hm1 : 1 ≤ P.m := by
    have := P.hm_ge_two
    omega
  have hticks : ∀ w ∈ E.ticksIn q u t, E.event w = Event.tick q := by
    intro w hw
    exact (Finset.mem_filter.mp hw).2
  rcases E.tick_finset_elapsed_ge hm1 hge hticks with ⟨hne, helapsed⟩
  have hcast : ((P.m - 1 : ℕ) : ℝ) = (P.m : ℝ) - 1 := cast_sub_one_eq hm1
  rw [hcast] at helapsed
  have hmin_mem : (E.ticksIn q u t).min' hne ∈ E.ticksIn q u t := Finset.min'_mem _ hne
  have hmax_mem : (E.ticksIn q u t).max' hne ∈ E.ticksIn q u t := Finset.max'_mem _ hne
  have hu_lt_min : u < (E.ticksIn q u t).min' hne :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmin_mem).1).1
  have hmax_le_t : (E.ticksIn q u t).max' hne ≤ t :=
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmax_mem).1).2
  have htime_u : E.time u ≤ E.time ((E.ticksIn q u t).min' hne) :=
    E.time_mono (le_of_lt hu_lt_min)
  have htime_t : E.time ((E.ticksIn q u t).max' hne) ≤ E.time t :=
    E.time_mono hmax_le_t
  exact ⟨u, hut, hreset, hnorecv, hne, helapsed, by linarith⟩
```

#### toHistory_perfect

The observer-local reports give strong accuracy and strong completeness in the failure-detector history used in Chapter 21.

[Lean source](../DistributedAlgorithms/IOA/TimedHeartbeatDetector.lean#L780)

```lean
/-- The timed crash-stop heartbeat detector implements a perfect failure detector. -/
theorem toHistory_perfect (E : Execution n P) (hsafe : P.SafeTimeout) :
    E.toHistory.StrongAccuracy ∧ E.toHistory.StrongCompleteness :=
  ⟨E.toHistory_strongAccuracy hsafe, E.toHistory_strongCompleteness⟩
```

#### advance_by

When every peer has sent the round packet or crashed by the starting cut, a correct receiver has an eligible tick within the stated real-time bound.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundBarrier.lean#L191)

```lean
/-- Finite timing bound for a round-`rnd` advance opportunity: if `q` remains correct and
    every distinct peer `p ≠ q` has either sent a round-`rnd` payload to `q` by cut `u` or
    crashed at some cut `≤ u`, then there is a genuine `Advance` opportunity `k` strictly
    after `u` with `E.time k ≤ E.time u + P.d + ((P.m : ℝ) + 3) * P.b`. -/
theorem advance_by (E : Execution n P) (tag : RoundTagMap n)
    {rnd u : ℕ} {q : Fin n}
    (hq : ∀ k, E.alive k q)
    (hpeers : ∀ p : Fin n, p ≠ q →
      (∃ s ≤ u, E.event s = Event.tick p ∧ tag s p q = some rnd) ∨
      (∃ c ≤ u, E.event c = Event.crash p)) :
    ∃ k, u < k ∧ Advance E tag rnd k q ∧
      E.time k ≤ E.time u + P.d + ((P.m : ℝ) + 3) * P.b := by
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hd_nonneg : 0 ≤ P.d := P.hd_nonneg
  have hm_nonneg : (0 : ℝ) ≤ (P.m : ℝ) := Nat.cast_nonneg P.m
  have hmb_pos : 0 < ((P.m : ℝ) + 1) * P.b := mul_pos (by linarith) hb_pos
  have hu_nonneg : 0 ≤ E.time u := E.time_nonneg u
  let tBound : ℝ := E.time u + P.d + ((P.m : ℝ) + 1) * P.b
  have htBound : tBound = E.time u + P.d + ((P.m : ℝ) + 1) * P.b := rfl
  have htBound_nonneg : 0 ≤ tBound := by linarith
  rcases minimal_cut_after E hq htBound_nonneg with ⟨j, hj_gt, _, hj_le⟩
  have huj : u < j := E.lt_of_time_lt (by linarith)
  have hready_j : Ready E tag rnd j q := by
    intro p hpq
    rcases hpeers p hpq with ⟨s, hsu, hsend, htag⟩ | ⟨c, hcu, hcrash⟩
    · rcases E.recv_deliver hsend hpq.symm with ⟨r, hrecv⟩
      rcases E.recv_valid hrecv with ⟨_, _, _, hr_time⟩
      have hs_time : E.time s ≤ E.time u := E.time_mono hsu
      have hrj : r < j := E.lt_of_time_lt (by linarith)
      exact Or.inl ⟨r, le_of_lt hrj, s, hrecv, hsend, htag⟩
    · have hc_time : E.time c ≤ E.time u := E.time_mono hcu
      have htime : E.time c + P.d + ((P.m : ℝ) + 1) * P.b < E.time j := by linarith
      exact Or.inr (E.crash_detection_after_real_time hpq.symm hcrash hq htime)
  rcases E.next_tick_after hq j with ⟨k, hjk, hktick, hktime⟩
  have hready_k : Ready E tag rnd k q := ready_mono E tag (le_of_lt hjk) hready_j
  have halg : ((P.m : ℝ) + 1) * P.b + P.b + P.b = ((P.m : ℝ) + 3) * P.b := by ring
  exact ⟨k, by omega, ⟨hktick, hready_k⟩, by linarith⟩
```

#### advance_preserves_sent

A peer discharges the waiting condition through a matching round receipt or a safe report. In the report case, any earlier packet for that round is already available.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundBarrier.lean#L122)

```lean
/-- At an `Advance` cut `k` under `P.SafeTimeout`, the slot for a distinct peer `p` with a
    matching round-`rnd` send by cut `k` (`s ≤ k`) has already been `Heard` by `k`, even when a
    latched suspicion report discharges `p`'s barrier slot. -/
theorem advance_preserves_sent (E : Execution n P) (tag : RoundTagMap n)
    {rnd k s : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout)
    (hadv : Advance E tag rnd k q)
    (hpq : p ≠ q)
    (_hsk : s ≤ k)
    (hsend : E.event s = Event.tick p)
    (htag : tag s p q = some rnd) :
    Heard E tag rnd k q p :=
  ready_preserves_sent E tag hsafe hadv.2 hpq hsend htag
```

#### reported_drains

A safe report implies that every packet the peer sent to this observer arrived strictly before the report became visible in the event order.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundBarrier.lean#L35)

```lean
/-- If `E.reported k q p = true` under `P.SafeTimeout`, then every real heartbeat tick `s`
    of `p` has already been delivered to `q` strictly before cut `k`.

    This holds even when `q` crashes between its timeout witness tick and cut `k`, and
    allows tied timestamps on cuts. -/
theorem reported_drains (E : Execution n P) {k s : ℕ} {q p : Fin n}
    (hsafe : P.SafeTimeout)
    (hrep : E.reported k q p = true)
    (hsend : E.event s = Event.tick p) :
    ∃ r < k, E.event r = Event.recv q p s := by
  rcases (E.reported_eq_true_iff k q p).mp hrep with
    ⟨t, htk, hqp, halive_q, htick_q, hage⟩
  rcases E.timeout_window_and_elapsed hqp halive_q hage with
    ⟨u, _, _, hnorecv, _, _, helapsed⟩
  have hs_alive : E.alive s p := E.tick_alive hsend
  have hb_pos : 0 < P.b := lt_of_lt_of_le P.ha_pos P.ha_le_b
  have hsafe' : P.d + 2 * P.b < ((P.m : ℝ) - 1) * P.a := hsafe
  have hs_time : E.time s ≤ E.time u + P.b := by
    by_contra hnot
    have hgt : E.time u + P.b < E.time s := lt_of_not_ge hnot
    have hus : u ≤ s := le_of_lt (E.lt_of_time_lt (by linarith))
    rcases E.tick_max_gap hus hgt hs_alive with ⟨w, huw, _, hwtick, hwtime⟩
    rcases E.recv_deliver hwtick hqp with ⟨rw_cut, hrw⟩
    rcases E.recv_valid hrw with ⟨_, _, hw_lt_r, hrw_time⟩
    have hrw_lt_t : rw_cut < t := E.lt_of_time_lt (by linarith)
    exact hnorecv rw_cut (by omega) (le_of_lt hrw_lt_t) w hrw
  rcases E.recv_deliver hsend hqp with ⟨r, hr⟩
  rcases E.recv_valid hr with ⟨_, _, _, hr_time⟩
  have hrt : r < t := E.lt_of_time_lt (by linarith)
  exact ⟨r, by omega, hr⟩
```

#### actual_state_eq_run

The completed-round history defines a stopping schedule. The actual round inbox at each advance contains exactly the packet values in that synchronous schedule.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundConsensus.lean#L404)

```lean
/-- Main refinement theorem: under `P.SafeTimeout`, the actual FloodSet local state after `t`
    rounds coincides with `StoppingConsensus.run` on the extracted schedule and fragment. -/
theorem actual_state_eq_run {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (hsafe : P.SafeTimeout) (t : ℕ) :
    actualState proto input t =
      StoppingConsensus.run input (schedule proto) (partialSends proto) t := by
  induction t with
  | zero =>
    funext q
    rfl
  | succ t ih =>
    funext q
    dsimp only [actualState, StoppingConsensus.run]
    cases hfin : proto.finish t q with
    | none =>
      dsimp only
      have hnotlive : ¬ (StoppingConsensus.live (schedule proto) (t + 1) q = true) := by
        intro hlive
        rcases (live_succ_iff proto t q).mp hlive with ⟨c, hc⟩
        rw [hfin] at hc
        cases hc
      rw [ite_eq_right hnotlive, ih]
    | some c =>
      dsimp only
      have hlive : StoppingConsensus.live (schedule proto) (t + 1) q = true :=
        (live_succ_iff proto t q).mpr ⟨c, hfin⟩
      have hinbox := actualInbox_eq_packet proto hsafe hfin (actualState proto input t)
      rw [ite_eq_left hlive, hinbox, ih]
```

#### correct_decides

A process that keeps taking ticks eventually completes all required rounds and decides. Its decision remains visible.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundConsensus.lean#L749)

```lean
/-- Termination for correct processes: every physically correct process finishes round `f`
    at an actual cut `c` and observes a decision at every cut `k ≥ c`. -/
theorem correct_decides {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (f : ℕ) {q : Fin n} (hq : Correct E q) :
    ∃ c b, proto.finish f q = some c ∧
      ∀ k, c ≤ k → observedDecision proto input f k q = some b := by
  rcases correct_finishes proto f q hq with ⟨c, hfin⟩
  refine ⟨c, StoppingConsensus.decideValue false (actualState proto input (f + 1) q), hfin, ?_⟩
  intro k hck
  exact observedDecision_of_finish proto input hfin hck
```

#### input_validity

Every decided bit is an input of some process, including when the decision uses the binary default rule.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundConsensus.lean#L733)

```lean
/-- Input validity (binary): any decided bit must be the input of some process.
    If no process has input `b`, then every `Bool` input equals `!b`, contradicting
    `unanimous_validity`. -/
theorem input_validity {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (hsafe : P.SafeTimeout)
    {f k : ℕ} {q : Fin n} {b : Bool}
    (hdec : observedDecision proto input f k q = some b) :
    ∃ i : Fin n, input i = b := by
  by_contra hno
  have hall : ∀ i : Fin n, input i = !b := by
    intro i
    have hne : input i ≠ b := fun h => hno ⟨i, h⟩
    cases hi : input i <;> cases hb : b <;> simp_all
  have hEq : b = !b := unanimous_validity proto input hsafe hall hdec
  cases b <;> cases hEq
```

#### uniform_agreement

Two decisions have the same bit even when they occur at different cuts or a decider subsequently crashes.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundConsensus.lean#L701)

```lean
/-- Uniform agreement: under `P.SafeTimeout` and at most `f` distinct physically crashed
    processes, any two processes that observe decisions (at possibly different cuts,
    including processes that subsequently crash) decide the same bit. -/
theorem uniform_agreement {E : Execution n P} (proto : Protocol E)
    (input : Fin n → Bool) (hsafe : P.SafeTimeout)
    {f : ℕ} (hbudget : crashedCount E ≤ f)
    {k₁ k₂ : ℕ} {u v : Fin n} {a b : Bool}
    (hu : observedDecision proto input f k₁ u = some a)
    (hv : observedDecision proto input f k₂ v = some b) :
    a = b := by
  have hsched : (StoppingConsensus.events (schedule proto)).length ≤ f :=
    Nat.le_trans (events_length_le_crashedCount proto) hbudget
  have hdu := decision_of_observedDecision proto input hsafe hu
  have hdv := decision_of_observedDecision proto input hsafe hv
  exact StoppingConsensus.agreement input (schedule proto) (partialSends proto)
    false f hsched u v a b hdu hdv
```

#### exists_safe_threshold

Rounding the ratio of the receipt window to the minimum tick gap yields a safe integer threshold. The extra wait is at most (b/a)(d + 2b) + 4b.

[Lean source](../DistributedAlgorithms/IOA/TimedRoundConsensusDeadline.lean#L574)

```lean
/-- Choose a safe heartbeat threshold by rounding up the ratio of the receipt window
    to the minimum tick spacing, then adding two ticks for the strict check. -/
theorem exists_safe_threshold (P : TimingParams) :
    ∃ m : ℕ, 2 ≤ m ∧ P.d + 2 * P.b < ((m : ℝ) - 1) * P.a ∧
      ((m : ℝ) + 1) * P.b ≤ (P.b / P.a) * (P.d + 2 * P.b) + 4 * P.b := by
  let x := (P.d + 2 * P.b) / P.a
  have hb : 0 < P.b := P.ha_pos.trans_le P.ha_le_b
  have hx : 0 ≤ x := div_nonneg (by linarith [P.hd_nonneg]) P.ha_pos.le
  have hx_mul : x * P.a = P.d + 2 * P.b := div_mul_cancel₀ _ P.ha_pos.ne'
  have hround : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hround_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  refine ⟨⌈x⌉₊ + 2, by omega, ?_, ?_⟩
  · push_cast
    have hspacing := mul_lt_mul_of_pos_right (show x < (⌈x⌉₊ : ℝ) + 1 by linarith) P.ha_pos
    calc
      P.d + 2 * P.b = x * P.a := hx_mul.symm
      _ < (↑⌈x⌉₊ + 1) * P.a := hspacing
      _ = (↑⌈x⌉₊ + 2 - 1) * P.a := by ring
  · push_cast
    have hcost := mul_lt_mul_of_pos_right hround_lt hb
    have hratio : x * P.b = P.b / P.a * (P.d + 2 * P.b) := by
      dsimp only [x]
      ring
    calc
      (↑⌈x⌉₊ + 2 + 1) * P.b ≤ x * P.b + 4 * P.b := by linarith only [hcost]
      _ = _ := by rw [hratio]
```
