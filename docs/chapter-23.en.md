# Chapter 23 · Adding timing information

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Task deadlines, clock translation and timed simulation connect executions to observable timing guarantees.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/23"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 67 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[23.1 · MMT timed executions](#section-23-1) · [23.2 · General timed automata](#section-23-2) · [23.3 · Timed invariants and simulations](#section-23-3) · [23.4 · Shared memory and network systems](#section-23-4) · [23.5 · Bibliographic notes](#section-23-5)

<a id="section-23-1"></a>

## 23.1 · MMT timed executions

An MMT automaton gives each locally controlled task a lower time bound and an optional finite upper bound. An enabled task starts a new timing interval when it becomes enabled or takes one of its own steps and stays enabled. Other actions preserve the start time while the task stays enabled. The lower bound sets the earliest permitted task action. A finite upper bound limits how long the run may leave an enabled task waiting, including when the next action would disable it. [Read the timed step rule](../DistributedAlgorithms/IOA/MMT.lean#L114)

An admissible finite run can stop only when each enabled task has an unbounded upper limit. Infinite admissible runs have unbounded elapsed time. A task with a finite upper bound cannot stay enabled indefinitely without acting in such a run. [Check progress from the deadline](../DistributedAlgorithms/IOA/MMT.lean#L541)

Compatible components keep their own task bounds and share a clock. An action that one component does not participate in leaves its state unchanged, and the time spent waiting still counts toward its enabled tasks’ deadlines. [Inspect the product step](../DistributedAlgorithms/IOA/MMTComposition.lean#L839) [Check projection and pasting on a common schedule](../DistributedAlgorithms/IOA/MMTComposition.lean#L1169)

A finite composition can stop admissibly when each component has no enabled finite deadline. [Check admissibility](../DistributedAlgorithms/IOA/MMTComposition.lean#L1226) Hiding an output makes it internal while preserving its task and timing constraints. [Check timed trace hiding](../DistributedAlgorithms/IOA/MMTHiding.lean#L63)

In the timed FIFO channel, sends append to the queue and all receives share one task with bounds [0, d]. A send to a nonempty queue preserves the current head’s deadline. Receiving that head starts a new interval when another message is queued. In either kind of admissible execution, the first receive following a pending head delivers that occurrence by its deadline. This bounds the head’s wait. Messages still waiting behind it become subject to the bound as they reach the head. [Check an infinite run](../DistributedAlgorithms/IOA/MMTFIFO.lean#L307) [Check a finite run that drains the queue](../DistributedAlgorithms/IOA/MMTFIFO.lean#L431)

The one-shot timeout receiver starts active with counter k. A receipt disables it. Without a receipt, each internal decrement takes between ℓ₁ and ℓ₂ time units. At zero, the timeout task can act immediately and must act within ℓ time units. A timeout occurs in the closed interval [kℓ₁, kℓ₂ + ℓ] and has no earlier receipt. A finite admissible run without a receipt reaches a timeout. An infinite run whose receipts all come after the upper deadline must also time out within the window. [Check the timeout window](../DistributedAlgorithms/IOA/MMTTimeout.lean#L633) [Check finite progress](../DistributedAlgorithms/IOA/MMTTimeout.lean#L739) [Check infinite progress](../DistributedAlgorithms/IOA/MMTTimeout.lean#L909)

The two-task race uses one clock for increment, decrement, and report. A separate interrupt sets the flag by time ℓ. It leaves the main clock unchanged. With main task bounds [ℓ₁, ℓ₂] and ℓ₁ > 0, the interrupt finds at most ℓ/ℓ₁ increments. The main task then counts back to zero and reports by ℓ + ℓ₂ + (ℓ₂/ℓ₁)ℓ. [Check the report deadline](../DistributedAlgorithms/IOA/MMTRace.lean#L812) [Check admissible finite runs](../DistributedAlgorithms/IOA/MMTRace.lean#L835) [Check infinite runs](../DistributedAlgorithms/IOA/MMTRace.lean#L874) See [MIT lecture 25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f7930f285cf7124c2b2c478eafd0584a_MIT6_852JF09_lec25.pdf#page=11).

The heartbeat example composes a sender, a timed FIFO channel, and the one-shot receiver. The sender starts alive or dead and stays in that state. While alive it sends within ℓ time units, and the FIFO delivers its first message within d more. The sender's send bound and the receiver's timeout task upper bound both use ℓ. If kℓ₁ > ℓ + d, the receiver cannot finish counting down before that message disables it. If the sender starts dead, the FIFO stays empty and every admissible finite run reports exactly one timeout by kℓ₂ + ℓ. An infinite run must start with a live sender. [Check live-sender safety](../DistributedAlgorithms/IOA/MMTHeartbeat.lean#L1376) [Check admissible finite runs](../DistributedAlgorithms/IOA/MMTHeartbeat.lean#L1409) [Check admissible infinite runs](../DistributedAlgorithms/IOA/MMTHeartbeat.lean#L1437) See [MIT lecture 25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f7930f285cf7124c2b2c478eafd0584a_MIT6_852JF09_lec25.pdf#page=10).

The timing conventions follow [MIT 6.852J lecture 25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f7930f285cf7124c2b2c478eafd0584a_MIT6_852JF09_lec25.pdf#page=6).

A compatible pair of MMT automata realizes an admissible global trace exactly when each component can realize its projection and the global trace is well-formed. The proof covers executions that can stop and executions whose time diverges. Events at the same time keep their occurrence order. [Project and paste admissible MMT timed traces](../DistributedAlgorithms/IOA/MMTAdmissibleTrace.lean#L592).

<a id="section-23-2"></a>

## 23.2 · General timed automata

A general timed automaton has separate discrete and delay transitions. Delay transitions take positive real amounts of time. Consecutive delays can merge, and a delay can split at any interior time through a suitable intermediate state. [Check that splitting preserves observations](../DistributedAlgorithms/IOA/GeneralTimed.lean#L83)

A finite observation records visible actions at their occurrence times and the final elapsed time. An infinite execution is admissible if elapsed time grows without bound. Infinite internal activity at a fixed time does not suffice.

In a binary product, both components take every delay. When a discrete label is absent from one component, that component stutters. Given a common schedule, projecting onto each signature gives component executions and valid component executions paste back together. [Check projection](../DistributedAlgorithms/IOA/GeneralTimed.lean#L184) [Check pasting along the common schedule](../DistributedAlgorithms/IOA/GeneralTimed.lean#L259) See [MIT lecture 25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f7930f285cf7124c2b2c478eafd0584a_MIT6_852JF09_lec25.pdf#page=12).

Two compatible automata can divide the same elapsed time into different delays. The proposed finite product observation uses only product-visible actions and has nondecreasing timestamps within its duration. If both component runs start at the same time, reproduce their respective visible projections and reach the common final time, they can be pasted into a product execution with exactly that observation. [Check finite timed trace pasting](../DistributedAlgorithms/IOA/GeneralTimedTrace.lean#L825).

An admissible observation keeps the ordered list of visible occurrences in each half-open unit interval. These lists preserve order at equal timestamps and can stay empty forever while time advances. For two compatible automata, a well-formed product observation is realizable exactly when both component projections are realizable by admissible runs. The proof cuts actual executions at common times and pastes the resulting fragments before reconstructing a time-divergent product run. [Check admissible timed trace composition](../DistributedAlgorithms/IOA/GeneralTimedAdmissible.lean#L1968).

The MMT translation represents a task’s earliest firing time and its optional deadline as absolute clock values. When a task starts a new enabled interval, both values move with the interval start. Disabling a task cancels its deadline. Explicit waits preserve the base state and respect every active deadline. A finite MMT execution translates to a general timed execution. Conversely, collecting the discrete steps with their timestamps recovers the finite MMT execution and accounts for any final wait. A quiescent tail can idle without bound exactly when no enabled task has a finite deadline. [Check the translation](../DistributedAlgorithms/IOA/MMTGeneralTimed.lean#L1095) [Check recovery of the MMT execution](../DistributedAlgorithms/IOA/MMTGeneralTimed.lean#L1222) [Check unbounded idling](../DistributedAlgorithms/IOA/MMTGeneralTimed.lean#L1351). With no finite deadline left, the translated run can continue forever by taking waits whose total duration is unbounded. Conversely, an admissible wait-only suffix implies the same condition at the start of the suffix.

An infinite MMT action stream translates by inserting a positive wait only when time advances. A general timed run with infinitely many discrete actions recovers the same timestamped stream by collecting those actions in order, even across several waits or at the same time. The translation preserves time divergence. [Check the infinite translation](../DistributedAlgorithms/IOA/MMTGeneralTimedInfinite.lean#L447) [Check recovery of the infinite action stream](../DistributedAlgorithms/IOA/MMTGeneralTimedInfinite.lean#L673).

A general timed FIFO appends each message with an absolute deadline equal to its send time plus the channel bound. Receipt removes the oldest entry. Waiting cannot advance beyond any queued deadline. Time divergence forces each send occurrence to be received by its own deadline, including repeated payloads. [Check the per-message deadline](../DistributedAlgorithms/IOA/GeneralTimedFIFO.lean#L520).

A Zeno sender starts with a send at time zero and places each next send halfway to time 1. The model permits a wait to reach the next deadline, and it has an infinite run with these sends. Every run stays below time 1, so no run is admissible. [Check the absence of admissible runs](../DistributedAlgorithms/IOA/GeneralTimedZeno.lean#L164).

A finite-task MMT automaton cannot match the timed traces of this FIFO with a positive per-message bound. A short send burst can contain more distinct timestamps than the task clocks and the clock at the end of that burst. Advancing one unrecorded send leaves the MMT configuration there unchanged. The original receive then arrives after the earlier send’s FIFO deadline. The separation uses finite observations and permits internal MMT actions. [Check finite-trace separation](../DistributedAlgorithms/IOA/MMTFIFOExpressiveness.lean#L670).

Hiding makes chosen outputs internal while keeping the same discrete steps and delays. In a finite observation it removes those occurrences and preserves the final elapsed time. In an admissible trace it removes them from every unit interval, preserving the order and timestamps of the remaining occurrences. [Check finite observations](../DistributedAlgorithms/IOA/GeneralTimedHiding.lean#L44) [Check admissible traces](../DistributedAlgorithms/IOA/GeneralTimedHiding.lean#L97)

For a compatible pair of MMT automata, one may translate their product or compose their separate clock translations. The two reachable systems agree on the same schedule. The product clock vector splits by task owner, the component clocks share one current time, and a component stays fixed on discrete actions outside its signature. [Check the finite run correspondence](../DistributedAlgorithms/IOA/MMTGeneralTimedComposition.lean#L1023)

A compatible finite family of general timed automata shares every delay and synchronizes on each discrete action in the participating signatures. Projecting an admissible product execution preserves time divergence and removes only actions absent from the component signature. Its visible trace keeps the original timestamps and order. [Project finite-family timed executions and traces](../DistributedAlgorithms/IOA/GeneralTimedFamily.lean#L1043)

A well-formed timed trace of the family can be assembled from its component projections. For finite traces the projections share a nonnegative ending time, and each component may divide time passage differently. For admissible traces the projections agree on the ordered occurrences in each unit interval, and the assembled execution lets time diverge. [Paste finite timed traces](../DistributedAlgorithms/IOA/GeneralTimedFamilyPasting.lean#L742) · [Paste admissible timed traces](../DistributedAlgorithms/IOA/GeneralTimedFamilyPasting.lean#L770)

For two compatible automata, finite execution pasting also preserves each supplied local state boundary and every internal action occurrence. The product follows the common visible observation and can subdivide a component wait at another component’s event or boundary. [Check finite execution pasting](../DistributedAlgorithms/IOA/GeneralTimedTrace.lean#L761).

Finite execution pasting extends to any compatible finite family. The product keeps the prescribed start and end states of every component, all its original wait boundaries, and every internal action occurrence. Local waits can be subdivided, and an absent action leaves the component fixed. [Check finite-family execution pasting](../DistributedAlgorithms/IOA/GeneralTimedFamilyPasting.lean#L1070).

Admissible execution pasting extends this correspondence to time-divergent runs. Cutting the runs into linked unit intervals may split a wait across several intervals. Each interval retains the supplied local states and actions, including internal actions at interval boundaries. The pasted execution realizes the common timed trace and lets time diverge. [Check admissible execution pasting](../DistributedAlgorithms/IOA/GeneralTimedFamilyPasting.lean#L1324).

<a id="section-23-3"></a>

## 23.3 · Timed invariants and simulations

A timed invariant holds in every reachable state. To prove one for a general timed automaton, check its initial states, every discrete action, and every allowed positive delay. Induction reaches every state of a finite execution and each indexed state of an infinite execution, including a time-divergent run. [Check preservation for general timed runs](../DistributedAlgorithms/IOA/TimedInvariant.lean#L53).

The MMT formulation keeps the current time and task episode start times in the configuration and checks the bounded timed step. In the two-task race, with interrupt bound ℓ and main task bounds [ℓ₁, ℓ₂] with ℓ₁ > 0, the invariant bounds the time of any report by ℓ + ℓ₂ + (ℓ₂/ℓ₁)ℓ. [Check timed configuration induction](../DistributedAlgorithms/IOA/TimedInvariant.lean#L96) [Check the race report bound](../DistributedAlgorithms/IOA/TimedInvariant.lean#L116).

A timed forward simulation matches an initial state and replaces every step from related reachable states with a finite fragment. The fragment preserves the ordered visible actions with their timestamps and preserves total elapsed time. This also allows an internal source action to match an empty fragment. The same guarantees extend to finite runs. [Check finite timed observation preservation](../DistributedAlgorithms/IOA/TimedSimulation.lean#L162).

For an admissible run, transfer each successive unit interval to a matching target fragment. The boundaries and visible timestamps agree, so these fragments form a time-divergent target run with the same timed trace. [Check admissible timed trace inclusion](../DistributedAlgorithms/IOA/TimedSimulation.lean#L265).

In the receive-free timeout example (Lynch Example 23.3.3), a receiver starts with a positive count k. Each internal decrement takes between lo and hi time units. Once the count reaches zero, it can output timeout within grace time units. The specification replaces the countdown with a single timeout in the inclusive window [k × lo, k × hi + grace]. The relation compares the remaining countdown bounds with that window. A decrement leaves the specification state unchanged, and a delay or timeout has a matching step. [Inspect the countdown simulation](../DistributedAlgorithms/IOA/TimedTimeoutSimulation.lean#L591). [Check the timeout trace inclusion](../DistributedAlgorithms/IOA/TimedTimeoutSimulation.lean#L864).

In the composed heartbeat example, the pre-receipt invariant bounds the time of an action before the receiver gets its first heartbeat. Under k × lo > u + d, a live sender rules out timeout. Hiding send and receive preserves the task clocks and leaves timeout as the only visible action. An admissible finite execution starting with a dead sender has exactly one visible timeout in [k × lo, k × hi + u]. An admissible infinite execution starts with a live sender. Under k × lo > u + d, all its visible prefixes are empty. [Inspect the pre-receipt invariant](../DistributedAlgorithms/IOA/MMTHeartbeatTrace.lean#L195). [Check live-sender traces](../DistributedAlgorithms/IOA/MMTHeartbeatTrace.lean#L228). [Check the single bounded timeout](../DistributedAlgorithms/IOA/MMTHeartbeatTrace.lean#L254). [Check infinite prefixes](../DistributedAlgorithms/IOA/MMTHeartbeatTrace.lean#L291).

<a id="section-23-4"></a>

## 23.4 · Shared memory and network systems

Adding bounds to an asynchronous system preserves its states and discrete transitions. In shared memory, an atomic access and the process’s decision use the same process task. An input from a user is outside that task. The bounds measure time from the start of the current enabled episode. [Check the process-step bounds](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L91).

A task with a finite deadline and pending work must act or become disabled by that deadline in an admissible execution. Time divergence prevents an infinite run from waiting forever. A finite run may end only after all bounded tasks are disabled. [Check the infinite-run deadline](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L102) [Check the finite-run deadline](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L145)

In a directed FIFO network, endpoint tasks carry process-step bounds and each link has its own delivery task. Sending uses its source process’s timing. Receiving removes the head under the link’s timing, even if unrelated steps or further sends intervene. [Check endpoint timing](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L255) [Check delivery of the pending head](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L357).

The link deadline measures waiting at the head. A bound measured from each message’s send time instead uses the timestamped queue in §23.2. In a [checked two-message schedule](../checks/IOAMMTFIFO.lean#L85), the second packet is sent at time 2 and delivered at time 5, although each head waits at most 2 time units. The heartbeat example in §23.1 combines a bounded send task with a bound on delivery of its first message. See [MIT lecture 25 on timed systems](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f7930f285cf7124c2b2c478eafd0584a_MIT6_852JF09_lec25.pdf#page=3).

An endpoint that receives its stop input can no longer take locally controlled actions. Subsequent inputs remain enabled and leave the stopped endpoint’s local state unchanged. In particular, a stopped destination can still accept delivery of a queued message. Live process tasks use a common interval with a positive lower bound and a finite upper bound. Their ratio gives the timing uncertainty. The FIFO head uses its own link clock. [Check the stop transition](../DistributedAlgorithms/IOA/StoppedTimedNetwork.lean#L313) [Check that stopped processes cannot fire](../DistributedAlgorithms/IOA/StoppedTimedNetwork.lean#L425) [Check the live process interval](../DistributedAlgorithms/IOA/StoppedTimedNetwork.lean#L300).

The per-message transit model uses finitely many endpoints and links, finitely many tasks at each process and nonnegative link delays. The deadline starts at the send. Each queued occurrence keeps its deadline even behind earlier sends. A run in which time diverges must deliver that occurrence by its deadline, even when the destination has stopped. The receive leaves the stopped endpoint’s state unchanged. [Check the transit bound](../DistributedAlgorithms/IOA/StoppedTimedTransit.lean#L936) [Check delivery to a stopped endpoint](../DistributedAlgorithms/IOA/StoppedTimedTransit.lean#L1035).

<a id="section-23-5"></a>

## 23.5 · Bibliographic notes

Merritt, Modugno and Tuttle add task timing constraints to I/O automata. Their model includes eventual upper bounds. The automata in §23.1 use one nonnegative lower bound and one positive finite or infinite upper bound per task. The timed step applies an enabled task's upper bound even when the next action disables it. [Time-Constrained Automata](https://www.markrtuttle.com/data/papers/mmt91-concur.pdf) [Timed step rule](../DistributedAlgorithms/IOA/MMT.lean#L114)

Lynch and Attiya encode timing information in automaton states and use mappings to prove quantitative behavior, including a two-process race. Section 23.3 verifies the race bound by invariant induction and uses a forward simulation to map a receive-free countdown to a single timeout window. [Using Mappings to Prove Timing Properties](https://groups.csail.mit.edu/tds/papers/Lynch/podc90.pdf)

Lynch and Vaandrager develop general timed automata and several kinds of simulations. The proofs here cover forward simulation and transfer of finite and admissible timed observations. For the stopped network models, §23.4 distinguishes a deadline for serving the queue head from a transit deadline measured at each send. [Forward and Backward Simulations, Part II](https://groups.csail.mit.edu/tds/papers/Lynch/IC96.html) [MIT lecture 25](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/f7930f285cf7124c2b2c478eafd0584a_MIT6_852JF09_lec25.pdf)

The standalone exercises in §23.6 are deferred. [Lynch’s chapter outline](https://www.educate.elsevier.com/book/details/9781558603486)

## Supporting definitions and lemmas

#### infiniteRun

Both discrete actions and positive delays preserve the predicate established in the initial state.

[Lean source](../DistributedAlgorithms/IOA/TimedInvariant.lean#L53)

```lean
/-- Preservation at every index of an infinite run (including admissible runs). -/
theorem InductiveInvariant.infiniteRun {State Action : Type}
    {A : Automaton State Action} {Inv : State → Prop}
    (hinv : InductiveInvariant A Inv)
    (r : InfiniteRun A) (k : Nat) : Inv (r.state k) := by
  induction k with
  | zero => exact hinv.initial r.initial
  | succ k ih => exact hinv.step ih (r.step k)
```

#### observe_eq

Dropping absent discrete actions and subdividing positive waits preserve the timestamps of visible actions and the final elapsed time.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedExecution.lean#L143)

```lean
/-- Path refinement preserves the component's timed observation. -/
theorem PathRefines.observe_eq {S Act : Type} {A : Automaton S Act}
    {s : S} {refined orig : List (Event Act × S)}
    (href : PathRefines A s refined orig) (now : Real) :
    observe A.role now (pathEvents refined) = observe A.role now (pathEvents orig) := by
  induction href generalizing now with
  | nil _ => rfl
  | @act s mid a refinedTail origTail _ _ ih =>
    cases hv : visible A.role a
    · change observe A.role now (.act a :: pathEvents refinedTail) =
        observe A.role now (.act a :: pathEvents origTail)
      rw [observeActFalse A.role now a _ hv,
        observeActFalse A.role now a _ hv]
      exact ih now
    · change observe A.role now (.act a :: pathEvents refinedTail) =
        observe A.role now (.act a :: pathEvents origTail)
      rw [observeActTrue A.role now a _ hv,
        observeActTrue A.role now a _ hv, ih now]
  | @dropAbsent s a refinedTail orig hAbs _ ih =>
    have hv : visible A.role a = false := by
      simp [visible, hAbs]
    change observe A.role now (.act a :: pathEvents refinedTail) =
      observe A.role now (pathEvents orig)
    rw [observeActFalse A.role now a (pathEvents refinedTail) hv]
    exact ih now
  | @waitExact s mid d refinedTail origTail _ _ ih =>
    exact ih (now + d)
  | @waitSplit s mid t d₁ d refinedTail origTail _ _ _ ih =>
    change observe A.role (now + d₁) (pathEvents refinedTail) =
      observe A.role (now + d) (pathEvents origTail)
    rw [ih (now + d₁)]
    change observe A.role ((now + d₁) + (d - d₁)) (pathEvents origTail) =
      observe A.role (now + d) (pathEvents origTail)
    rw [show (now + d₁) + (d - d₁) = now + d by linarith]
```

#### hasAdmissibleTrace_hideOutputs_iff

The hidden automaton realizes exactly the filtered traces of original time-divergent runs.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedHiding.lean#L97)

```lean
/-- The hidden admissible traces are exactly the original admissible traces
with selected output occurrences removed in each interval. -/
theorem hasAdmissibleTrace_hideOutputs_iff (β : UnitTimedTrace Act) :
    HasAdmissibleTrace (hideOutputs A selected outputs) β ↔
      ∃ α, HasAdmissibleTrace A α ∧
        β = fun n => (α n).filter (fun e => !decide (selected e.1)) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    let original := unhideRun A selected outputs r
    exact ⟨runUnitTrace original hr, ⟨original, hr, rfl⟩,
      runUnitTrace_hideRun A selected outputs original hr hr⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨hideRun A selected outputs r, hr, runUnitTrace_hideRun A selected outputs r hr hr⟩
```

#### observe_hideOutputs

The visible subsequence loses the selected occurrences. Elapsed time and the remaining timestamps are preserved.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedHiding.lean#L44)

```lean
/-- Hiding removes the selected occurrences and preserves the final elapsed time. -/
theorem observe_hideOutputs (now : Real) (es : List (Event Act)) :
    observe (hideOutputs A selected outputs).role now es =
      let obs := observe A.role now es
      (obs.1.filter (fun e => !decide (selected e.1)), obs.2) := by
  induction es generalizing now with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | wait d => exact ih (now + d)
    | act a =>
      rw [observe, observe, ih]
      by_cases hs : selected a
      · simp [hideOutputs, hs, outputs a hs, visible]
      · by_cases hv : visible A.role a = true <;> simp [visible_hideOutputs, hs, hv]
```

#### observe_split_wait

Every discrete occurrence time and the end time stay the same when one delay is split.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimed.lean#L83)

```lean
theorem observe_split_wait (role : Act → Role) (now d e : Real)
    (events : List (Event Act)) :
    observe role now (.wait d :: events) =
      observe role now (.wait e :: .wait (d - e) :: events) := by
  rw [observe_combine_waits]
  rw [show e + (d - e) = d by linarith]
```

#### paste

Each delay must appear in both component runs. A discrete action can be absent on one side, leaving that state unchanged.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimed.lean#L259)

```lean
/-- Given a common schedule, matching component executions paste to a
product execution. A label outside both signatures cannot be inserted. -/
theorem paste {A : Automaton S Act} {B : Automaton T Act}
    (compat : Compatible A B) {s t : S × T} {events : List (Event Act)}
    (labels : ∀ a, Event.act a ∈ events → (product A B compat).role a ≠ .absent)
    (left : Execution A s.1 (project A events) t.1)
    (right : Execution B s.2 (project B events) t.2) :
    Execution (product A B compat) s events t := by
  induction events generalizing s with
  | nil =>
    change Execution A s.1 [] t.1 at left
    change Execution B s.2 [] t.2 at right
    have left_eq : t.1 = s.1 := nil_target left
    have right_eq : t.2 = s.2 := nil_target right
    rw [Prod.ext left_eq right_eq]
    exact .nil _
  | cons event events ih =>
    have valid : LabelPresent (product A B compat).role event := by
      cases event with
      | act a => exact labels a List.mem_cons_self
      | wait d => trivial
    obtain ⟨midL, stepL, tailL⟩ := unproject_head left
    obtain ⟨midR, stepR, tailR⟩ := unproject_head right
    have step : Step (product A B compat) s event (midL, midR) :=
      (product_step_iff compat event).mpr ⟨valid, stepL, stepR⟩
    exact .cons step (ih (fun a ha => labels a (List.mem_cons_of_mem _ ha)) tailL tailR)
```

#### project_left

A finite execution of compatible timed components projects to a valid left-component execution.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimed.lean#L184)

```lean
theorem project_left {A : Automaton S Act} {B : Automaton T Act}
    (compat : Compatible A B) {s t : S × T} {events : List (Event Act)}
    (run : Execution (product A B compat) s events t) :
    Execution A s.1 (project A events) t.1 := by
  induction run with
  | nil => exact .nil _
  | @cons s mid t event events step _ ih =>
    have h := ((product_step_iff compat event).mp step).2.1
    cases event with
    | wait d => exact .cons h ih
    | act a =>
      by_cases ha : A.role a = .absent
      · have eq : mid.1 = s.1 := by simpa [AlignedStep, Participates, ha] using h
        simpa [project, ha, eq] using ih
      · have localStep : A.discrete s.1 a mid.1 := by
          simpa [AlignedStep, Participates, ha] using h
        simpa [project, ha] using (Execution.cons (event := .act a) localStep ih)
```

#### flattenLinked_unitTrace

Concatenating the fragments preserves the ordered observations in every interval. Each fragment adds one unit of elapsed time.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedAdmissible.lean#L1496)

```lean
/-- Flattening preserves every unit-interval observation exactly. -/
theorem flattenLinked_unitTrace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (L : LinkedUnitExecution A) :
    runUnitTrace (flattenLinked L) (flattenLinked_admissible L) = L.trace := by
  funext n
  let r := flattenLinked L
  let len : Nat → Nat := fun k => (L.events k).length
  have hN : ((n + 1 : Nat) : Real) ≤ GeneralTimed.elapsed r.event (cumLen len (n + 1)) := by
    rw [flattenLinked_elapsed_cumLen L (n + 1)]
  rw [runUnitTrace_eq_prefixObsInRange r (flattenLinked_admissible L) n (cumLen len (n + 1)) hN]
  change prefixObsInRange r (n : Real) ((n + 1 : Nat) : Real) (cumLen len n + len n) = L.trace n
  rw [prefixObsInRange_eq_sliceObs r (n : Real) ((n + 1 : Nat) : Real) (cumLen len n) (len n)]
  · exact flattenLinked_seg_obs L n
  · intro j hj entry hentry
    obtain ⟨hp_lt, hp_sum⟩ := locate_spec (linked_len_pos L) j
    let seg := (locate len j).1
    have hseg_lt : seg < n := by
      cases Nat.lt_or_ge seg n with
      | inl h => exact h
      | inr hge =>
        have h1 : cumLen len n ≤ cumLen len seg := cumLen_mono hge
        have h2 : cumLen len seg ≤ cumLen len seg + (locate len j).2 := Nat.le_add_right _ _
        have hcontra : j < j := by
          calc j < cumLen len n := hj
            _ ≤ cumLen len seg := h1
            _ ≤ cumLen len seg + (locate len j).2 := h2
            _ = j := hp_sum
        exact False.elim (Nat.lt_irrefl j hcontra)
    have hmem_slice : entry ∈ sliceObs r (cumLen len seg) (len seg) :=
      sliceObs_mem r (by rw [← hp_sum]; exact Nat.le_add_right _ _)
        (by rw [← hp_sum]; exact Nat.add_lt_add_left hp_lt _) hentry
    rw [flattenLinked_seg_obs L seg] at hmem_slice
    have hstrict := L.strict seg entry hmem_slice
    have hbound : ((seg + 1 : Nat) : Real) ≤ (n : Real) := Nat.cast_le.mpr hseg_lt
    intro hcond
    linarith [hcond.1]
  · intro j hj1 hj2 entry hentry
    have hmem_slice : entry ∈ sliceObs r (cumLen len n) (len n) :=
      sliceObs_mem r hj1 hj2 hentry
    rw [flattenLinked_seg_obs L n] at hmem_slice
    exact ⟨(observe_mem_bounds (L.exec n) (n : Real) hmem_slice).1,
      L.strict n entry hmem_slice⟩
```

#### normalizeRun_trace

The linked fragments reproduce the ordinary run’s visible occurrences in every interval. A cut inside a delay keeps a valid remaining delay to the original endpoint.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedAdmissible.lean#L1253)

```lean
theorem normalizeRun_trace {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (hr : r.Admissible) :
    (normalizeRun r hr).trace = runUnitTrace r hr :=
  normalizeRunPath_trace r hr
```

#### hasAdmissibleTrace_product_iff

A well-formed product observation is realizable exactly when both component projections have admissible executions. The shared trace keeps the order of actions at the same time.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedAdmissible.lean#L1968)

```lean
/-- Full binary compositionality for ordinary admissible `InfiniteRun`s: a unit-interval
timed trace `β` is an admissible timed trace of `product A B compat` if and only if
`β` is well-formed for the product signature and its left and right projections are
admissible timed traces of `A` and `B`, respectively. -/
theorem hasAdmissibleTrace_product_iff {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (β : UnitTimedTrace Act) :
    HasAdmissibleTrace (GeneralTimed.product A B compat) β ↔
      WellFormedUnitTrace (GeneralTimed.product A B compat).role β ∧
      HasAdmissibleTrace A (projectUnitTrace A.role β) ∧
      HasAdmissibleTrace B (projectUnitTrace B.role β) := by
  rw [hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace,
      hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace,
      hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace]
  exact hasLinkedAdmissibleTrace_product_iff compat β
```

#### send_delivered_unique

Follow the sent occurrence through the FIFO queue. Time can pass beyond its deadline only after that occurrence has been removed by a receive.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedFIFO.lean#L520)

```lean
/-- Uniqueness refinement: each send occurrence at index `i` has a unique matching receive
step `j > i` in an admissible run, even when duplicate payloads coexist in the queue. -/
theorem send_delivered_unique {M : Type} {d : Real} (hd : 0 ≤ d)
    (r : InfiniteRun (automaton M d)) (hadm : r.Admissible)
    {i : Nat} {m : M} (hsend : r.event i = .act (.send m)) :
    ∃! j,
      i < j ∧
      Tracked r (sentPacket d r i m) (i + 1) (r.state i).queue j ∧
      r.event j = .act (.receive m) ∧
      elapsed r.event j ≤ elapsed r.event i + d := by
  obtain ⟨j, hj_gt, htrack, hj_ev, _, hj_time⟩ := send_delivered hd r hadm hsend
  refine ⟨j, ⟨hj_gt, htrack, hj_ev, hj_time⟩, ?_⟩
  rintro j' ⟨_, htrack', _, _⟩
  exact htrack'.unique htrack
```

#### hasAdmissibleTrace_family_iff

Paste well-formed unit-interval traces across a compatible finite family, preserving occurrence order and time divergence.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedFamilyPasting.lean#L770)

```lean
/-- Admissible unit-interval timed-trace compositionality for arbitrary finite
compatible families of general timed automata (Lynch, §23.2.3). -/
theorem hasAdmissibleTrace_family_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (β : UnitTimedTrace Act) :
    HasAdmissibleTrace (product A compat) β ↔
      WellFormedUnitTrace (product A compat).role β ∧
      ∀ i, HasAdmissibleTrace (A i) (projectUnitTrace (A i).role β) := by
  constructor
  · intro h
    refine ⟨?_, fun i => hasAdmissibleTrace_project compat i h⟩
    obtain ⟨L, rfl⟩ := (hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace β).mp h
    exact L.trace_wellFormed
  · rintro ⟨hwf, hcomp⟩
    obtain ⟨cover, hcover⟩ := compat.finite
    exact hasAdmissibleTrace_family_of_cover cover.length compat cover (Nat.le_refl _) hcover
      β hwf hcomp
```

#### hasFiniteTrace_family_iff

Paste the projected finite traces at a common nonnegative end time, allowing different subdivisions of elapsed time.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedFamilyPasting.lean#L742)

```lean
/-- Finite timed-trace compositionality for arbitrary finite compatible families of
general timed automata (Lynch, §23.2.3). -/
theorem hasFiniteTrace_family_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (obs : List (Act × Real) × Real) :
    HasFiniteTrace (product A compat) obs ↔
      0 ≤ obs.2 ∧ TimedOrdered obs.1 ∧
      (∀ entry ∈ obs.1, GeneralTimed.visible (product A compat).role entry.1 = true) ∧
      ∀ i, HasFiniteTrace (A i) (projectObservation (A i) obs) := by
  constructor
  · rintro ⟨s, events, t, ⟨hinit, exec⟩, hobs⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hobs]
      exact observe_final_ge exec 0
    · rw [← hobs]
      exact GeneralTimedTrace.observe_timedOrdered exec 0
    · rw [← hobs]
      exact GeneralTimedTrace.observe_all_visible (product A compat).role 0 events
    · intro i
      refine ⟨s i, GeneralTimed.project (A i) events, t i,
        project_finiteRun compat i ⟨hinit, exec⟩, ?_⟩
      exact (observe_project_eq_projectObservation compat i 0 events).trans
        (congrArg (projectObservation (A i)) hobs)
  · rintro ⟨h0, hord, hvis, hcomp⟩
    obtain ⟨cover, hcover⟩ := compat.finite
    exact hasFiniteTrace_family_of_cover cover.length compat cover (Nat.le_refl _) hcover
      obs h0 hord hvis hcomp
```

#### paste_admissible_execution_family

Link finite product paths across unit boundaries. The local cuts preserve the prescribed action occurrences and original wait endpoints.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedFamilyPasting.lean#L1324)

```lean
/-- Admissible execution-level pasting for arbitrary finite compatible families of
general timed automata: given prescribed admissible component runs `r i` and a
well-formed product unit-interval trace `β` whose component projections match
`runUnitTrace (r i) (hr i)`, there exists a single admissible family-product
`InfiniteRun` realizing `β` together with a coherent explicit unit-linked path
decomposition whose per-unit state-bearing slices refine exact `SourceWalk`
normalizations of every `r i` (preserving internal actions and state boundaries). -/
theorem paste_admissible_execution_family {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    (r : (i : ι) → GeneralTimed.InfiniteRun (A i))
    (hr : ∀ i, (r i).Admissible)
    (β : UnitTimedTrace Act)
    (hwf : WellFormedUnitTrace (product A compat).role β)
    (hcomp : ∀ i, projectUnitTrace (A i).role β = runUnitTrace (r i) (hr i)) :
    Nonempty (AdmissibleExecutionPasting compat r β) :=
  ⟨pasteAdmissibleExecutionFamily compat r hr β hwf hcomp⟩
```

#### paste_timed_execution_path_family

Split off one component and assemble the rest recursively. Each component keeps its ordered actions and original wait boundaries.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedFamilyPasting.lean#L1070)

```lean
/-- Finite-family timed execution-path pasting for arbitrary finite compatible families
of general timed automata: given explicit component execution paths between specified
start and terminal states whose observations at common start time `now` match the
component projections of an ordered, product-visible common observation `obs` with
`now ≤ obs.2`, there exists an explicit family-product execution path between the
exact product endpoints with observation `obs` whose pointwise state projection onto
every component `i` refines the prescribed local path `localSteps i`. -/
theorem paste_timed_execution_path_family {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    {s t : (i : ι) → S i}
    {localSteps : (i : ι) → List (GeneralTimed.Event Act × S i)}
    (paths : ∀ i, GeneralTimed.ExecutionPath (A i) (s i) (localSteps i) (t i))
    (now : Real) (obs : List (Act × Real) × Real)
    (hge : now ≤ obs.2)
    (hord : TimedOrdered obs.1)
    (hvis : ∀ entry ∈ obs.1,
      GeneralTimed.visible (product A compat).role entry.1 = true)
    (hcomp : ∀ i, projectObservation (A i) obs =
      GeneralTimed.observe (A i).role now (GeneralTimed.pathEvents (localSteps i))) :
    ∃ steps : List (GeneralTimed.Event Act × ((k : ι) → S k)),
      GeneralTimed.ExecutionPath (product A compat) s steps t ∧
      GeneralTimed.observe (product A compat).role now (GeneralTimed.pathEvents steps) = obs ∧
      ∀ i, GeneralTimed.PathRefines (A i) (s i) (projectPath i steps) (localSteps i) := by
  obtain ⟨cover, hcover⟩ := compat.finite
  exact paste_timed_execution_path_family_of_cover cover.length compat cover
    (Nat.le_refl _) hcover s t localSteps paths now obs hge hord hvis hcomp
```

#### project_admissible_infiniteRun

Project each component of a time-divergent product execution by retaining all delays and the discrete labels in its signature. Each retained occurrence keeps its timestamp.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedFamily.lean#L1043)

```lean
/-- Combined projection theorem bundling the projected admissible run, its structural
certificate, and exact canonical unit-interval trace correspondence. -/
theorem project_admissible_infiniteRun {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible) (i : ι) :
    ∃ (rᵢ : GeneralTimed.InfiniteRun (A i)) (hrᵢ : rᵢ.Admissible),
      Nonempty (InfiniteRunProjection r i rᵢ) ∧
      GeneralTimedAdmissible.runUnitTrace rᵢ hrᵢ =
        GeneralTimedAdmissible.projectUnitTrace (A i).role
          (GeneralTimedAdmissible.runUnitTrace r hr) :=
  ⟨projectInfiniteRun r hr i, projectInfiniteRun_admissible r hr i,
    ⟨projectInfiniteRun_certificate r hr i⟩,
    projectInfiniteRun_runUnitTrace r hr i⟩
```

#### hasFiniteTrace_product_iff

A visible, time-ordered observation belongs to a compatible product exactly when both components realize its projected observation.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedTrace.lean#L879)

```lean
/-- Finite timed-trace composition theorem: an observation is a finite trace of the
compatible product iff its timestamps are nondecreasing, all labels are visible in the
product, and its projections are finite traces of the two components. -/
theorem hasFiniteTrace_product_iff {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B) (obs : List (Act × Real) × Real) :
    HasFiniteTrace (GeneralTimed.product A B compat) obs ↔
      TimedOrdered obs.1 ∧
      (∀ entry ∈ obs.1,
        GeneralTimed.visible (GeneralTimed.product A B compat).role entry.1 = true) ∧
      HasFiniteTrace A (projectObservation A obs) ∧
      HasFiniteTrace B (projectObservation B obs) := by
  constructor
  · rintro ⟨s, events, t, ⟨hinit, run⟩, hobs⟩
    have hproj := project_product_observation compat 0 events
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hobs]
      exact observe_timedOrdered run 0
    · rw [← hobs]
      exact observe_all_visible (GeneralTimed.product A B compat).role 0 events
    · refine ⟨s.1, GeneralTimed.project A events, t.1,
        ⟨hinit.1, GeneralTimed.project_left compat run⟩, ?_⟩
      rw [← hobs]
      exact hproj.1.symm
    · refine ⟨s.2, GeneralTimed.project B events, t.2,
        ⟨hinit.2, GeneralTimed.project_right compat run⟩, ?_⟩
      rw [← hobs]
      exact hproj.2.symm
  · rintro ⟨hord, hvis, ⟨s₁, events₁, t₁, run₁, hobs₁⟩, ⟨s₂, events₂, t₂, run₂, hobs₂⟩⟩
    have hproj₁ : projectTimedTrace A.role obs.1 = (GeneralTimed.observe A.role 0 events₁).1 :=
      (congrArg Prod.fst hobs₁).symm
    have hproj₂ : projectTimedTrace B.role obs.1 = (GeneralTimed.observe B.role 0 events₂).1 :=
      (congrArg Prod.fst hobs₂).symm
    have hfin₁ : (GeneralTimed.observe A.role 0 events₁).2 = obs.2 :=
      by simpa only [projectObservation] using (congrArg Prod.snd hobs₁)
    have hfin₂ : (GeneralTimed.observe B.role 0 events₂).2 = obs.2 :=
      by simpa only [projectObservation] using (congrArg Prod.snd hobs₂)
    have hfin : (GeneralTimed.observe A.role 0 events₁).2 =
        (GeneralTimed.observe B.role 0 events₂).2 :=
      hfin₁.trans hfin₂.symm
    obtain ⟨events, run, hobs⟩ :=
      paste_finite_run compat run₁ run₂ 0 obs.1 hord hvis hproj₁ hproj₂ hfin
    exact ⟨(s₁, s₂), events, (t₁, t₂), run, hobs.trans (Prod.ext rfl hfin₁)⟩
```

#### paste_timed_execution_path

Synchronize the common visible actions while retaining the local state boundaries and internal actions. Split waits where the two local schedules differ.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedTrace.lean#L761)

```lean
/-- Finite execution-level pasting theorem for compatible general timed automata:
given explicit component execution paths between arbitrary endpoints whose visible
occurrences at common start time `now` match the projections of a timestamp-ordered
product-visible trace `tr` and whose final times agree, there exists an explicit
product execution path between the paired endpoints with exact observation
`(tr, (observe A.role now (pathEvents steps₁)).2)` whose pointwise left and right
projections refine the exact two supplied local paths. -/
theorem paste_timed_execution_path {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    {s₁ t₁ : S} {steps₁ : List (Event Act × S)}
    {s₂ t₂ : T} {steps₂ : List (Event Act × T)}
    (path₁ : ExecutionPath A s₁ steps₁ t₁)
    (path₂ : ExecutionPath B s₂ steps₂ t₂)
    (now : Real) (tr : List (Act × Real))
    (hord : GeneralTimedTrace.TimedOrdered tr)
    (hvis : ∀ entry ∈ tr,
      visible (GeneralTimed.product A B compat).role entry.1 = true)
    (hproj₁ : GeneralTimedTrace.projectTimedTrace A.role tr =
      (observe A.role now (pathEvents steps₁)).1)
    (hproj₂ : GeneralTimedTrace.projectTimedTrace B.role tr =
      (observe B.role now (pathEvents steps₂)).1)
    (hfin : (observe A.role now (pathEvents steps₁)).2 =
      (observe B.role now (pathEvents steps₂)).2) :
    ∃ steps : List (Event Act × (S × T)),
      ExecutionPath (GeneralTimed.product A B compat) (s₁, s₂) steps (t₁, t₂) ∧
      observe (GeneralTimed.product A B compat).role now (pathEvents steps) =
        (tr, (observe A.role now (pathEvents steps₁)).2) ∧
      PathRefines A s₁ (projectPathLeft steps) steps₁ ∧
      PathRefines B s₂ (projectPathRight steps) steps₂ :=
  paste_timed_execution_path_aux compat
    ((pathEvents steps₁).length + (pathEvents steps₂).length)
    steps₁ steps₂ (le_refl _) path₁ path₂ now tr hord hvis hproj₁ hproj₂ hfin
```

#### paste_timed_observation

Align the delays while preserving component endpoints, the exact visible occurrence order, and the common final time.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedTrace.lean#L825)

```lean
/-- Finite timed-trace pasting for compatible general timed automata: given actual
component executions between arbitrary endpoints whose visible occurrences at common
start time `now` match the projections of a timestamp-ordered product-visible trace `tr`
and whose final times agree, there exists an actual product execution between the paired
endpoints with exact observation `(tr, (observe A.role now events₁).2)`. -/
theorem paste_timed_observation {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (compat : GeneralTimed.Compatible A B)
    {s₁ t₁ : S} {events₁ : List (GeneralTimed.Event Act)}
    {s₂ t₂ : T} {events₂ : List (GeneralTimed.Event Act)}
    (run₁ : GeneralTimed.Execution A s₁ events₁ t₁)
    (run₂ : GeneralTimed.Execution B s₂ events₂ t₂)
    (now : Real) (tr : List (Act × Real))
    (hord : TimedOrdered tr)
    (hvis : ∀ entry ∈ tr,
      GeneralTimed.visible (GeneralTimed.product A B compat).role entry.1 = true)
    (hproj₁ : projectTimedTrace A.role tr = (GeneralTimed.observe A.role now events₁).1)
    (hproj₂ : projectTimedTrace B.role tr = (GeneralTimed.observe B.role now events₂).1)
    (hfin : (GeneralTimed.observe A.role now events₁).2 =
      (GeneralTimed.observe B.role now events₂).2) :
    ∃ events,
      GeneralTimed.Execution (GeneralTimed.product A B compat) (s₁, s₂) events (t₁, t₂) ∧
      GeneralTimed.observe (GeneralTimed.product A B compat).role now events =
        (tr, (GeneralTimed.observe A.role now events₁).2) := by
  obtain ⟨steps₁, rfl, path₁⟩ := GeneralTimed.ExecutionPath.ofExecution run₁
  obtain ⟨steps₂, rfl, path₂⟩ := GeneralTimed.ExecutionPath.ofExecution run₂
  obtain ⟨steps, path, obs, _, _⟩ :=
    paste_timed_execution_path compat path₁ path₂ now tr hord hvis hproj₁ hproj₂ hfin
  exact ⟨GeneralTimed.pathEvents steps, path.toExecution, obs⟩
```

#### no_admissible_run

Each send updates the deadline to the midpoint between the current time and 1. Each wait stays at or before that deadline, so elapsed time is bounded even when the sender acts infinitely often.

[Lean source](../DistributedAlgorithms/IOA/GeneralTimedZeno.lean#L164)

```lean
/-- Because elapsed time never reaches `1`, no infinite run of `zenoSender` is
admissible. -/
theorem no_admissible_run (r : InfiniteRun zenoSender) : ¬ r.Admissible := by
  intro hadm
  obtain ⟨k, hk⟩ := hadm 1
  linarith [elapsed_lt_one r k]
```

#### infiniteRun

Induction uses the timed steps with their task episode bounds and start-time updates.

[Lean source](../DistributedAlgorithms/IOA/TimedInvariant.lean#L96)

```lean
/-- Preservation at every index of an infinite MMT run (including admissible runs),
via its finite prefix run. -/
theorem InductiveInvariant.infiniteRun {State Action : Type} {n : Nat}
    {M : Automaton State Action n} {Inv : Config State n → Prop}
    (hinv : InductiveInvariant M Inv)
    (r : InfiniteRun M) (k : Nat) : Inv (r.cfg k) :=
  hinv.finiteRun (r.prefix_finiteRun k)
```

#### eventually_fires_of_continuously_enabled

If the task never acts, its episode start remains fixed. Unbounded elapsed time eventually crosses the finite deadline.

[Lean source](../DistributedAlgorithms/IOA/MMT.lean#L541)

```lean
/-- Derived liveness for MMT automata: on a time-divergent infinite run, any task with
a finite upper bound that remains continuously enabled from `k₀` onward must eventually fire. -/
theorem InfiniteRun.eventually_fires_of_continuously_enabled {State Action : Type} {n : Nat}
    {M : Automaton State Action n} (r : InfiniteRun M)
    (hadm : r.Admissible)
    (c : Fin n) (u : Real) (hupper : M.upper c = some u)
    (k₀ : Nat) (hcont : ∀ k, k₀ ≤ k → taskEnabled M (r.cfg k).state c) :
    ∃ k, k₀ ≤ k ∧ M.task (r.event k).action = some c := by
  apply Classical.byContradiction
  intro hnone
  have hno : ∀ k, k₀ ≤ k → M.task (r.event k).action ≠ some c :=
    fun k hk hfire => hnone ⟨k, hk, hfire⟩
  cases hadm ((r.cfg k₀).start c + u) with
  | intro m hm =>
    let j : Nat := k₀ + m
    have hkj : k₀ ≤ j := Nat.le_add_right k₀ m
    have hmj : m ≤ j + 1 := Nat.le_succ_of_le (Nat.le_add_left m k₀)
    have hpersist : (r.cfg j).start c = (r.cfg k₀).start c :=
      r.start_persist c hkj
        (fun i hi _ => hcont i hi)
        (fun i hi _ => hno i hi)
    have hstep := r.step_ok j
    have hub : (r.event j).time ≤ (r.cfg j).start c + u :=
      hstep.upper_bound c u (hcont j hkj) hupper
    have hub' : (r.event j).time ≤ (r.cfg k₀).start c + u := by
      rw [← hpersist]
      exact hub
    have htime : (r.cfg k₀).start c + u < (r.event j).time := by
      rw [← hstep.time_eq]
      exact lt_of_lt_of_le hm (r.time_mono hmj)
    exact lt_irrefl _ (lt_of_lt_of_le htime hub')
```

#### Step

A discrete action carries its occurrence time. Each task enabled in the source configuration must still be within its upper bound at that time.

[Lean source](../DistributedAlgorithms/IOA/MMT.lean#L114)

```lean
/-- Single timed transition predicate for an MMT automaton. -/
structure Step {State Action : Type} {n : Nat}
    (M : Automaton State Action n)
    (cfg : Config State n) (e : TimedAction Action) (cfg' : Config State n) : Prop where
  base_step : M.base.step cfg.state e.action cfg'.state
  time_ge : cfg.time ≤ e.time
  time_eq : cfg'.time = e.time
  lower_bound : ∀ c, M.task e.action = some c → cfg.start c + M.lower c ≤ e.time
  upper_bound : ∀ c u, taskEnabled M cfg.state c → M.upper c = some u →
    e.time ≤ cfg.start c + u
  start_reset : ∀ c, taskEnabled M cfg'.state c →
    (¬ taskEnabled M cfg.state c ∨ M.task e.action = some c) →
    cfg'.start c = e.time
  start_preserve : ∀ c, taskEnabled M cfg.state c → taskEnabled M cfg'.state c →
    M.task e.action ≠ some c →
    cfg'.start c = cfg.start c
```

#### finiteAdmissible_progress_no_receive

While the receiver is active, either decrement or timeout has a finite deadline.

[Lean source](../DistributedAlgorithms/IOA/MMTTimeout.lean#L739)

```lean
/-- Progress for finite admissible runs without a receipt: the run ends in `⟨0, .done⟩`
and contains a `timeout` event occurring in `[k * lo, k * hi + u]`. -/
theorem finiteAdmissible_progress_no_receive {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hadm : MMT.FiniteAdmissible (automaton Msg p) cfg es cfg')
    (hno : ∀ e ∈ es, ¬ isReceive e.action) :
    cfg'.state = ⟨0, .done⟩ ∧
    ∃ e ∈ es, e.action = .timeout ∧
      (↑p.k : Real) * p.lo ≤ e.time ∧ e.time ≤ (↑p.k : Real) * p.hi + p.u := by
  cases finiteAdmissible_has_timeout_or_receive hadm with
  | inr hrec =>
    cases hrec with
    | intro e he => exact False.elim (hno e he.1 he.2)
  | inl hto =>
    cases hto with
    | intro e he =>
      cases list_split_of_mem he.1 with
      | intro pre hpre =>
        cases hpre with
        | intro suf hsuf =>
          have hrun' : MMT.FiniteRun (automaton Msg p) cfg (pre ++ e :: suf) cfg' := by
            rw [← hsuf]
            exact hadm.1
          have ⟨hwin, _, _, _, hfin⟩ := timeout_bounds_and_prefix hrun' he.2
          exact ⟨hfin, e, he.1, he.2, hwin.1, hwin.2⟩
```

#### infiniteRun_timeout_of_no_receive_before_deadline

Any receipt that interrupts the countdown must respect the current task deadline. If all receipts arrive later than the final deadline, the countdown and timeout have already run.

[Lean source](../DistributedAlgorithms/IOA/MMTTimeout.lean#L909)

```lean
/-- Real-time liveness on infinite runs (non-vacuous when receipts arrive after the
deadline): if every receipt occurs strictly after `k * hi + u`, then `timeout` must
occur at step `k` within `[k * lo, k * hi + u]`. -/
theorem infiniteRun_timeout_of_no_receive_before_deadline {Msg : Type} {p : Params}
    (r : MMT.InfiniteRun (automaton Msg p))
    (hlate : ∀ i, isReceive (r.event i).action → (↑p.k : Real) * p.hi + p.u < (r.event i).time) :
    (r.event p.k).action = .timeout ∧
    ((↑p.k : Real) * p.lo ≤ (r.event p.k).time ∧ (r.event p.k).time ≤ (↑p.k : Real) * p.hi + p.u) ∧
    (∀ i, i < p.k → (r.event i).action = .decrement) ∧
    (∀ i, p.k < i → isReceive (r.event i).action) := by
  have hno_prefix : ∀ n : Nat, n ≤ p.k + 1 → ∀ i, i < n → ¬ isReceive (r.event i).action := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      cases hi
    | succ n ih =>
      intro hn i hi
      have hn_le : n ≤ p.k := Nat.le_of_succ_le_succ hn
      have hprev : ∀ j, j < n → ¬ isReceive (r.event j).action :=
        ih (Nat.le_of_succ_le hn)
      have hi_le : i ≤ n := Nat.le_of_succ_le_succ hi
      cases Nat.lt_or_eq_of_le hi_le with
      | inl hlt => exact hprev i hlt
      | inr heq =>
        rw [heq]
        intro hrec
        have hst : (r.cfg n).state = ⟨p.k - n, .active⟩ :=
          infiniteRun_active_of_no_receive_lt r n hn_le hprev
        have hact : (r.cfg n).state.status = .active := by rw [hst]
        have hcnt : (r.cfg n).state.count = p.k - n := by rw [hst]
        have ⟨_, _, hub_cfg, hdec_start, hto_start⟩ :=
          activeInv_finiteRun (r.prefix_finiteRun n) hact
        rw [hcnt, nat_sub_sub_self hn_le] at hub_cfg
        have hrole : (automaton Msg p).base.role (r.event n).action = .input :=
          role_eq_input_of_isReceive hrec
        have hgt : (↑p.k : Real) * p.hi + p.u < (r.event n).time := hlate n hrec
        cases Nat.lt_or_eq_of_le hn_le with
        | inl hn_lt =>
          have hpos : 0 < (r.cfg n).state.count := by
            rw [hcnt, nat_sub_eq_sub_succ_add_one hn_lt]
            exact Nat.succ_pos _
          have hen : MMT.taskEnabled (automaton Msg p) (r.cfg n).state decTask :=
            (taskEnabled_dec_iff Msg p (r.cfg n).state).mpr ⟨hact, hpos⟩
          have hub_ev : (r.event n).time ≤ (r.cfg n).start decTask + p.hi :=
            (r.step_ok n).upper_bound_on_input hrole hen rfl
          rw [hdec_start hpos] at hub_ev
          have hub1 : (r.event n).time ≤ (↑(n + 1) : Real) * p.hi :=
            by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              exact le_trans hub_ev (add_le_add hub_cfg (le_refl p.hi))
          have hhi_nonneg : 0 ≤ p.hi :=
            le_trans (le_of_lt p.lo_pos) p.lo_le_hi
          have hub2 : (↑(n + 1) : Real) * p.hi ≤ (↑p.k : Real) * p.hi :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_lt) hhi_nonneg
          have hub3 : (↑p.k : Real) * p.hi ≤ (↑p.k : Real) * p.hi + p.u := by
            have h0 := add_le_add (le_refl ((↑p.k : Real) * p.hi)) (le_of_lt p.u_pos)
            rw [add_zero] at h0
            exact h0
          exact lt_irrefl _ (lt_of_lt_of_le hgt (le_trans hub1 (le_trans hub2 hub3)))
        | inr hn_eq =>
          have hzero : (r.cfg n).state.count = 0 := by
            rw [hcnt, hn_eq, Nat.sub_self]
          have hen : MMT.taskEnabled (automaton Msg p) (r.cfg n).state timeoutTask :=
            (taskEnabled_timeout_iff Msg p (r.cfg n).state).mpr ⟨hact, hzero⟩
          have hub_ev : (r.event n).time ≤ (r.cfg n).start timeoutTask + p.u :=
            (r.step_ok n).upper_bound_on_input hrole hen rfl
          rw [hto_start hzero] at hub_ev
          have hub_cfg' : (r.cfg n).time ≤ (↑p.k : Real) * p.hi := by
            rw [← hn_eq]
            exact hub_cfg
          have hub1 : (r.event n).time ≤ (↑p.k : Real) * p.hi + p.u :=
            le_trans hub_ev (add_le_add hub_cfg' (le_refl p.u))
          exact lt_irrefl _ (lt_of_lt_of_le hgt hub1)
  exact infiniteRun_timeout_of_no_early_receive r
    (fun i hi => hno_prefix (p.k + 1) (Nat.le_refl _) i (Nat.succ_le_succ hi))
```

#### timeout_bounds_and_prefix

Each decrement resets its task clock while the counter is positive. At zero, the timeout task starts its own interval.

[Lean source](../DistributedAlgorithms/IOA/MMTTimeout.lean#L633)

```lean
/-- Exact characterization of any `timeout` event in a finite timed run:
it occurs in `[k * lo, k * hi + u]`, its prefix consists of exactly `k` decrements
(so no receipt or timeout precedes it), every subsequent event is a receipt (so
timeout occurs at most once), and the run ends in `⟨0, .done⟩`. -/
theorem timeout_bounds_and_prefix {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2}
    {pre suf : List (MMT.TimedAction (Action Msg))}
    {e : MMT.TimedAction (Action Msg)}
    (hrun : MMT.FiniteRun (automaton Msg p) cfg (pre ++ e :: suf) cfg')
    (he : e.action = .timeout) :
    ((↑p.k : Real) * p.lo ≤ e.time ∧ e.time ≤ (↑p.k : Real) * p.hi + p.u) ∧
    (∀ x ∈ pre, x.action = .decrement) ∧
    pre.length = p.k ∧
    (∀ x ∈ suf, isReceive x.action) ∧
    cfg'.state = ⟨0, .done⟩ := by
  cases timedExecution_split_append hrun.2 with
  | intro cfg₁ hsplit =>
    have hpre := hsplit.1
    have htail := hsplit.2
    cases htail with
    | @cons _ cfg₂ _ _ _ hstep hsuf =>
      have ⟨hs₁, hs₂⟩ := trans_of_timeout hstep.base_step he
      have hact₁ : cfg₁.state.status = .active := by rw [hs₁]
      have hcnt₁ : cfg₁.state.count = 0 := by rw [hs₁]
      have ⟨_, hall_pre, hlen⟩ := exec_to_active hpre hact₁
      have hpre_len : pre.length = p.k := by
        rw [hrun.1.1, hcnt₁, Nat.zero_add] at hlen
        exact hlen.symm
      have ⟨_, hlb₁, hub₁, _, hto_start⟩ := activeInv_finiteRun ⟨hrun.1, hpre⟩ hact₁
      rw [hcnt₁, Nat.sub_zero] at hlb₁ hub₁
      have hstart : cfg₁.start timeoutTask = cfg₁.time := hto_start hcnt₁
      have hlb : (↑p.k : Real) * p.lo ≤ e.time := le_trans hlb₁ hstep.time_ge
      have htask : (automaton Msg p).task e.action = some timeoutTask := by
        rw [he]
        rfl
      have hstep_ub : e.time ≤ cfg₁.start timeoutTask + p.u :=
        hstep.upper_bound_self htask rfl
      rw [hstart] at hstep_ub
      have hub : e.time ≤ (↑p.k : Real) * p.hi + p.u :=
        le_trans hstep_ub (add_le_add hub₁ (le_refl p.u))
      have hd₂ : cfg₂.state.status = .done := by rw [hs₂]
      have ⟨hfin, hall_suf⟩ := exec_done_preserves hsuf hd₂
      exact ⟨⟨hlb, hub⟩, hall_pre, hpre_len, hall_suf, Eq.trans hfin hs₂⟩
```

#### finiteAdmissible_iff

Every component must reach a state with no enabled task subject to a finite upper bound.

[Lean source](../DistributedAlgorithms/IOA/MMTComposition.lean#L1226)

```lean
/-- Exact finite admissibility correspondence (combining initial, execution, and
terminal finite-task equivalence). -/
theorem finiteAdmissible_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg cfg' : Config (S × T) (n + m)) (es : List (TimedAction Act)) :
    FiniteAdmissible (product A B compat) cfg es cfg' ↔
      (∀ e ∈ es, IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent) ∧
      AlignedFiniteAdmissible A cfg.projLeft es cfg'.projLeft ∧
      AlignedFiniteAdmissible B cfg.projRight es cfg'.projRight := by
  unfold FiniteAdmissible AlignedFiniteAdmissible
  rw [finiteRun_iff, not_hasEnabledFiniteTask_iff]
  constructor
  · intro h
    exact ⟨h.1.1, ⟨h.1.2.1, h.2.1⟩, ⟨h.1.2.2, h.2.2⟩⟩
  · intro h
    exact ⟨⟨h.1, h.2.1.1, h.2.2.1⟩, h.2.1.2, h.2.2.2⟩
```

#### step_iff

Each participant takes its own action. Any component outside the action’s signature waits until the same time and must still meet its deadline.

[Lean source](../DistributedAlgorithms/IOA/MMTComposition.lean#L839)

```lean
/-- Exact single-step projection and pasting for the binary MMT product:
a product `Step` holds iff the action belongs to at least one component's signature
and each component satisfies `Step` when the action is in its signature or `IdleStep`
when the action is absent. -/
theorem step_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg cfg' : Config (S × T) (n + m)) (e : TimedAction Act) :
    Step (product A B compat) cfg e cfg' ↔
      IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent ∧
      ParticipatesTimed A cfg.projLeft e cfg'.projLeft ∧
      ParticipatesTimed B cfg.projRight e cfg'.projRight := by
  constructor
  · intro h
    have hcomb : IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent :=
      h.base_step.1
    refine ⟨hcomb, ?_, ?_⟩
    · by_cases ha : A.base.role e.action = .absent
      · apply ParticipatesTimed.of_idle ha
        have hst : cfg'.state.1 = cfg.state.1 := by
          simpa [product, IOA.product, IOA.Participates, ha] using h.base_step.2.1
        refine ⟨hst, h.time_ge, h.time_eq, ?_, ?_⟩
        · intro c u hen hu
          have henP := (taskEnabled_left_iff A B compat cfg.state c).mpr hen
          have huP : (product A B compat).upper (Fin.castAdd m c) = some u := by
            rw [product_upper_left]; exact hu
          exact h.upper_bound (Fin.castAdd m c) u henP huP
        · intro c hen
          have hen' : taskEnabled A cfg'.state.1 c := by rw [hst]; exact hen
          have henP := (taskEnabled_left_iff A B compat cfg.state c).mpr hen
          have henP' := (taskEnabled_left_iff A B compat cfg'.state c).mpr hen'
          have hne : (product A B compat).task e.action ≠ some (Fin.castAdd m c) := by
            intro htask
            have hAtask := (productTask_eq_castAdd_iff A B e.action c).mp htask
            have hnone := task_none_of_absent A ha
            rw [hAtask] at hnone
            cases hnone
          exact h.start_preserve (Fin.castAdd m c) henP henP' hne
      · unfold ParticipatesTimed
        rw [ite_eq_right ha]
        have hst : A.base.step cfg.state.1 e.action cfg'.state.1 := by
          simpa [product, IOA.product, IOA.Participates, ha] using h.base_step.2.1
        refine ⟨hst, h.time_ge, h.time_eq, ?_, ?_, ?_, ?_⟩
        · intro c hAtask
          have htask := (productTask_eq_castAdd_iff A B e.action c).mpr hAtask
          have hlb := h.lower_bound (Fin.castAdd m c) htask
          rw [product_lower_left] at hlb
          exact hlb
        · intro c u hen hu
          have henP := (taskEnabled_left_iff A B compat cfg.state c).mpr hen
          have huP : (product A B compat).upper (Fin.castAdd m c) = some u := by
            rw [product_upper_left]; exact hu
          exact h.upper_bound (Fin.castAdd m c) u henP huP
        · intro c hen' hdisj
          have henP' := (taskEnabled_left_iff A B compat cfg'.state c).mpr hen'
          have hdisjP : ¬ taskEnabled (product A B compat) cfg.state (Fin.castAdd m c) ∨
              (product A B compat).task e.action = some (Fin.castAdd m c) := by
            cases hdisj with
            | inl hnot =>
              exact Or.inl (fun henP => hnot ((taskEnabled_left_iff A B compat cfg.state c).mp henP))
            | inr hAtask =>
              exact Or.inr ((productTask_eq_castAdd_iff A B e.action c).mpr hAtask)
          exact h.start_reset (Fin.castAdd m c) henP' hdisjP
        · intro c hen hen' hne
          have henP := (taskEnabled_left_iff A B compat cfg.state c).mpr hen
          have henP' := (taskEnabled_left_iff A B compat cfg'.state c).mpr hen'
          have hneP : (product A B compat).task e.action ≠ some (Fin.castAdd m c) :=
            fun htask => hne ((productTask_eq_castAdd_iff A B e.action c).mp htask)
          exact h.start_preserve (Fin.castAdd m c) henP henP' hneP
    · by_cases hb : B.base.role e.action = .absent
      · apply ParticipatesTimed.of_idle hb
        have hst : cfg'.state.2 = cfg.state.2 := by
          simpa [product, IOA.product, IOA.Participates, hb] using h.base_step.2.2
        refine ⟨hst, h.time_ge, h.time_eq, ?_, ?_⟩
        · intro d u hen hu
          have henP := (taskEnabled_right_iff A B compat cfg.state d).mpr hen
          have huP : (product A B compat).upper (Fin.natAdd n d) = some u := by
            rw [product_upper_right]; exact hu
          exact h.upper_bound (Fin.natAdd n d) u henP huP
        · intro d hen
          have hen' : taskEnabled B cfg'.state.2 d := by rw [hst]; exact hen
          have henP := (taskEnabled_right_iff A B compat cfg.state d).mpr hen
          have henP' := (taskEnabled_right_iff A B compat cfg'.state d).mpr hen'
          have hne : (product A B compat).task e.action ≠ some (Fin.natAdd n d) := by
            intro htask
            have hBtask := (productTask_eq_natAdd_iff compat e.action d).mp htask
            have hnone := task_none_of_absent B hb
            rw [hBtask] at hnone
            cases hnone
          exact h.start_preserve (Fin.natAdd n d) henP henP' hne
      · unfold ParticipatesTimed
        rw [ite_eq_right hb]
        have hst : B.base.step cfg.state.2 e.action cfg'.state.2 := by
          simpa [product, IOA.product, IOA.Participates, hb] using h.base_step.2.2
        refine ⟨hst, h.time_ge, h.time_eq, ?_, ?_, ?_, ?_⟩
        · intro d hBtask
          have htask := (productTask_eq_natAdd_iff compat e.action d).mpr hBtask
          have hlb := h.lower_bound (Fin.natAdd n d) htask
          rw [product_lower_right] at hlb
          exact hlb
        · intro d u hen hu
          have henP := (taskEnabled_right_iff A B compat cfg.state d).mpr hen
          have huP : (product A B compat).upper (Fin.natAdd n d) = some u := by
            rw [product_upper_right]; exact hu
          exact h.upper_bound (Fin.natAdd n d) u henP huP
        · intro d hen' hdisj
          have henP' := (taskEnabled_right_iff A B compat cfg'.state d).mpr hen'
          have hdisjP : ¬ taskEnabled (product A B compat) cfg.state (Fin.natAdd n d) ∨
              (product A B compat).task e.action = some (Fin.natAdd n d) := by
            cases hdisj with
            | inl hnot =>
              exact Or.inl (fun henP => hnot ((taskEnabled_right_iff A B compat cfg.state d).mp henP))
            | inr hBtask =>
              exact Or.inr ((productTask_eq_natAdd_iff compat e.action d).mpr hBtask)
          exact h.start_reset (Fin.natAdd n d) henP' hdisjP
        · intro d hen hen' hne
          have henP := (taskEnabled_right_iff A B compat cfg.state d).mpr hen
          have henP' := (taskEnabled_right_iff A B compat cfg'.state d).mpr hen'
          have hneP : (product A B compat).task e.action ≠ some (Fin.natAdd n d) :=
            fun htask => hne ((productTask_eq_natAdd_iff compat e.action d).mp htask)
          exact h.start_preserve (Fin.natAdd n d) henP henP' hneP
  · intro h
    obtain ⟨hcomb, hA, hB⟩ := h
    refine ⟨⟨hcomb, hA.untimed, hB.untimed⟩, hA.time_ge, hA.time_eq, ?_, ?_, ?_, ?_⟩
    · intro k htask
      revert htask
      induction k using Fin.addCases with
      | left c =>
        intro htask
        have hAtask := (productTask_eq_castAdd_iff A B e.action c).mp htask
        have hAne := role_ne_absent_of_task A hAtask
        rw [product_lower_left]
        exact (hA.step_of_ne_absent hAne).lower_bound c hAtask
      | right d =>
        intro htask
        have hBtask := (productTask_eq_natAdd_iff compat e.action d).mp htask
        have hBne := role_ne_absent_of_task B hBtask
        rw [product_lower_right]
        exact (hB.step_of_ne_absent hBne).lower_bound d hBtask
    · intro k u hen hu
      revert hen hu
      induction k using Fin.addCases with
      | left c =>
        intro hen hu
        have henA := (taskEnabled_left_iff A B compat cfg.state c).mp hen
        rw [product_upper_left] at hu
        exact hA.upper_bound c u henA hu
      | right d =>
        intro hen hu
        have henB := (taskEnabled_right_iff A B compat cfg.state d).mp hen
        rw [product_upper_right] at hu
        exact hB.upper_bound d u henB hu
    · intro k hen' hdisj
      revert hen' hdisj
      induction k using Fin.addCases with
      | left c =>
        intro hen' hdisj
        have henA' := (taskEnabled_left_iff A B compat cfg'.state c).mp hen'
        have hdisjA : ¬ taskEnabled A cfg.state.1 c ∨ A.task e.action = some c := by
          cases hdisj with
          | inl hnot =>
            exact Or.inl (fun henA => hnot ((taskEnabled_left_iff A B compat cfg.state c).mpr henA))
          | inr htask =>
            exact Or.inr ((productTask_eq_castAdd_iff A B e.action c).mp htask)
        exact hA.start_reset c henA' hdisjA
      | right d =>
        intro hen' hdisj
        have henB' := (taskEnabled_right_iff A B compat cfg'.state d).mp hen'
        have hdisjB : ¬ taskEnabled B cfg.state.2 d ∨ B.task e.action = some d := by
          cases hdisj with
          | inl hnot =>
            exact Or.inl (fun henB => hnot ((taskEnabled_right_iff A B compat cfg.state d).mpr henB))
          | inr htask =>
            exact Or.inr ((productTask_eq_natAdd_iff compat e.action d).mp htask)
        exact hB.start_reset d henB' hdisjB
    · intro k hen hen' hne
      revert hen hen' hne
      induction k using Fin.addCases with
      | left c =>
        intro hen hen' hne
        have henA := (taskEnabled_left_iff A B compat cfg.state c).mp hen
        have henA' := (taskEnabled_left_iff A B compat cfg'.state c).mp hen'
        have hneA : A.task e.action ≠ some c :=
          fun hAtask => hne ((productTask_eq_castAdd_iff A B e.action c).mpr hAtask)
        exact hA.start_preserve c henA henA' hneA
      | right d =>
        intro hen hen' hne
        have henB := (taskEnabled_right_iff A B compat cfg.state d).mp hen
        have henB' := (taskEnabled_right_iff A B compat cfg'.state d).mp hen'
        have hneB : B.task e.action ≠ some d :=
          fun hBtask => hne ((productTask_eq_natAdd_iff compat e.action d).mpr hBtask)
        exact hB.start_preserve d henB henB' hneB
```

#### timedExecution_iff

A product execution corresponds exactly to component executions aligned on the same schedule. A component’s local event sequence drops the actions outside its signature.

[Lean source](../DistributedAlgorithms/IOA/MMTComposition.lean#L1169)

```lean
/-- Exact finite execution correspondence for the binary MMT product on a shared
timed action schedule. -/
theorem timedExecution_iff {S T Act : Type} {n m : Nat}
    (A : Automaton S Act n) (B : Automaton T Act m) (compat : Compatible A B)
    (cfg cfg' : Config (S × T) (n + m)) (es : List (TimedAction Act)) :
    TimedExecution (product A B compat) cfg es cfg' ↔
      (∀ e ∈ es, IOA.combinedRole (A.base.role e.action) (B.base.role e.action) ≠ .absent) ∧
      AlignedExecution A cfg.projLeft es cfg'.projLeft ∧
      AlignedExecution B cfg.projRight es cfg'.projRight := by
  constructor
  · intro h
    induction h with
    | nil cfg =>
      exact ⟨(fun _ hx => False.elim (List.not_mem_nil hx)), AlignedExecution.nil _, AlignedExecution.nil _⟩
    | @cons cfg cfg₁ cfg₂ e es hstep hrest ih =>
      have hparts := (step_iff A B compat cfg cfg₁ e).mp hstep
      refine ⟨?_, AlignedExecution.cons hparts.2.1 ih.2.1, AlignedExecution.cons hparts.2.2 ih.2.2⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl heq => rw [heq]; exact hparts.1
      | inr hmem => exact ih.1 x hmem
  · intro h
    obtain ⟨hsig, hA, hB⟩ := h
    have hp := AlignedExecution.pair compat (rfl : cfg.projLeft.time = cfg.projRight.time) hsig hA hB
    rw [Config.pair_proj, Config.pair_proj] at hp
    exact hp
```

#### timedTrace_hideOutputs

Filtering selected outputs preserves the time of each remaining observation.

[Lean source](../DistributedAlgorithms/IOA/MMTHiding.lean#L63)

```lean
/-- Hiding erases only the selected occurrences and preserves every retained occurrence time. -/
theorem timedTrace_hideOutputs (es : List (TimedAction A)) :
    timedTrace (hideOutputs M selected outputs) es =
      (timedTrace M es).filter (fun e => !decide (selected e.action)) := by
  simp only [timedTrace, List.filter_filter]
  apply List.filter_congr
  intro e _
  change IOA.external (IOA.hideOutputs M.base selected outputs) e.action = _
  unfold IOA.external
  rw [IOA.hideOutputs_role]
  by_cases h : selected e.action <;> simp [h]
```

#### hasAdmissibleTrace_product_iff

Split a realized product trace or build a product witness from compatible component observations. The witnesses cover finite stopping and infinite time divergence.

[Lean source](../DistributedAlgorithms/IOA/MMTAdmissibleTrace.lean#L592)

```lean
/-- Admissible timed trace composition (projection and pasting) for binary MMT
composition: a unit-interval trace `β` is an admissible timed trace of
`MMT.product A B compat` iff it is well-formed for the product signature and its
component projections are admissible timed traces of `A` and `B`. -/
theorem hasAdmissibleTrace_product_iff {S T Act : Type} {n m : Nat}
    {A : MMT.Automaton S Act n} {B : MMT.Automaton T Act m}
    (compat : MMT.Compatible A B)
    (β : GeneralTimedAdmissible.UnitTimedTrace Act) :
    HasAdmissibleTrace (MMT.product A B compat) β ↔
      GeneralTimedAdmissible.WellFormedUnitTrace (MMT.product A B compat).base.role β ∧
      HasAdmissibleTrace A (GeneralTimedAdmissible.projectUnitTrace A.base.role β) ∧
      HasAdmissibleTrace B (GeneralTimedAdmissible.projectUnitTrace B.base.role β) := by
  rw [hasAdmissibleTrace_iff_gta (MMT.product A B compat) β,
      gta_hasAdmissibleTrace_product_iff compat β,
      GeneralTimedAdmissible.hasAdmissibleTrace_product_iff
        (MMTGeneralTimed.compatible_toGeneralTimed compat) β,
      ← MMTGeneralTimed.product_role_eq A B compat,
      ← hasAdmissibleTrace_iff_gta A,
      ← hasAdmissibleTrace_iff_gta B]
  rfl
```

#### finiteAdmissible_head_deadline

A run cannot end admissibly with a message queued. The first receive in the suffix must remove the original head within its current deadline.

[Lean source](../DistributedAlgorithms/IOA/MMTFIFO.lean#L431)

```lean
/-- Corollary for a `FiniteAdmissible` run decomposed at an intermediate configuration
whose queue starts with `m`. -/
theorem finiteAdmissible_head_deadline {M : Type} {d : Real} {hd : 0 < d}
    {cfg₀ cfg cfg' : MMT.Config (List M) 1}
    {es₀ es : List (MMT.TimedAction (Port × M))}
    (hadm : MMT.FiniteAdmissible (channel M d hd) cfg₀ (es₀ ++ es) cfg')
    (hpre : MMT.TimedExecution (channel M d hd) cfg₀ es₀ cfg)
    (hsuf : MMT.TimedExecution (channel M d hd) cfg es cfg')
    {m : M} {q : List M} (hhead : cfg.state = m :: q) :
    ∃ pre e suf,
      es = pre ++ e :: suf ∧
      e ∈ es ∧
      (∀ a ∈ pre, a.action.1 ≠ .receive) ∧
      e.action = (.receive, m) ∧
      e.time ≤ cfg.start 0 + d ∧
      e.time ≤ cfg.time + d :=
  reachable_timedExecution_head_deadline ⟨hadm.1.1, hpre⟩ hsuf hadm.2 hhead
```

#### infinite_head_deadline

On a time-divergent run, a pending head keeps the receive task enabled. Until the first receive, sends preserve the head and its deadline.

[Lean source](../DistributedAlgorithms/IOA/MMTFIFO.lean#L307)

```lean
/-- Infinite-run head deadline theorem: on every admissible infinite run and index `i`
whose queue starts with `m`, there is a first receive `j ≥ i`, with no receive in
`[i, j)`, delivering that head occurrence `m` at time `≤ (r.cfg i).start 0 + d`
(and hence `≤ (r.cfg i).time + d` by the existing start-time invariant). -/
theorem infinite_head_deadline {M : Type} {d : Real} {hd : 0 < d}
    (r : MMT.InfiniteRun (channel M d hd)) (hadm : r.Admissible)
    (i : Nat) {m : M} {q : List M}
    (hhead : (r.cfg i).state = m :: q) :
    ∃ j, i ≤ j ∧
      (∀ t, i ≤ t → t < j → (r.event t).action.1 ≠ .receive) ∧
      (r.event j).action = (.receive, m) ∧
      (r.event j).time ≤ (r.cfg i).start 0 + d ∧
      (r.event j).time ≤ (r.cfg i).time + d := by
  have hex : ∃ k, i ≤ k ∧ (r.event k).action.1 = .receive :=
    infinite_exists_receive r hadm hhead
  let j : Nat := Nat.find hex
  have hj : i ≤ j ∧ (r.event j).action.1 = .receive := Nat.find_spec hex
  have hno : ∀ t, i ≤ t → t < j → (r.event t).action.1 ≠ .receive := by
    intro t hit htj hrecv
    exact Nat.find_min hex htj ⟨hit, hrecv⟩
  rcases infinite_head_persist r hj.1 hhead hno with ⟨⟨qj, hqj⟩, hstartj⟩
  rcases step_receive_head (r.step_ok j) hqj hj.2 with ⟨hact, _, htimej⟩
  have htime_start : (r.event j).time ≤ (r.cfg i).start 0 + d := by
    rw [← hstartj]
    exact htimej
  have hstart_le : (r.cfg i).start 0 ≤ (r.cfg i).time := by
    have hen : MMT.taskEnabled (channel M d hd) (r.cfg i).state 0 := by
      rw [hhead]
      exact taskEnabled_cons m q 0
    exact r.start_le_time i 0 hen
  have htime_cfg : (r.event j).time ≤ (r.cfg i).time + d :=
    le_trans htime_start (add_le_add hstart_le (le_refl d))
  exact ⟨j, hj.1, hno, hact, htime_start, htime_cfg⟩
```

#### fifo_mmt_finiteTrace_separation

A short send burst lets a matching MMT advance one send while retaining every clock at the cut. Its unchanged receive then misses the FIFO deadline.

[Lean source](../DistributedAlgorithms/IOA/MMTFIFOExpressiveness.lean#L670)

```lean
/-- A positive-delay FIFO on an inhabited message type has no finite-task MMT
with the same finite timed traces, including their final elapsed times. -/
theorem fifo_mmt_finiteTrace_separation {M S Act : Type} {n : Nat}
    {d : Real} (hd : 0 < d) (payload : M)
    (A : MMT.Automaton S Act n) (sig : MatchingExternalSignature M A) :
    ¬ SameFiniteTraces d A sig := by
  classical
  have : Nonempty (GeneralTimedFIFO.Action M) := ⟨.send payload⟩
  let decode : Act → Option (GeneralTimedFIFO.Action M) :=
    fun a => some (Function.invFun sig.emb a)
  have decoded (obs : Word M × Real) :
      (mapObs sig.emb obs).1.filterMap (fun pair => (decode pair.1).map fun a => (a,pair.2)) =
        obs.1 := by
    have inv (a : GeneralTimedFIFO.Action M) : Function.invFun sig.emb (sig.emb a) = a :=
      Function.leftInverse_invFun sig.emb_inj a
    simp [mapObs, decode, Function.comp_def, inv]
  intro same
  apply fifo_not_mmt payload A decode hd
  intro word
  constructor
  · rintro ⟨finish, fifo⟩
    exact ⟨_, (same _).mpr ⟨_, fifo, rfl⟩, decoded (word, finish)⟩
  · rintro ⟨obs, mmt, projected⟩
    obtain ⟨fifoObs, fifo, rfl⟩ := (same _).mp mmt
    rw [decoded] at projected
    exact ⟨fifoObs.2, projected ▸ fifo⟩
```

#### admissible_waitOnly_tail_to_finiteAdmissible

A time-divergent wait-only tail rules out a pending finite deadline, so its discrete prefix yields a finitely admissible MMT run.

[Lean source](../DistributedAlgorithms/IOA/MMTGeneralTimed.lean#L1738)

```lean
/-- Any admissible GTA infinite run that becomes wait-only from index `N` onward
extracts its length-`N` prefix to a finitely admissible MMT run idling to `r.state N`. -/
theorem admissible_waitOnly_tail_to_finiteAdmissible {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (r : GeneralTimed.InfiniteRun (toGeneralTimed M)) (N : Nat)
    (hwaitTail : ∀ m, ∃ d, r.event (N + m) = .wait d)
    (hadm : r.Admissible) :
    ∃ cfg₀ cfgFinal,
      MMT.FiniteAdmissible M cfg₀ (extractTimedActions 0 (prefixFrom r.event 0 N)) cfgFinal ∧
      SameEpisodeIdle M cfgFinal (r.state N) := by
  have hfin : GeneralTimed.FiniteRun (toGeneralTimed M)
      (r.state 0) (prefixFrom r.event 0 N) (r.state N) := by
    refine ⟨r.initial, ?_⟩
    have hex := prefixFrom_execution r 0 N
    simpa using hex
  obtain ⟨cfg₀, cfgFinal, hrunMMT, hidle⟩ := gta_to_mmt_finiteRun hfin
  have hnoFin : ¬ MMT.HasEnabledFiniteTask M cfgFinal.state := by
    rw [← hidle.state_eq]
    exact waitOnly_tail_admissible_no_finite_task r N hwaitTail hadm
  exact ⟨cfg₀, cfgFinal, ⟨hrunMMT, hnoFin⟩, hidle⟩
```

#### finiteAdmissible_iff_unbounded_sameEpisodeIdle

An enabled finite deadline places a limit on idling. Disabled tasks and enabled tasks with infinite deadlines place no such limit.

[Lean source](../DistributedAlgorithms/IOA/MMTGeneralTimed.lean#L1351)

```lean
theorem finiteAdmissible_iff_unbounded_sameEpisodeIdle {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg₀ cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hrun : MMT.FiniteRun M cfg₀ es cfg') :
    MMT.FiniteAdmissible M cfg₀ es cfg' ↔
      ∀ T : Real, cfg'.time ≤ T → ∃ s, SameEpisodeIdle M cfg' s ∧ s.now = T := by
  constructor
  · intro hadm
    exact (unbounded_sameEpisodeIdle_iff_no_enabled_finite_task M cfg').mpr hadm.2
  · intro hunb
    exact ⟨hrun, (unbounded_sameEpisodeIdle_iff_no_enabled_finite_task M cfg').mp hunb⟩
```

#### finiteAdmissible_to_admissible_waitOnly_infiniteRun

Any positive wait sequence with unbounded partial sums extends the translated finite admissible run without adding discrete actions.

[Lean source](../DistributedAlgorithms/IOA/MMTGeneralTimed.lean#L1659)

```lean
/-- Any finitely admissible MMT run extends, via any divergent positive wait
sequence `dur`, to an admissible wait-only-tail infinite GTA run whose prefix
extracts back to `es`. -/
theorem finiteAdmissible_to_admissible_waitOnly_infiniteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg₀ cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hadm : MMT.FiniteAdmissible M cfg₀ es cfg')
    (dur : Nat → Real) (hpos : ∀ k, 0 < dur k)
    (hunb : ∀ B : Real, ∃ m : Nat, B < partialSum dur m) :
    ∃ r : GeneralTimed.InfiniteRun (toGeneralTimed M),
      r.Admissible ∧
      prefixFrom r.event 0 (liftEvents 0 es).length = liftEvents 0 es ∧
      extractTimedActions 0 (prefixFrom r.event 0 (liftEvents 0 es).length) = es ∧
      (∀ m, r.event ((liftEvents 0 es).length + m) = .wait (dur m)) ∧
      SameEpisodeIdle M cfg' (r.state (liftEvents 0 es).length) := by
  have hgta := mmt_to_gta_finiteRun hadm.1
  have hnoFin : ¬ MMT.HasEnabledFiniteTask M (encodeConfig M cfg').state := hadm.2
  let r := extendByWaits hgta hnoFin dur hpos
  have hpref : prefixFrom r.event 0 (liftEvents 0 es).length = liftEvents 0 es :=
    prefixFrom_eq_list (liftEvents 0 es) r.event
      (fun k hk => extendByWaits_prefix hgta hnoFin dur hpos hk)
  refine ⟨r, (extendByWaits_admissible_iff hgta hnoFin dur hpos).mpr hunb, hpref, ?_, ?_, ?_⟩
  · rw [hpref, ← hadm.1.1.2.1]
    exact extractTimedActions_liftEvents hadm.1.2
  · exact extendByWaits_tail hgta hnoFin dur hpos
  · have hst := extendByWaits_state_tail hgta hnoFin dur hpos 0
    have hadd : (liftEvents 0 es).length + 0 = (liftEvents 0 es).length := by omega
    rw [hadd, idleTailState_zero] at hst
    rw [hst]
    exact ClockRel.toSameEpisodeIdle (clockRel_encodeConfig M cfg')
```

#### finiteRun_split_iff

Split task clocks by owner and share current time to transport finite runs on the same event list.

[Lean source](../DistributedAlgorithms/IOA/MMTGeneralTimedComposition.lean#L1023)

```lean
/-- Bidirectional finite-run equivalence along `splitClockState` on the exact common schedule. -/
theorem finiteRun_split_iff {S T Act : Type} {n m : Nat}
    (A : MMT.Automaton S Act n) (B : MMT.Automaton T Act m)
    (compat : MMT.Compatible A B)
    (s₀ s' : ClockState (S × T) (n + m)) (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.FiniteRun (toGeneralTimed (MMT.product A B compat)) s₀ events s' ↔
      GeneralTimed.FiniteRun
        (GeneralTimed.product (toGeneralTimed A) (toGeneralTimed B)
          (compatible_toGeneralTimed compat))
        (splitClockState s₀) events (splitClockState s') := by
  constructor
  · exact finiteRun_to_product
  · intro hrun
    have hback := finiteRun_from_product (compat := compat) hrun
    rw [pairClockState_splitClockState s₀, pairClockState_splitClockState s'] at hback
    exact hback
```

#### gta_to_mmt_finiteRun

Read each discrete action at its elapsed time and preserve the legality of any wait after the last action.

[Lean source](../DistributedAlgorithms/IOA/MMTGeneralTimed.lean#L1222)

```lean
/-- Backward translation of an arbitrary finite GTA run to an MMT finite run
plus a (possibly zero) trailing same-episode wait. -/
theorem gta_to_mmt_finiteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {s₀ sFinal : ClockState State n} {events : List (GeneralTimed.Event Action)}
    (hrun : GeneralTimed.FiniteRun (toGeneralTimed M) s₀ events sFinal) :
    ∃ cfg₀ cfgFinal,
      MMT.FiniteRun M cfg₀ (extractTimedActions 0 events) cfgFinal ∧
      SameEpisodeIdle M cfgFinal sFinal := by
  have hwt₀ : WellTimed M s₀ := InitialState.wellTimed hrun.1
  obtain ⟨cfgFinal, hmmt, hidle⟩ := gta_to_mmt_execution hwt₀ hrun.2
  rw [hrun.1.2.1] at hmmt
  exact ⟨decodeConfig M s₀, cfgFinal, ⟨InitialState.decode_initial hrun.1, hmmt⟩, hidle⟩
```

#### gta_to_mmt_infiniteRun

Read every discrete action at its elapsed time. The increasing action indices skip any finite sequence of waits.

[Lean source](../DistributedAlgorithms/IOA/MMTGeneralTimedInfinite.lean#L673)

```lean
/-- Reverse translation of any general timed infinite run of `toGeneralTimed M`
with arbitrarily late discrete-action indices (including Zeno runs and runs with
arbitrary wait subdivisions or equal-time actions) to an MMT infinite run with
the exact ordered all-action stream and equivalent admissibility. -/
theorem gta_to_mmt_infiniteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rG : GeneralTimed.InfiniteRun (toGeneralTimed M))
    (hinf : HasInfinitelyManyActions rG) :
    ∃ rM : MMT.InfiniteRun M,
      InfiniteRunMatch rM rG ∧ (rM.Admissible ↔ rG.Admissible) := by
  have hmatch : InfiniteRunMatch (reverseRun rG hinf) rG :=
    ⟨revActIndex rG hinf, reverse_match rG hinf⟩
  exact ⟨reverseRun rG hinf, hmatch, hmatch.admissible_iff⟩
```

#### mmt_to_gta_finiteRun

Insert a positive wait when the next discrete action is later than the current time. Actions at equal times remain consecutive.

[Lean source](../DistributedAlgorithms/IOA/MMTGeneralTimed.lean#L1095)

```lean
theorem mmt_to_gta_finiteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    {cfg₀ cfg' : MMT.Config State n} {es : List (MMT.TimedAction Action)}
    (hrun : MMT.FiniteRun M cfg₀ es cfg') :
    GeneralTimed.FiniteRun (toGeneralTimed M)
      (encodeConfig M cfg₀) (liftEvents 0 es) (encodeConfig M cfg') := by
  refine ⟨initialState_of_mmt_initial hrun.1 (clockRel_encodeConfig M cfg₀), ?_⟩
  rw [← hrun.1.2.1]
  exact mmt_to_gta_execution hrun.2 (clockRel_encodeConfig M cfg₀) (clockRel_encodeConfig M cfg')
```

#### mmt_to_gta_infiniteRun

Keep every discrete action in order. Insert waits only when time advances and preserve divergence of time.

[Lean source](../DistributedAlgorithms/IOA/MMTGeneralTimedInfinite.lean#L447)

```lean
/-- Forward translation of any MMT infinite run (including Zeno runs) to a
general timed infinite run of `toGeneralTimed M` with the exact ordered
all-action stream and equivalent admissibility. -/
theorem mmt_to_gta_infiniteRun {State Action : Type} {n : Nat}
    {M : MMT.Automaton State Action n}
    (rM : MMT.InfiniteRun M) :
    ∃ rG : GeneralTimed.InfiniteRun (toGeneralTimed M),
      InfiniteRunMatch rM rG ∧ (rM.Admissible ↔ rG.Admissible) := by
  have hmatch : InfiniteRunMatch rM (forwardRun rM) :=
    ⟨forwardActIndex rM, forward_match rM⟩
  exact ⟨forwardRun rM, hmatch, hmatch.admissible_iff⟩
```

#### finiteAdmissible_observedTrace_dead

After hiding heartbeat traffic, an admissible finite run from a dead sender has exactly one visible output in the original closed timeout window.

[Lean source](../DistributedAlgorithms/IOA/MMTHeartbeatTrace.lean#L254)

```lean
/-- On every finite admissible run of `observedSystem M p` starting initially
dead, the observed timed trace is a singleton actual `timeout` event occurring
in `[k * lo, k * hi + u]`. -/
theorem finiteAdmissible_observedTrace_dead {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hadm : MMT.FiniteAdmissible (observedSystem M p) cfg es cfg')
    (hdead : aliveOf cfg.state = false) :
    ∃ e : MMT.TimedAction (Action M),
      MMT.timedTrace (observedSystem M p) es = [e] ∧
      e ∈ es ∧
      e.action = .timeout ∧
      (↑p.k : Real) * p.lo ≤ e.time ∧
      e.time ≤ (↑p.k : Real) * p.hi + p.u := by
  have hadm' : MMT.FiniteAdmissible (system M p) cfg es cfg' :=
    (MMT.finiteAdmissible_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) cfg cfg' es).mp hadm
  rcases finiteAdmissible_timeout_iff_dead hadm' with ⟨hiff, hbounds, honce⟩
  have hcnt : countTimeout es = 1 := honce (hiff.mpr hdead)
  rcases filter_isTimeoutBool_eq_singleton_of_countTimeout_one hcnt with
    ⟨e, hfilt, hmem, hto⟩
  rcases hbounds e hmem hto with ⟨hlb, hub⟩
  refine ⟨e, ?_, hmem, hto, hlb, hub⟩
  rw [timedTrace_observedSystem, hfilt]
```

#### finiteAdmissible_timeout_iff_dead

An initially dead sender leaves the FIFO empty while the receiver counts down to its unique timeout.

[Lean source](../DistributedAlgorithms/IOA/MMTHeartbeat.lean#L1409)

```lean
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
```

#### finiteRun_alive_no_timeout

The send and receive deadlines force the first receipt before the earliest possible timeout.

[Lean source](../DistributedAlgorithms/IOA/MMTHeartbeat.lean#L1376)

```lean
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
```

#### finiteRun_observedTrace_alive

Under the heartbeat policy, an initially live finite run yields an empty observed timed trace.

[Lean source](../DistributedAlgorithms/IOA/MMTHeartbeatTrace.lean#L228)

```lean
/-- Safety on all finite runs of `observedSystem M p`: under `u + d < k * lo`,
an initially alive run produces an empty observed timed trace. -/
theorem finiteRun_observedTrace_alive {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p)
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (observedSystem M p) cfg es cfg')
    (halive : aliveOf cfg.state = true) :
    MMT.timedTrace (observedSystem M p) es = [] := by
  have hrun' : MMT.FiniteRun (system M p) cfg es cfg' :=
    finiteRun_observedSystem_iff.mp hrun
  rw [timedTrace_observedSystem]
  exact filter_isTimeoutBool_eq_nil_of_countTimeout_zero
    (finiteRun_alive_countTimeout_zero hpol hrun' halive)
```

#### infiniteAdmissible_observedTrace_empty

Under the heartbeat policy, each finite prefix of an admissible run yields an empty observed timed trace.

[Lean source](../DistributedAlgorithms/IOA/MMTHeartbeatTrace.lean#L291)

```lean
/-- On every infinite admissible run of `observedSystem M p` under policy
`u + d < k * lo`, every finite prefix has an empty observed timed trace (no
`timeout` occurs). -/
theorem infiniteAdmissible_observedTrace_empty {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p)
    (r : MMT.InfiniteRun (observedSystem M p))
    (hadm : r.Admissible)
    (m : Nat) :
    MMT.timedTrace (observedSystem M p) (r.prefixEvents m) = [] := by
  rcases (MMT.infiniteRun_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) r.cfg r.event).mp ⟨r, rfl, rfl, hadm⟩ with
    ⟨r', _, hevent, _⟩
  have halive : aliveOf (r'.cfg 0).state = true := infiniteRun_initially_alive r'
  have hcnt : countTimeout (r'.prefixEvents m) = 0 :=
    finiteRun_alive_countTimeout_zero hpol (r'.prefix_finiteRun m) halive
  have hpre : r.prefixEvents m = r'.prefixEvents m :=
    prefixEvents_eq_of_event_eq r r' hevent.symm m
  rw [hpre, timedTrace_observedSystem]
  exact filter_isTimeoutBool_eq_nil_of_countTimeout_zero hcnt
```

#### infiniteRun_timeout_iff_dead

A dead sender leaves only the finite countdown, so an infinite admissible run starts alive and contains no timeout.

[Lean source](../DistributedAlgorithms/IOA/MMTHeartbeat.lean#L1437)

```lean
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
```

#### observed_alive_before_receive_no_timeout

Under the heartbeat policy, a step before the first receive of an initially live execution occurs before the timeout threshold and cannot be a timeout.

[Lean source](../DistributedAlgorithms/IOA/MMTHeartbeatTrace.lean#L195)

```lean
/-- On any initially alive run of `observedSystem M p` before the first
`receive`, `AliveNoReceiveInv` holds, the next step occurs at time at most
`u + d`, and under the strict policy `u + d < k * lo` that step occurs strictly
before `k * lo` and cannot be `timeout`. -/
theorem observed_alive_before_receive_no_timeout {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p)
    {cfg cfg₁ cfg₂ : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {pre : List (MMT.TimedAction (Action M))}
    {e : MMT.TimedAction (Action M)}
    (hrun : MMT.FiniteRun (observedSystem M p) cfg pre cfg₁)
    (halive : aliveOf cfg.state = true)
    (hno : ∀ x ∈ pre, ¬ isReceive x.action)
    (hstep : MMT.Step (observedSystem M p) cfg₁ e cfg₂) :
    AliveNoReceiveInv p cfg₁ ∧
    e.time ≤ p.u + p.d ∧
    e.time < (↑p.k : Real) * p.lo ∧
    e.action ≠ .timeout := by
  have hrun' : MMT.FiniteRun (system M p) cfg pre cfg₁ :=
    finiteRun_observedSystem_iff.mp hrun
  have hstep' : MMT.Step (system M p) cfg₁ e cfg₂ :=
    (MMT.step_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) cfg₁ cfg₂ e).mp hstep
  have hinv : AliveNoReceiveInv p cfg₁ :=
    aliveNoReceiveInv_of_finiteRun hrun' halive hno
  have hle := aliveNoReceiveInv_step_time_le hinv hstep'
  have hrun_ext : MMT.FiniteRun (system M p) cfg (pre ++ [e]) cfg₂ :=
    ⟨hrun'.1, hrun'.2.append (MMT.TimedExecution.single hstep')⟩
  have hne : e.action ≠ .timeout :=
    finiteRun_alive_no_timeout hpol hrun_ext halive e (by simp)
  exact ⟨hinv, hle, lt_of_le_of_lt hle hpol, hne⟩
```

#### finiteAdmissible_report_exact_once_bounded

The main task has a finite deadline while the race is waiting to report. Reporting disables both tasks permanently.

[Lean source](../DistributedAlgorithms/IOA/MMTRace.lean#L835)

```lean
/-- Every finite admissible run of Race performs `report` exactly once and no later
than `reportDeadline p = a + l2 + (l2 / l1) * a`. -/
theorem finiteAdmissible_report_exact_once_bounded (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hadm : FiniteAdmissible (raceAutomaton p) cfg es cfg') :
    ∃ e,
      reportEvents es = [e] ∧
      timedTrace (raceAutomaton p) es = [e] ∧
      reportCount es = 1 ∧
      e ∈ es ∧
      e.action = .report ∧
      0 ≤ e.time ∧
      e.time ≤ reportDeadline p := by
  have hterm := not_hasEnabledFiniteTask_implies_terminal p hadm.2
  have hchar := finiteRun_report_characterization p hadm.1
  cases hchar.2 hterm.2.2 with
  | intro e he =>
    have htrace : timedTrace (raceAutomaton p) es = [e] := by
      rw [← reportEvents_eq_timedTrace p es]
      exact he.1
    have hcount : reportCount es = 1 := by
      unfold reportCount
      rw [he.1]
      rfl
    have hmem : e ∈ es := by
      have hmr : e ∈ reportEvents es := by
        rw [he.1]
        exact List.Mem.head []
      exact (mem_of_mem_reportEvents hmr).1
    exact ⟨e, he.1, htrace, hcount, hmem, he.2.1, he.2.2.1, he.2.2.2⟩
```

#### finiteRun_report_time_le_deadline

The main task lower bound limits how many increments the interrupt can find. The main task upper bound limits the remaining decrements and report.

[Lean source](../DistributedAlgorithms/IOA/MMTRace.lean#L812)

```lean
/-- Standalone timing safety statement: every `report` event in any finite run
occurs in `[0, reportDeadline p]`. -/
theorem finiteRun_report_time_le_deadline (p : Params)
    {cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    (hrun : FiniteRun (raceAutomaton p) cfg es cfg')
    {e : TimedAction Action} (hmem : e ∈ es) (hrep : e.action = .report) :
    0 ≤ e.time ∧ e.time ≤ reportDeadline p := by
  have hchar := finiteRun_report_characterization p hrun
  have hmem_rep : e ∈ reportEvents es := mem_reportEvents_of_mem hmem hrep
  cases hfin : cfg'.state.reported with
  | false =>
    rw [hchar.1 hfin] at hmem_rep
    exact nomatch hmem_rep
  | true =>
    cases hchar.2 hfin with
    | intro er her =>
      rw [her.1] at hmem_rep
      have heq : e = er := List.mem_singleton.mp hmem_rep
      rw [heq]
      exact ⟨her.2.2.1, her.2.2.2⟩
```

#### inductiveRaceReportBound

The quantitative invariant holds through the prefix before the report. The report transition then gives the deadline bound.

[Lean source](../DistributedAlgorithms/IOA/TimedInvariant.lean#L116)

```lean
/-- Any `report` step from the ending configuration of a finite Race run occurs by
`reportDeadline p`, proved via generic MMT finite-run induction. -/
theorem inductiveRaceReportBound (p : Params)
    {cfg₀ cfg cfg' : Config State 2} {es : List (TimedAction Action)}
    {e : TimedAction Action}
    (hrun : FiniteRun (raceAutomaton p) cfg₀ es cfg)
    (hstep : Step (raceAutomaton p) cfg e cfg')
    (hact : e.action = .report) :
    e.time ≤ reportDeadline p :=
  step_report_time_le_deadline p
    ((prefixInductiveInvariant p).finiteRun hrun)
    hstep hact
```

#### no_admissible_infinite_run

An infinite admissible run would have to keep advancing time after the finite report deadline.

[Lean source](../DistributedAlgorithms/IOA/MMTRace.lean#L874)

```lean
/-- No infinite timed run of Race is admissible (time cannot diverge past `reportDeadline p`). -/
theorem no_admissible_infinite_run (p : Params)
    (r : InfiniteRun (raceAutomaton p)) :
    ¬ r.Admissible := by
  intro hadm
  exact (r.admissible_iff_not_bounded).mp hadm
    ⟨reportDeadline p, infiniteRun_time_le_deadline p r⟩
```

#### stoppedTimedNetwork_no_locally_controlled_step

A stopped process still accepts inputs but can no longer execute a locally controlled step.

[Lean source](../DistributedAlgorithms/IOA/StoppedTimedNetwork.lean#L425)

```lean
/-- No locally controlled action of a stopped endpoint can occur on an actual
timed network transition. -/
theorem stoppedTimedNetwork_no_locally_controlled_step
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    {i : Node} (hstopped : endpointStopped s.state i = true)
    (hloc : LocallyControlled (P.process i) event.action) :
    False := by
  obtain ⟨c, hmem⟩ := ((processTasks i).covers event.action).1 hloc
  exact stoppedTimedNetwork_no_local_action_step P processTasks index procInterval link
    step hstopped hmem
```

#### stoppedTimedNetwork_process_step_bounds

The process action occurs within the positive finite interval measured from its current enablement episode.

[Lean source](../DistributedAlgorithms/IOA/StoppedTimedNetwork.lean#L300)

```lean
/-- Any process action step in the stopped timed network obeys the common
positive finite process interval `[procInterval.lower, procInterval.upper]`. -/
theorem stoppedTimedNetwork_process_step_bounds
    (i : Node) (c : (processTasks i).Task)
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    (own : (processTasks i).member c event.action) :
    s.start (index (processTask P processTasks i c)) + procInterval.lower ≤ event.time ∧
      event.time ≤ s.start (index (processTask P processTasks i c)) + procInterval.upper :=
  network_process_step_bounds (stopEndpoints P) (stopProcessTasks P processTasks)
    (stoppedIndex P processTasks index)
    (fun j => procInterval.toBounds (processTasks j).Task) link i c step own rfl
```

#### stoppedTimedNetwork_stop_step

The stop input flips the endpoint’s flag. The channel remains a separate timed component.

[Lean source](../DistributedAlgorithms/IOA/StoppedTimedNetwork.lean#L313)

```lean
/-- Taking node `i`'s own stop input on an actual timed network transition
marks `i` as stopped and retains its base state. -/
theorem stoppedTimedNetwork_stop_step
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    {i : Node} (hstop : event.action = .stop i) :
    t.state (.inl i) = (true, endpointBase s.state i) := by
  have hpart := step.base_step.2 (.inl i)
  rw [hstop] at hpart
  have hrole : (P.process i).role (.stop i) = .input := by
    rw [P.interface i (.stop i)]
    exact role_own_stop G i
  change Participates (stopProcess (P.process i) i)
    (s.state (.inl i)) (.stop i) (t.state (.inl i)) at hpart
  simp [Participates, stopProcess, stopStep, hrole, isOwnStop] at hpart
  exact hpart
```

#### send_delivered_stopped_target

The target stays stopped and accepts the receive without changing its local state.

[Lean source](../DistributedAlgorithms/IOA/StoppedTimedTransit.lean#L1035)

```lean
/-- If the destination has stopped by the matching receive, the destination state
at the receive and just after it is the same as at the given stopped boundary.
This also covers a stop after the send while the packet is still queued. -/
theorem send_delivered_stopped_target
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (hdelay : ∀ e : Edge, 0 ≤ delay e)
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    (hr : r.Admissible)
    {e : Edge} {m : M} {i : Nat}
    (hsend : r.event i = .act (.send e m)) :
    ∃ sendIndex receiveIndex j,
      TransitDelivery r hr e m i sendIndex receiveIndex j ∧
        ∀ k, k ≤ j → endpointStopped (r.state k) (G.target e) = true →
          (r.state j (.inl (G.target e))).state = (r.state k (.inl (G.target e))).state ∧
          (r.state (j + 1) (.inl (G.target e))).state = (r.state k (.inl (G.target e))).state := by
  obtain ⟨sendIndex, ⟨receiveIndex, j⟩, delivered, _⟩ :=
    send_delivered_unique hNode hEdge P processTasks taskIndex I delay hdelay r hr hsend
  refine ⟨sendIndex, receiveIndex, j, delivered, ?_⟩
  intro k le stopped
  exact ⟨run_stopped_persists r stopped le,
    run_stopped_persists r stopped (Nat.le_succ_of_le le)⟩
```

#### send_delivered_unique

Project onto the link to track the queued occurrence and transfer the link’s elapsed-time bound to the network run.

[Lean source](../DistributedAlgorithms/IOA/StoppedTimedTransit.lean#L936)

```lean
/-- Main timely unique FIFO delivery theorem on the composed general timed network:
for any admissible product run `r` with nonnegative edge bounds `delay`, every
`send e m` at global index `i` is uniquely delivered as that exact FIFO packet
occurrence by `receive e m` at some global index `j > i` by time
`elapsed r.event i + delay e`, preserving the `GeneralTimedFIFO.Tracked`
occurrence certificate and before and after removal link queue identities. -/
theorem send_delivered_unique
    (hNode : ∃ nodes : List Node, ∀ i : Node, i ∈ nodes)
    (hEdge : ∃ edges : List Edge, ∀ e : Edge, e ∈ edges)
    (P : PointToPoint.Endpoints G State M Input Output Local)
    (processTasks : ∀ i : Node, TaskPartition (P.process i))
    {taskCount : Node → Nat}
    (taskIndex : ∀ i : Node, (processTasks i).Task ≃ Fin (taskCount i))
    (I : StoppedTimedNetwork.ProcessInterval)
    (delay : Edge → Real)
    (hdelay : ∀ e : Edge, 0 ≤ delay e)
    (r : GeneralTimed.InfiniteRun (network hNode hEdge P processTasks taskIndex I delay))
    (hr : r.Admissible)
    {e : Edge} {m : M} {i : Nat}
    (hsend : r.event i = .act (.send e m)) :
    ∃ sendIndex, ∃! pair : Nat × Nat,
      TransitDelivery r hr e m i sendIndex pair.1 pair.2 := by
  let r_fifo := linkFIFORun hNode hEdge P processTasks taskIndex I delay r hr e
  let proj := linkProjection hNode hEdge P processTasks taskIndex I delay r hr e
  let r_link := linkProjectedRun hNode hEdge P processTasks taskIndex I delay r hr e
  have hr_link : r_link.Admissible :=
    GeneralTimedFamily.projectInfiniteRun_admissible
      (A := family P processTasks taskIndex I delay)
      (compat := compatible hNode hEdge P processTasks taskIndex I delay)
      r hr (.inr e)
  have hr_fifo : r_fifo.Admissible := toFIFORun_admissible r_link hr_link
  have hpresent :
      GeneralTimed.LabelPresent
        (family P processTasks taskIndex I delay (.inr e)).role (r.event i) := by
    rw [hsend]
    dsimp only [GeneralTimed.LabelPresent, family, timedLink, linkRole, edgeAction]
    simp [GeneralTimedFIFO.role]
  obtain ⟨i_loc, hi_loc⟩ := (proj.range_iff i).2 hpresent
  have hsend_link : r_link.event i_loc = .act (.send e m) := by
    rw [proj.event_eq i_loc, hi_loc, hsend]
  have hsend_fifo : r_fifo.event i_loc = .act (.send m) :=
    toFIFORun_event_send r_link hsend_link
  have hstate_i : r_fifo.state i_loc = r.state i (.inr e) := by
    change r_link.state i_loc = r.state i (.inr e)
    rw [proj.src_state_eq i_loc, hi_loc]
  have helapsed_i : GeneralTimed.elapsed r_fifo.event i_loc = GeneralTimed.elapsed r.event i := by
    calc
      _ = GeneralTimed.elapsed r_link.event i_loc := toFIFORun_elapsed r_link i_loc
      _ = GeneralTimed.elapsed r.event (proj.index i_loc) := proj.elapsed_eq i_loc
      _ = _ := by rw [hi_loc]
  obtain ⟨j_loc, hlt_loc, htrack_fifo, hrec_fifo,
    ⟨post, hq_before_fifo, hq_after_fifo⟩, htime_fifo⟩ :=
    GeneralTimedFIFO.send_delivered (hdelay e) r_fifo hr_fifo hsend_fifo
  let j := proj.index j_loc
  have hlt_glob : i < j := by
    rw [← hi_loc]
    exact proj.strictMono hlt_loc
  have hrec_link : r_link.event j_loc = .act (.receive e m) :=
    link_event_of_toFIFORun_receive r_link hrec_fifo
  have hrec_glob : r.event j = .act (.receive e m) := by
    rw [← proj.event_eq j_loc]
    exact hrec_link
  have helapsed_j : GeneralTimed.elapsed r_fifo.event j_loc = GeneralTimed.elapsed r.event j := by
    exact (toFIFORun_elapsed r_link j_loc).trans (proj.elapsed_eq j_loc)
  have htime_glob :
      GeneralTimed.elapsed r.event j ≤ GeneralTimed.elapsed r.event i + delay e := by
    rw [← helapsed_j, ← helapsed_i]
    exact htime_fifo
  have hstate_j : r_fifo.state j_loc = r.state j (.inr e) := by
    change r_link.state j_loc = r.state (proj.index j_loc) (.inr e)
    exact proj.src_state_eq j_loc
  have hstate_j_succ : r_fifo.state (j_loc + 1) = r.state (j + 1) (.inr e) := by
    change r_link.state (j_loc + 1) = r.state (proj.index j_loc + 1) (.inr e)
    exact proj.dst_state_eq j_loc
  have htrack_glob :
      GeneralTimedFIFO.Tracked r_fifo
        (GeneralTimedFIFO.sentPacket (delay e) r_fifo i_loc m)
        (i_loc + 1) (r.state i (.inr e)).queue j_loc := by
    rw [← hstate_i]
    exact htrack_fifo
  have hq_before_glob :
      (r.state j (.inr e)).queue =
        GeneralTimedFIFO.sentPacket (delay e) r_fifo i_loc m :: post := by
    rw [← hstate_j]
    exact hq_before_fifo
  have hq_after_glob : (r.state (j + 1) (.inr e)).queue = post := by
    rw [← hstate_j_succ]
    exact hq_after_fifo
  refine ⟨i_loc, (j_loc, j), ⟨hi_loc, rfl, hlt_glob, hrec_glob, htime_glob,
    htrack_glob, ⟨post, hq_before_glob, hq_after_glob⟩⟩, ?_⟩
  intro candidate h
  have tracked := h.tracked
  change GeneralTimedFIFO.Tracked r_fifo (GeneralTimedFIFO.sentPacket (delay e) r_fifo i_loc m)
    (i_loc + 1) (r.state i (.inr e)).queue candidate.1 at tracked
  rw [← hstate_i] at tracked
  have eq := tracked.unique htrack_fifo
  have indexEq : proj.index candidate.1 = candidate.2 := h.receive_index
  exact Prod.ext eq (indexEq.symm.trans (congrArg proj.index eq))
```

#### admissibleTrace

The matching fragments across unit intervals give a time-divergent run with the same ordered timed observations.

[Lean source](../DistributedAlgorithms/IOA/TimedSimulation.lean#L265)

```lean
/-- Admissible timed trace inclusion via linked unit executions. -/
theorem admissibleTrace {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    {β : GeneralTimedAdmissible.UnitTimedTrace Act}
    (h : GeneralTimedAdmissible.HasAdmissibleTrace A β) :
    GeneralTimedAdmissible.HasAdmissibleTrace B β := by
  obtain ⟨L, htr⟩ :=
    (GeneralTimedAdmissible.hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace β).mp h
  exact (GeneralTimedAdmissible.hasAdmissibleTrace_iff_hasLinkedAdmissibleTrace β).mpr
    ⟨transferLinkedExecution sim L, (transferLinkedExecution_trace sim L).trans htr⟩
```

#### finiteTrace

Concatenating matching fragments preserves the order and timestamps of visible actions, as well as the final time.

[Lean source](../DistributedAlgorithms/IOA/TimedSimulation.lean#L162)

```lean
/-- Finite run observation inclusion at start time zero (both visible
timestamped actions and final elapsed time). -/
theorem finiteTrace {S T Act : Type}
    {A : GeneralTimed.Automaton S Act} {B : GeneralTimed.Automaton T Act}
    (sim : TimedSimulation A B)
    {s s' : S} {events : List (GeneralTimed.Event Act)}
    (hrun : GeneralTimed.FiniteRun A s events s') :
    ∃ t events' t',
      GeneralTimed.FiniteRun B t events' t' ∧
      GeneralTimed.observe B.role 0 events' = GeneralTimed.observe A.role 0 events := by
  obtain ⟨hinitA, hexA⟩ := hrun
  obtain ⟨t₀, hinitB, hrel₀⟩ := sim.init s hinitA
  obtain ⟨events', t', hexB, _, hobs⟩ :=
    sim.simulateExecution hexA t₀ (Reachable.initial hinitA) (Reachable.initial hinitB) hrel₀ 0
  exact ⟨t₀, events', t', ⟨hinitB, hexB⟩, hobs⟩
```

#### finite_episode_closes

If the final state has no enabled finite task, the enabled task first fires or becomes disabled by its deadline.

[Lean source](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L145)

```lean
/-- In an admissibly ending finite suffix, an initially enabled bounded task
likewise has a first event ending the current episode. -/
theorem finite_episode_closes {M : MMT.Automaton S Act n}
    {s t : MMT.Config S n} {events : List (MMT.TimedAction Act)}
    (run : MMT.TimedExecution M s events t)
    (stop : ¬ MMT.HasEnabledFiniteTask M t.state)
    (c : Fin n) (u : Real) (bound : M.upper c = some u)
    (enabled : taskEnabled M s.state c) :
    ∃ pre e post before after, events = pre ++ e :: post ∧
      MMT.TimedExecution M s pre before ∧ MMT.Step M before e after ∧
      MMT.TimedExecution M after post t ∧
      (M.task e.action = some c ∨ ¬ taskEnabled M after.state c) ∧
      e.time ≤ s.start c + u ∧ ∀ a ∈ pre, M.task a.action ≠ some c := by
  classical
  induction run with
  | nil s => exact (stop ⟨c, u, enabled, bound⟩).elim
  | @cons s next t e es step run ih =>
    by_cases closes : M.task e.action = some c ∨ ¬ taskEnabled M next.state c
    · exact ⟨[], e, es, s, next, rfl, .nil s, step, run, closes,
        step.upper_bound c u enabled bound, by simp⟩
    have stays : taskEnabled M next.state c := by
      by_contra disabled
      exact closes (Or.inr disabled)
    have no_fire : M.task e.action ≠ some c := fun fires => closes (Or.inl fires)
    have start := step.start_preserved enabled stays no_fire
    obtain ⟨pre, event, post, before, after, shape, runPre, fire, runPost, done, deadline, clean⟩ := ih stop stays
    refine ⟨e :: pre, event, post, before, after, congrArg (e :: ·) shape,
      .cons step runPre, fire, runPost, done, start ▸ deadline, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact no_fire
    · exact clean a ha
```

#### infinite_episode_closes

An enabled task with a finite upper bound first fires or becomes disabled by its deadline in an admissible run.

[Lean source](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L102)

```lean
/-- The first event ending a bounded task's current episode meets its
deadline, whether it is a firing or a disabling event. -/
theorem infinite_episode_closes {M : MMT.Automaton S Act n}
    (r : MMT.InfiniteRun M) (adm : r.Admissible) (c : Fin n) (u : Real)
    (bound : M.upper c = some u) (i : Nat)
    (enabled : taskEnabled M (r.cfg i).state c) :
    ∃ j ≥ i, (M.task (r.event j).action = some c ∨
      ¬ taskEnabled M (r.cfg (j + 1)).state c) ∧
      (r.event j).time ≤ (r.cfg i).start c + u ∧
      (∀ k, i ≤ k → k < j → M.task (r.event k).action ≠ some c) := by
  classical
  let closes (j : Nat) := i ≤ j ∧ (M.task (r.event j).action = some c ∨
    ¬ taskEnabled M (r.cfg (j + 1)).state c)
  have exists_close : ∃ j, closes j := by
    rcases r.eventually_fires_or_disabled adm c u bound i with ⟨j, hij, fires⟩ | ⟨j, hij, disabled⟩
    · exact ⟨j, hij, Or.inl fires⟩
    · cases j with
      | zero =>
        have eq : i = 0 := Nat.eq_zero_of_le_zero hij
        exact (disabled (eq ▸ enabled)).elim
      | succ j =>
        have lt : i < j + 1 := lt_of_le_of_ne hij (fun eq => disabled (eq ▸ enabled))
        exact ⟨j, Nat.le_of_lt_succ lt, Or.inr disabled⟩
  let j := Nat.find exists_close
  have chosen : closes j := Nat.find_spec exists_close
  have no_close (k : Nat) (lt : k < j) : ¬ closes k := Nat.find_min exists_close lt
  have before_enabled (k : Nat) (hik : i ≤ k) (hkj : k ≤ j) :
      taskEnabled M (r.cfg k).state c := by
    by_cases eq : i = k
    · exact eq ▸ enabled
    cases k with
    | zero => exact (eq (Nat.eq_zero_of_le_zero hik)).elim
    | succ k =>
      have hik' : i ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hik eq)
      by_contra disabled
      exact no_close k (Nat.lt_of_succ_le hkj) ⟨hik', Or.inr disabled⟩
  have no_fire (k : Nat) (hik : i ≤ k) (lt : k < j) :
      M.task (r.event k).action ≠ some c :=
    fun fires => no_close k lt ⟨hik, Or.inl fires⟩
  have start := r.start_persist c chosen.1 before_enabled no_fire
  have deadline := (r.step_ok j).upper_bound c u (before_enabled j chosen.1 le_rfl) bound
  exact ⟨j, chosen.1, chosen.2, start ▸ deadline, no_fire⟩
```

#### network_head_deadline

Non-delivery steps preserve the head, so the first event ending the episode delivers that packet.

[Lean source](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L357)

```lean
/-- For a pending FIFO head in a time-divergent run, the first delivery
on the link removes that occurrence by the current head deadline. -/
theorem network_head_deadline (r : MMT.InfiniteRun (timedNetwork P processTasks index process link))
    (adm : r.Admissible) (e : Edge) {u : Real} (bound : link.upper e = some u)
    (i : Nat) (m : M) (head : ∃ rest, linkQueue (r.cfg i).state e = m :: rest) :
    ∃ j ≥ i, (r.event j).action = .receive e m ∧
      (r.event j).time ≤ (r.cfg i).start (index (linkTask P processTasks e)) + u ∧
      (∀ k, i ≤ k → k < j → ¬ ∃ x, (r.event k).action = .receive e x) := by
  let c := index (linkTask P processTasks e)
  have first := (network_delivery_enabled_iff P processTasks index process link e (r.cfg i).state).2
    (by obtain ⟨_, eq⟩ := head; simp [eq])
  have task_iff := network_receive_task_iff P processTasks index process link e
  obtain ⟨j, hij, close, deadline, past⟩ := infinite_episode_closes r adm c u
    (by simpa [timedNetwork, ofPartition, c, networkBounds] using bound) i first
  have keep (k : Nat) (low : i ≤ k) (hi : k ≤ j) :
      ∃ rest, linkQueue (r.cfg k).state e = m :: rest := by
    induction low with
    | refl => exact head
    | @step k hik ih =>
      exact link_keeps_head P e m (r.step_ok k).base_step
        (ih (Nat.le_of_succ_le hi))
        (fun recv => past k hik (Nat.lt_of_succ_le hi) ((task_iff _).2 recv))
  exact ⟨j, hij, link_closing_delivers P processTasks index process link (r.step_ok j) e m
      (keep j hij le_rfl) close, deadline,
    fun k lo hi recv => past k lo hi ((task_iff _).2 recv)⟩
```

#### network_process_step_bounds

An action assigned to a process task obeys that task’s lower and finite upper timestamp bounds in the timed network.

[Lean source](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L255)

```lean
/-- A process action is bounded by its own task, irrespective of the
separate deadlines on the channels. -/
theorem network_process_step_bounds (i : Node) (c : (processTasks i).Task)
    {s t : MMT.Config NetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (timedNetwork P processTasks index process link) s event t)
    (own : (processTasks i).member c event.action) {u : Real} (bound : (process i).upper c = some u) :
    s.start (index (processTask P processTasks i c)) + (process i).lower c ≤ event.time ∧
      event.time ≤ s.start (index (processTask P processTasks i c)) + u := by
  have task := (network_process_task_iff P processTasks index process link i c event.action).2 own
  have upper : (timedNetwork P processTasks index process link).upper (index (processTask P processTasks i c)) =
      some u := by
    change (networkBounds P processTasks process link).upper (index.symm (index (processTask P processTasks i c))) =
      some u
    rw [index.symm_apply_apply]
    exact bound
  have hit := step.bounds_self task upper
  change _ + (networkBounds P processTasks process link).lower (index.symm (index (processTask P processTasks i c))) ≤
    event.time ∧ _ at hit
  rw [index.symm_apply_apply] at hit
  exact hit
```

#### sharedMemory_step_bounds

Both a memory access and a decision use their process’s enabled-episode clock.

[Lean source](../DistributedAlgorithms/IOA/TimedSystemModels.lean#L91)

```lean
/-- The local bound constrains actual process actions, including atomic accesses.
The interval is measured from the current enablement episode's start. -/
theorem sharedMemory_step_bounds (bounds : Bounds (Fin p))
    {s t : MMT.Config (State p V) p} {event : MMT.TimedAction (Action p V)}
    (step : MMT.Step (sharedMemory bounds) s event t) {i : Fin p}
    (own : owner event.action = some i) {u : Real} (upper : bounds.upper i = some u) :
    s.start i + bounds.lower i ≤ event.time ∧ event.time ≤ s.start i + u :=
  step.bounds_self ((sharedMemory_task_iff bounds event.action i).2 own) upper
```

#### source_admissibleTrace_subset_target

Any admissible timed trace of the receive-free countdown is a timed trace of the specification with a single timeout window.

[Lean source](../DistributedAlgorithms/IOA/TimedTimeoutSimulation.lean#L864)

```lean
/-- Every admissible timed trace of `gen(A)` is an admissible timed trace of `gen(B)`. -/
theorem source_admissibleTrace_subset_target (p : Params)
    (β : GeneralTimedAdmissible.UnitTimedTrace Action)
    (h : GeneralTimedAdmissible.HasAdmissibleTrace (sourceGTA p) β) :
    GeneralTimedAdmissible.HasAdmissibleTrace (targetGTA p) β :=
  TimedSimulation.admissibleTrace (timeoutSimulation p) h
```

#### timeoutSimulation

Packages the countdown invariant in a timed simulation between the source and target timeout automata.

[Lean source](../DistributedAlgorithms/IOA/TimedTimeoutSimulation.lean#L591)

```lean
/-- Forward `TimedSimulation` from `gen(A)` to `gen(B)`, matching `decrement` by
stuttering and `timeout` / time passage by singleton steps. -/
def timeoutSimulation (p : Params) : TimedSimulation (sourceGTA p) (targetGTA p) where
  rel := SimRel p
  input_iff := by
    intro a
    cases a with
    | decrement => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | timeout => exact Iff.rfl
  output_iff := by
    intro a
    cases a with
    | decrement => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    | timeout => exact Iff.rfl
  init := by
    intro s hs
    let t : TargetClockState := MMTGeneralTimed.mkInitial (targetMMT p) targetInit
    have ht : (targetGTA p).initial t :=
      MMTGeneralTimed.initialState_mkInitial (targetMMT p) rfl
    refine ⟨t, ht, ?_⟩
    have hs_st : s.state = ⟨p.k, .active⟩ := hs.1
    have hs_now : s.now = 0 := hs.2.1
    have ht_st : t.state = .active := ht.1
    have ht_now : t.now = 0 := ht.2.1
    have hen_dec : MMT.taskEnabled (sourceMMT p) s.state decTask := by
      apply (decTask_enabled_iff p s.state).mpr
      rw [hs_st]
      exact ⟨p.k_pos, rfl⟩
    obtain ⟨hs_fdec, hs_ldec⟩ := hs.2.2.1 decTask hen_dec
    have hen_spec : MMT.taskEnabled (targetMMT p) t.state specTimeoutTask :=
      (specTimeoutTask_enabled_iff p t.state).mpr ht_st
    obtain ⟨ht_fspec, ht_lspec⟩ := ht.2.2.1 specTimeoutTask hen_spec
    obtain ⟨m, hm⟩ : ∃ m, p.k = m + 1 := by
      cases hk : p.k with
      | zero =>
        have hpos := p.k_pos
        rw [hk] at hpos
        exact False.elim (Nat.not_lt_zero 0 hpos)
      | succ m => exact ⟨m, rfl⟩
    refine
      { now_eq := by rw [ht_now, hs_now]
        status_eq := by rw [ht_st, hs_st]
        active_pos := by
          intro _ _
          have hcnt : s.state.count = m + 1 := by
            rw [hs_st]
            exact hm
          constructor
          · rw [ht_fspec, hs_fdec, hcnt, succ_sub_one]
            change (p.k : Real) * p.lo ≤ p.lo + (m : Real) * p.lo
            rw [hm, natCast_mul_succ]
            linarith
          · intro uA uB huA huB
            rw [hs_ldec] at huA
            rw [ht_lspec] at huB
            change some p.hi = some uA at huA
            change some ((p.k : Real) * p.hi + p.grace) = some uB at huB
            injection huA with huA'
            injection huB with huB'
            rw [hcnt, succ_sub_one, ← huA', ← huB', hm, natCast_mul_succ]
            linarith
        active_zero := by
          intro _ hzero
          rw [hs_st] at hzero
          change p.k = 0 at hzero
          have hpos := p.k_pos
          rw [hzero] at hpos
          exact False.elim (Nat.not_lt_zero 0 hpos) }
  step := by
    intro s s' t e hrs hrt hrel hstep
    cases e with
    | act a =>
      have hdisc : MMTGeneralTimed.DiscreteStep (sourceMMT p) s a s' := hstep
      cases sourceTrans_cases hdisc.base_step with
      | inl hdec =>
        obtain ⟨n, ha, hs_st, hs'_st⟩ := hdec
        cases ha
        refine ⟨[], t, GeneralTimed.Execution.nil t, ?_, rfl⟩
        have hs_act : s.state.status = .active := by rw [hs_st]
        have hs_cnt : s.state.count = n + 1 := by rw [hs_st]
        have hs_pos : 0 < s.state.count := by
          rw [hs_cnt]
          exact Nat.zero_lt_succ n
        have hs'_act : s'.state.status = .active := by rw [hs'_st]
        have hs'_cnt : s'.state.count = n := by rw [hs'_st]
        obtain ⟨hf_before, hl_before⟩ := hrel.active_pos hs_act hs_pos
        rw [hs_cnt, succ_sub_one] at hf_before hl_before
        have hdec_first : s.first decTask ≤ s.now := hdisc.first_guard decTask rfl
        obtain ⟨⟨uA, huA⟩, _, _⟩ := source_active_pos_clocks p hrs hs_act hs_pos
        have hdec_last : s.now ≤ uA := hdisc.last_guard decTask uA huA
        refine
          { now_eq := by
              rw [hdisc.now_eq]
              exact hrel.now_eq
            status_eq := by
              rw [hs'_act, ← hs_act]
              exact hrel.status_eq
            active_pos := by
              intro _ hpos'
              cases n with
              | zero =>
                rw [hs'_cnt] at hpos'
                exact False.elim (Nat.not_lt_zero 0 hpos')
              | succ m =>
                have hen'_dec : MMT.taskEnabled (sourceMMT p) s'.state decTask :=
                  (decTask_enabled_iff p s'.state).mpr ⟨hpos', hs'_act⟩
                obtain ⟨hf', hl'⟩ := hdisc.reset decTask hen'_dec (Or.inr rfl)
                change s'.first decTask = s.now + p.lo at hf'
                change s'.last decTask = some (s.now + p.hi) at hl'
                rw [hs'_cnt, succ_sub_one]
                constructor
                · rw [natCast_mul_succ] at hf_before
                  linarith
                · intro uA' uB huA' huB
                  rw [hl'] at huA'
                  injection huA' with huA'_eq
                  have hle := hl_before uA uB huA huB
                  rw [natCast_mul_succ] at hle
                  linarith
            active_zero := by
              intro _ hzero'
              cases n with
              | succ m =>
                rw [hs'_cnt] at hzero'
                cases hzero'
              | zero =>
                have hen'_to : MMT.taskEnabled (sourceMMT p) s'.state timeoutTask :=
                  (timeoutTask_enabled_iff p s'.state).mpr ⟨hzero', hs'_act⟩
                have hdis_to : ¬ MMT.taskEnabled (sourceMMT p) s.state timeoutTask := by
                  intro hen
                  have hz := ((timeoutTask_enabled_iff p s.state).mp hen).1
                  rw [hs_cnt] at hz
                  cases hz
                obtain ⟨hf', hl'⟩ := hdisc.reset timeoutTask hen'_to (Or.inl hdis_to)
                change s'.first timeoutTask = s.now + 0 at hf'
                change s'.last timeoutTask = some (s.now + p.grace) at hl'
                constructor
                · rw [natCast_mul_zero] at hf_before
                  linarith
                · intro uA' uB huA' huB
                  rw [hl'] at huA'
                  injection huA' with huA'_eq
                  have hle := hl_before uA uB huA huB
                  rw [natCast_mul_zero] at hle
                  linarith }
      | inr hto =>
        obtain ⟨ha, hs_st, hs'_st⟩ := hto
        cases ha
        have hs_act : s.state.status = .active := by rw [hs_st]
        have hs_zero : s.state.count = 0 := by rw [hs_st]
        have hs'_done : s'.state.status = .done := by rw [hs'_st]
        have ht_act : t.state = .active := hrel.status_eq.trans hs_act
        obtain ⟨hf_le, hl_le⟩ := hrel.active_zero hs_act hs_zero
        have hs_first : s.first timeoutTask ≤ s.now := hdisc.first_guard timeoutTask rfl
        obtain ⟨⟨uA, huA⟩, _, _⟩ := source_active_zero_clocks p hrs hs_act hs_zero
        have hs_last : s.now ≤ uA := hdisc.last_guard timeoutTask uA huA
        let t' : TargetClockState :=
          { state := .done, now := t.now, first := fun _ => 0, last := fun _ => none }
        have htstep : MMTGeneralTimed.DiscreteStep (targetMMT p) t .timeout t' :=
          { base_step := by
              rw [ht_act]
              exact TargetTrans.timeout
            now_eq := rfl
            first_guard := by
              intro c _
              rw [fin1_eq c]
              linarith [hf_le, hs_first, hrel.now_eq]
            last_guard := by
              intro c uB huB
              rw [fin1_eq c] at huB
              have hle := hl_le uA uB huA huB
              linarith [hs_last, hle, hrel.now_eq]
            reset := by
              intro c hen' _
              rw [fin1_eq c] at hen'
              have hact := (specTimeoutTask_enabled_iff p .done).mp hen'
              cases hact
            preserve := by
              intro c _ hen' _
              rw [fin1_eq c] at hen'
              have hact := (specTimeoutTask_enabled_iff p .done).mp hen'
              cases hact
            cancel := by
              intro _ _
              exact ⟨rfl, rfl⟩ }
        refine ⟨[.act .timeout], t', MMTGeneralTimed.gtaExecution_single htstep, ?_, rfl⟩
        exact
          { now_eq := by
              change t.now = s'.now
              rw [hdisc.now_eq]
              exact hrel.now_eq
            status_eq := by
              change Status.done = s'.state.status
              rw [hs'_done]
            active_pos := by
              intro hact _
              rw [hs'_done] at hact
              cases hact
            active_zero := by
              intro hact _
              rw [hs'_done] at hact
              cases hact }
    | wait d =>
      have hdelay : MMTGeneralTimed.DelayStep (sourceMMT p) s d s' := hstep
      let t' : TargetClockState :=
        { state := t.state, now := t.now + d, first := t.first, last := t.last }
      have htstep : MMTGeneralTimed.DelayStep (targetMMT p) t d t' :=
        { pos := hdelay.pos
          state_eq := rfl
          now_eq := rfl
          first_eq := rfl
          last_eq := rfl
          last_guard := by
            intro c uB huB
            rw [fin1_eq c] at huB
            cases htst : t.state with
            | done =>
              have hinvT := wellTimed_of_reachable (targetMMT p) hrt
              have hdisT : ¬ MMT.taskEnabled (targetMMT p) t.state specTimeoutTask := by
                intro hen
                have hact := (specTimeoutTask_enabled_iff p t.state).mp hen
                rw [htst] at hact
                cases hact
              have hnone := (hinvT.disabled_canon specTimeoutTask hdisT).2
              rw [hnone] at huB
              cases huB
            | active =>
              have hs_act : s.state.status = .active := hrel.status_eq.symm.trans htst
              cases hcnt : s.state.count with
              | zero =>
                obtain ⟨⟨uA, huA⟩, _, _⟩ := source_active_zero_clocks p hrs hs_act hcnt
                have hlg := hdelay.last_guard timeoutTask uA huA
                have hle := (hrel.active_zero hs_act hcnt).2 uA uB huA huB
                linarith [hrel.now_eq]
              | succ m =>
                have hs_pos : 0 < s.state.count := by
                  rw [hcnt]
                  exact Nat.zero_lt_succ m
                obtain ⟨⟨uA, huA⟩, _, _⟩ := source_active_pos_clocks p hrs hs_act hs_pos
                have hlg := hdelay.last_guard decTask uA huA
                have hle := (hrel.active_pos hs_act hs_pos).2 uA uB huA huB
                have hmul : 0 ≤ ((s.state.count - 1 : Nat) : Real) * p.hi :=
                  natCast_mul_nonneg (s.state.count - 1) (le_of_lt p.hi_pos)
                linarith [hrel.now_eq, p.grace_pos] }
      refine ⟨[.wait d], t', MMTGeneralTimed.gtaExecution_single htstep, ?_, rfl⟩
      exact
        { now_eq := by
            change t.now + d = s'.now
            linarith [hrel.now_eq, hdelay.now_eq]
          status_eq := by
            change t.state = s'.state.status
            rw [hdelay.state_eq]
            exact hrel.status_eq
          active_pos := by
            intro hact hpos
            rw [hdelay.state_eq] at hact hpos ⊢
            change t.first specTimeoutTask ≤
                s'.first decTask + ((s.state.count - 1 : Nat) : Real) * p.lo ∧
              ∀ uA uB, s'.last decTask = some uA → t.last specTimeoutTask = some uB →
                uA + ((s.state.count - 1 : Nat) : Real) * p.hi + p.grace ≤ uB
            rw [hdelay.first_eq, hdelay.last_eq]
            exact hrel.active_pos hact hpos
          active_zero := by
            intro hact hzero
            rw [hdelay.state_eq] at hact hzero
            change t.first specTimeoutTask ≤ s'.first timeoutTask ∧
              ∀ uA uB, s'.last timeoutTask = some uA → t.last specTimeoutTask = some uB →
                uA ≤ uB
            rw [hdelay.first_eq, hdelay.last_eq]
            exact hrel.active_zero hact hzero }
```
