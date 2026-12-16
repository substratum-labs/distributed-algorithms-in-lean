# Chapter 8 · An asynchronous execution model

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

I/O automata connect internal steps, observable traces and specifications.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/8"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 304 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[8.1–8.2 · Finite schedules and hiding](#section-8-1) · [§8.2.1 · Theorem 8.1 · Projecting an execution and its trace](#section-8-2) · [§8.2.1 · Theorems 8.2–8.3 · Pasting local executions](#section-8-3) · [§8.2.2 · Hiding output actions](#section-8-4) · [§8.3 · Theorem 8.4 · Projecting a fair execution](#section-8-5) · [§8.3 · Theorems 8.5–8.6 · Pasting fair executions](#section-8-6) · [§8.3 · Theorem 8.7 · Extending a finite execution fairly](#section-8-7) · [§§8.4–8.5.3 · Theorem 8.8 · When safety and liveness coincide](#section-8-8) · [§8.5.3 · Theorem 8.9 · Decomposing a trace property](#section-8-9) · [§8.5.4 · Theorem 8.10 · Composing trace guarantees](#section-8-10) · [§8.5.4 · Theorem 8.11 · Preserving a safety property](#section-8-11) · [§8.5.5 · Theorems 8.12–8.13 · Matching an execution by simulation](#section-8-12) · [§8.5.1 · Reachable-state invariants and observed histories](#section-8-13) · [§8.6 · Time bounds for asynchronous tasks](#section-8-14) · [§8.7 · Indistinguishable executions](#section-8-15) · [§8.8 · Randomized executions](#section-8-16) · [§8.5.5 · Example 8.5.6 · Two FIFO channels in series](#section-8-17) · [§8.5.3 · Example 8.5.3 · Decisions after an input](#section-8-18) · [§8.5.2 · Example 8.5.1 · Which actions can fairness guarantee?](#section-8-19) · [§8.5.4 · Example 8.5.5 · Alternating handshake](#section-8-20) · [§8.5.4 · Example 8.5.4 · Process and channel safety](#section-8-21) · [§8.9 · Origins and further reading](#section-8-22) · [§8.10 · Exercise guide](#section-8-23) · [Chapter 8 · Section-to-proof map](#section-8-24) · [§§8.1, 8.3 · Examples 8.1.3 and 8.3.1 · Executions of a single FIFO](#section-8-25) · [§8.2.1 · Example 8.2.1 · Adding stored values](#section-8-26) · [§8.3 · Example 8.3.2 · Fairness of a clock with requests](#section-8-27) · [§8.3 · Example 8.3.3 · Fair progress in the process and channel network](#section-8-28)

<a id="section-8-1"></a>

## 8.1–8.2 · Finite schedules and hiding

A finite global execution of compatible components is equivalent to executions of both signature-filtered schedules, provided every global label belongs to at least one component. Endpoints agree; the propositional execution does not record intermediate states. Hiding preserves states and steps, makes selected signature actions internal, and its finite traces are exactly the image of the original traces under deletion. The two components may use different internal schedules. Fix a finite word of external product actions. It occurs exactly when each component can produce its own external projection. The proof inserts private internal steps as needed before each visible action. The following sections cover projection, pasting and output hiding for finite and infinite executions. Section 8.3 covers fair projection, pasting and extension with prescribed inputs. Theorem 8.8 identifies the language of a property that is both safe and live. Theorem 8.9 gives separate safety and liveness conditions for any nonempty trace language. Theorem 8.10 derives a trace guarantee for a composition from guarantees proved for its components. Theorem 8.11 shows how checking which component produces each output establishes safety for a closed system. Theorems 8.12–8.13 use stepwise simulation to construct a matching specification execution with the same trace. For the invariant proof method, see [reachable states and observable histories](#section-8-13). For the elapsed-time bound, see [asynchronous task deadlines](#section-8-14). For a comparison across compositions, see [indistinguishable executions](#section-8-15). For the order of scheduling and sampling, see [randomized executions](#section-8-16). The binary composition result at the start of this section is the finite-behavior case of Proposition 3. See [Lynch and Tuttle §3](https://groups.csail.mit.edu/tds/papers/Lynch/CWI89.pdf). [Two FIFO channels in series](#section-8-17) applies Theorem 8.12 to a hidden handoff. [Decision liveness in Example 8.5.3](#section-8-18) asks how to extend any finite observation over the input/output signature. [Fair and ordinary traces in Example 8.5.1](#section-8-19) compares an output the automaton can guarantee with an input the environment can withhold. [Alternation in Example 8.5.5](#section-8-20) follows from local output preservation. [Process and channel safety in Example 8.5.4](#section-8-21) applies Theorem 8.10 to these concrete interfaces. [Chapter 8 · Section-to-proof map](#section-8-24)

<a id="section-8-2"></a>

## §8.2.1 · Theorem 8.1 · Projecting an execution and its trace

An output can synchronize its owner with several input recipients. All of them take one step on that label. Every other component keeps its old state. This state equality lets us delete any interval of unrelated steps between two local events. If the component participates only once and the rest of the system runs forever, its projection ends after that one event. The same reasoning gives one initial state for a component that never participates. To obtain the external trace, also discard the component’s internal actions. An infinite local execution can thus have a finite observable trace. Exercise 8.2 asks for proofs of Theorems 8.1–8.3. This section proves 8.1. The next section gives both pasting proofs. See [Lynch, MIT 6.852, lecture 7, slides 24–29](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/666ea5c2d621cd26c6badf37a750d290_MIT6_852JF09_lec07.pdf#page=24). [What does one component see in an infinite execution?](#ioa-indexed-projection)

| Declaration | Role in the proof | Lean source |
| --- | --- | --- |
| Compatible signatures | Each action has finitely many participants. Distinct components have disjoint outputs and cannot share an internal action. | [Compatible signatures](../DistributedAlgorithms/IOA/FamilyProduct.lean#L9) |
| Indexed product | The state is a tuple with one coordinate per component. A global input enables a successor in every participating component. The other coordinates keep their values. | [Indexed product](../DistributedAlgorithms/IOA/FamilyProduct.lean#L60) |
| Finite and infinite words | Present events occupy an initial segment of the natural numbers. A missing event ends the word. | [Finite and infinite words](../DistributedAlgorithms/IOA/Word.lean#L6) |
| Which event was retained? | The kth event carries the original label and the projected poststate. Its index counts earlier actions in the component signature. | [Which event was retained?](../DistributedAlgorithms/IOA/ExecutionPath.lean#L54) |
| States between local actions | At each global boundary, count the local events so far. The local state at that count equals the selected global coordinate, including across skipped steps. | [States between local actions](../DistributedAlgorithms/IOA/ExecutionPath.lean#L87) |
| The last local state | When no more local actions occur, the projected event word is a finite list. Its terminal state equals the coordinate at every subsequent global boundary. | [The last local state](../DistributedAlgorithms/IOA/ExecutionPath.lean#L115) |
| Execution projection | Initial coordinates satisfy the local start predicate. Each retained event takes a legal step from the state reached by earlier retained events. | [Execution projection](../DistributedAlgorithms/IOA/Projection.lean#L14) |
| Two ways to obtain the same word | Erase internal actions globally and keep the local signature, or project the path first and then erase local internal actions. Both operations produce the same word. | [Two ways to obtain the same word](../DistributedAlgorithms/IOA/Projection.lean#L20) |
| Trace projection | Take an initialized execution witnessing the product trace. Its projection witnesses that the restriction of the trace belongs to the component. | [Trace projection](../DistributedAlgorithms/IOA/Projection.lean#L27) |

Lynch, Distributed Algorithms, Chapter 8, p. 211. The claim holds for any component of a compatible countable family.

<a id="section-8-3"></a>

## §8.2.1 · Theorems 8.2–8.3 · Pasting local executions

What pins two components to the same occurrence when a label appears twice? The external word gives each occurrence a position. At a shared visible event, every participant must reach its corresponding local step, with any preceding private steps already taken. A component may also have private work after its last visible event. With countably many components, the construction must eventually include every such step. Theorem 8.2 preserves each supplied local path. Theorem 8.3 lets us choose a local execution witnessing each projected trace and then paste those executions. [Lynch’s MIT lecture, slide 30](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/666ea5c2d621cd26c6badf37a750d290_MIT6_852JF09_lec07.pdf#page=30). [Can one run reproduce every component’s history?](#ioa-indexed-pasting)

| Declaration | Role in the proof | Lean source |
| --- | --- | --- |
| Restrict the external word | Every letter of the proposed word is external to the product. On those letters, a component signature selects exactly its local external actions. | [Restrict the external word](../DistributedAlgorithms/IOA/PastingSchedule.lean#L15) |
| Give every component another turn | A countable index set admits a sequence of turns in which each component, and the attempt to take the next visible action, recurs arbitrarily late. | [Give every component another turn](../DistributedAlgorithms/IOA/PastingSchedule.lean#L198) |
| Reach each visible occurrence | If the visible position stopped advancing, each participant would reach the matching occurrence. There are only finitely many participants, so a later shared turn would find them all ready. | [Reach each visible occurrence](../DistributedAlgorithms/IOA/PastingSchedule.lean#L252) |
| Include every local occurrence | A private step gets another turn. If a component were stuck on a visible step instead, the shared sequence would eventually pass its matching occurrence, contradicting the local count. | [Include every local occurrence](../DistributedAlgorithms/IOA/PastingSchedule.lean#L273) |
| Discard idle turns | Check the letter at each occupied turn against its rank. When the ranks pass every required position, erasing idle turns gives exactly the desired word. | [Discard idle turns](../DistributedAlgorithms/IOA/SparseWord.lean#L20) |
| Interleave the action words | The constructed word of actions has the prescribed visible part. Restrict it to a component’s signature to recover all of that component’s actions, including its private steps. | [Interleave the action words](../DistributedAlgorithms/IOA/PastingSchedule.lean#L324) |
| Recover the poststate | Counting earlier actions in a participant’s signature selects its exact event and poststate, including when the same label occurs more than once. | [Recover the poststate](../DistributedAlgorithms/IOA/Pasting.lean#L79) |
| Theorem 8.2 · Paste executions | A single initialized product path realizes the given external word. Its projection is the supplied local path for each component, including its initial state and every poststate. | [Theorem 8.2 · Paste executions](../DistributedAlgorithms/IOA/Pasting.lean#L135) |
| Theorem 8.3 · Paste traces | Choose a witnessing execution for each projected trace. Pasting those executions yields a witness that the original word is a product trace. | [Theorem 8.3 · Paste traces](../DistributedAlgorithms/IOA/Pasting.lean#L150) |

Lynch, Distributed Algorithms, §8.2.1, p. 211. These declarations give the pasting proofs assigned in Exercise 8.2.

<a id="section-8-4"></a>

## §8.2.2 · Hiding output actions

A trace with a last visible event can belong to a run that keeps changing state forever. Hiding changes which labels the observer can see. Lean first compares observations of the very same run, then uses that run as a witness in both directions of the trace-set equality. For the finite-list specialization, the list describes all execution events, including internal steps. [Counter execution and its two traces](../checks/IOAExecutionHiding.lean). A counter first emits ready, emits tick 0, receives read, then emits tick 1, tick 2 and so on. Hide every indexed tick and the entire visible word is [ready, read]. After the read, every hidden tick still increases the counter. [What can an observer see after an output is hidden?](#ioa-execution-hiding)

| Declaration | Role in the proof | Lean source |
| --- | --- | --- |
| Choose outputs to hide | The membership proof restricts the selected labels to outputs. Classical decidability lets the same definition take an arbitrary set of labels. | [Choose outputs to hide](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L51) |
| Read the new signature | A selected output becomes internal. Every other label retains its original role, including inputs and labels absent from the signature. | [Read the new signature](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L55) |
| Keep the same execution | The initial predicate and transition relation still apply to the same path, with the same poststate at every event. | [Keep the same execution](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L62) |
| Compose the two filters | Reading external events after reclassification gives the same word as reading the original trace and then deleting the selected occurrences. | [Compose the two filters](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L19) |
| Recover the finite list law | When the path’s entire event sequence is a finite list, filtering its visible word agrees with filtering the list trace. | [Recover the finite list law](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L28) |
| Delete just the selected outputs | The observable word keeps every unselected external occurrence in order, even if infinitely many hidden events follow the last visible one. | [Delete just the selected outputs](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L66) |
| Characterize all traces after hiding | A hidden trace has an original trace as a preimage. Conversely, any original witnessing execution produces the filtered trace after hiding. | [Characterize all traces after hiding](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L71) |

Lynch, Distributed Algorithms, §8.2.2, p. 212. The selected labels belong to the output signature.

<a id="section-8-5"></a>

## §8.3 · Theorem 8.4 · Projecting a fair execution

Lynch partitions outputs and internal actions into tasks. A task is enabled when at least one of its actions can take a step. In an infinite fair execution, each task acts infinitely often or is disabled at infinitely many state positions. Why does this survive projection? If a component can take a task step, compatibility gives it sole control of the action. Any other component that participates accepts the action as an input. Thus another component cannot block the step. Between successive visits to a component, its state stays fixed. This accounts for both an infinite local run and a component left forever at its final state. Exercise 8.3 asks where compatibility and input enabling enter the proof. [Lynch’s lecture on I/O automata](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/666ea5c2d621cd26c6badf37a750d290_MIT6_852JF09_lec07.pdf). A clock ticks, receives one send, then ticks forever. The sender sees just [send] and ends with its ready bit false. If the clock only ticks, send stays enabled forever and the run is unfair. [Checked clock and sender executions](../checks/IOAFairProjection.lean). [When is it fair for a component to stop taking steps?](#ioa-fair-execution-projection)

| Proof step | What it establishes | Lean declaration |
| --- | --- | --- |
| Partition locally controlled actions | Each output or internal action belongs to exactly one nonempty task class. There are at most countably many classes. | [Partition locally controlled actions](../DistributedAlgorithms/IOA/TaskPartition.lean#L12) |
| Recognize an enabled task | An action in the class must have an outgoing transition at the current state. | [Recognize an enabled task](../DistributedAlgorithms/IOA/TaskPartition.lean#L31) |
| Inherit component tasks | A product task is indexed by a component and one of its classes. Compatibility keeps different owners’ classes disjoint. | [Inherit component tasks](../DistributedAlgorithms/IOA/TaskPartition.lean#L60) |
| Extend a controlled step | Keep the owner’s chosen poststate. Other participants accept the input, and absent components keep their states. | [Extend a controlled step](../DistributedAlgorithms/IOA/TaskPartition.lean#L84) |
| Compare enabledness | An inherited task is enabled in the product exactly when it is enabled at its owner’s coordinate. | [Compare enabledness](../DistributedAlgorithms/IOA/TaskPartition.lean#L103) |
| Read fairness on one path | For each task, its actions must occur arbitrarily late or the path must visit states disabling that task arbitrarily late. After the last event the state stays fixed. | [Read fairness on one path](../DistributedAlgorithms/IOA/FairProjection.lean#L20) |
| Check the last state | A finite path is fair exactly when its final state disables every task. | [Check the last state](../DistributedAlgorithms/IOA/FairProjection.lean#L33) |
| Check an infinite schedule | Every index in an infinite event stream is an actual step. The two alternatives use the event labels and the states at step boundaries. | [Check an infinite schedule](../DistributedAlgorithms/IOA/FairProjection.lean#L53) |
| Locate a stopped component | When the count of retained events is bounded, the projection is a finite list. Every task is disabled at the state after that list. | [Locate a stopped component](../DistributedAlgorithms/IOA/FairProjection.lean#L98) |
| Project the fair execution | For an infinite projection, the retained-event count eventually reaches any local index. For a finite projection, its terminal state supplies fairness. | [Project the fair execution](../DistributedAlgorithms/IOA/FairProjection.lean#L117) |
| Choose a fair witness | A word is a fair trace when an initialized fair execution has precisely that observable word. | [Choose a fair witness](../DistributedAlgorithms/IOA/FairProjection.lean#L65) |
| Project the fair trace | Project a fair witnessing execution. Its observable word is the original word restricted to the component signature by Theorem 8.1. | [Project the fair trace](../DistributedAlgorithms/IOA/FairProjection.lean#L148) |

Lynch, Distributed Algorithms, §8.3, Theorem 8.4, p. 214.

<a id="section-8-6"></a>

## §8.3 · Theorems 8.5–8.6 · Pasting fair executions

Theorem 8.2 interleaves the supplied executions so that each component sees exactly its original path, down to its private events and states. To show this interleaving is fair, pick a task and follow the component that controls it. If that component takes infinitely many steps, its later task occurrences or disabled states also appear arbitrarily late in the product. If it finishes, every task is disabled at its last state, and every later product state keeps that coordinate. The same construction works when the whole execution ends. For the trace statement, choose a fair execution witnessing each local trace and paste those witnesses. Exercise 8.3 assigns the proofs of both results. The sender emits startClock once and stops. The clock enters state 3 on that event, then reaches 5, 7, … on private ticks. Only startClock is visible. Stopping immediately gives a legal empty word, but every fair sender must emit an output, so the empty word has no fair product witness. [Checked sender and clock examples](../checks/IOAFairPasting.lean). [Can one fair execution realize all these component histories?](#ioa-fair-execution-pasting)

| Proof step | What it establishes | Lean declaration |
| --- | --- | --- |
| Lift each task’s fairness | For each inherited task, find arbitrarily late occurrences or disabled states in the product. A component that has finished stays at its disabled final state. | [Lift each task’s fairness](../DistributedAlgorithms/IOA/FairPasting.lean#L13) |
| Realize all prescribed paths | The execution constructed in Theorem 8.2 is fair. It has the specified external word and reproduces each component’s initial state, events and poststates. | [Realize all prescribed paths](../DistributedAlgorithms/IOA/FairPasting.lean#L63) |
| Paste the fair trace witnesses | Choose one fair execution for each component restriction of the word. Their pasted execution witnesses that the word is a fair product trace. | [Paste the fair trace witnesses](../DistributedAlgorithms/IOA/FairPasting.lean#L76) |

Lynch, Distributed Algorithms, §8.3, Theorems 8.5–8.6, p. 214.

<a id="section-8-7"></a>

## §8.3 · Theorem 8.7 · Extending a finite execution fairly

Fix the starting state and every action and poststate already recorded. At the last state, schedule turns for the environment and for each task. On an input turn, input enabling supplies a transition for the next prescribed occurrence. On a task turn, take an enabled step if there is one. Erase idle turns. If the execution continues forever, every continuously enabled task gets arbitrarily late opportunities to act. If the execution ends, every task is disabled in the terminal state. Only input turns can add an input to the suffix. Taking the empty input word gives a fair extension with no further inputs. For a finite visible trace, cut a witness after its last visible event, even if that witness continues internally forever. Apply the execution construction at that cut. The resulting trace preserves the visible prefix and the chosen inputs follow the cut in order. In the gate example, one press leaves a send pending. With no later inputs a fair continuation sends once and stops. After a visible press, two further presses count as two suffix inputs. Another automaton can receive presses forever while starving both internal tasks. Its fair witness receives the same presses and performs each task infinitely often. [Checked gate and persistent-task examples](../checks/IOAFairExtension.lean). [Which inputs can follow this history in a fair execution?](#ioa-fair-execution-extension)

| Proof step | What it establishes | Lean declaration |
| --- | --- | --- |
| Schedule a fair continuation | From any state, interleave the prescribed input occurrences with turns for the countably many tasks. The packed events form a legal, fair path fragment with exactly those inputs. | [Schedule a fair continuation](../DistributedAlgorithms/IOA/FairExtensionSchedule.lean#L216) |
| Keep every prefix state | At every boundary through the last prefix event, the joined path has the state recorded by the original execution. | [Keep every prefix state](../DistributedAlgorithms/IOA/FairExtensionPrefix.lean#L101) |
| Cut a finite visible history | Keep the events and poststates through the last visible action. An empty visible history has a zero-event cut, even when the witness takes infinitely many internal steps. | [Cut a finite visible history](../DistributedAlgorithms/IOA/FairExtensionPrefix.lean#L146) |
| Recognize a finite trace | A finite word has an execution-path witness exactly when it has a finite execution witness with the same trace. | [Recognize a finite trace](../DistributedAlgorithms/IOA/FairExtensionPrefix.lean#L227) |
| 8.7(3) · Choose the later inputs | Extend the supplied finite execution from its last state. The input restriction of the suffix equals the prescribed word at every position. | [8.7(3) · Choose the later inputs](../DistributedAlgorithms/IOA/FairExtension.lean#L26) |
| 8.7(1) · Extend the execution | Choose the empty input word. The resulting execution is fair and preserves the original events and poststates. | [8.7(1) · Extend the execution](../DistributedAlgorithms/IOA/FairExtension.lean#L50) |
| 8.7(2) · Extend the trace | Observe a fair extension. At every index within the original finite trace, the extended trace has the same action. | [8.7(2) · Extend the trace](../DistributedAlgorithms/IOA/FairExtension.lean#L57) |
| 8.7(4) · Locate both sides of the cut | One fair execution supplies both witnesses. Its finite prefix has the given observable trace and its suffix has precisely the chosen inputs. | [8.7(4) · Locate both sides of the cut](../DistributedAlgorithms/IOA/FairExtension.lean#L36) |

Lynch, Distributed Algorithms, §8.3, Theorem 8.7, p. 215. Exercise 8.7 assigns the proof.

<a id="section-8-8"></a>

## §§8.4–8.5.3 · Theorem 8.8 · When safety and liveness coincide

Lynch models a problem’s inputs and outputs as input and output actions (§8.4, pp. 215–216). An automaton and a trace property must assign the same input and output roles. Section 8.5.2 distinguishes inclusion of all observable traces from inclusion of fair traces. Theorem 8.8 (§8.5.3, p. 220) concerns the language on the interface itself. Safety requires a nonempty language closed under finite prefixes and limits of increasing finite prefixes. Liveness permits a finite word to serve as its own extension. Every finite prefix of an infinite word is therefore accepted, and its limit is the original infinite word. In the checked sequence ack, receive, alarm, a property that forbids alarm accepts each proper prefix. It rejects the full sequence and every extension, because the third action persists. [Checked alarm and finite-word examples](../checks/IOATraceProperty.lean#L48) For example, the language of all finite words is live. Over an alphabet with an input action, the prefixes consisting of one, two, then arbitrarily many copies of that input are finite. Their infinite limit falls outside the language. [Which words can a property exclude if it is both safe and live?](#ioa-trace-safety-liveness)

| Proof step | Reason | Lean declaration |
| --- | --- | --- |
| Matching the interface | Both automata and properties distinguish input from output. Matching compares the two roles separately for every action. | [Matching the interface](../DistributedAlgorithms/IOA/TraceProperty.lean#L17) |
| Words over the external signature | Every accepted word uses only actions declared in the interface, including when the ambient action type contains other letters. | [Words over the external signature](../DistributedAlgorithms/IOA/TraceProperty.lean#L23) |
| Satisfaction on all traces | Every observable trace of an initialized execution must belong to the language, and the two external signatures must match. | [Satisfaction on all traces](../DistributedAlgorithms/IOA/TraceProperty.lean#L31) |
| Satisfaction on fair traces | The chosen task partition determines which executions are fair. Inclusion is required for traces witnessed by those executions. | [Satisfaction on fair traces](../DistributedAlgorithms/IOA/TraceProperty.lean#L35) |
| The prefix order | An extension keeps the letter at each occupied position of the shorter word. This definition also lets a word extend itself. | [The prefix order](../DistributedAlgorithms/IOA/TracePropertyPrefix.lean#L7) |
| The limit of an increasing chain | A letter occurs in the union exactly when some stage has it at the same position. This union is the least word extending every stage. | [The limit of an increasing chain](../DistributedAlgorithms/IOA/TracePropertyPrefix.lean#L88) |
| Recovering a word from its finite cuts | Reading at most n letters produces a finite prefix. As n grows, these prefixes have the original word as their least upper bound. | [Recovering a word from its finite cuts](../DistributedAlgorithms/IOA/TracePropertyPrefix.lean#L152) |
| The three safety conditions | At least one word is accepted. Each finite prefix of an accepted word and each limit of an increasing chain of accepted finite words is accepted. | [The three safety conditions](../DistributedAlgorithms/IOA/TraceProperty.lean#L39) |
| A continuation for every finite word | Each finite word over the signature has an accepted extension. Equality is allowed, which also covers the empty signature. | [A continuation for every finite word](../DistributedAlgorithms/IOA/TraceProperty.lean#L48) |
| Why finite words are accepted | Liveness supplies an accepted extension. Safety brings acceptance back to the finite prefix we started with. | [Why finite words are accepted](../DistributedAlgorithms/IOA/TraceProperty.lean#L54) |
| Why infinite words are accepted | The finite argument applies to every finite cut of the stream. Limit closure then admits the stream itself. | [Why infinite words are accepted](../DistributedAlgorithms/IOA/TraceProperty.lean#L60) |
| Theorem 8.8 · The whole external language | An arbitrary word is finite or infinite. Safety and liveness admit either form over the signature. The signature condition on trace properties excludes every word containing an undeclared action. | [Theorem 8.8 · The whole external language](../DistributedAlgorithms/IOA/TraceProperty.lean#L69) |

Theorem 8.8, from the external signature to the entire language

<a id="section-8-9"></a>

## §8.5.3 · Theorem 8.9 · Decomposing a trace property

In Lynch, Distributed Algorithms, §8.5.3, pp. 220–221, both factors retain every input and output role. The safety factor accepts a word if each of its finite prefixes has a continuation in the original language. The liveness factor keeps the original language and adds each finite word over the signature with no such continuation. A word added in this way is already excluded by safety. Hence their intersection recovers the specification on finite and infinite words. [How can a safety condition and a liveness condition together specify exactly the original traces?](#ioa-trace-property-decomposition)

| Proof step | Reason | Lean declaration |
| --- | --- | --- |
| Find a finite prefix in one stage | For a nonempty prefix, choose a stage containing its last letter. A word has no gaps, and the stage agrees with the limit at every occupied position. The empty prefix already fits at stage zero. | [Find a finite prefix in one stage](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L9) |
| Can this observation still satisfy the specification? | A finite observation has an extension if some accepted word begins with it. The accepted word may end at the observation itself. | [Can this observation still satisfy the specification?](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L36) |
| Keep every possibility that survives finite observation | Each finite prefix must have an accepted extension. Different prefixes of an infinite word can use different extensions. | [Keep every possibility that survives finite observation](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L40) |
| Use the whole finite word as a prefix | For a finite word it suffices to find one accepted extension of the whole word. That extension also works for every shorter prefix. | [Use the whole finite word as a prefix](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L58) |
| Verify the safety conditions | An original member witnesses nonemptiness. Prefix closure follows by taking a shorter observation. For an increasing chain, any finite observation of its limit already occurs at one stage, where it has an accepted extension. | [Verify the safety conditions](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L65) |
| Why this is the smallest safety closure | Any safety language containing the specification must keep the finite cuts of each word in the closure. They are prefixes of original members, and their least upper bound is the word itself. | [Why this is the smallest safety closure](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L73) |
| Add finite observations that can no longer succeed | Keep every original member. Add exactly the finite words over the interface for which no original member begins with that word. | [Add finite observations that can no longer succeed](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L84) |
| Find an extension for every finite observation | Use an original extension when one exists. Otherwise the finite observation is one of the added members and serves as its own extension. | [Find an extension for every finite observation](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L94) |
| Recover the original language | Every original word passes both tests. A finite extra member of the liveness factor cannot pass the safety test, since that would supply the original extension it lacks. | [Recover the original language](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L101) |
| Theorem 8.9 on the same interface | The two factors have exactly the original input and output signature. For every ambient word, acceptance in the original language is equivalent to acceptance by both factors. | [Theorem 8.9 on the same interface](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L108) |

Theorem 8.9 and its supporting declarations

<a id="section-8-10"></a>

## §8.5.4 · Theorem 8.10 · Composing trace guarantees

Lynch, Distributed Algorithms, §8.5.2, pp. 217–218 and §8.5.4, p. 221. When one component produces an action and another accepts it as input, the composition exposes it as an output. Take any trace of the product automaton. Theorem 8.1 supplies a component trace for each projection, so each component guarantee applies. If the guarantees cover only fair traces, start with a fair product trace under the inherited tasks. Theorem 8.4 supplies the fairness of each projection. [Sender and receiver checks](../checks/IOATracePropertyComposition.lean). [When does checking each component establish a guarantee for the whole system?](#ioa-trace-property-composition)

| Proof step | Reason | Lean declaration |
| --- | --- | --- |
| Check the property interfaces | Each output has at most one owner. Only finitely many components see any one action. Both facts pass from the automata to the matching external signatures. | [Check the property interfaces](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L25) |
| Identify the product outputs | An action is a product output exactly when some component declares it as an output. Other components may receive it as an input. | [Identify the product outputs](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L47) |
| Identify the product inputs | An action is a product input when at least one component lists it as an input and no component owns it as an output. | [Identify the product inputs](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L55) |
| Match the two product interfaces | Match the input roles and the output roles separately. A private internal action of one automaton cannot also be an input of another. | [Match the two product interfaces](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L64) |
| Recognize a product word | Check that every letter is globally visible and that each component accepts its own projection. A foreign letter can disappear from every projection. | [Recognize a product word](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L110) |
| Compare the two projections | For a word over the product interface, a component’s full automaton signature retains exactly the same subsequence as its external property signature. | [Compare the two projections](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L117) |
| Apply ordinary trace projection | Start with a trace of the composition. Its projection is a trace of each component by Theorem 8.1. Each local guarantee therefore applies to the corresponding subsequence. | [Apply ordinary trace projection](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L129) |
| Apply fair trace projection | Give the countable family its inherited task partition. Theorem 8.4 projects a fair trace to a fair trace of each component, so the local fair-trace guarantees suffice. | [Apply fair trace projection](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L141) |

The ordinary and fair trace clauses of Theorem 8.10

<a id="section-8-11"></a>

## §8.5.4 · Theorem 8.11 · Preserving a safety property

Lynch, §8.5.4, pp. 222–224. Choose a safety property whose actions exclude the system’s internal actions and whose inputs exclude its outputs. Each output of a compatible product has an owner. Projecting to that owner lets its local preservation proof justify the next output. In a closed system every visible step is an output. Starting with the empty trace, the preservation test then applies at each finite step. Safety closes the passage to an infinite trace. If the property alphabet is contained in the external alphabet, the guarantee concerns the projection onto the property. If the alphabets agree, it covers the trace itself. Exercise 8.15 supplies the proof of all three clauses. A source can output grant and accept tick as an input. It preserves the grant-only rule, yet the environment can issue a tick immediately. In the closed example, tick is an output outside the property alphabet. One grant followed by ticks forever projects to the accepted one-letter word. The full stream fails the rule at its second letter. [How can each component check just its own outputs?](#ioa-safety-property-preservation)

| Declaration | Role in the proof | Lean source |
| --- | --- | --- |
| Identify a closed automaton | A closed automaton has no input actions. Its visible steps must be outputs. | [Identify a closed automaton](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L8) |
| Check the next output | A finite history may contain foreign actions. Exclude the automaton’s internal actions, then compare the extended history projected to the automaton with its projection to the property. | [Check the next output](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L13) |
| Find the output owner | Trace projection supplies a legal local trace at the component that produced the output. Its preservation test applies to the same ambient history. | [Find the output owner](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L40) |
| Project a closed-system trace | Induction justifies each finite execution prefix. The filtered prefixes have the projected word as their limit, even when it has only finitely many actions. | [Project a closed-system trace](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L175) |
| Recover the entire trace | When the external and property alphabets agree, filtering retains every visible action. Projected acceptance gives acceptance of the original word. | [Recover the entire trace](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L201) |
| Apply all three clauses | Local preservation gives product preservation. Closing the product gives projected or full trace inclusion, according to its alphabet. | [Apply all three clauses](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L211) |

Lynch, Theorem 8.11. The two closed-system conclusions use different alphabet assumptions.

<a id="section-8-12"></a>

## §8.5.5 · Theorems 8.12–8.13 · Matching an execution by simulation

Lynch, §8.5.5, pp. 224–228. The implementation and specification have the same input and output actions. The step condition applies at a pair of related, reachable states. Adding the length of each matching fragment gives the index of the next specification boundary. An empty fragment repeats an index, while a fragment of several steps advances it by several positions. These boundaries exhaust the constructed execution. Corresponding states are related, and matching successive segments preserves the complete visible word. Thus every ordinary implementation trace is a specification trace. Exercise 8.16 assigns the proof of Theorem 8.12. Transferring liveness also requires a progress argument. [How can one implementation step correspond to several specification steps?](#ioa-simulation-execution-correspondence)

| Proof step | Meaning | Lean declaration |
| --- | --- | --- |
| Reachable states | A finite execution from a start state reaches this state. | [Reachable states](../DistributedAlgorithms/IOA/Simulation.lean#L9) |
| Match one step | Every implementation start has a related specification start. From related reachable states, match each step by a finite fragment with the same visible actions. | [Match one step](../DistributedAlgorithms/IOA/Simulation.lean#L13) |
| Match execution boundaries | A nondecreasing index map starts at zero. Every target position lies at or before a mapped boundary. States at matched boundaries are related, and each intervening segment has the required trace. | [Match execution boundaries](../DistributedAlgorithms/IOA/SimulationCorrespondence.lean#L31) |
| Construct a matching execution | Theorem 8.13. Choose successive legal fragments and take the union of their growing prefixes. Every event of the resulting specification execution belongs to a chosen fragment. | [Construct a matching execution](../DistributedAlgorithms/IOA/Simulation.lean#L160) |
| When the target stops | The specification execution is finite exactly when the matching boundary indices have a common upper bound. An infinite implementation can keep taking hidden steps at the same specification boundary. | [When the target stops](../DistributedAlgorithms/IOA/SimulationCorrespondence.lean#L51) |
| Recover the complete trace | Equal observations on each matching segment give the same complete observable word. Exhaustion ensures that no target event falls beyond all the matched prefixes. | [Recover the complete trace](../DistributedAlgorithms/IOA/SimulationCorrespondence.lean#L183) |
| Transfer ordinary traces | Theorem 8.12. Pick an implementation execution for any given trace. Its matching specification execution witnesses that very trace. | [Transfer ordinary traces](../DistributedAlgorithms/IOA/Simulation.lean#L172) |

From a local step match to an entire execution.

<a id="section-8-13"></a>

## §8.5.1 · Reachable-state invariants and observed histories

Lynch gives the invariant rule in §8.5.1 (p. 216), the validity specification in Example 8.5.2 (§8.5.3, p. 218), and the history construction on p. 219. Add a history to the automaton state. Start with an empty list, append each input or output, and leave the list alone on internal steps. Projecting a reachable history gives a finite trace. Conversely, each finite trace has a run of the augmented machine that records it. In the example, a decision at position j needs an input of the same value at some position i < j. A violation has a finite witness even if the execution continues forever. For a safety property the observations of finite execution prefixes determine the whole trace, including a finite trace produced by an infinite run. With matching signatures, this gives a step-by-step test for validity. The [checked examples](../checks/IOAInvariants.lean) include a machine that can decide a value it never received. [How can a state record whether each decision had a matching input?](#ioa-reachable-state-invariants)

| Proof step | What it establishes | Lean source |
| --- | --- | --- |
| Invariant | A state predicate holds at every endpoint reachable from a start state. | [Invariant](../DistributedAlgorithms/IOA/Invariants.lean#L11) |
| Induct over steps | Check every initial state and preserve the predicate from each reachable prestate. Reachability allows previously proved invariants to be used in the step. | [Induct over steps](../DistributedAlgorithms/IOA/Invariants.lean#L21) |
| Reach a path boundary | The first n transitions of an initialized path witness reachability of the state there. Beyond a finite path the endpoint repeats. | [Reach a path boundary](../DistributedAlgorithms/IOA/Simulation.lean#L30) |
| Record external actions | Pair the state with an initially empty list. Each transition appends its visible contribution. | [Record external actions](../DistributedAlgorithms/IOA/Invariants.lean#L37) |
| Preserve enablement | At any state and for any history, the augmented machine enables exactly the same actions as the original state. | [Preserve enablement](../DistributedAlgorithms/IOA/Invariants.lean#L51) |
| Recover exactly the finite traces | A list occurs in some reachable augmented state exactly when it is a finite trace of the original automaton. | [Recover exactly the finite traces](../DistributedAlgorithms/IOA/Invariants.lean#L78) |
| Pass from finite traces to all traces | For safety properties, project finite execution prefixes, then take their limit to obtain the full observation. | [Pass from finite traces to all traces](../DistributedAlgorithms/IOA/Invariants.lean#L159) |
| Find the earlier matching input | For each decision of v at position i, find an input of v at a strictly smaller index. | [Find the earlier matching input](../DistributedAlgorithms/IOA/Invariants.lean#L202) |
| Prove validity is safety | An accepted prefix retains the input that justifies each decision in it. A decision in a chain limit already occurs at a finite stage. | [Prove validity is safety](../DistributedAlgorithms/IOA/Invariants.lean#L215) |
| Characterize validity by a state invariant | With matching external signatures, the automaton satisfies validity exactly when every reachable history is accepted. | [Characterize validity by a state invariant](../DistributedAlgorithms/IOA/Invariants.lean#L242) |
| Prove validity at each transition | The empty history satisfies validity. For a particular automaton, prove that each reachable step preserves it to obtain validity on all ordinary traces. | [Prove validity at each transition](../DistributedAlgorithms/IOA/Invariants.lean#L251) |

From reachable states to the input that justifies a decision.

<a id="section-8-14"></a>

## §8.6 · Time bounds for asynchronous tasks

Lynch §8.6 (pp. 228–229) defines elapsed time by taking the supremum over admissible assignments of timestamps to the same execution. Example 8.6.1 uses the processes and FIFO channels of Examples 8.1.1, 8.1.2 and 8.2.1. Each ordered pair of distinct processes has its own send task and its own channel. Here each message is a process value. Delivering the FIFO head therefore fills the slot for its sender, even when other messages are queued. In the larger alphabet of Example 8.3.3, a channel-only message can precede the first process value. Its delivery leaves that slot unchanged. Subsequent inputs and deliveries can overwrite filled entries. Once every entry is filled, the decision task stays enabled. The bound starts at the last first input, whose arrival the environment controls. For two designated events, elapsed time is their nonnegative timestamp difference. If the end is earlier, the remaining wait is zero. The example takes the latest first decision in event order, which also handles simultaneous timestamps. For a pair of present events, the supremum ranges over clocks admitted by this execution. An unbounded set of durations has value infinity. The finite task family and positive deadlines admit a clock even on an infinite fair execution. In the [checked examples](../checks/IOATaskDeadlines.lean), two processes attain time 3 with unit deadlines. On another fair path, removing a deadline makes the supremum infinite. [How soon must everyone decide after the last first input?](#ioa-asynchronous-task-deadlines)

| Proof step | What it establishes | Lean source |
| --- | --- | --- |
| Admissible timestamps | Time starts at zero. Every finite deadline includes the event that serves or disables the task. Infinite paths require divergent time. | [Admissible timestamps](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L25) |
| First closing event | Choose the earliest closing event. Its timestamp lies within the deadline even when adjacent events share a time. | [First closing event](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L221) |
| Time from the origin | For a present event, take its latest possible timestamp as a supremum over the clocks of the fixed execution. | [Time from the origin](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L41) |
| Time between events | For each clock take the nonnegative difference between the two timestamps. The supremum of those differences may be infinite. | [Time between events](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L45) |
| Bounding the supremum | A bound on the elapsed time is equivalent to the same bound for every admissible clock on this execution. | [Bounding the supremum](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L51) |
| Building a clock | Divide a fair path into finite blocks in which each task acts or is disabled. A wait starting inside one block closes by the end of the next. | [Building a clock](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L152) |
| Process and channel steps | An input overwrites the process’s own entry. A send appends that value to a queue. Delivery removes the head. A full vector permits a decision without consuming any value. | [Process and channel steps](../DistributedAlgorithms/IOA/DecisionNetwork.lean#L50) |
| Task ownership | Each directed edge has a send task and a delivery task. Each process has a decision task. Inputs have no task deadline. | [Task ownership](../DistributedAlgorithms/IOA/DecisionNetwork.lean#L81) |
| A clock for every fair run | Advance time by half the smaller deadline per block. This supplies an admissible clock for any positive ℓ and d. | [A clock for every fair run](../DistributedAlgorithms/IOA/TimeToDecide.lean#L30) |
| Starting event | Select each process’s first input and use the latest of those event positions as the common reference. | [Starting event](../DistributedAlgorithms/IOA/TimeToDecide.lean#L24) |
| A value reaches a neighbor | A sender with a filled own entry can send within ℓ. Within a further d, the receiver has a value from that sender, including when an older message was first in the queue. | [A value reaches a neighbor](../DistributedAlgorithms/IOA/TimeToDecide.lean#L94) |
| A complete vector | For each receiver take the latest of its finitely many filling events. Earlier entries stay filled, so the receiver is ready within ℓ + d. | [A complete vector](../DistributedAlgorithms/IOA/TimeToDecide.lean#L118) |
| Service of a ready process | A complete vector keeps the decision task enabled. Its next service costs at most one additional process deadline ℓ. | [Service of a ready process](../DistributedAlgorithms/IOA/TimeToDecide.lean#L136) |
| Existence of first decisions | Choose one admissible clock and apply the service bound to each process. The resulting decision occurrences belong to the underlying execution. | [Existence of first decisions](../DistributedAlgorithms/IOA/TimeToDecide.lean#L149) |
| Finishing event | Select each process’s first decision, then take the latest event position among them. | [Finishing event](../DistributedAlgorithms/IOA/TimeToDecide.lean#L27) |
| Decision time in Example 8.6.1 | On a fair execution of the finite nonempty network, once every process has an input, the worst elapsed time between these endpoints is at most d + 2ℓ. | [Decision time in Example 8.6.1](../DistributedAlgorithms/IOA/TimeToDecide.lean#L158) |

Time from the last first input through sends and deliveries to a decision at every process.

<a id="section-8-15"></a>

## §8.7 · Indistinguishable executions

Lynch (§8.7, p. 229) compares executions of two compositions that contain the same automaton. An action taken only by a neighbor disappears from the projection. An internal action of the shared automaton stays, together with its successor state. To compare states at two global boundaries, count how many actions the automaton has taken at each. Equal local executions give equal states whenever those counts agree, even if the global indices differ. In the [checked examples](../checks/IOAIndistinguishability.lean), the external trace consists of one sample. The recorder can store either bit when it samples. It can also take a private inspection step that leaves the bit unchanged. Either difference can distinguish local executions with the same external trace. [When do two schedules look the same to one component?](#ioa-local-execution-indistinguishability)

| Declaration | What it establishes | Lean source |
| --- | --- | --- |
| Compare the local executions | The coordinate maps locate the same automaton in the two system states. Equality includes its starting state and every retained action and successor state. | [Compare the local executions](../DistributedAlgorithms/IOA/Indistinguishability.lean#L21) |
| Read the local external trace | Keeping only external action labels in two equal local paths gives the same word. | [Read the local external trace](../DistributedAlgorithms/IOA/Indistinguishability.lean#L33) |
| Restrict the global traces | When each composition’s visibility agrees with the component’s on its signature, filtering both global traces to that signature yields equal words. | [Restrict the global traces](../DistributedAlgorithms/IOA/Indistinguishability.lean#L38) |
| Align the two local states | In legal runs, each product step follows the component’s participation rule. At boundaries with the same count of component events, both coordinates give the state at that position in the common local path. | [Align the two local states](../DistributedAlgorithms/IOA/Indistinguishability.lean#L49) |

The local execution and its consequences

<a id="section-8-16"></a>

## §8.8 · Randomized executions

Lynch (§8.8, pp. 229–230) allows a probabilistic I/O automaton to have several transitions available in the same state. The scheduler selects one transition, fixing both the action and the distribution of successor states. The ordinary automaton N(A) has one step for each possible successor of each available transition. A point mass gives a deterministic successor. The scheduler is fair only if every execution generated by its choices satisfies ordinary task fairness. A claim about success probability may then be required for every input and every fair scheduler. See the [checked examples](../checks/IOAProbabilisticExecution.lean). A fair coin is tossed once. Heads disables the only output task and the scheduler stops. Tails leaves that task enabled, but the scheduler supplies input ticks forever. Both paths follow the same policy, so the tails path suffices to disprove its fairness. The Lean model uses discrete probability masses whose positive support is at most countable. Its probabilities describe individual draws. [What does a fair scheduler have to guarantee before the next random draw?](#ioa-probabilistic-executions)

| Declaration | What it establishes | Lean source |
| --- | --- | --- |
| Form the ordinary automaton | Keep the initial states and action roles. Each successor with positive mass in an available transition gives an ordinary step. | [Form the ordinary automaton](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L32) |
| Recover an ordinary edge | Putting a point mass at the destination of every ordinary edge recovers exactly the original step relation. | [Recover an ordinary edge](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L55) |
| Follow one fixed scheduler | The path starts at the chosen initial state. At each boundary its event must match the selected action and a supported outcome. A finite path ends only when the scheduler chooses to stop. | [Follow one fixed scheduler](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L116) |
| Check legality along the path | Initialization and the choices at individual boundaries imply that the whole path is an execution of the ordinary automaton. | [Check legality along the path](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L121) |
| Identify the endpoint | For a finite resolution, keeping the actions gives an initialized ordinary execution ending at the state after its last event. | [Identify the endpoint](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L130) |
| Construct a supported path | Every selected distribution has a possible successor. Choosing one at each step constructs a resolution, including the case where the scheduler stops. | [Construct a supported path](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L137) |
| Test every possible execution | A scheduler satisfies task fairness exactly when every supported resolution is an initialized fair execution of its ordinary automaton. | [Test every possible execution](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L179) |

From a randomized transition to an ordinary execution

<a id="section-8-17"></a>

## §8.5.5 · Example 8.5.6 · Two FIFO channels in series

Lynch, §8.5.5, Example 8.5.6, pp. 225–227, connects two copies of the FIFO in Example 8.1.1. External sends enter B and external receives leave A. Between them, B and A synchronize on pass(m). Hide that port and read the queues from the delivery end. This gives one queue whose sends and receives reproduce the visible history. The claim allows a run to stop with messages pending and requires neither fair scheduling nor a delivery deadline. [Why can C stand still when B hands a message to A?](#ioa-serial-fifo) In the [checked two-message execution](../checks/IOASerialFIFO.lean), the downstream channel refuses the second message while the first is at its head.

| Proof step | Queue behavior | Lean source |
| --- | --- | --- |
| Label a message | Pair a message with send, pass, or receive. Participation depends only on the port, so choosing a channel never requires a comparison of message values. | [Port](../DistributedAlgorithms/IOA/SerialFIFO.lean#L8-L11) |
| Give a queue its two ports | The only start queue is empty. Any input can append one message. An output carrying m can take a queue to t exactly when the old queue is m followed by t. | [channel](../DistributedAlgorithms/IOA/SerialFIFO.lean#L15-L33) |
| Enter through B | B accepts send and offers its head on pass. A receive takes no step at B. | [upstream](../DistributedAlgorithms/IOA/SerialFIFO.lean#L36) |
| Leave through A | A accepts the message on pass and offers its oldest message on receive. | [downstream](../DistributedAlgorithms/IOA/SerialFIFO.lean#L35) |
| Specify one queue | C uses send for input and receive for output. Its signature contains no pass, so its execution can match a handoff by staying in place. | [single](../DistributedAlgorithms/IOA/SerialFIFO.lean#L37) |
| Check the shared port | B owns the pass output and A takes it as input. Each other port belongs to one component. Checking these three cases proves compatibility for every message. | [compatible](../DistributedAlgorithms/IOA/SerialFIFO.lean#L39-L42) |
| Compose, then hide | Form the product in state order (A, B). A single pass step requires both local transitions. Hiding every pass preserves those steps and makes their labels internal. | [series](../DistributedAlgorithms/IOA/SerialFIFO.lean#L44-L46) |
| Read from the delivery end | Read A from head to tail, then B from head to tail. When both hold messages, every message at A crossed the shared port before any message still at B. | [Represents](../DistributedAlgorithms/IOA/SerialFIFO.lean#L48-L49) |
| Follow both messages | After two sends the whole queue is at B. The first pass leaves [x] at A and [y] at B. The second puts both at A in their original order. | [twoMessagePath](../DistributedAlgorithms/IOA/SerialFIFO.lean#L83-L88) |
| Check the six transitions | Both queues start empty. At each listed event the poststate satisfies the product step, including both participants at each pass. | [twoMessage_execution](../DistributedAlgorithms/IOA/SerialFIFO.lean#L90-L96) |
| Try receiving the second message | Choose distinct x and y. In state ([x], [y]), receiving y would require y to be the head of [x]. Hence there is no possible successor for that output. | [twoMessage_refusal](../DistributedAlgorithms/IOA/SerialFIFO.lean#L98-L103) |
| Erase the two handoffs | Project the six events of that path through the external signature of the hidden product. The word contains send(x), send(y), receive(x), receive(y), in that order. | [twoMessage_observable](../DistributedAlgorithms/IOA/SerialFIFO.lean#L105-L110) |
| Match each kind of step | Send appends at the far end of the concatenation. Receive removes its first element. A pass changes A ++ (m :: tail) into (A ++ [m]) ++ tail, the same list. Its match in C is the empty execution at that list. | [simulation](../DistributedAlgorithms/IOA/SerialFIFO.lean#L51-L75) |
| Apply Theorem 8.12 | Apply the existing simulation theorem to the channel relation. Given an initialized execution of the series, the single FIFO admits its complete observable word, whether finite or infinite. | [trace_inclusion](../DistributedAlgorithms/IOA/SerialFIFO.lean#L77-L81) |

From the channel ports to initialized trace inclusion.

<a id="section-8-18"></a>

## §8.5.3 · Example 8.5.3 · Decisions after an input

In Lynch’s Example 8.5.3 (p. 219), an input creates an obligation about later positions. One rule asks for a later decision of any value. The other asks for decisions arbitrarily far beyond the input. The [checked traces](../checks/IOADecisionLiveness.lean) distinguish them. In [init false, decide true], the decision at position 1 answers the input at 0, but there is no decision beyond 1. Append init true and both rules fail at position 2. The empty word and a word consisting only of outputs satisfy both. [How can one more decision suffice for one rule while the other needs infinitely many?](#ioa-decision-liveness)

| Proof step | Reason | Lean source |
| --- | --- | --- |
| Fix the alphabet | The signature admits init(v) as input and decide(v) as output. The ambient label other is absent. | [signature](../DistributedAlgorithms/IOA/Invariants.lean#L195-L200) |
| A continuation for every finite word | Each finite word over the signature has an accepted extension. Equality is allowed, which also covers the empty signature. | [IsLive](../DistributedAlgorithms/IOA/TraceProperty.lean#L48-L50) |
| Locate a response | For an input at i, choose a decision position j strictly greater than i. Its value d is quantified independently of the input value. | [singleDecision](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L9-L14) |
| Append one output | For a prefix of length n containing an input, append a decision at n. Every input lies before n, so the same output answers all of them. | [singleDecision_isLive](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L24-L47) |
| Ask for another response | Given an input position i and any bound k, find a decision beyond both. Choosing k at the last observed decision forces a later one. | [recurringDecision](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L16-L22) |
| Append an infinite tail | Keep the first n letters and put the same decision at every position from n onward. For any i and k, position n + max(i, k) + 1 lies in the tail and exceeds both bounds. | [recurringDecision_isLive](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L49-L70) |

Each liveness theorem constructs its own accepted extension.

<a id="section-8-19"></a>

## §8.5.2 · Example 8.5.1 · Which actions can fairness guarantee?

Lynch, §8.5.2, Example 8.5.1 (printed p. 217). The external alphabet has input 0 and outputs 1 and 2. At the emitter’s only state, stopping immediately gives the empty ordinary trace. Task {1} remains enabled, so stopping after any finite number of steps is unfair. On an infinite fair execution the task must act arbitrarily late. For example, the stream 1, 1, … serves {1} on every step while {2} stays disabled. This fair word satisfies the output property and violates the input property. For an arbitrary automaton with this interface, initialization still supplies the zero-step execution. Theorem 8.7 also supplies a fair execution with empty input projection, even when the automaton can take internal steps. [Checked empty and all-1 traces](../checks/IOAFairOutputTraces.lean#L6-L47) [Why can every fair trace contain 1 while a fair trace can omit 0?](#ioa-fair-output-traces) [Locate the no-input proof in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/8/DistributedAlgorithms.IOA.FairOutputTraces.not_fairly_satisfies_zero)

| Proof step | Reason | Lean declaration |
| --- | --- | --- |
| The three letters and private labels | A separate type supplies any additional labels an automaton may use internally. | [Action](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L9-L11) |
| Fix the external roles | The property assigns input to 0 and output to both 1 and 2. Every other label is absent from its signature. | [interface](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L15-L21) |
| Find a letter in the word | Every occupied position must carry an external action. At least one position must carry the specified letter. This test applies to finite and infinite words. | [contains](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L23-L27) |
| Require an output 1 | An occurrence of 1 anywhere in the external word suffices. | [containsOne](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L29) |
| Require an input 0 | An occurrence of 0 anywhere in the external word suffices. | [containsZero](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L30) |
| Build the one-state automaton | Its only state is initial. Input 0 and output 1 each have a self-loop. Output 2 belongs to the signature and has no transition. | [emitter](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L32-L41) |
| Give each output a singleton task | The two tasks cover the locally controlled actions. A step of the task for 1 can only emit 1. | [tasks](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L43-L52) |
| Every fair trace contains 1 | Task {1} is enabled at every state. Fairness therefore supplies an occurrence, which survives the external projection. A finite path cannot end with all tasks disabled. | [fairly_satisfies_one](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L66-L79) |
| Take zero steps | Choose an initial state using Automaton.initialized. The execution of length zero there has the empty observable word. | [empty_trace](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L81-L84) |
| Ordinary satisfaction fails for every automaton | Ordinary satisfaction tests the empty trace too. That word has no position witnessing an output 1. | [not_satisfies_one](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L86-L90) |
| Schedule a fair continuation | From any state, interleave the prescribed input occurrences with turns for the countably many tasks. The packed events form a legal, fair path fragment with exactly those inputs. | [exists_suffix](../DistributedAlgorithms/IOA/FairExtensionSchedule.lean#L216-L221) |
| Start a fair execution with no inputs | Apply the suffix construction at an initial state with the empty input word. TaskPartition.countable supplies the scheduling assumption. The resulting legal fair path starts at the chosen state. | [fair_execution_without_inputs](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L92-L98) |
| Fair satisfaction cannot guarantee input 0 | A visible 0 in this execution would come from an action labeled 0. Matching the input roles would retain it in the input projection, whose word is empty. | [not_fairly_satisfies_zero](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L100-L112) |

Lynch, §8.5.2, Example 8.5.1, printed p. 217.

<a id="section-8-20"></a>

## §8.5.4 · Example 8.5.5 · Alternating handshake

Lynch, Distributed Algorithms, §8.5.4, Example 8.5.5, printed pp. 223–224. The empty word, every finite prefix of abab…, and the infinite stream itself form the safety language. A local preservation test starts with an accepted finite history and an execution that extends it by one output. On that history both turn variables follow the expected letter in their respective automata, and the responder stays healthy. An environment can also send a second a before receiving b. The responder then admits the trace aabb, although the second b would be disabled after a healthy reply. In the closed product a and b each have an output owner. Theorem 8.11 therefore places every ordinary product trace in the language, with no fairness hypothesis. [Rejected local histories](../checks/IOAHandshakePreservation.lean#L7-L32) [Closed executions and stream check](../checks/IOAHandshakePreservation.lean#L44-L59) [Why can the responder preserve alternation even though it can emit b twice?](#ioa-handshake-preservation) [trace_alternates](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L181-L189) [Handshake proof in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/8/DistributedAlgorithms.IOA.HandshakePreservation.trace_alternates)

| Proof step | Reason | Lean declaration |
| --- | --- | --- |
| Two shared actions | Both automata participate in a and b. Each letter names a turn as well as an action. | [Action](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L7-L9) |
| Switch turns | After a comes b, and after b comes a. | [other](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L13-L15) |
| Read the expected letter | Position zero carries the starting turn. To read position n + 1, switch turns and read position n. | [letter](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L17-L20) |
| Prefixes of the alternating stream | Both letters are property outputs. A word is accepted exactly when every position it occupies agrees with the stream beginning a, b, a, b. | [alternating](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L22-L26) |
| Safety in the prefix order | The empty word is a prefix. Transitivity gives prefix closure. The alternating stream bounds each stage of an increasing chain, so it bounds their least upper bound. | [alternating_isSafety](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L28-L31) |
| The initiator’s turn | Initially the turn is a. Output a requires this turn and changes it to b. Input b sets the turn to a from either state. | [initiator](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L33-L46) |
| The responder’s error flag | The responder starts healthy on turn a. A healthy input a sets the turn to b and records whether it was already b. A healthy output b requires turn b and restores turn a. In error both letters are enabled self-loops. | [responder](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L48-L62) |
| Remove the first letter | For a nonempty list to match the stream starting at p, its head must equal p and its tail must match the stream starting at the opposite turn. | [cons_prefix](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L64-L73) |
| Follow an accepted history | Read the history along its local execution. Each matching letter advances the local state to the state for the opposite turn. Once the history is exhausted, apply the output guard to the remaining step. | [extend_output](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L75-L95) |
| Recover the local execution | The signature filters retain every letter. The trace premise therefore supplies an initialized execution of the history followed by the output. Prefix membership is assumed only for the history. | [preserves_of_guards](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L97-L123) |
| Justify an initiating output | Along an accepted history the initiator’s state is the expected turn. Its only output a requires that turn to be a. | [initiator_preserves](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L125-L135) |
| Justify a responding output | From a healthy state on the expected turn, either matching letter advances the turn and keeps the flag clear. At the end of such a history the output b therefore requires turn b. | [responder_preserves](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L137-L147) |
| Index the two state spaces | The initiator stores a turn. The responder stores a turn and a Boolean error flag. | [LocalState](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L149-L151) |
| Select a component | The false coordinate selects the initiator and the true coordinate selects the responder. | [component](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L153-L155) |
| Check compatibility | Both coordinates participate in each action. Each output has a unique owner and neither component has internal actions. | [compatible](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L157-L163) |
| Synchronize the two automata | The family product takes a shared action by stepping both coordinates on that letter. | [handshake](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L165) |
| Identify the output owner | For a, use the initiator’s role in the family. For b, use the responder’s role. Both actions have output role in the product. | [output_role](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L167-L170) |
| Close the product | Every action already has output role, so the product has no inputs. | [closed](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L172) |
| Identify the visible alphabets | The property and the product retain both a and b. Their Boolean visibility predicates agree at every letter. | [alphabet](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L174-L176) |
| Match input and output roles | The property and the product have the same input set and the same output set. | [signature_matches](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L178-L179) |
| Apply all three clauses | Local preservation gives product preservation. Closing the product gives projected or full trace inclusion, according to its alphabet. | [family_safety_preservation](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L211-L221) |
| Apply Theorem 8.11 to the handshake | Supply the two local proofs to the compatible-family theorem. Closure and alphabet equality select its unfiltered conclusion for any ordinary trace w. | [trace_alternates](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L181-L189) |

Lynch, Distributed Algorithms, §8.5.4, Example 8.5.5, printed pp. 223–224.

<a id="section-8-21"></a>

## §8.5.4 · Example 8.5.4 · Process and channel safety

Lynch, Distributed Algorithms, Examples 8.1.1–2, Example 8.2.1 (pp. 209–210) and Example 8.5.4 (pp. 221–222). Take a finite set of processes and a FIFO for each ordered pair of distinct processes. The process values V embed into the message alphabet V ⊕ Extra. With Extra = Empty every channel label has a process value. With extra messages the environment may send one directly to a FIFO and observe its delivery. At a decision, completeness of the vector requires an earlier initialization at that same process. Its result f(x) may differ from the input. At each finite cut h on an edge, sent(h) = received(h) ++ queue(h). For instance, after sending x then y with x ≠ y, receiving y first would fail at position zero of the message lists. Even identical complete lists could conceal a receive before its send. In the limit an infinite received word occupies every position and hence equals the sent word. A finite receive projection may leave pending messages forever. The proof uses ordinary traces throughout. [Checked histories and infinite run](../checks/IOAProcessChannelSafety.lean#L11-L162) [Which earlier events justify a decision or a receive in the composite trace?](#ioa-process-channel-safety) [trace_safety](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L490-L496) [Composite theorem in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/8/DistributedAlgorithms.IOA.ProcessChannelSafety.trace_safety)

| Proof step | Argument | Lean source |
| --- | --- | --- |
| Values at two interfaces | An initialization carries a process value. A channel event carries either an embedded process value or an extra message. Decisions may have a different result type. | [Action](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L14-L19) |
| Process and channel steps | An input overwrites the process’s own entry. A send appends that value to a queue. Delivery removes the head. A full vector permits a decision without consuming any value. | [Step](../DistributedAlgorithms/IOA/DecisionNetwork.lean#L50-L59) |
| Who can write each slot? | Initialization overwrites the process’s own slot. A receive overwrites the sender’s slot. A send reads the current own value. A decision chooses a complete vector x matching the stored entries and emits f(x). | [ProcessStep](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L44-L54) |
| Build the process automaton | Every slot starts absent. Both kinds of input have a successor for every vector, including one in which the affected slot is already filled. | [process](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L56-L77) |
| Give a queue its two ports | The only start queue is empty. Any input can append one message. An output carrying m can take a queue to t exactly when the old queue is m followed by t. | [channel](../DistributedAlgorithms/IOA/SerialFIFO.lean#L15-L33) |
| Use the single FIFO on each edge | The edge’s send and receive translate to the two ports of SerialFIFO.single. Its empty initial queue, unconditional append and matching-head removal give the local transition relation. | [fifo](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L85-L106) |
| Select the local state space | A process coordinate stores one vector. A directed edge between distinct processes stores one message list. The dependent product has a separate coordinate for each of these components. | [family](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L112-L115) |
| Check output ownership | An action names at most one producer. The interfaces contain no internal actions. Filtering the finite set of components supplies the participant list even when some coordinates have no role in an event. | [compatible](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L120-L129) |
| Form the synchronized product | The product uses all process and channel coordinates at once. A shared label steps every participant; a coordinate whose signature omits it keeps its old state. | [network](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L273-L274) |
| Read the external roles | An embedded send synchronizes its process with the FIFO. An extra send enters as an environment input. The FIFO owns both kinds of receive, and only an embedded receive updates a process. | [network_role](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L276-L302) |
| Relate the timing model | Read row i of DecisionNetwork.State as process i’s vector and embed each queue element. On a delivery the FIFO and receiver step together. Every merged transition lifts this way, with other coordinates fixed. | [merged_step](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L330-L398) |
| Read the send stream | Keep the payload of every send on the selected directed edge. Each occurrence contributes one element, even when successive payloads coincide. | [sent](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L131-L134) |
| Read the receive stream | Select receives on that same directed edge using the same message type. The resulting word can be finite even if the original history continues forever. | [received](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L136-L138) |
| Test one observation boundary | If the last process event is a decision, search the preceding list for an initialization of that process. For an edge, retain message values in order and require the receive list to prefix the send list. | [boundary](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L140-L144) |
| Check all finite prefixes | Acceptance requires the local alphabet and a successful boundary test on every finite prefix. A matched pair of complete lists alone could hide a receive that preceded its send. | [property](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L146-L149) |
| Close the language under limits | The empty observation passes. Every finite prefix of a prefix is still a prefix of the original word. At a chain limit any proposed finite test fits inside one stage, where it has already passed. | [property_isSafety](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L151-L168) |
| Trace the own slot backwards | From a filled own slot at the end of a fragment, either the slot was filled at its start or an initialization occurs in the fragment. An incoming edge comes from a distinct process and writes another slot. | [own_slot_origin](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L181-L196) |
| Stop just before deciding | Split off the final decision. Its guard requires the own slot to be filled in the preceding state. At the initial state the slot was empty, so the earlier fragment contains the required initialization. | [process_boundary](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L198-L208) |
| Account for each message | For a fragment h from queue q to queue t, q ++ sent(h) = received(h) ++ t. Induction moves the sent value to the tail or the received head to the other side of the equation. With q empty, t witnesses list prefix. | [queue_balance](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L210-L232) |
| Match the local signatures | For every label, the property and its component give the same input and output roles. This equality includes extra messages on the channel interface. | [interface_matches](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L234-L237) |
| Derive ordinary local satisfaction | All steps of a local execution are visible. Split off its chosen finite prefix and apply the process or FIFO induction there. Safety extends these finite checks to every ordinary local trace. | [local_satisfies](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L239-L269) |
| Apply ordinary trace projection | Start with a trace of the composition. Its projection is a trace of each component by Theorem 8.1. Each local guarantee therefore applies to the corresponding subsequence. | [satisfies_product](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L129-L139) |
| Apply Theorem 8.10 | Supply the compatible family and the proved local satisfaction theorems to the ordinary product clause. Each component now accepts its own projection of the same composite trace. | [product_satisfies](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L400-L404) |
| Project the chosen global prefix | Filtering preserves the prefix order. A finite piece of the composite history therefore supplies a prefix to which the local boundary test applies, even if the complete local observation is finite. | [projected_boundary](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L406-L416) |
| Recover an original position | Cut immediately after position k and keep its final decision in the process projection. The initialization occurs in the filtered part strictly before k. Its membership gives an index j < k in the original word. | [decision_precedence](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L418-L435) |
| Keep the earlier witness in the cut | A finite prefix containing position k contains every j < k. At the witness position it agrees with the complete word on the process and input value. | [decision_at_prefix](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L437-L444) |
| Read the edge at the same cut | The channel filter retains both ports for every message on this edge. Removing that redundant filter gives the receive and send lists of the actual global prefix, including repeated values. | [fifo_at_prefix](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L456-L476) |
| The prefix order | An extension keeps the letter at each occupied position of the shorter word. This definition also lets a word extend itself. | [IsPrefix](../DistributedAlgorithms/IOA/TracePropertyPrefix.lean#L7-L8) |
| Take the projected limit | The complete send word bounds the received projection of every finite cut. Their least upper bound is the complete receive word, including when infinitely many global actions leave only finitely many edge events. | [fifo_complete](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L478-L488) |
| State both guarantees on the composite word | Every decision position has an earlier initialization of its own process. For every edge the receive list prefixes the send list at every finite cut, and the complete receive word prefixes the complete send word in the positional order. | [trace_safety](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L490-L496) |

Lynch, Distributed Algorithms, Examples 8.1.1–2, Example 8.2.1 (pp. 209–210) and Example 8.5.4 (pp. 221–222).

<a id="section-8-22"></a>

## §8.9 · Origins and further reading

Lynch traces the I/O automaton model to Tuttle’s thesis and the work of Lynch and Tuttle, drawing on shared-memory systems, Actors and CSP. Schedule modules influenced the formulation of trace properties. Lamport and Alpern and Schneider developed the safety and liveness distinction. Theorem 8.9 adapts the Alpern–Schneider decomposition. A serial database specification illustrates how to reason with projected traces, and Lynch and Tuttle developed the safety-preservation argument. The discussion of simulation connects refinement mappings, history variables and possibilities mappings, and points to earlier Isabelle and Larch proofs. Segala and Lynch developed the randomized model. The checked treatment here follows supported execution paths and universally quantifies fairness over the paths a scheduler permits. Lynch, Distributed Algorithms (1996), §8.9, pp. 230–231. [Lynch & Tuttle](https://groups.csail.mit.edu/tds/papers/Lynch/CWI89.pdf) [§8.5.3 · Theorem 8.9 · Decomposing a trace property](#section-8-9) · [§8.5.4 · Theorem 8.11 · Preserving a safety property](#section-8-11) · [§8.8 · Randomized executions](#section-8-16) · [Lynch, Distributed Algorithms (1996)](https://www.educate.elsevier.com/book/details/9781558603486)

<a id="section-8-23"></a>

## §8.10 · Exercise guide

The proof links below cover the named obligations. Each remaining construction or classification has its own evidence status.

| Exercise | Task | Status | Evidence |
| --- | --- | --- | --- |
| 8.1 | Trace the states of the given two-process run and construct two families of three-process runs for the specified input streams. | Deferred | The network model is available. The three requested calculations are deferred. [§8.5.4 · Example 8.5.4 · Process and channel safety](#section-8-21) |
| 8.2 | Prove Theorems 8.1–8.3 and locate their uses of compatibility. | Proved | The assigned projection and pasting results are proved. A shared action has at most one output owner, and a private internal action can be inserted without changing a peer’s state. [§8.2.1 · Theorem 8.1 · Projecting an execution and its trace](#section-8-2) · [§8.2.1 · Theorems 8.2–8.3 · Pasting local executions](#section-8-3) · [family_execution_projection](../DistributedAlgorithms/IOA/Projection.lean#L14) · [family_trace_projection](../DistributedAlgorithms/IOA/Projection.lean#L27) · [family_execution_pasting](../DistributedAlgorithms/IOA/Pasting.lean#L135) · [family_trace_pasting](../DistributedAlgorithms/IOA/Pasting.lean#L150) |
| 8.3 | Prove Theorems 8.4–8.6 and explain the compatibility and input-enabling hypotheses. | Proved | The fair projection, fair pasting and trace results are proved. When an owner can take a controlled step, other participants see an input and can accept it. This lets the fairness argument relate local and product task enabledness. [§8.3 · Theorem 8.4 · Projecting a fair execution](#section-8-5) · [§8.3 · Theorems 8.5–8.6 · Pasting fair executions](#section-8-6) · [family_task_enabled_iff](../DistributedAlgorithms/IOA/TaskPartition.lean#L103) · [family_fair_execution_projection](../DistributedAlgorithms/IOA/FairProjection.lean#L117) · [family_fair_trace_projection](../DistributedAlgorithms/IOA/FairProjection.lean#L148) · [family_fair_execution_pasting](../DistributedAlgorithms/IOA/FairPasting.lean#L63) · [family_fair_trace_pasting](../DistributedAlgorithms/IOA/FairPasting.lean#L76) |
| 8.4 | Describe the ordinary and fair trace languages of each go/ack component and their product. | Deferred | Deferred. The six full languages require separate characterizations. |
| 8.5 | Build a channel that preserves order within two alphabets and enforces the specified asymmetric order across them. Exhibit fair and unfair runs and traces. | Deferred | Deferred. The checked FIFO model uses a different order. |
| 8.6 | Realize exactly the singleton natural-number output words as fair traces. | Deferred | Deferred. Example 8.5.1 uses another interface and language. |
| 8.7 | Prove Theorem 8.7. | Proved | All four fair-extension clauses are proved, including the prescribed input sequence. [§8.3 · Theorem 8.7 · Extending a finite execution fairly](#section-8-7) · [fair_execution_extension](../DistributedAlgorithms/IOA/FairExtension.lean#L50) · [fair_trace_extension](../DistributedAlgorithms/IOA/FairExtension.lean#L57) · [fair_execution_extension_with_inputs](../DistributedAlgorithms/IOA/FairExtension.lean#L26) · [fair_trace_extension_with_inputs](../DistributedAlgorithms/IOA/FairExtension.lean#L36) |
| 8.8 | Reduce an automaton to one task with the required fair-trace inclusion. Every fair trace of the new automaton B must also be a fair trace of A (fairtraces(B) ⊆ fairtraces(A)). | Deferred | Deferred. |
| 8.9 | Refine a single-task automaton to one with a unique start, action determinism and at most one enabled locally controlled action at each state. Every fair trace of the new automaton B must also be a fair trace of A (fairtraces(B) ⊆ fairtraces(A)). | Deferred | The construction and its fair-trace inclusion are deferred. |
| 8.10 | Compose the two preceding reductions. Every fair trace of the new automaton B must also be a fair trace of A (fairtraces(B) ⊆ fairtraces(A)). | Deferred | Deferred with Exercises 8.8 and 8.9. |
| 8.11 | Determine when equality can replace inclusion in Exercises 8.8–8.10. | Deferred | Deferred. Each equality variant needs a construction or an impossibility argument. |
| 8.12 | Compare safety satisfaction on ordinary, fair and finite traces. | Partial | Partial. The finite and ordinary cases are equivalent. Fair extension supplies an ingredient for the remaining direction. The three-way equivalence is deferred. [finiteTrace_iff_all_traces](../DistributedAlgorithms/IOA/Invariants.lean#L159) [§8.5.1 · Reachable-state invariants and observed histories](#section-8-13) · [§8.3 · Theorem 8.7 · Extending a finite execution fairly](#section-8-7) · [fair_trace_extension](../DistributedAlgorithms/IOA/FairExtension.lean#L57) |
| 8.13 | Classify three two-output properties and decompose the immediate-response property. | Deferred | Deferred. The general decomposition theorem is available; the three concrete classifications remain open. |
| 8.14 | Define execution-level safety and liveness and derive counterparts of Theorems 8.8–8.9. | Deferred | Deferred. The proved theorems concern trace properties. |
| 8.15 | Prove Theorem 8.11. | Proved | All three safety-preservation clauses are proved. [§8.5.4 · Theorem 8.11 · Preserving a safety property](#section-8-11) · [preserves_familyProduct](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L40) · [accepts_filter_of_preserves](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L175) · [accepts_of_preserves](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L201) · [family_safety_preservation](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L211) |
| 8.16 | Prove Theorem 8.12. | Proved | Ordinary trace inclusion is proved using the matching executions constructed for Theorem 8.13. [§8.5.5 · Theorems 8.12–8.13 · Matching an execution by simulation](#section-8-12) Theorem 8.12 · [trace_inclusion](../DistributedAlgorithms/IOA/Simulation.lean#L172). Its execution witness comes from Theorem 8.13 · [execution_correspondence](../DistributedAlgorithms/IOA/Simulation.lean#L160). |

Lynch, Distributed Algorithms, first edition, Chapter 8, pp. 230–234.

<a id="section-8-24"></a>

## Chapter 8 · Section-to-proof map

Read in textbook order. For each example, the claim column explains which part the linked declarations establish and which part remains open.

| Section | Claim and assumptions | Reader and sources |
| --- | --- | --- |
| §8.1 | An automaton has at least one start state and can admit several successors for an action. Inputs can occur in every state. Outputs and internal actions are locally controlled. A fragment follows legal steps from any state. An execution starts in an initial state. Its schedule lists the actions, and its trace retains just inputs and outputs. An infinite execution can have a finite trace. | [8.1–8.2 · Finite schedules and hiding](#section-8-1) · [Automaton](../DistributedAlgorithms/IOA.lean#L11) · [Execution](../DistributedAlgorithms/IOA.lean#L70) · [trace](../DistributedAlgorithms/IOA.lean#L78) |
| §8.1 · Example 8.1.1 | A single FIFO starts empty. A send appends its message to the tail and a receive can remove only the current head. An ordinary execution can stop with messages still queued. | [§8.5.5 · Example 8.5.6 · Two FIFO channels in series](#section-8-17) · [channel](../DistributedAlgorithms/IOA/SerialFIFO.lean#L15) · [single](../DistributedAlgorithms/IOA/SerialFIFO.lean#L37) |
| §8.1 · Example 8.1.2 | A process keeps one slot per source. An input can overwrite its own value, a receive updates the sender’s slot, and a decision applies the chosen function to a complete vector. Neither sending nor deciding changes the stored values. | [§8.5.4 · Example 8.5.4 · Process and channel safety](#section-8-21) · [process](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L56) · [ProcessStep](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L44) |
| §8.1 · Example 8.1.3 | The four events leave [1], [], [2], []. The three-event prefix ends with [2]. Sending 1 forever leaves exactly n copies at boundary n. All three paths start empty and obey the FIFO transitions. | [§§8.1, 8.3 · Examples 8.1.3 and 8.3.1 · Executions of a single FIFO](#section-8-25) · [drained_execution](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L48) · [pending_execution](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L53) · [sends_execution](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L65) · [sends_stateAt](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L62) |
| §8.2.1 · Example 8.2.1 | The initialized product admits all ten visible events. Every execution with this trace ends with rows (4, 1) and (2, 0) and both queues empty. | [§8.2.1 · Example 8.2.1 · Adding stored values](#section-8-26) · [history](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L22) · [initialized_execution](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L42) · [addition_trace](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L124) |
| §8.2.1 · Theorem 8.1 | In a countable compatible family each action has finitely many participants, at most one output owner, and any internal action is private. Keep the participating steps and their local poststates. Projecting an infinite run can yield a finite local execution. | [§8.2.1 · Theorem 8.1 · Projecting an execution and its trace](#section-8-2) · [FamilyCompatible](../DistributedAlgorithms/IOA/FamilyProduct.lean#L9) · [family_execution_projection](../DistributedAlgorithms/IOA/Projection.lean#L14) · [family_trace_projection](../DistributedAlgorithms/IOA/Projection.lean#L27) |
| §8.2.1 · Theorems 8.2–8.3 | Fix a word over the product’s external alphabet. Each supplied execution must have the prescribed local trace. Pasting synchronizes the shared occurrences and retains private events, giving back every local execution on projection. Choosing local witnesses gives the trace version. | [§8.2.1 · Theorems 8.2–8.3 · Pasting local executions](#section-8-3) · [family_execution_pasting](../DistributedAlgorithms/IOA/Pasting.lean#L135) · [family_trace_pasting](../DistributedAlgorithms/IOA/Pasting.lean#L150) |
| §8.2.2 | Hide a set of outputs by making them internal. Every step and poststate survives. The new trace language consists exactly of the old traces with those outputs erased, including words with a last visible event followed by infinitely many hidden steps. | [§8.2.2 · Hiding output actions](#section-8-4) · [hideOutputs](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L51) · [isExecution_hideOutputs_iff](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L62) · [isTrace_hideOutputs_iff](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L71) |
| §8.3 · Example 8.3.1 | The four-event execution is fair because it ends empty. Its three-event prefix is unfair because 2 can still be received. The infinite send-only execution is unfair because the receive task stays enabled from boundary 1 onward and never occurs. | [§§8.1, 8.3 · Examples 8.1.3 and 8.3.1 · Executions of a single FIFO](#section-8-25) · [enabled_iff](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L29) · [drained_fair](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L72) · [pending_unfair](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L78) · [sends_unfair](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L93) |
| §8.3 · Example 8.3.2 | Uninterrupted ticks from the initial state are fair. Three ticks are unfair because every finite execution ends with tick enabled. Answering with clock(4) before ticking forever is fair. Leaving the request unanswered keeps the reply task enabled as its possible reading changes. | [§8.3 · Example 8.3.2 · Fairness of a clock with requests](#section-8-27) · [finite_unfair](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L92) · [unanswered_suffix](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L133) · [clock_executions](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L153) |
| §8.3 · Example 8.3.3 | On a fair execution, every message is received at its send ordinal on that FIFO. If every process gets an input, every edge sends process values infinitely often and every process decides infinitely often. If any process never gets an input, no process decides. | [§8.3 · Example 8.3.3 · Fair progress in the process and channel network](#section-8-28) · [fifo_delivery](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L234) · [recurring_sends](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L320) · [recurring_decisions](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L351) · [missing_init_no_decision](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L426) · [no_finite_all_initialized](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L371) |
| §8.3 · Theorem 8.4 | A product task belongs to one component. Input enabling lets every other participant accept its controlled action, so local and global enabledness agree. Fair executions and their observable traces project to fair ones, even when the component eventually stops moving. | [§8.3 · Theorem 8.4 · Projecting a fair execution](#section-8-5) · [family_task_enabled_iff](../DistributedAlgorithms/IOA/TaskPartition.lean#L103) · [family_fair_execution_projection](../DistributedAlgorithms/IOA/FairProjection.lean#L117) · [family_fair_trace_projection](../DistributedAlgorithms/IOA/FairProjection.lean#L148) |
| §8.3 · Theorems 8.5–8.6 | Paste fair local executions along a common external word with the required projections. Each product task inherits fairness from its owner. If the owner’s execution is finite, its tasks are disabled in the terminal state. | [§8.3 · Theorems 8.5–8.6 · Pasting fair executions](#section-8-6) · [family_fair_execution_pasting](../DistributedAlgorithms/IOA/FairPasting.lean#L63) · [family_fair_trace_pasting](../DistributedAlgorithms/IOA/FairPasting.lean#L76) |
| §8.3 · Theorem 8.7 | A countable task partition permits a fair continuation from any finite initialized execution. Its suffix can have exactly the prescribed finite or infinite input word, including the empty word. Cutting at the last visible event yields the finite-trace clauses. | [§8.3 · Theorem 8.7 · Extending a finite execution fairly](#section-8-7) · [fair_execution_extension_with_inputs](../DistributedAlgorithms/IOA/FairExtension.lean#L26) · [fair_trace_extension_with_inputs](../DistributedAlgorithms/IOA/FairExtension.lean#L36) |
| §8.4 | Specify a problem by its input and output actions and the finite or infinite external words it accepts. Matching the interface checks the input and output roles separately. Internal steps disappear from the problem’s observations. | [§§8.4–8.5.3 · Theorem 8.8 · When safety and liveness coincide](#section-8-8) · [Matches](../DistributedAlgorithms/IOA/TraceProperty.lean#L17) · [TraceProperty](../DistributedAlgorithms/IOA/TraceProperty.lean#L23) |
| §8.5.1 | Establish the invariant at every start and preserve it on each step from a reachable state satisfying it. Induction on a finite prefix then gives the invariant at every reached boundary, including boundaries of infinite executions. | [§8.5.1 · Reachable-state invariants and observed histories](#section-8-13) · [isInvariant_of_step](../DistributedAlgorithms/IOA/Invariants.lean#L21) · [reachable_at](../DistributedAlgorithms/IOA/Simulation.lean#L30) |
| §8.5.2 · Example 8.5.1 | With matching interfaces, ordinary satisfaction checks every trace and fair satisfaction checks traces with a fair witness. The emitter guarantees output 1 on fair runs. The empty ordinary trace omits it, and the environment can withhold input 0 throughout a fair run. | [§8.5.2 · Example 8.5.1 · Which actions can fairness guarantee?](#section-8-19) · [Satisfies](../DistributedAlgorithms/IOA/TraceProperty.lean#L31) · [FairSatisfies](../DistributedAlgorithms/IOA/TraceProperty.lean#L35) · [fairly_satisfies_one](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L66) · [not_fairly_satisfies_zero](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L100) |
| §8.5.3 · Example 8.5.2 | Record the visible history in the state. Validity requires an earlier input of the same value for each decision. A violation already appears in a finite history, so checking the invariant on reachable augmented states suffices. | [§8.5.1 · Reachable-state invariants and observed histories](#section-8-13) · [exists_reachable_withHistory_iff](../DistributedAlgorithms/IOA/Invariants.lean#L78) · [satisfies_iff_invariant](../DistributedAlgorithms/IOA/Invariants.lean#L242) |
| §8.5.3 · Example 8.5.3 | One property asks for a later decision after each input. A stronger one requires decisions arbitrarily late after each input. A single appended decision can discharge all pending requests in a finite word, while an infinite tail of decisions witnesses liveness for the stronger property. | [§8.5.3 · Example 8.5.3 · Decisions after an input](#section-8-18) · [singleDecision_isLive](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L24) · [recurringDecision_isLive](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L49) |
| §8.5.3 · Theorem 8.8 | Safety requires a nonempty language closed under finite prefixes and their increasing limits. Liveness lets every finite interface word extend to a member. Together they force acceptance of every word over the interface, finite or infinite. | [§§8.4–8.5.3 · Theorem 8.8 · When safety and liveness coincide](#section-8-8) · [IsSafety](../DistributedAlgorithms/IOA/TraceProperty.lean#L39) · [IsLive](../DistributedAlgorithms/IOA/TraceProperty.lean#L48) · [accepts_iff_over_of_safety_liveness](../DistributedAlgorithms/IOA/TraceProperty.lean#L69) |
| §8.5.3 · Theorem 8.9 | A nonempty trace property can be recovered by intersecting its safety closure with a suitable liveness condition over the same signature. The closure accepts a trace when each of its finite prefixes has an extension in the original language. | [§8.5.3 · Theorem 8.9 · Decomposing a trace property](#section-8-9) · [safetyClosure](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L40) · [livenessComponent](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L84) · [exists_safety_liveness_decomposition](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L108) |
| §8.5.4 · Theorem 8.10 | For a compatible family, match each property to its component’s interface. Ordinary local guarantees give an ordinary guarantee for the product. Fair local guarantees give the corresponding fair guarantee using fair projection. | [§8.5.4 · Theorem 8.10 · Composing trace guarantees](#section-8-10) · [satisfies_product](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L129) · [fairSatisfies_product](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L141) |
| §8.5.4 · Example 8.5.4 | On every ordinary network trace a decision follows an input at that process. At each finite cut on a link the received list is a prefix of the sent list. Messages can remain queued at the end of the observation. | [§8.5.4 · Example 8.5.4 · Process and channel safety](#section-8-21) · [product_satisfies](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L400) · [trace_safety](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L490) |
| §8.5.4 · Theorem 8.11 | The property’s alphabet excludes internal actions and its inputs exclude system outputs. Local preservation of accepted histories across outputs composes. For a closed system, a contained property alphabet gives acceptance of the projected trace. Equal external alphabets give acceptance of the whole trace. | [§8.5.4 · Theorem 8.11 · Preserving a safety property](#section-8-11) · [family_safety_preservation](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L211) |
| §8.5.4 · Example 8.5.5 | Each side preserves alternation when it controls the next output on a valid history. The closed handshake therefore admits only finite prefixes of the alternating stream or that stream itself, even without fairness. | [§8.5.4 · Example 8.5.5 · Alternating handshake](#section-8-20) · [initiator_preserves](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L125) · [responder_preserves](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L137) · [trace_alternates](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L181) |
| §8.5.5 · Theorem 8.12 | Ordinary trace inclusion. Match input and output roles, relate each implementation start to a specification start, and match each step from related reachable states by a finite fragment with the same visible word. Every ordinary implementation trace then occurs in the specification. Fair-trace inclusion needs a separate progress argument. | [§8.5.5 · Theorems 8.12–8.13 · Matching an execution by simulation](#section-8-12) · [IsSimulation](../DistributedAlgorithms/IOA/Simulation.lean#L13) · [trace_inclusion](../DistributedAlgorithms/IOA/Simulation.lean#L172) |
| §8.5.5 · Theorem 8.13 | Execution correspondence. Given an initialized implementation execution, assemble its matching fragments into a specification execution. The nondecreasing boundary indices cover the target cofinally and relate the paired states. An empty fragment repeats a boundary, so an infinite source can have a finite match. | [§8.5.5 · Theorems 8.12–8.13 · Matching an execution by simulation](#section-8-12) · [execution_correspondence](../DistributedAlgorithms/IOA/Simulation.lean#L160) · [observable_eq_of_correspondence](../DistributedAlgorithms/IOA/SimulationCorrespondence.lean#L183) |
| §8.5.5 · Example 8.5.6 | Hide the handoff between two FIFOs. Concatenating the downstream queue and then the upstream queue represents a single FIFO. A hidden handoff matches zero steps there. Every ordinary trace of the series is a trace of the single channel. | [§8.5.5 · Example 8.5.6 · Two FIFO channels in series](#section-8-17) · [Represents](../DistributedAlgorithms/IOA/SerialFIFO.lean#L48) · [simulation](../DistributedAlgorithms/IOA/SerialFIFO.lean#L51) · [trace_inclusion](../DistributedAlgorithms/IOA/SerialFIFO.lean#L77) |
| §8.6 · Example 8.6.1 | On one fair execution, admissible timestamps never decrease and grow without bound on infinite runs. Each bounded enabled task must act or become disabled within its deadline. Take the supremum of elapsed time over these clocks. For a finite nonempty process set with only process values in the FIFOs, once every process has an input, the delay from the last first input to the last first decision is at most d + 2ℓ, for positive process and channel deadlines ℓ and d. | [§8.6 · Time bounds for asynchronous tasks](#section-8-14) · [Admissible](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L25) · [timeBetween](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L45) · [timeToDecide_le](../DistributedAlgorithms/IOA/TimeToDecide.lean#L158) |
| §8.7 | Compare two compositions sharing a component. Equal projected executions retain its private actions and poststates. At boundaries with the same local event count its states agree. Agreement of visible traces alone leaves those states undetermined. | [§8.7 · Indistinguishable executions](#section-8-15) · [IndistinguishableTo](../DistributedAlgorithms/IOA/Indistinguishability.lean#L21) · [coordinate_eq_of_localCount_eq](../DistributedAlgorithms/IOA/Indistinguishability.lean#L49) |
| §8.8 | Given the history, a scheduler stops or chooses an action and a discrete distribution before the successor is sampled. Each supported outcome gives an ordinary step. Fairness quantifies over every supported execution of that scheduler. The declarations describe individual draws and paths. A probability measure on complete executions remains outside their scope. | [§8.8 · Randomized executions](#section-8-16) · [ordinary](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L32) · [Resolves](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L116) · [fair_iff](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L179) |
| §8.9 | Lynch’s historical notes identify the sources of task fairness, trace properties and simulation. Lynch and Tuttle give an introduction to the automaton model and its composition rules. | [§8.9 · Origins and further reading](#section-8-22) · [Lynch & Tuttle, An Introduction to Input/Output Automata](https://groups.csail.mit.edu/tds/papers/Lynch/CWI89.pdf) · [Lynch, Distributed Algorithms (1996)](https://www.educate.elsevier.com/book/details/9781558603486) |
| §8.10 | The exercise guide links the projection, pasting, extension, preservation and simulation proofs to their assigned questions. Exercise 8.12 records the outstanding fair-satisfaction implication. | [§8.10 · Exercise guide](#section-8-23) |

Nancy A. Lynch, Distributed Algorithms (1996), §§8.1–8.10.

<a id="section-8-25"></a>

## §§8.1, 8.3 · Examples 8.1.3 and 8.3.1 · Executions of a single FIFO

Lynch, Distributed Algorithms, Examples 8.1.1 and 8.1.3 (printed pp. 204–206) and Example 8.3.1 (p. 213). One reliable, unbounded FIFO starts empty on a fixed directed link. Sending appends at the tail and receiving removes the matching head. An ordinary execution can choose any enabled step and can stop after any finite prefix. All receives belong to one task. [Which of the three FIFO executions are fair?](#ioa-fifo-executions) [Lean checks](../checks/IOAFIFOExecutions.lean) [Infinite unfairness in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/8/DistributedAlgorithms.IOA.FIFOExecutions.sends_unfair)

| Proof step | Argument | Lean source |
| --- | --- | --- |
| Specify one queue | The fixed link uses the send input and receive output. Its state is the list of messages queued in order. | [single](../DistributedAlgorithms/IOA/SerialFIFO.lean#L37) |
| Two message symbols | The constructors one and two distinguish the two messages that cross the fixed directed link. | [Message](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L12-L15) |
| Group the receives | One task owns both receive outputs. Sends are inputs and can occur while a receive is enabled. | [receiveTask](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L19-L27) |
| Look at the head | A receive step requires the old queue to consist of its message followed by its poststate. Every nonempty queue supplies both witnesses. | [enabled_iff](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L29-L37) |
| Check an initialized path | The path starts in an initial state, and every recorded event takes a legal step from its boundary state to its stated poststate. | [IsExecution](../DistributedAlgorithms/IOA/ExecutionPath.lean#L25-L26) |
| Follow four events | From the empty queue, send 1 leaves [1], receive 1 leaves [], send 2 leaves [2], and receive 2 leaves []. | [drained](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L39-L42) |
| Check all four steps | The start is empty. Each send appends its label and each receive removes exactly the head. The word ends after the second receive. | [drained_execution](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L48-L51) |
| Stop after the third event | The first three events have the same labels and poststates as the four-event run. Its final queue is [2]. | [pending](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L44-L46) |
| Check the prefix | The prefix starts empty, and each of its three steps follows the FIFO rules. A legal finite execution may end with a receive enabled. | [pending_execution](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L53-L56) |
| Send 1 forever | Event n sends 1 and records a queue of n + 1 copies. The stream has an event at every natural-number index. | [sends](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L58-L60) |
| Read the queue at a boundary | Before event n the queue contains exactly n copies of 1. Boundary zero uses the initial queue and each later boundary uses the preceding poststate. | [sends_stateAt](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L62-L63) |
| Check every append | At any index n, appending one more 1 to n copies gives the recorded poststate of n + 1 copies. This verifies the transition at every index. | [sends_execution](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L65-L70) |
| Read fairness on one path | For each task, its actions must occur arbitrarily late or the path must visit states disabling that task arbitrarily late. After the last event the state stays fixed. | [Fair](../DistributedAlgorithms/IOA/FairProjection.lean#L20-L23) |
| Check the last state | A finite path is fair exactly when its final state disables every task. | [fair_iff_of_finite](../DistributedAlgorithms/IOA/FairProjection.lean#L33-L51) |
| Test the empty terminal queue | At boundary 4 there is no head to receive. The finite fairness criterion holds for the only task. | [drained_fair](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L72-L76) |
| Test the pending head | At boundary 3 a receive of 2 can still take a step to the empty queue. Fairness of this finite path would require the receive task to be disabled there. | [pending_unfair](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L78-L82) |
| Find an enabled receive after each send | At boundary n + 1 the queue has a head for every n. Receiving 1 could therefore take a step at any of these boundaries. | [sends_enabled](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L84-L86) |
| Inspect the event at any index | Every event uses the send port. Membership in the task would require that same event to use the receive port. | [sends_no_receive](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L88-L91) |
| Rule out both fairness witnesses | No index witnesses a receive. From boundary 1 onward no boundary witnesses a disabled task. Thus neither alternative of path fairness holds. | [sends_unfair](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L93-L103) |

Lynch, Distributed Algorithms, Examples 8.1.1 and 8.1.3 (printed pp. 204–206) and Example 8.3.1 (p. 213).

<a id="section-8-26"></a>

## §8.2.1 · Example 8.2.1 · Adding stored values

Lynch, Distributed Algorithms, Example 8.2.1, pp. 209–210. After P1 receives 1, both processes hold (2, 1). Giving P1 a new input changes only its own row. Giving P2 a new input does the same there. The decisions therefore read different sums. To see why every execution with this trace ends here, compare two executions one visible label at a time. [Why does P1 decide 5 and P2 decide 2?](#ioa-two-process-addition) [Wrong-receive check](../checks/IOATwoProcessAddition.lean#L16-L23) [Endpoint theorem in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/8/DistributedAlgorithms.IOA.TwoProcessAddition.addition_trace)

| Proof step | Argument | Lean source |
| --- | --- | --- |
| Choose the message alphabet | Every natural number has one message label. The inverse map recovers its value, and the empty summand contributes no other messages. | [message](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L14-L15) |
| Read the deciding process’s row | Evaluate the vector at P1 and P2 and add the two entries. The process rule supplies this vector from the deciding process’s own storage. | [addition](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L18) |
| Compose two processes and two queues | The two Boolean indices name P1 and P2. Each ordered pair of distinct indices has its own FIFO. | [system](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L19) |
| Fix the ten visible labels | P1 sends 2 and P2 receives it. Then P2 sends 1 and P1 receives it. The later inputs 4 and 0 arrive after both deliveries. | [history](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L22-L26) |
| Recover the schedule from the trace | Every label has an input or output role in the product. Filtering an arbitrary schedule for external actions preserves the whole list. | [visible_history](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L28-L32) |
| Follow the stored copies | Each receive removes the sole message on its edge and writes it into the receiver’s slot for the sender. The final two inputs overwrite only the diagonal entries. | [exchanged](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L34-L40) |
| Relate the timing model | Read row i of DecisionNetwork.State as process i’s vector and embed each queue element. On a delivery the FIFO and receiver step together. Every merged transition lifts this way, with other coordinates fixed. | [merged_step](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L330-L398) |
| Check initialization and every step | Start with all entries absent and both FIFOs empty. Lift each legal update into the product. At the decisions the complete-row witnesses supply 4 + 1 at P1 and 2 + 0 at P2. | [initialized_execution](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L42-L59) |
| Compare two successors of the same label | A nonparticipant keeps its state. For a participating process the label fixes the row update. For a participating FIFO the port fixes the append or the tail of the matching head. | [step_unique](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L71-L94) |
| Induct over the common action list | Initialization fixes every coordinate in both runs. At each label the two successors agree, so induction reaches equal endpoints. | [endpoint_unique](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L96-L116) |
| Read the six final coordinates | Read each row in source order P1, P2. P1 holds (4, 1), P2 holds (2, 0), and each directed FIFO holds the empty list. | [finalContents](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L118-L122) |
| Characterize every endpoint of the trace | The checked run witnesses existence. Any initialized run producing this trace has the same action list, so its endpoint equals the witness endpoint in all six coordinates. | [addition_trace](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L124-L133) |

Lynch, Distributed Algorithms, Example 8.2.1, pp. 209–210.

<a id="section-8-27"></a>

## §8.3 · Example 8.3.2 · Fairness of a clock with requests

Lynch, Distributed Algorithms, Example 8.3.2, printed pp. 213–214. After the request at counter 2, a tick changes which reply can occur. It preserves the pending flag, so the same task owns an enabled output on both sides of the tick. A reply clears the flag. [Why can ticking forever leave a task waiting?](#ioa-clock-request-fairness) [Wrong-valued reply check](../checks/IOAClockRequestFairness.lean#L22-L24) [Four executions in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/8/DistributedAlgorithms.IOA.ClockRequestFairness.clock_executions)

| Proof step | Argument | Lean source |
| --- | --- | --- |
| Read the counter and flag | The initial state is (0, false). A request sets the flag. A tick advances the counter by one. A clock output must carry the current counter while the flag is set, and its step clears the flag. | [system](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L12-L29) |
| Group the outputs | The internal tick forms one task. Every clock(v) belongs to the other task, for every natural number v. The environment supplies requests. | [tasks](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L38-L54) |
| Find a tick successor | From (v, p) a tick always reaches (v + 1, p). This witnesses enabledness even at the last boundary of a finite execution. | [tick_enabled](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L56-L57) |
| Find the enabled reading | When a request is pending, the label clock(v) at counter v witnesses enabledness of the reply task. Conversely, any step in that task requires the flag to be true. | [reply_enabled_iff](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L59-L64) |
| Write the infinite tick suffix | Starting at (v, p), event n has label tick and poststate (v + n + 1, p). The stream supplies an event at every index. | [ticking](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L66-L68) |
| Read a boundary before its tick | Just before event n the counter is v + n. Boundary zero uses the start state, and each successor boundary reads the preceding poststate. | [ticking_state](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L70-L71) |
| Check every increment | At each index the recorded poststate adds one to the boundary counter and keeps the flag. This checks the whole suffix from any starting state. | [ticking_legal](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L73-L77) |
| Check the two fairness alternatives | With the flag initially clear, every index witnesses a tick and every boundary witnesses a disabled reply task. Each witness can be chosen as late as required. | [ticking_fair](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L79-L86) |
| (a) Tick forever | Start the fair tick suffix at (0, false). Its first state is initial and every tick is legal, giving an initialized fair execution. | [ticks_forever_fair](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L88-L90) |
| Test an arbitrary terminal state | Finite fairness requires all tasks to be disabled after the last event. The tick successor at that very boundary rules out fairness for every finite execution, including the empty one. | [finite_unfair](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L92-L95) |
| Fix the stopping point | The three recorded ticks leave counters 1, 2 and 3 with the flag clear throughout. The finite word ends there. | [threeTicks](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L97-L98) |
| (b) Stop after three ticks | All three increments follow the step rule from the initial state. The general terminal-state argument applies at (3, false). | [three_ticks_unfair](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L100-L104) |
| Request a reading at two | Two ticks bring the counter to 2. The request preserves that value and leaves the flag set at boundary 3. | [requestPrefix](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L106-L108) |
| Read the counter at reply time | Two more ticks move through (3, true) to (4, true). The next output carries 4 and leaves (4, false). | [replyPrefix](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L110-L111) |
| Continue after the reply | Join the six recorded events to infinite ticking from (4, false). The join keeps both the reply event and the boundary from which ticking resumes. | [answered](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L113-L114) |
| (c) Answer and keep ticking | Check the six steps from the initial state. At the join the flag is clear, so the tick suffix supplies arbitrarily late fairness witnesses for both tasks. | [answered_fair](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L116-L122) |
| Continue with the request pending | Join the first three events to ticks from (2, true). The flag that was set by the request persists as the counter advances. | [unanswered](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L124-L125) |
| Check the unanswered execution | The request is legal after two ticks. Its poststate matches the start of the legal suffix, so every recorded transition belongs to the automaton. | [unanswered_execution](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L127-L131) |
| Inspect every boundary after the request | At boundary 3 + n the counter reads 2 + n and the flag is true. The enabled output is clock(2 + n), while the event at that index is a tick. | [unanswered_suffix](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L133-L138) |
| (d) Test the reply task from boundary three | A fairness witness at or beyond boundary 3 would require a reply occurrence or a disabled reply task. Every later event is a tick, and the current reading supplies an enabled reply at every such boundary. | [unanswered_unfair](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L140-L151) |
| Classify all four executions | The first and third executions are fair. The second stops with the tick task enabled. The fourth takes ticks forever with a request pending, so its reply task stays enabled without acting. | [clock_executions](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L153-L158) |

Lynch, Distributed Algorithms, Example 8.3.2, printed pp. 213–214.

<a id="section-8-28"></a>

## §8.3 · Example 8.3.3 · Fair progress in the process and channel network

Example 8.3.3 (p. 215) uses the process and channel system of Example 8.2.1 (pp. 209–210). Its message alphabet is V ⊕ E, where V contains the process values and E is arbitrary. Fairness imposes no initialization requirement. With both inputs absent, the environment can send an extra letter, the FIFO can return it, and the run can stop fairly with every slot empty. Stopping while the letter is queued leaves the receive task enabled. Inputs can also repeat. The progress proof uses ordinary task fairness without a time bound. [Which receive belongs to the second send of 7?](#ioa-fair-network-progress) [Checked stopping points](../checks/IOAFairNetworkProgress.lean#L31-L150) [Network theorem in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/8/DistributedAlgorithms.IOA.FairNetworkProgress.fair_network_progress)

| Proof step | Argument | Lean source |
| --- | --- | --- |
| Identify the owner’s task | On each directed edge the source owns one send task for all process values. Sending an extra letter is a channel-only input. The channel owns one receive task for both kinds of message. Each process owns one decision task for all its results. | [classOf](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L18-L24) |
| Partition each component’s outputs | A class enters the local partition when the component produces at least one label in it. Initialization and extra-letter sends have no producer, so neither can satisfy a task fairness obligation. | [localTasks](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L26-L45) |
| Inherit the tasks in the product | The compatible family product takes the union of the local classes. Input enabling at the other participants lets an enabled action at its owner run in the product. | [tasks](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L47-L48) |
| One receive task per FIFO | The sent message itself witnesses that this edge has a receive action. Two different witnesses identify the same receive task. This also covers a channel whose alphabet consists entirely of extra letters. | [receiveTask](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L55-L58) |
| Number the occurrences on a link | At boundary n, select the sends or the receives among the first n event positions. The length of this list gives the zero-based ordinal of the next selected event. | [history](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L166-L169) |
| Account for the pending suffix | The send history equals the receive history followed by the current queue. This equality counts every message, including duplicates and extra letters. Each send appends one message and each receive removes the matching head. | [balance](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L178-L188) |
| Match a send by ordinal | Fix send number k. If the receive task acts arbitrarily late, its history eventually has more than k entries. If it is disabled arbitrarily late, take a later empty queue. Conservation in either case identifies receive number k and places it strictly after the send. | [fifo_delivery](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L234-L277) |
| Distinguish equal messages | Two sends on the same link in strict order have strictly increasing send ordinals. Their matched receive ordinals have the same order, so the first receive precedes the second even when both labels carry 7. | [ordered_delivery](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L279-L293) |
| Keep the sender enabled | An input fills the sender’s own slot. Later steps may overwrite a value but preserve occupancy. At each subsequent boundary the current value enables the same per-link send task, so it sends beyond every cutoff. | [recurring_sends](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L320-L339) |
| Fill a receiver’s slot | For a diagonal entry use the input itself. For distinct source and destination, take an actual send from the initialized source and its matching receive. The receive transition writes the destination’s slot for that source. | [slot_eventually](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L341-L349) |
| Enable decisions at every later boundary | For a fixed process take the maximum of its finitely many slot-filling boundaries. From then on its complete vector enables a decision. Deciding leaves the vector full, so fairness supplies decisions beyond every cutoff. | [recurring_decisions](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L351-L369) |
| Rule out a finite all-input run | Choose any process in a nonempty population. A finite event list has no event at or beyond its length, whereas decision recurrence gives an actual decision there or later. This also covers a single process with no links. | [no_finite_all_initialized](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L371-L377) |
| State the missing-input invariant | For a source j still awaiting input, every process has an empty slot for j. Each FIFO leaving j excludes process values and may contain extra letters supplied by the environment. | [Missing](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L379-L382) |
| Preserve the missing source’s column | A value send would require a filled slot at the source. FIFO balance therefore excludes process values from both the next queue and any reception on the edge. Receiving an extra letter leaves every process slot unchanged. | [missing_step](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L392-L424) |
| Exclude decisions throughout the network | A decision transition reads a full vector. Its entry for the missing source is empty at every boundary of the initialized execution. This argument uses only the executed transitions. | [missing_init_no_decision](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L426-L447) |
| Combine the three claims | On a fair execution, every message is received at its send ordinal on that FIFO. If every process gets an input, every edge sends process values infinitely often and every process decides infinitely often. If any process never gets an input, no process decides. | [fair_network_progress](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L449-L459) |

Lynch, Distributed Algorithms, Example 8.3.3, printed p. 215.

<a id="ioa-finite"></a>

## §§8.1–8.2 · How do product executions project to components?

Start with input enabledness and compatibility, then derive both projections and their traces from the global finite execution.

#### Automaton

Nonempty initial states, labeled transitions and input enabledness are component obligations.

[Lean source](../DistributedAlgorithms/IOA.lean#L11)

```lean
structure Automaton (State Action : Type) where
  role : Action → Role
  initial : State → Prop
  step : State → Action → State → Prop
  initialized : ∃ s, initial s
  step_labeled : ∀ {s a t}, step s a t → role a ≠ .absent
  input_enabled : ∀ s a, role a = .input → ∃ t, step s a t
```

#### Compatible

Outputs cannot conflict and an internal action must be absent from the other signature; shared inputs are allowed.

[Lean source](../DistributedAlgorithms/IOA.lean#L19)

```lean
def Compatible (A : Automaton S Act) (B : Automaton T Act) : Prop :=
  ∀ a, (A.role a = .output → B.role a ≠ .output) ∧
    (A.role a = .internal → B.role a = .absent) ∧
    (B.role a = .internal → A.role a = .absent)
```

#### Participates

A signature member takes a local step; an absent component preserves its state without a local labeled step.

[Lean source](../DistributedAlgorithms/IOA.lean#L33)

```lean
def Participates (A : Automaton S Act) (s : S) (a : Act) (t : S) : Prop :=
  if A.role a = .absent then t = s else A.step s a t
```

#### product

Initial states are paired and every step has a participant. Component obligations and compatibility establish a valid automaton.

[Lean source](../DistributedAlgorithms/IOA.lean#L36)

```lean
def product (A : Automaton S Act) (B : Automaton T Act)
    (compat : Compatible A B) : Automaton (S × T) Act where
  role a := combinedRole (A.role a) (B.role a)
  initial s := A.initial s.1 ∧ B.initial s.2
  step s a t := combinedRole (A.role a) (B.role a) ≠ .absent ∧
    Participates A s.1 a t.1 ∧ Participates B s.2 a t.2
  initialized := by
    obtain ⟨s, hs⟩ := A.initialized
    obtain ⟨t, ht⟩ := B.initialized
    exact ⟨(s,t), hs, ht⟩
  step_labeled := by intro s a t h; exact h.1
  input_enabled := by
    intro s a h
    have hc := compat a
    cases ha : A.role a <;> cases hb : B.role a <;>
      simp_all [combinedRole, Participates]
    · obtain ⟨x, hx⟩ := A.input_enabled s.1 a ha
      obtain ⟨y, hy⟩ := B.input_enabled s.2 a hb
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    · obtain ⟨x, hx⟩ := A.input_enabled s.1 a ha
      exact ⟨x, hx⟩
    · obtain ⟨y, hy⟩ := B.input_enabled s.2 a hb
      exact ⟨y, hy⟩
```

#### product_input_enabled

Every product input is enabled, including inputs received by both components.

[Lean source](../DistributedAlgorithms/IOA.lean#L60)

```lean
theorem product_input_enabled (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (s : S × T) (a : Act)
    (ha : (product A B h).role a = .input) :
    ∃ t, (product A B h).step s a t :=
  (product A B h).input_enabled s a ha
```

#### product_initial_iff

A product state is initial exactly when both component states are initial.

[Lean source](../DistributedAlgorithms/IOA.lean#L66)

```lean
theorem product_initial_iff (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (s : S × T) :
    (product A B h).initial s ↔ A.initial s.1 ∧ B.initial s.2 := Iff.rfl
```

#### Execution

A finite execution is the inductive closure of labeled steps, with explicit start, label list and end.

[Lean source](../DistributedAlgorithms/IOA.lean#L70)

```lean
inductive Execution (A : Automaton S Act) : S → List Act → S → Prop where
  | nil (s) : Execution A s [] s
  | cons {s t u a as} : A.step s a t → Execution A t as u → Execution A s (a :: as) u
```

#### project_left

Induct on the global execution: stutter when the left component is absent, otherwise retain its actual transition. Endpoints project left.

[Lean source](../DistributedAlgorithms/IOA.lean#L80)

```lean
theorem project_left (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    {s t : S × T} {as : List Act} (run : Execution (product A B h) s as t) :
    Execution A s.1 (as.filter (signature A)) t.1 := by
  induction run with
  | nil => exact .nil _
  | @cons s t u a as step run ih =>
    by_cases ha : A.role a = .absent
    · have eq : t.1 = s.1 := by simpa [product, Participates, ha] using step.2.1
      simpa [signature, ha, eq] using ih
    · have st : A.step s.1 a t.1 := by simpa [product, Participates, ha] using step.2.1
      have hf : signature A a = true := by simp [signature, ha]
      simpa [List.filter_cons, hf] using (Execution.cons st ih)
```

#### project_right

Induct on the global execution: stutter when the right component is absent, otherwise retain its actual transition. Endpoints project right.

[Lean source](../DistributedAlgorithms/IOA.lean#L93)

```lean
theorem project_right (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    {s t : S × T} {as : List Act} (run : Execution (product A B h) s as t) :
    Execution B s.2 (as.filter (signature B)) t.2 := by
  induction run with
  | nil => exact .nil _
  | @cons s t u a as step run ih =>
    by_cases ha : B.role a = .absent
    · have eq : t.2 = s.2 := by simpa [product, Participates, ha] using step.2.2
      simpa [signature, ha, eq] using ih
    · have st : B.step s.2 a t.2 := by simpa [product, Participates, ha] using step.2.2
      have hf : signature B a = true := by simp [signature, ha]
      simpa [List.filter_cons, hf] using (Execution.cons st ih)
```

#### project_initialized

A fragment may begin anywhere. If its starting pair is initial, both projected starting states are initial and both filtered action lists give valid fragments ending at their respective projected endpoints.

[Lean source](../DistributedAlgorithms/IOA.lean#L110)

```lean
theorem project_initialized (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    {s t : S × T} {as : List Act} (run : InitialExecution (product A B h) s as t) :
    InitialExecution A s.1 (as.filter (signature A)) t.1 ∧
    InitialExecution B s.2 (as.filter (signature B)) t.2 :=
  ⟨⟨run.1.1, project_left A B h run.2⟩, ⟨run.1.2, project_right A B h run.2⟩⟩
```

#### trace

Deletes nonexternal actions.

[Lean source](../DistributedAlgorithms/IOA.lean#L78)

```lean
def trace (A : Automaton S Act) (as : List Act) : List Act := as.filter (external A)
```

#### trace_project_left

Filtering the global trace by the left external signature yields the trace of the left projection.

[Lean source](../DistributedAlgorithms/IOA.lean#L116)

```lean
theorem trace_project_left (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    (as : List Act) :
    (trace (product A B h) as).filter (external A) = trace A (as.filter (signature A)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hc := h a
    cases ha : A.role a <;> cases hb : B.role a <;>
      simp_all [trace, external, signature, product, combinedRole]
```

#### trace_project_right

Filtering the global trace by the right external signature yields the trace of the right projection.

[Lean source](../DistributedAlgorithms/IOA.lean#L126)

```lean
theorem trace_project_right (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    (as : List Act) :
    (trace (product A B h) as).filter (external B) = trace B (as.filter (signature B)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hc := h a
    cases ha : A.role a <;> cases hb : B.role a <;>
      simp_all [trace, external, signature, product, combinedRole]
```

<a id="ioa-pasting"></a>

## §8.2 · When can two local traces be pasted into a global trace?

A producer may need a private preparation step before sending. Its observer sees only the handshake. Follow how the proof restores the preparation when building a global schedule, then see what remains observable after hiding.

#### execution_product_iff

Each action has a participant, and both filtered executions have matching endpoints.

[Lean source](../DistributedAlgorithms/IOA/Composition.lean#L5)

```lean
/-- A schedule is executable exactly when every action is present and both
filtered local schedules are executable between the corresponding endpoints. -/
theorem execution_product_iff (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (s t : S × T) (w : List Act) :
    Execution (product A B h) s w t ↔
      (∀ a ∈ w, signature A a = true ∨ signature B a = true) ∧
      Execution A s.1 (w.filter (signature A)) t.1 ∧
      Execution B s.2 (w.filter (signature B)) t.2 := by
  constructor
  · intro run
    refine ⟨?_, project_left A B h run, project_right A B h run⟩
    induction run with
    | nil => simp
    | @cons s t u a as st run ih =>
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · have hp := st.1
        cases ha : A.role b <;> cases hb : B.role b <;>
          simp_all [product, combinedRole, signature]
      · exact ih b hb
  · rintro ⟨present, left, right⟩
    induction w generalizing s with
    | nil =>
      cases s with
      | mk s₁ s₂ =>
        cases t with
        | mk t₁ t₂ =>
          cases left
          cases right
          exact .nil _
    | cons a w ih =>
      have hp := present a (by simp)
      have prest : ∀ b ∈ w, signature A b = true ∨ signature B b = true := by
        intro b hb; exact present b (by simp [hb])
      by_cases ha : A.role a = .absent <;> by_cases hb : B.role a = .absent
      · simp [signature, ha, hb] at hp
      · have rb : Execution B s.2 (a :: w.filter (signature B)) t.2 := by
          simpa [List.filter_cons, signature, hb] using right
        cases rb with
        | @cons _ mid _ _ _ bst br =>
          have al : Execution A s.1 (w.filter (signature A)) t.1 := by
            simpa [List.filter_cons, signature, ha] using left
          apply Execution.cons (t := (s.1, mid))
          · simp [product, Participates, ha, hb, bst, combinedRole]
            cases hr : B.role a <;> simp_all
          · exact ih (s.1, mid) prest al br
      · have la : Execution A s.1 (a :: w.filter (signature A)) t.1 := by
          simpa [List.filter_cons, signature, ha] using left
        cases la with
        | @cons _ mid _ _ _ ast ar =>
          have br : Execution B s.2 (w.filter (signature B)) t.2 := by
            simpa [List.filter_cons, signature, hb] using right
          apply Execution.cons (t := (mid, s.2))
          · simp [product, Participates, ha, hb, ast, combinedRole]
            cases hr : A.role a <;> simp_all
          · exact ih (mid, s.2) prest ar br
      · have la : Execution A s.1 (a :: w.filter (signature A)) t.1 := by
          simpa [List.filter_cons, signature, ha] using left
        have rb : Execution B s.2 (a :: w.filter (signature B)) t.2 := by
          simpa [List.filter_cons, signature, hb] using right
        cases la with
        | @cons _ midA _ _ _ ast ar =>
          cases rb with
          | @cons _ midB _ _ _ bst br =>
            apply Execution.cons (t := (midA, midB))
            · simp [product, Participates, ha, hb, ast, bst]
              cases hA : A.role a <;> cases hB : B.role a <;> simp_all [combinedRole]
            · exact ih (midA, midB) prest ar br
```

#### FiniteTrace

An initial state and a finite execution witness the external trace.

[Lean source](../DistributedAlgorithms/IOA/Hide.lean#L5)

```lean
/-- Finite external behavior exists when an initialized finite schedule has this trace. -/
def FiniteTrace (A : Automaton S Act) (w : List Act) : Prop :=
  ∃ s t as, A.initial s ∧ Execution A s as t ∧ trace A as = w
```

#### split_visible

Split the local execution immediately before its first visible action. All preceding steps are legal internal actions.

[Lean source](../DistributedAlgorithms/IOA/FiniteTrace.lean#L21)

```lean
private theorem split_visible (A : Automaton S Act) {s t : S} {xs : List Act}
    (run : Execution A s xs t) (a : Act) (w : List Act) (eq : trace A xs = a :: w) :
    ∃ pre p q tail, Execution A s pre p ∧ (∀ b ∈ pre, A.role b = .internal) ∧
      A.step p a q ∧ Execution A q tail t ∧ trace A tail = w := by
  induction run with
  | nil => contradiction
  | @cons s u t b bs first later ih =>
    by_cases eb : external A b = true
    · change (b::bs).filter (external A) = a::w at eq
      simp only [List.filter_cons_of_pos eb, List.cons.injEq] at eq
      obtain ⟨rfl, eq⟩ := eq
      exact ⟨[],s,u,bs,.nil _, by simp, first,later,eq⟩
    · have eq' : trace A bs = a :: w := by simpa [trace, List.filter_cons, eb] using eq
      obtain ⟨pre,p,q,tail,hpre,hi,hstep,htail,ht⟩ := ih eq'
      have ib : A.role b = .internal := by
        have present := A.step_labeled first
        cases hr : A.role b <;> simp_all [external]
      refine ⟨b::pre, p,q,tail,.cons first hpre,?_,hstep,htail,ht⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ib
      · exact hi c hc
```

#### prepare

A participating component takes its private internal prefix and then the visible step. A component lacking that label waits in place.

[Lean source](../DistributedAlgorithms/IOA/FiniteTrace.lean#L45)

```lean
private theorem prepare (A : Automaton S Act) {s t : S} {xs : List Act} (run : Execution A s xs t)
    (a : Act) (w : List Act) (visible : A.role a ≠ .internal)
    (eq : trace A xs = (a::w).filter (external A)) :
    ∃ pre p q rest, Execution A s pre p ∧ (∀ b ∈ pre, A.role b = .internal) ∧
      Participates A p a q ∧ Execution A q rest t ∧ trace A rest = w.filter (external A) := by
  by_cases present : external A a = true
  · obtain ⟨pre,p,q,rest,h₁,h₂,h₃,h₄,h₅⟩ := split_visible A run a _ (by simpa [present] using eq)
    have ha := A.step_labeled h₃
    exact ⟨pre,p,q,rest,h₁,h₂,by simpa [Participates,ha] using h₃,h₄,h₅⟩
  · have absent : A.role a = .absent := by cases hr : A.role a <;> simp_all [external]
    exact ⟨[],s,s,xs,.nil _,by simp,by simp [Participates,absent],run,
      by simpa [List.filter_cons,present] using eq⟩
```

#### silent_prefixes

Compatibility makes each internal action absent from the other signature. The left prefix and then the right prefix form a valid product execution with empty visible trace.

[Lean source](../DistributedAlgorithms/IOA/FiniteTrace.lean#L76)

```lean
/-- Lift the two internal prefixes in sequence. Compatibility makes their actions private. -/
private theorem silent_prefixes (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    {s p : S} {t q : T} {xs ys : List Act} (lx : Execution A s xs p) (ly : Execution B t ys q)
    (ix : ∀ b ∈ xs, A.role b = .internal) (iy : ∀ b ∈ ys, B.role b = .internal) :
    Execution (product A B h) (s,t) (xs++ys) (p,q) ∧ trace (product A B h) (xs++ys) = [] := by
  have bx b (hb : b ∈ xs) := (h b).2.1 (ix b hb)
  have ay b (hb : b ∈ ys) := (h b).2.2 (iy b hb)
  constructor
  · apply (execution_product_iff _ _ h _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with ex | ey
      · exact .inl (by simp [signature, ix b ex])
      · exact .inr (by simp [signature, iy b ey])
    · have here := filter_all_true (pred := signature A) (l := xs)
          (fun b hb => by simp [signature, ix b hb])
      have absent := filter_all_false (pred := signature A) (l := ys)
          (fun b hb => by simp [signature, ay b hb])
      simpa only [List.filter_append, here, absent, List.append_nil] using lx
    · have absent := filter_all_false (pred := signature B) (l := xs)
          (fun b hb => by simp [signature, bx b hb])
      have here := filter_all_true (pred := signature B) (l := ys)
          (fun b hb => by simp [signature, iy b hb])
      simpa only [List.filter_append, absent, here, List.nil_append] using ly
  · apply filter_all_false
    intro b hb
    rcases List.mem_append.mp hb with ex | ey
    · simp [external, product, combinedRole, ix b ex, bx b ex]
    · simp [external, product, combinedRole, iy b ey, ay b ey]
```

#### paste_visible

For each external event, insert the two internal prefixes, take one product step, and recurse. The finite witness may end as soon as the external word is exhausted.

[Lean source](../DistributedAlgorithms/IOA/FiniteTrace.lean#L106)

```lean
private theorem paste_visible (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    (w : List Act) (good : ∀ a ∈ w, external (product A B h) a = true)
    {s f : S} {t g : T} {xs ys : List Act}
    (lx : Execution A s xs f) (ly : Execution B t ys g)
    (tx : trace A xs = w.filter (external A)) (ty : trace B ys = w.filter (external B)) :
    ∃ endState sched, Execution (product A B h) (s,t) sched endState ∧ trace (product A B h) sched = w := by
  induction w generalizing s t xs ys with
  | nil => exact ⟨_,[],.nil _,rfl⟩
  | cons a w ih =>
    have ea := good a (by simp)
    have compat := h a
    have roles : A.role a ≠ .internal ∧ B.role a ≠ .internal ∧
        combinedRole (A.role a) (B.role a) ≠ .absent := by
      cases ha : A.role a <;> cases hb : B.role a <;> simp_all [external, product, combinedRole]
    obtain ⟨preA,pA,qA,tailA,runA,intA,actA,nextA,wordA⟩ := prepare A lx a w roles.1 tx
    obtain ⟨preB,pB,qB,tailB,runB,intB,actB,nextB,wordB⟩ := prepare B ly a w roles.2.1 ty
    obtain ⟨runPre,tracePre⟩ := silent_prefixes A B h runA runB intA intB
    obtain ⟨dest,tail,runTail,traceTail⟩ := ih (fun b hb => good b (by simp [hb])) nextA nextB wordA wordB
    have step : (product A B h).step (pA,pB) a (qA,qB) := ⟨roles.2.2,actA,actB⟩
    exact ⟨dest,(preA++preB)++(a::tail),exec_append _ runPre (.cons step runTail),by
      simp only [trace, List.filter_append, List.filter_cons_of_pos ea] at *
      rw [tracePre, traceTail]; rfl⟩
```

#### finiteTrace_product_iff

Fix a finite word over the external signature of the product. It is a trace from a product initial state exactly when each external projection is a trace from an initial state of its component.

[Lean source](../DistributedAlgorithms/IOA/FiniteTrace.lean#L129)

```lean
/-- A finite external word belongs to the product exactly when its projections belong to both components. -/
theorem finiteTrace_product_iff (A : Automaton S Act) (B : Automaton T Act) (h : Compatible A B)
    (w : List Act) (good : ∀ a ∈ w, external (product A B h) a = true) :
    FiniteTrace (product A B h) w ↔ FiniteTrace A (w.filter (external A)) ∧
      FiniteTrace B (w.filter (external B)) := by
  refine ⟨finiteTrace_product_forward A B h w,?_⟩
  rintro ⟨⟨s,f,xs,initA,lx,tx⟩,⟨t,g,ys,initB,ly,ty⟩⟩
  obtain ⟨dest,sched,run,tr⟩ := paste_visible A B h w good lx ly tx ty
  exact ⟨(s,t), dest, sched, ⟨initA,initB⟩, run, tr⟩
```

#### hide

Selected signature actions become internal; steps are unchanged.

[Lean source](../DistributedAlgorithms/IOA/Hide.lean#L9)

```lean
/-- Hidden actions retain their steps; absent actions remain absent. -/
def hide (A : Automaton S Act) (H : Act → Bool) : Automaton S Act where
  role a := if A.role a = .absent then .absent else if H a then .internal else A.role a
  initial := A.initial
  step := A.step
  initialized := A.initialized
  step_labeled := by
    intro s a t st
    have ha := A.step_labeled st
    simp [ha]
    split <;> simp_all
  input_enabled := by
    intro s a ha
    have orig : A.role a = .input := by
      by_cases absent : A.role a = .absent
      · simp [absent] at ha
      · by_cases hidden : H a = true
        · simp [absent, hidden] at ha
        · simpa [absent, hidden] using ha
    exact A.input_enabled s a orig
```

#### finiteTrace_hide_iff

Hidden finite traces are exactly the filtered image of original finite traces.

[Lean source](../DistributedAlgorithms/IOA/Hide.lean#L45)

```lean
theorem finiteTrace_hide_iff (A : Automaton S Act) (H : Act → Bool) (w : List Act) :
    FiniteTrace (hide A H) w ↔
      ∃ v, FiniteTrace A v ∧ v.filter (fun a => !H a) = w := by
  constructor
  · rintro ⟨s,t,as,init,run,tr⟩
    exact ⟨trace A as, ⟨s,t,as,init,(execution_hide_iff A H s t as).mp run,rfl⟩,
      (trace_hide A H as).symm.trans tr⟩
  · rintro ⟨v, ⟨s,t,as,init,run,tr⟩, filtered⟩
    exact ⟨s,t,as,init,(execution_hide_iff A H s t as).mpr run,
      (trace_hide A H as).trans (by rw [tr]; exact filtered)⟩
```

<a id="ioa-indexed-projection"></a>

## §8.2.1 · Theorem 8.1 · What does one component see in an infinite execution?

Follow one coordinate through a product run. Keep its initial state. Whenever an action belongs to that component, keep the action and its local poststate. A self-loop therefore contributes an event, even though its two states agree. In the checked four-component run, a clock ticks, a sender broadcasts send, the clock ticks again, and the sender performs prepare and poll. Only the clock moves afterward. Starting at 0, the sender records (send, 1), (prepare, 2), (poll, 2). The shared input poll is a self-loop and remains visible. The internal prepare changes the state and disappears from the trace, leaving [send, poll].

#### FamilyCompatible

Each action has finitely many participants. Distinct components have disjoint outputs and cannot share an internal action.

[Lean source](../DistributedAlgorithms/IOA/FamilyProduct.lean#L9)

```lean
/-- Each action belongs to finitely many signatures. Distinct components have
disjoint outputs and each internal action is private to its owner. -/
structure FamilyCompatible (A : (i : ι) → Automaton (S i) Act) : Prop where
  pairwise : ∀ i j, i ≠ j → Compatible (A i) (A j)
  finite_participation : ∀ a, ∃ participants : List ι,
    ∀ i, i ∈ participants ↔ (A i).role a ≠ .absent
```

#### familyProduct

The state is a tuple with one coordinate per component. A global input enables a successor in every participating component. The other coordinates keep their values.

[Lean source](../DistributedAlgorithms/IOA/FamilyProduct.lean#L60)

```lean
/-- All participants take the same action and all other coordinates are fixed.
The construction applies in particular to every at-most-countable index type. -/
noncomputable def familyProduct (_h : FamilyCompatible A) : Automaton ((i : ι) → S i) Act where
  role := familyRole A
  initial s := ∀ i, (A i).initial (s i)
  step s a t := familyRole A a ≠ .absent ∧ ∀ i, Participates (A i) (s i) a (t i)
  initialized := ⟨fun i => (A i).initialized.choose, fun i => (A i).initialized.choose_spec⟩
  step_labeled := And.left
  input_enabled := by
    intro s a ha
    let next (i : ι) := if hi : (A i).role a = .absent then s i
      else ((A i).input_enabled (s i) a (input_participant A a ha i hi)).choose
    refine ⟨next, by simp [ha], ?_⟩
    intro i
    by_cases hi : (A i).role a = .absent
    · simp [next, Participates, hi]
    · simpa [next, Participates, hi] using
        ((A i).input_enabled (s i) a (input_participant A a ha i hi)).choose_spec
```

#### Word

Present events occupy an initial segment of the natural numbers. A missing event ends the word.

[Lean source](../DistributedAlgorithms/IOA/Word.lean#L6)

```lean
/-- Events occupy an initial segment of the natural numbers. -/
@[ext] structure Word (α : Type) where
  get? : Nat → Option α
  noHoles : ∀ {i j}, i < j → (get? j).isSome → (get? i).isSome
```

#### project_event_iff

The kth event carries the original label and the projected poststate. Its index counts earlier actions in the component signature.

[Lean source](../DistributedAlgorithms/IOA/ExecutionPath.lean#L54)

```lean
/-- The kth local event has the exact label and coordinate poststate of its
source event. Its index counts only earlier occurrences in the signature. -/
theorem project_event_iff (r : Path S Act) (B : Automaton T Act) (coord : S → T)
    (k : Nat) (a : Act) (u : T) :
    (r.project B coord).events.get? k = some (a,u) ↔
      ∃ n t, r.events.get? n = some (a,t) ∧ signature B a = true ∧
        r.localCount B n = k ∧ coord t = u := by
  rw [project, Word.filterMap_get?_iff, count_localEvent]
  constructor
  · rintro ⟨n, hk, he⟩
    obtain ⟨⟨b,t⟩, ht, h⟩ := Option.bind_eq_some_iff.mp he
    by_cases hb : signature B b = true <;> simp [localEvent, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨n, t, ht, hb, hk, rfl⟩
  · rintro ⟨n, t, ht, hb, hk, rfl⟩
    exact ⟨n, hk, by simp [ht, localEvent, hb]⟩
```

#### project_stateAt

At each global boundary, count the local events so far. The local state at that count equals the selected global coordinate, including across skipped steps.

[Lean source](../DistributedAlgorithms/IOA/ExecutionPath.lean#L87)

```lean
/-- At every global boundary the local state at the retained-event count is
exactly the corresponding coordinate, including throughout silent intervals. -/
theorem project_stateAt (n : Nat) :
    (r.project B coord).stateAt (r.localCount B n) = coord (r.stateAt n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (r.project B coord).stateAt (r.localCount B n +
      (if (r.events.get? n).any (fun e => signature B e.1) then 1 else 0)) = _
    cases he : r.events.get? n with
    | none => simpa [he, stateAt] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      have step := participant (legal n a t he)
      by_cases ha : B.role a = .absent
      · have fixed : coord t = coord (r.stateAt n) := by simpa [Participates, ha] using step
        simpa [stateAt, he, signature, ha, fixed] using ih
      · have present : signature B a = true := by simp [signature, ha]
        have retained := (project_event_iff r B coord _ a _).2 ⟨n, t, he, present, rfl, rfl⟩
        simp [he, present, stateAt, retained]
```

#### project_terminal

When no more local actions occur, the projected event word is a finite list. Its terminal state equals the coordinate at every subsequent global boundary.

[Lean source](../DistributedAlgorithms/IOA/ExecutionPath.lean#L115)

```lean
/-- A silent suffix gives a genuinely finite projected path. Its terminal state
is the component coordinate at every global boundary throughout that suffix. -/
theorem project_terminal (n : Nat)
    (quiet : ∀ m, n ≤ m → ∀ a t, r.events.get? m = some (a,t) → signature B a = false) :
    ∃ xs : List (Act × T), xs.length = r.localCount B n ∧
      (r.project B coord).events = Word.ofList xs ∧
      ∀ m, n ≤ m → coord (r.stateAt m) = (r.project B coord).stateAt xs.length := by
  have tail m (hm : n ≤ m) : (r.events.get? m).bind (localEvent B coord) = none := by
    cases he : r.events.get? m with
    | none => rfl
    | some e => simp [localEvent, quiet m hm e.1 e.2 he]
  obtain ⟨xs, len, eq⟩ := Word.filterMap_finite_of_tail _ _ n tail
  rw [count_localEvent] at len
  refine ⟨xs, len, eq, ?_⟩
  intro m hm
  have counts : r.events.count (localEvent B coord) m = r.events.count (localEvent B coord) n := by
    induction hm with
    | refl => rfl
    | step h ih => simp [Word.count_succ, tail _ h, ih]
  rw [count_localEvent] at counts
  rw [← project_stateAt legal participant m, len, counts]
```

#### family_execution_projection

Initial coordinates satisfy the local start predicate. Each retained event takes a legal step from the state reached by earlier retained events.

[Lean source](../DistributedAlgorithms/IOA/Projection.lean#L14)

```lean
/-- Theorem 8.1, execution clause. Project this execution onto any component. -/
theorem family_execution_projection (r : Path ((i : ι) → S i) Act)
    (run : r.IsExecution (familyProduct A h)) (i : ι) :
    (r.project (A i) (fun s => s i)).IsExecution (A i) :=
  ⟨run.1 i, Path.project_legal run.2 (fun st => st.2 i)⟩
```

#### family_observable_projection

Erase internal actions globally and keep the local signature, or project the path first and then erase local internal actions. Both operations produce the same word.

[Lean source](../DistributedAlgorithms/IOA/Projection.lean#L20)

```lean
/-- Projecting the observable word by the full signature gives precisely the
observable word of the projected path. -/
theorem family_observable_projection (r : Path ((i : ι) → S i) Act) (i : ι) :
    (r.observable (familyProduct A h)).filter (signature (A i)) =
      (r.project (A i) (fun s => s i)).observable (A i) :=
  r.project_observable _ _ _ (family_external_signature A h i)
```

#### family_trace_projection

Take an initialized execution witnessing the product trace. Its projection witnesses that the restriction of the trace belongs to the component.

[Lean source](../DistributedAlgorithms/IOA/Projection.lean#L27)

```lean
/-- Theorem 8.1, trace clause. The witness is the projection of a witnessing execution. -/
theorem family_trace_projection {w : Word Act} (hw : IsTrace (familyProduct A h) w) (i : ι) :
    IsTrace (A i) (w.filter (signature (A i))) := by
  obtain ⟨r, run, rfl⟩ := hw
  exact ⟨_, family_execution_projection h r run i, (family_observable_projection h r i).symm⟩
```

<a id="ioa-indexed-pasting"></a>

## §8.2.1 · Theorem 8.2–8.3 · Can one run reproduce every component’s history?

Fix the visible order first. For each component, read just the letters it recognizes. If those letters match the trace of its chosen execution, one product execution reproduces all those local histories, including the internal actions and the state after each step. Imagine one clock for each natural number. Each clock counts only its own private ticks. Their common external word is empty. Recovering all the prescribed clock histories requires a run in which every clock reaches every finite count.

#### family_external_word_filter

Every letter of the proposed word is external to the product. On those letters, a component signature selects exactly its local external actions.

[Lean source](../DistributedAlgorithms/IOA/PastingSchedule.lean#L15)

```lean
/-- On a prescribed product-external word, membership in a component signature
agrees with membership in its external signature, before any execution is built. -/
theorem family_external_word_filter {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act} (h : FamilyCompatible A) {w : Word Act}
    (hw : w.Over (external (familyProduct A h))) (i : ι) :
    w.filter (signature (A i)) = w.filter (external (A i)) := by
  apply Word.filter_congr_on
  intro n a ha
  simpa [hw n a ha] using family_external_signature A h i a
```

#### recurrent_visits

A countable index set admits a sequence of turns in which each component, and the attempt to take the next visible action, recurs arbitrarily late.

[Lean source](../DistributedAlgorithms/IOA/PastingSchedule.lean#L198)

```lean
private theorem recurrent_visits (ι : Type) [Countable ι] :
    ∃ visit : Nat → Option ι, Recurrent visit := by
  obtain ⟨f, onto⟩ := exists_surjective_nat (Option ι)
  refine ⟨fun t => f t.unpair.1, fun task T => ?_⟩
  obtain ⟨j, rfl⟩ := onto task
  exact ⟨Nat.pair j T, Nat.right_le_pair .., by simp [Nat.unpair_pair]⟩
```

#### shared_progress

If the visible position stopped advancing, each participant would reach the matching occurrence. There are only finitely many participants, so a later shared turn would find them all ready.

[Lean source](../DistributedAlgorithms/IOA/PastingSchedule.lean#L252)

```lean
/-- A bounded shared cursor would stop at a letter. Its finitely many
participants would all be ready together at a later shared turn. -/
private theorem shared_progress (d : Alignment A) {visit : Nat → Option ι}
    (often : Recurrent visit) {k a} (ha : d.word.get? k = some a) :
    ∃ t, k < (cursor d visit t).shared := by
  by_contra! bound
  obtain ⟨T, _, fixed⟩ := stabilizes (shared_mono d visit) (T := 0) (fun t _ => bound t)
  obtain ⟨b, hb⟩ := present_before (bound T) ha
  obtain ⟨members, mem⟩ := d.compat.finite_participation b
  obtain ⟨u, ready⟩ := common_time members (P := fun i t =>
    (d.component i).get? ((cursor d visit t).pos i) = some b) (fun i hi =>
      participant_ready d often fixed hb i (by simpa [signature] using (mem i).1 hi))
  obtain ⟨t, ht, who⟩ := often none (max T u)
  have hT := (le_max_left T u).trans ht
  have allReady : Ready d (cursor d visit t) b := fun i hi =>
    ready t ((le_max_right T u).trans ht) i ((mem i).2 (by simpa [signature] using hi))
  have hs : slot d visit t = some b := by simp [slot, who, attempt, fixed t hT, hb, allReady]
  have step := shared_succ d visit t
  rw [fixed t hT, fixed (t+1) (by omega)] at step
  simp [hs, d.visible _ b hb] at step
```

#### component_progress

A private step gets another turn. If a component were stuck on a visible step instead, the shared sequence would eventually pass its matching occurrence, contradicting the local count.

[Lean source](../DistributedAlgorithms/IOA/PastingSchedule.lean#L273)

```lean
/-- A bounded local cursor with work remaining would stop at an external
occurrence. Passing its matching shared occurrence contradicts the tally. -/
private theorem component_progress (d : Alignment A) {visit : Nat → Option ι}
    (often : Recurrent visit) (i) {k a} (ha : (d.component i).get? k = some a) :
    ∃ t, k < (cursor d visit t).pos i := by
  by_contra! bound
  obtain ⟨u, _, rest⟩ := stabilizes (pos_mono d visit i) (T := 0) (fun t _ => bound t)
  obtain ⟨b, hb⟩ := present_before (bound u) ha
  have vis := stationary_visible d often rest hb
  have matchPos := filter_at hb vis
  rw [d.agree i] at matchPos
  obtain ⟨n, hn, hnb⟩ := filter_source matchPos
  obtain ⟨t, ht⟩ := shared_progress d often hnb
  let v := max t u
  have passed : n < (cursor d visit v).shared :=
    ht.trans_le (shared_mono d visit (le_max_left t u))
  have lt := tally_strict hnb vis passed
  rw [hn, ← aligned, rest v (le_max_right t u)] at lt
  exact (Nat.lt_irrefl _ lt)
```

#### pack_eq

Check the letter at each occupied turn against its rank. When the ranks pass every required position, erasing idle turns gives exactly the desired word.

[Lean source](../DistributedAlgorithms/IOA/SparseWord.lean#L20)

```lean
/-- A packed schedule reproduces a word if each occupied slot agrees at its rank
and the ranks eventually pass every position of the word. -/
theorem pack_eq (slots : Nat → Option α) (w : Word α)
    (sound : ∀ t a, slots t = some a →
      w.get? (rank (fun s => (slots s).isSome) t) = some a)
    (progress : ∀ k a, w.get? k = some a →
      ∃ t, k < rank (fun s => (slots s).isSome) t) : pack slots = w := by
  apply Word.ext
  funext k
  apply Option.ext fun a => ?_
  rw [pack_get?_iff]
  constructor
  · rintro ⟨t, rfl, ha⟩
    exact sound t a ha
  · intro ha
    obtain ⟨t, ht⟩ := progress k a ha
    have hit : ∃ s, rank (fun u => (slots u).isSome) s = k ∧ (slots s).isSome := by
      induction t with
      | zero => simp [rank] at ht
      | succ t ih =>
        by_cases h : k < rank (fun u => (slots u).isSome) t
        · exact ih h
        · unfold rank at ht
          split at ht
          · exact ⟨t, by omega, by assumption⟩
          · omega
    obtain ⟨s, hs, hb⟩ := hit
    obtain ⟨b, hsb⟩ := Option.isSome_iff_exists.mp hb
    have he := sound s b hsb
    rw [hs, ha] at he
    exact ⟨s, hs, he ▸ hsb⟩
```

#### family_action_interleaving

The constructed word of actions has the prescribed visible part. Restrict it to a component’s signature to recover all of that component’s actions, including its private steps.

[Lean source](../DistributedAlgorithms/IOA/PastingSchedule.lean#L324)

```lean
/-- Interleave the component action words, preserving each signature subword
and realizing the prescribed product-external word. -/
theorem family_action_interleaving [Countable ι] {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act} (h : FamilyCompatible A)
    {w : Word Act} (hw : w.Over (external (familyProduct A h)))
    (v : ι → Word Act) (hv : ∀ i, (v i).Over (signature (A i)))
    (agree : ∀ i, (v i).filter (external (A i)) = w.filter (signature (A i))) :
    ∃ u : Word Act, u.Over (signature (familyProduct A h)) ∧
      u.filter (external (familyProduct A h)) = w ∧ ∀ i, u.filter (signature (A i)) = v i := by
  let d : Alignment A := ⟨h, w, v, hw, hv, fun i =>
    (agree i).trans (family_external_word_filter h hw i)⟩
  obtain ⟨visit, often⟩ := recurrent_visits ι
  refine ⟨Word.pack (slot d visit), ?_, ?_, ?_⟩
  · intro k a ha
    obtain ⟨t, _, he⟩ := (Word.pack_get?_iff ..).1 ha
    simpa [signature, familyProduct] using (attempt_sound d _ he).1
  · exact packed_filter_eq _ _ _ (fun t => (cursor d visit t).shared) rfl
      (shared_succ d visit) (fun _ _ he => (attempt_sound d _ he).2.2)
      (fun _ _ he => shared_progress d often he)
  · intro i
    exact packed_filter_eq _ _ _ (fun t => (cursor d visit t).pos i) rfl
      (pos_succ d visit i) (fun _ _ he => (attempt_sound d _ he).2.1 i)
      (fun _ _ he => component_progress d often i he)
```

#### participant_event

Counting earlier actions in a participant’s signature selects its exact event and poststate, including when the same label occurs more than once.

[Lean source](../DistributedAlgorithms/IOA/Pasting.lean#L79)

```lean
/-- The count singles out the poststate of this precise occurrence in the
given path, even if other occurrences carry the same action. -/
private theorem participant_event
    (agree : ∀ i, u.filter (signature (A i)) = (r i).actions) {n a}
    (he : u.get? n = some a) {i} (hi : signature (A i) a = true) :
    (r i).events.get? (position A u i n) = some (a, boundary A r u (n+1) i) := by
  have selected : (u.filter (signature (A i))).get? (position A u i n) = some a :=
    Word.filterMap_at_count _ _ (by simp [he, Option.guard, hi])
  rw [agree i, Path.actions_get?] at selected
  obtain ⟨⟨b,s⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp selected
  simp [boundary, position_succ A u i he, hi, Path.stateAt, hs]
```

#### family_execution_pasting

A single initialized product path realizes the given external word. Its projection is the supplied local path for each component, including its initial state and every poststate.

[Lean source](../DistributedAlgorithms/IOA/Pasting.lean#L135)

```lean
/-- Lynch Theorem 8.2. Paste the supplied initialized executions along their
common external word, retaining each component path in full. -/
theorem family_execution_pasting {ι Act : Type} [Countable ι] {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act} (h : FamilyCompatible A) {w : Word Act}
    (hw : w.Over (external (familyProduct A h))) (r : (i : ι) → Path (S i) Act)
    (run : ∀ i, (r i).IsExecution (A i))
    (agree : ∀ i, (r i).observable (A i) = w.filter (signature (A i))) :
    ∃ p : Path ((i : ι) → S i) Act, p.IsExecution (familyProduct A h) ∧
      p.observable (familyProduct A h) = w ∧ ∀ i, p.project (A i) (fun s => s i) = r i := by
  obtain ⟨u, labels, obs, proj⟩ := family_action_interleaving h hw (fun i => (r i).actions)
    (fun i => Path.actions_over_signature (run i).2) agree
  refine ⟨assemble A r u, ⟨fun i => (run i).1, assembled_legal h (fun i => (run i).2) labels proj⟩,
    ?_, assembled_project proj⟩
  rwa [Path.observable, assembled_actions]
```

#### family_trace_pasting

Choose a witnessing execution for each projected trace. Pasting those executions yields a witness that the original word is a product trace.

[Lean source](../DistributedAlgorithms/IOA/Pasting.lean#L150)

```lean
/-- Lynch Theorem 8.3. A product-external word whose component restrictions
are traces is a trace of the product. -/
theorem family_trace_pasting {ι Act : Type} [Countable ι] {S : ι → Type}
    {A : (i : ι) → Automaton (S i) Act} (h : FamilyCompatible A) {w : Word Act}
    (hw : w.Over (external (familyProduct A h)))
    (localTraces : ∀ i, IsTrace (A i) (w.filter (signature (A i)))) :
    IsTrace (familyProduct A h) w := by
  choose r run agree using localTraces
  obtain ⟨p, hp, obs, _⟩ := family_execution_pasting h hw r run agree
  exact ⟨p, hp, obs⟩
```

<a id="ioa-execution-hiding"></a>

## §8.2.2 · Hiding output actions · What can an observer see after an output is hidden?

Choose the outputs to make private. Each execution keeps its initial state, its actions and the state after every step. To obtain its new trace, read the original trace in order and skip every occurrence of a chosen output. A counter first emits ready, emits tick 0, receives read, then emits tick 1, tick 2 and so on. Hide every indexed tick and the entire visible word is [ready, read]. After the read, every hidden tick still increases the counter.

#### hideOutputs

The membership proof restricts the selected labels to outputs. Classical decidability lets the same definition take an arbitrary set of labels.

[Lean source](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L51)

```lean
/-- Reclassify the selected subset of outputs as internal actions (§8.2.2). -/
def hideOutputs (_outputs : ∀ a, selected a → A.role a = .output) : Automaton S Act :=
  hide A (fun a => decide (selected a))
```

#### hideOutputs_role

A selected output becomes internal. Every other label retains its original role, including inputs and labels absent from the signature.

[Lean source](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L55)

```lean
/-- Members become internal. Every label outside the subset keeps its original role. -/
theorem hideOutputs_role (a : Act) :
    (hideOutputs A selected outputs).role a = if selected a then .internal else A.role a := by
  by_cases h : selected a
  · simp [hideOutputs, hide, h, outputs a h]
  · cases hr : A.role a <;> simp [hideOutputs, hide, h, hr]
```

#### isExecution_hideOutputs_iff

The initial predicate and transition relation still apply to the same path, with the same poststate at every event.

[Lean source](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L62)

```lean
theorem Path.isExecution_hideOutputs_iff (r : Path S Act) :
    r.IsExecution (hideOutputs A selected outputs) ↔ r.IsExecution A :=
  r.isExecution_hide_iff A _
```

#### observable_hide

Reading external events after reclassification gives the same word as reading the original trace and then deleting the selected occurrences.

[Lean source](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L19)

```lean
/-- Filtering the original observation keeps the unselected occurrences in order. -/
theorem observable_hide (r : Path S Act) (A : Automaton S Act) (H : Act → Bool) :
    r.observable (hide A H) = (r.observable A).filter (fun a => !H a) := by
  unfold observable
  rw [Word.filter_filter]
  congr 1
  funext a
  cases hr : A.role a <;> cases hh : H a <;> simp [external, hide, hr, hh]
```

#### observable_hide_of_finite

When the path’s entire event sequence is a finite list, filtering its visible word agrees with filtering the list trace.

[Lean source](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L28)

```lean
/-- For a finite list of events, the word law recovers the list formula of `trace_hide`. -/
theorem observable_hide_of_finite (r : Path S Act) (A : Automaton S Act) (H : Act → Bool)
    {xs : List (Act × S)} (finite : r.events = Word.ofList xs) :
    r.observable (hide A H) = Word.ofList ((trace A (xs.map Prod.fst)).filter (fun a => !H a)) := by
  rw [observable_hide, observable_of_finite r A finite, Word.filter_ofList]
```

#### observable_hideOutputs

The observable word keeps every unselected external occurrence in order, even if infinitely many hidden events follow the last visible one.

[Lean source](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L66)

```lean
theorem Path.observable_hideOutputs (r : Path S Act) :
    r.observable (hideOutputs A selected outputs) =
      (r.observable A).filter (fun a => !decide (selected a)) :=
  r.observable_hide A _
```

#### isTrace_hideOutputs_iff

A hidden trace has an original trace as a preimage. Conversely, any original witnessing execution produces the filtered trace after hiding.

[Lean source](../DistributedAlgorithms/IOA/ExecutionHiding.lean#L71)

```lean
/-- A word is a trace after hiding outputs exactly when deleting their occurrences
from some original trace gives that word. -/
theorem isTrace_hideOutputs_iff (w : Word Act) :
    IsTrace (hideOutputs A selected outputs) w ↔
      ∃ v, IsTrace A v ∧ v.filter (fun a => !decide (selected a)) = w :=
  isTrace_hide_iff A _ w
```

<a id="ioa-fair-execution-projection"></a>

## §8.3 · Theorem 8.4 · Projecting a fair execution · When is it fair for a component to stop taking steps?

A component can finish while the rest of the system runs forever. Fairness requires every task of that component to be disabled in its final state. A clock ticks, receives one send, then ticks forever. The sender sees just [send] and ends with its ready bit false. If the clock only ticks, send stays enabled forever and the run is unfair.

#### TaskPartition

Each output or internal action belongs to exactly one nonempty task class. There are at most countably many classes.

[Lean source](../DistributedAlgorithms/IOA/TaskPartition.lean#L12)

```lean
/-- The nonempty, disjoint task classes cover exactly the locally controlled actions. -/
structure TaskPartition (A : Automaton S Act) where
  Task : Type
  [countable : Countable Task]
  member : Task → Act → Prop
  nonempty : ∀ c, ∃ a, member c a
  covers : ∀ a, LocallyControlled A a ↔ ∃ c, member c a
  disjoint : ∀ {c d a}, member c a → member d a → c = d
```

#### Enabled

An action in the class must have an outgoing transition at the current state.

[Lean source](../DistributedAlgorithms/IOA/TaskPartition.lean#L31)

```lean
/-- A task is enabled at a state if some action in the class has an outgoing step. -/
def TaskPartition.Enabled {A : Automaton S Act} (P : TaskPartition A) (c : P.Task) (s : S) : Prop :=
  ∃ a t, P.member c a ∧ A.step s a t
```

#### familyTaskPartition

A product task is indexed by a component and one of its classes. Compatibility keeps different owners’ classes disjoint.

[Lean source](../DistributedAlgorithms/IOA/TaskPartition.lean#L60)

```lean
/-- The product tasks are the union of the component classes. Unique control
keeps classes from different components disjoint. -/
def familyTaskPartition [Countable ι] (P : ∀ i, TaskPartition (A i)) :
    TaskPartition (familyProduct A h) where
  Task := (i : ι) × (P i).Task
  member c a := (P c.1).member c.2 a
  nonempty c := (P c.1).nonempty c.2
  covers a := by
    rw [family_controlled_iff h]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨c, hc⟩ := ((P i).covers a).1 hi
      exact ⟨⟨i, c⟩, hc⟩
    · rintro ⟨⟨i, c⟩, hc⟩
      exact ⟨i, (P i).controlled hc⟩
  disjoint := by
    rintro ⟨i, c⟩ ⟨j, d⟩ a hc hd
    by_cases eq : i = j
    · subst j
      exact congrArg (Sigma.mk i) ((P i).disjoint hc hd)
    · have hj := (P j).controlled hd
      rcases other_role h eq ((P i).controlled hc) with hj' | hj' <;>
        simp [LocallyControlled, hj'] at hj
```

#### family_lift_controlled_step

Keep the owner’s chosen poststate. Other participants accept the input, and absent components keep their states.

[Lean source](../DistributedAlgorithms/IOA/TaskPartition.lean#L84)

```lean
/-- Lift a particular step of the controlling component, preserving its
poststate. Other participants can take the action by input enabling. -/
theorem family_lift_controlled_step {s : (i : ι) → S i} {i a u}
    (owned : LocallyControlled (A i) a) (step : (A i).step (s i) a u) :
    ∃ t, (familyProduct A h).step s a t ∧ t i = u := by
  classical
  have present := (A i).step_labeled step
  have other (j : ι) (ne : i ≠ j) : ∃ v, Participates (A j) (s j) a v := by
    rcases other_role h ne owned with hj | hj
    · simpa [Participates, hj] using (A j).input_enabled (s j) a hj
    · exact ⟨s j, by simp [Participates, hj]⟩
  let t (j : ι) : S j := if eq : i = j then eq ▸ u else (other j eq).choose
  refine ⟨t, ⟨fun absent => present ((familyRole_absent_iff A a).1 absent i), ?_⟩, by simp [t]⟩
  intro j
  by_cases eq : i = j
  · subst j
    simpa [t, Participates, present] using step
  · simpa [t, eq] using (other j eq).choose_spec
```

#### family_task_enabled_iff

An inherited task is enabled in the product exactly when it is enabled at its owner’s coordinate.

[Lean source](../DistributedAlgorithms/IOA/TaskPartition.lean#L103)

```lean
/-- Exercise 8.3 for Theorem 8.4. Enabledness of an inherited task can be
tested at its owner's coordinate in any product state. -/
theorem family_task_enabled_iff [Countable ι] (P : ∀ i, TaskPartition (A i))
    (s : (i : ι) → S i) (i : ι) (c : (P i).Task) :
    (familyTaskPartition h P).Enabled ⟨i, c⟩ s ↔ (P i).Enabled c (s i) := by
  constructor
  · rintro ⟨a, t, ha, st⟩
    have owned := (P i).controlled ha
    have present : (A i).role a ≠ .absent := by rcases owned with ho | hi <;> simp [*]
    exact ⟨a, t i, ha, by simpa [Participates, present] using st.2 i⟩
  · rintro ⟨a, u, ha, st⟩
    obtain ⟨t, step, _⟩ := family_lift_controlled_step h ((P i).controlled ha) st
    exact ⟨a, t, ha, step⟩
```

#### Fair

For each task, its actions must occur arbitrarily late or the path must visit states disabling that task arbitrarily late. After the last event the state stays fixed.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L20)

```lean
/-- On the clock of this path, each task acts unboundedly often or is disabled
unboundedly often. After a finite word ends, `stateAt` repeats the terminal state. -/
def Fair : Prop :=
  ∀ c, UnboundedlyOften (r.TaskOccurs P c) ∨ UnboundedlyOften (fun n => ¬ P.Enabled c (r.stateAt n))
```

#### fair_iff_of_finite

A finite path is fair exactly when its final state disables every task.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L33)

```lean
/-- Finite fairness is exactly disablement of every task at the final state. -/
theorem fair_iff_of_finite {xs : List (Act × S)} (finite : r.events = Word.ofList xs) :
    r.Fair P ↔ ∀ c, ¬ P.Enabled c (r.stateAt xs.length) := by
  have stop : r.events.get? xs.length = none := by simp [finite, Word.ofList]
  constructor
  · intro fair c
    rcases fair c with acts | disabled
    · obtain ⟨m, le, a, t, he, _⟩ := acts xs.length
      rw [r.events.none_of_le stop le] at he
      contradiction
    · obtain ⟨m, le, off⟩ := disabled xs.length
      rwa [r.stateAt_of_end stop le] at off
  · intro terminal c
    right
    intro n
    refine ⟨max n xs.length, Nat.le_max_left .., ?_⟩
    change ¬ P.Enabled c (r.stateAt (max n xs.length))
    rw [r.stateAt_of_end stop (Nat.le_max_right n xs.length)]
    exact terminal c
```

#### fair_iff_of_infinite

Every index in an infinite event stream is an actual step. The two alternatives use the event labels and the states at step boundaries.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L53)

```lean
/-- On an infinite word every position is real. Only the labels of its events
and the states at its boundaries enter the usual infinite fairness condition. -/
theorem fair_iff_of_infinite {v : Nat → Act × S} (infinite : r.events = Word.ofStream v) :
    r.Fair P ↔ ∀ c, UnboundedlyOften (fun n => P.member c (v n).1) ∨
      UnboundedlyOften (fun n => ¬ P.Enabled c (r.stateAt n)) := by
  have occurs (c : P.Task) (n : Nat) : r.TaskOccurs P c n ↔ P.member c (v n).1 := by
    cases he : v n with
    | mk a t => simp [TaskOccurs, infinite, Word.ofStream, he]
  simp only [Fair, UnboundedlyOften, occurs]
```

#### family_fair_projection_of_bounded_count

When the count of retained events is bounded, the projection is a finite list. Every task is disabled at the state after that list.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L98)

```lean
/-- With bounded count the projection is a finite word, and every local task
is disabled at its exact terminal boundary, even for an infinite product execution. -/
theorem family_fair_projection_of_bounded_count (run : r.IsFairExecution (familyTaskPartition h P))
    (i : ι) {bound : Nat} (bounded : ∀ n, r.localCount (A i) n ≤ bound) :
    ∃ xs : List (Act × S i), (r.project (A i) (fun s => s i)).events = Word.ofList xs ∧
      ∀ c, ¬ (P i).Enabled c ((r.project (A i) (fun s => s i)).stateAt xs.length) := by
  obtain ⟨n, quiet⟩ := quiet_of_bounded_count r i bounded
  obtain ⟨xs, _, events, terminal⟩ := Path.project_terminal run.1.2 (fun st => st.2 i) n quiet
  refine ⟨xs, events, ?_⟩
  intro c
  rcases run.2 ⟨i, c⟩ with acts | disabled
  · obtain ⟨m, le, a, t, he, member⟩ := acts n
    have sig := (P i).signature_of_member member
    rw [quiet m le a t he] at sig
    contradiction
  · obtain ⟨m, le, off⟩ := disabled n
    rw [← terminal m le]
    exact fun on => off ((family_task_enabled_iff h P _ i c).2 on)
```

#### family_fair_execution_projection

For an infinite projection, the retained-event count eventually reaches any local index. For a finite projection, its terminal state supplies fairness.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L117)

```lean
/-- Theorem 8.4, execution clause. The projection retains initialization,
legality and fairness with respect to the component's own task partition. -/
theorem family_fair_execution_projection (run : r.IsFairExecution (familyTaskPartition h P))
    (i : ι) : (r.project (A i) (fun s => s i)).IsFairExecution (P i) := by
  refine ⟨family_execution_projection h r run.1 i, ?_⟩
  by_cases bounded : ∃ bound, ∀ n, r.localCount (A i) n ≤ bound
  · obtain ⟨_, bound⟩ := bounded
    obtain ⟨xs, events, terminal⟩ := family_fair_projection_of_bounded_count h P r run i bound
    exact (Path.fair_iff_of_finite _ _ events).2 terminal
  · have transfer {p q : Nat → Prop} (often : UnboundedlyOften p)
        (atCount : ∀ m, p m → q (r.localCount (A i) m)) : UnboundedlyOften q := by
      intro k
      have reaches : ∃ n, k ≤ r.localCount (A i) n := by
        by_contra! below
        exact bounded ⟨k, fun n => Nat.le_of_lt (below n)⟩
      obtain ⟨n, hn⟩ := reaches
      obtain ⟨m, le, hm⟩ := often n
      exact ⟨_, Nat.le_trans hn (Word.rank_mono _ le), atCount m hm⟩
    intro c
    rcases run.2 ⟨i, c⟩ with acts | disabled
    · left
      apply transfer acts
      rintro m ⟨a, t, he, member⟩
      exact ⟨a, t i, (r.project_event_iff ..).2
        ⟨m, t, he, (P i).signature_of_member member, rfl, rfl⟩, member⟩
    · right
      apply transfer disabled
      intro m off
      rw [Path.project_stateAt run.1.2 (fun st => st.2 i)]
      exact fun on => off ((family_task_enabled_iff h P _ i c).2 on)
```

#### IsFairTrace

A word is a fair trace when an initialized fair execution has precisely that observable word.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L65)

```lean
/-- A fair trace is the observable word of some initialized fair execution. -/
def IsFairTrace {A : Automaton S Act} (P : TaskPartition A) (w : Word Act) : Prop :=
  ∃ r : Path S Act, r.IsFairExecution P ∧ r.observable A = w
```

#### family_fair_trace_projection

Project a fair witnessing execution. Its observable word is the original word restricted to the component signature by Theorem 8.1.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L148)

```lean
/-- Theorem 8.4, trace clause. Project the fair execution witnessing the word
and use the observable-word equality from Theorem 8.1. -/
theorem family_fair_trace_projection {w : Word Act} (hw : IsFairTrace (familyTaskPartition h P) w)
    (i : ι) : IsFairTrace (P i) (w.filter (signature (A i))) := by
  obtain ⟨r, run, rfl⟩ := hw
  exact ⟨_, family_fair_execution_projection h P r run i, (family_observable_projection h r i).symm⟩
```

<a id="ioa-fair-execution-pasting"></a>

## §8.3 · Theorems 8.5–8.6 · Pasting fair executions · Can one fair execution realize all these component histories?

Fix the whole external word. Each component supplies a fair execution whose visible events appear in the order prescribed for that component. The sender emits startClock once and stops. The clock enters state 3 on that event, then reaches 5, 7, … on private ticks. Only startClock is visible. Stopping immediately gives a legal empty word, but every fair sender must emit an output, so the empty word has no fair product witness.

#### family_fair_of_fair_projections

For each inherited task, find arbitrarily late occurrences or disabled states in the product. A component that has finished stays at its disabled final state.

[Lean source](../DistributedAlgorithms/IOA/FairPasting.lean#L13)

```lean
/-- A legal product path is fair when all its projections are fair on their own clocks. -/
theorem family_fair_of_fair_projections (p : Path ((i : ι) → S i) Act)
    (legal : p.Legal (familyProduct A h))
    (fair : ∀ i, (p.project (A i) (fun s => s i)).Fair (P i)) :
    p.Fair (familyTaskPartition h P) := by
  rintro ⟨i, c⟩
  let q := p.project (A i) (fun s => s i)
  -- An event whose local index exceeds the count at n must come from after n.
  have source {n k a s} (late : p.localCount (A i) n < k)
      (event : q.events.get? k = some (a, s)) :
      ∃ m t, n ≤ m ∧ p.events.get? m = some (a, t) ∧ p.localCount (A i) m = k := by
    obtain ⟨m, t, he, _, hk, _⟩ := (p.project_event_iff ..).1 event
    refine ⟨m, t, ?_, he, hk⟩
    by_contra! before
    have mono : p.localCount (A i) m ≤ p.localCount (A i) n := Word.rank_mono _ before.le
    omega
  rcases fair i c with acts | disabled
  · left
    intro n
    obtain ⟨k, late, a, s, event, member⟩ := acts (p.localCount (A i) n + 1)
    obtain ⟨m, t, le, he, _⟩ := source late event
    exact ⟨m, le, a, t, he, member⟩
  · right
    let keep := Path.localEvent (A i) (fun s : (j : ι) → S j => s i)
    by_cases visits : UnboundedlyOften (fun m => ((p.events.get? m).bind keep).isSome)
    · obtain ⟨v, infinite⟩ := Word.filterMap_infinite_of_cofinal p.events keep visits
      intro n
      obtain ⟨k, late, off⟩ := disabled (p.localCount (A i) n + 1)
      have event : q.events.get? k = some (v k) := by
        change (p.events.filterMap keep).get? k = _
        rw [infinite]
        rfl
      obtain ⟨m, _, le, _, hk⟩ := source late event
      refine ⟨m, le, fun on => off ?_⟩
      rw [← hk, Path.project_stateAt legal (fun st => st.2 i)]
      exact (family_task_enabled_iff h P _ i c).1 on
    · -- The coordinate stays at the final local state, even for an empty projection.
      obtain ⟨N, quiet⟩ : ∃ N, ∀ m, N ≤ m → ¬ ((p.events.get? m).bind keep).isSome := by
        simpa [UnboundedlyOften] using visits
      obtain ⟨xs, _, finite, terminal⟩ := Path.project_terminal legal (fun st => st.2 i) N (by
        intro m le a t he
        have silent := quiet m le
        cases hs : signature (A i) a <;> simp_all [keep, Path.localEvent])
      have off := (q.fair_iff_of_finite (P i) finite).1 (fair i) c
      intro n
      let m := max n N
      refine ⟨m, Nat.le_max_left .., fun on => off ?_⟩
      rw [← terminal m (Nat.le_max_right ..)]
      exact (family_task_enabled_iff h P _ i c).1 on
```

#### family_fair_execution_pasting

The execution constructed in Theorem 8.2 is fair. It has the specified external word and reproduces each component’s initial state, events and poststates.

[Lean source](../DistributedAlgorithms/IOA/FairPasting.lean#L63)

```lean
/-- Lynch Theorem 8.5. The execution from Theorem 8.2 inherits fairness from
the prescribed component paths, including those that have already ended. -/
theorem family_fair_execution_pasting {w : Word Act} (hw : w.Over (external (familyProduct A h)))
    (r : (i : ι) → Path (S i) Act) (run : ∀ i, (r i).IsFairExecution (P i))
    (agree : ∀ i, (r i).observable (A i) = w.filter (signature (A i))) :
    ∃ p : Path ((i : ι) → S i) Act, p.IsFairExecution (familyTaskPartition h P) ∧
      p.observable (familyProduct A h) = w ∧ ∀ i, p.project (A i) (fun s => s i) = r i := by
  obtain ⟨p, hp, obs, proj⟩ := family_execution_pasting h hw r (fun i => (run i).1) agree
  refine ⟨p, ⟨hp, family_fair_of_fair_projections h P p hp.2 ?_⟩, obs, proj⟩
  intro i
  rw [proj i]
  exact (run i).2
```

#### family_fair_trace_pasting

Choose one fair execution for each component restriction of the word. Their pasted execution witnesses that the word is a fair product trace.

[Lean source](../DistributedAlgorithms/IOA/FairPasting.lean#L76)

```lean
/-- Lynch Theorem 8.6. Choose a fair witness for each restricted word and
paste those witnesses along the prescribed product-external word. -/
theorem family_fair_trace_pasting {w : Word Act} (hw : w.Over (external (familyProduct A h)))
    (localTraces : ∀ i, IsFairTrace (P i) (w.filter (signature (A i)))) :
    IsFairTrace (familyTaskPartition h P) w := by
  choose r run agree using localTraces
  obtain ⟨p, hp, obs, _⟩ := family_fair_execution_pasting h P hw r run agree
  exact ⟨p, hp, obs⟩
```

<a id="ioa-fair-execution-extension"></a>

## §8.3 · Theorem 8.7 · Extending a finite execution fairly · Which inputs can follow this history in a fair execution?

Choose a finite execution and write down the inputs the environment will supply next. The list may end or continue forever. A fair continuation can take exactly those inputs in that order. In the gate example, one press leaves a send pending. With no later inputs a fair continuation sends once and stops. After a visible press, two further presses count as two suffix inputs. Another automaton can receive presses forever while starving both internal tasks. Its fair witness receives the same presses and performs each task infinitely often.

#### exists_suffix

From any state, interleave the prescribed input occurrences with turns for the countably many tasks. The packed events form a legal, fair path fragment with exactly those inputs.

[Lean source](../DistributedAlgorithms/IOA/FairExtensionSchedule.lean#L216)

```lean
/-- A fragment may start at any join state. Only its tasks need be countable. -/
theorem exists_suffix (start : S) (hw : InputWord A w) :
    ∃ s : Path S Act, s.start = start ∧ s.Legal A ∧ s.Fair P ∧ s.inputs A = w := by
  obtain ⟨visit, recur⟩ := visits P.Task
  exact ⟨suffix P w visit start, rfl, suffix_legal P w visit start, suffix_fair P w visit start recur,
    suffix_inputs P w visit start hw⟩
```

#### join_state_le

At every boundary through the last prefix event, the joined path has the state recorded by the original execution.

[Lean source](../DistributedAlgorithms/IOA/FairExtensionPrefix.lean#L101)

```lean
theorem join_state_le (r s : Path S Act) {xs : List (Act × S)} (finite : r.events = Word.ofList xs)
    {n} (hn : n ≤ xs.length) : (r.join xs s).stateAt n = r.stateAt n :=
  stateAt_eq_of_prefix (r := r.join xs s) (q := r) rfl n (fun _ hi => join_event_lt r s finite (Nat.lt_of_lt_of_le hi hn))
```

#### finite_observable_cut

Keep the events and poststates through the last visible action. An empty visible history has a zero-event cut, even when the witness takes infinitely many internal steps.

[Lean source](../DistributedAlgorithms/IOA/FairExtensionPrefix.lean#L146)

```lean
/-- The finite path obtained by cutting this very execution. The event equality
includes its poststates. A nonempty cut stops with a visible event. -/
theorem finite_observable_cut {A : Automaton S Act} {r : Path S Act} (run : r.IsExecution A)
    {v : List Act} (observed : r.observable A = Word.ofList v) :
    ∃ xs : List (Act × S), (∀ i < xs.length, xs[i]? = r.events.get? i) ∧
      (ofList r.start xs).IsExecution A ∧ (ofList r.start xs).observable A = Word.ofList v ∧
      (v = [] → xs = []) ∧ (xs = [] ∨ ∃ a t, xs.getLast? = some (a,t) ∧ external A a) := by
  let f := fun e : Act × S => Option.guard (external A) e.1
  have obs (q : Path S Act) : q.observable A = q.events.filterMap f := by
    unfold observable actions Word.filter
    rw [Word.filterMap_filterMap]; rfl
  rw [obs] at observed
  obtain ⟨n, occupied, tail, zero, final⟩ := Word.last_boundary r.events f v observed
  let xs := List.ofFn (fun i : Fin n => (r.events.get? i).get (occupied i i.isLt))
  have len : xs.length = n := List.length_ofFn
  have same i (hi : i < xs.length) : xs[i]? = r.events.get? i := by
    rw [List.getElem?_eq_getElem hi]
    simp [xs]
  refine ⟨xs, same, ⟨run.1, ?_⟩, ?_, fun h => List.length_eq_zero_iff.mp (len.trans (zero h)), ?_⟩
  · intro i a t he
    change xs[i]? = some (a,t) at he
    have hi : i < xs.length := by simpa using (show xs[i]?.isSome from by simp [he])
    have state : (ofList r.start xs).stateAt i = r.stateAt i :=
      stateAt_eq_of_prefix (r := ofList r.start xs) (q := r) rfl i (fun j hj => same j (by omega))
    rw [state]
    exact run.2 i a t ((same i hi).symm.trans he)
  · rw [obs, ← observed]
    have agree i : ((Word.ofList xs).get? i).bind f = (r.events.get? i).bind f := by
      change xs[i]?.bind f = _
      by_cases hi : i < xs.length
      · rw [same i hi]
      · rw [List.getElem?_eq_none (by omega), tail i (by omega)]; rfl
    apply Word.ext
    funext k
    apply Option.ext fun b => ?_
    change ((Word.ofList xs).filterMap f).get? k = some b ↔ _
    simp only [Word.filterMap_get?_iff, Word.count, agree]
  · rcases final with h | h
    · exact Or.inl (List.length_eq_zero_iff.mp (len.trans h))
    · by_cases hzero : xs = []
      · exact Or.inl hzero
      · right
        have hi : n-1 < xs.length := by have := List.length_pos_iff.mpr hzero; omega
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨⟨a,t⟩, he, hf⟩ := Option.bind_eq_some_iff.mp hb
        refine ⟨a,t, ?_, ?_⟩
        · rw [List.getLast?_eq_getElem?, len]
          exact (same _ hi).trans he
        · cases ha : external A a <;> simp_all [f, Option.guard]
```

#### isTrace_ofList_iff_finiteTrace

A finite word has an execution-path witness exactly when it has a finite execution witness with the same trace.

[Lean source](../DistributedAlgorithms/IOA/FairExtensionPrefix.lean#L227)

```lean
/-- The two finite-trace presentations agree, including infinite silent tails. -/
theorem isTrace_ofList_iff_finiteTrace (A : Automaton S Act) (v : List Act) :
    IsTrace A (Word.ofList v) ↔ FiniteTrace A v := by
  constructor
  · rintro ⟨r, run, obs⟩
    obtain ⟨xs, _, cut, image, _⟩ := Path.finite_observable_cut run obs
    have labels := Path.observable_of_finite (Path.ofList r.start xs) A rfl
    exact ⟨_, _, _, cut.1, Path.toExecution cut.2 rfl, Word.ofList_injective (labels.symm.trans image)⟩
  · intro tr
    obtain ⟨r, _, run, _, obs⟩ := finiteTrace_exists_path tr
    exact ⟨r, run, obs⟩
```

#### fair_execution_extension_with_inputs

Extend the supplied finite execution from its last state. The input restriction of the suffix equals the prescribed word at every position.

[Lean source](../DistributedAlgorithms/IOA/FairExtension.lean#L26)

```lean
/-- Theorem 8.7(3). Preserve the given path through its last poststate and
realize the prescribed finite or infinite input word in the suffix. -/
theorem fair_execution_extension_with_inputs {r : Path S Act} {xs : List (Act × S)}
    (run : r.IsExecution A) (finite : r.events = Word.ofList xs) {w : Word Act}
    (hw : InputWord A w) : ∃ s e, Path.FairJoin P r xs s e ∧ s.inputs A = w := by
  obtain ⟨s, start, legal, fair, inputs⟩ := FairExtension.exists_suffix P w (r.stateAt xs.length) hw
  exact ⟨s, r.join xs s, ⟨finite, start, rfl, (Path.join_state_le r s finite (Nat.le_refl _)).trans start.symm,
    legal, fair, ⟨⟨run.1, Path.join_legal run.2 finite start legal⟩,
      Path.join_fair P finite start fair⟩⟩, inputs⟩
```

#### fair_execution_extension

Choose the empty input word. The resulting execution is fair and preserves the original events and poststates.

[Lean source](../DistributedAlgorithms/IOA/FairExtension.lean#L50)

```lean
/-- Theorem 8.7(1). A finite initialized execution extends fairly with zero
further inputs. All original event/poststate pairs occur in the join. -/
theorem fair_execution_extension {r : Path S Act} {xs : List (Act × S)}
    (run : r.IsExecution A) (finite : r.events = Word.ofList xs) :
    ∃ s e, Path.FairJoin P r xs s e ∧ s.inputs A = Word.ofList [] :=
  fair_execution_extension_with_inputs P run finite (empty_input_word A)
```

#### fair_trace_extension

Observe a fair extension. At every index within the original finite trace, the extended trace has the same action.

[Lean source](../DistributedAlgorithms/IOA/FairExtension.lean#L57)

```lean
/-- Theorem 8.7(2). A fair trace agrees with the given finite trace at each of
its positions. The witness can have additional external occurrences. -/
theorem fair_trace_extension {v : List Act} (tr : FiniteTrace A v) :
    ∃ u : Word Act, IsFairTrace P u ∧ ∀ i < v.length, u.get? i = v[i]? := by
  obtain ⟨r, xs, s, e, _, finite, obs, join, _⟩ :=
    fair_trace_extension_with_inputs P tr (empty_input_word A)
  have labels := Word.ofList_injective ((Path.observable_of_finite r A finite).symm.trans obs)
  refine ⟨e.observable A, ⟨e, join.execution, rfl⟩, ?_⟩
  intro i hi
  rw [join.path_eq, Path.join_observable, labels]
  exact Word.prepend_get?_lt _ _ hi
```

#### fair_trace_extension_with_inputs

One fair execution supplies both witnesses. Its finite prefix has the given observable trace and its suffix has precisely the chosen inputs.

[Lean source](../DistributedAlgorithms/IOA/FairExtension.lean#L36)

```lean
/-- Theorem 8.7(4). The finite trace and the suffix inputs belong to the two
parts of the same fair execution, split at event position `xs.length`. -/
theorem fair_trace_extension_with_inputs {v : List Act} (tr : FiniteTrace A v) {w : Word Act}
    (hw : InputWord A w) :
    ∃ (r : Path S Act) (xs : List (Act × S)) (s e : Path S Act),
      r.IsExecution A ∧ r.events = Word.ofList xs ∧ r.observable A = Word.ofList v ∧
      Path.FairJoin P r xs s e ∧ s.inputs A = w := by
  obtain ⟨r, xs, run, finite, obs⟩ := finiteTrace_exists_path tr
  obtain ⟨s, e, join, inputs⟩ := fair_execution_extension_with_inputs P run finite hw
  exact ⟨r, xs, s, e, run, finite, obs, join, inputs⟩
```

<a id="ioa-trace-safety-liveness"></a>

## §§8.4–8.5.3 · Theorem 8.8 · When safety and liveness coincide · Which words can a property exclude if it is both safe and live?

Choose an external input/output signature. Liveness gives every finite word over that signature an accepted extension. Prefix closure then admits the original word, even when the extension is longer. For example, the language of all finite words is live. Over an alphabet with an input action, the prefixes consisting of one, two, then arbitrarily many copies of that input are finite. Their infinite limit falls outside the language.

#### Matches

Both automata and properties distinguish input from output. Matching compares the two roles separately for every action.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L17)

```lean
/-- An automaton may also have internal actions. Each input and each output
must have the same role in the property and the automaton. -/
def ExternalSignature.Matches (sig : ExternalSignature Act) (A : Automaton S Act) : Prop :=
  (∀ a, sig.role a = .input ↔ A.role a = .input) ∧
  (∀ a, sig.role a = .output ↔ A.role a = .output)
```

#### TraceProperty

Every accepted word uses only actions declared in the interface, including when the ambient action type contains other letters.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L23)

```lean
/-- The language consists of words over the property's own external signature. -/
structure TraceProperty (Act : Type) where
  sig : ExternalSignature Act
  accepts : Word Act → Prop
  accepts_over : ∀ {w}, accepts w → w.Over sig.external
```

#### Satisfies

Every observable trace of an initialized execution must belong to the language, and the two external signatures must match.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L31)

```lean
/-- Satisfaction for all traces (§8.5.2). -/
def Satisfies (P : TraceProperty Act) (A : Automaton S Act) : Prop :=
  P.sig.Matches A ∧ ∀ w, IsTrace A w → P.accepts w
```

#### FairSatisfies

The chosen task partition determines which executions are fair. Inclusion is required for traces witnessed by those executions.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L35)

```lean
/-- Satisfaction for fair traces (§8.5.2), relative to the given task partition. -/
def FairSatisfies (P : TraceProperty Act) {A : Automaton S Act} (tasks : TaskPartition A) : Prop :=
  P.sig.Matches A ∧ ∀ w, IsFairTrace tasks w → P.accepts w
```

#### IsPrefix

An extension keeps the letter at each occupied position of the shorter word. This definition also lets a word extend itself.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyPrefix.lean#L7)

```lean
/-- A prefix agrees with the longer word at every position it occupies. -/
def IsPrefix (u w : Word α) : Prop := ∀ ⦃i a⦄, u.get? i = some a → w.get? i = some a
```

#### isLUB_chainUnion

A letter occurs in the union exactly when some stage has it at the same position. This union is the least word extending every stage.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyPrefix.lean#L88)

```lean
theorem isLUB_chainUnion (c : Nat → Word α) (inc : Monotone c) :
    IsLUB (Set.range c) (chainUnion c inc) := isLUB_of_get?_iff (chainUnion_get?_iff c inc)
```

#### isLUB_finiteCuts

Reading at most n letters produces a finite prefix. As n grows, these prefixes have the original word as their least upper bound.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyPrefix.lean#L152)

```lean
/-- Every word is the least upper bound of its own finite cuts. -/
theorem isLUB_finiteCuts (w : Word α) : IsLUB (Set.range (fun n => ofList (w.finiteCut n))) w := by
  apply isLUB_of_get?_iff
  intro i a
  constructor
  · intro ha
    exact ⟨i+1, by simpa [ofList, get?_finiteCut] using ha⟩
  · rintro ⟨n, hn⟩
    change (w.finiteCut n)[i]? = some a at hn
    rw [get?_finiteCut] at hn
    split at hn <;> first | exact hn | contradiction
```

#### IsSafety

At least one word is accepted. Each finite prefix of an accepted word and each limit of an increasing chain of accepted finite words is accepted.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L39)

```lean
/-- The language contains a word, contains every finite prefix of any member,
and contains the limit of each increasing chain of finite members. -/
structure IsSafety (P : TraceProperty Act) : Prop where
  nonempty : ∃ w, P.accepts w
  prefixClosed : ∀ {xs w}, P.accepts w → Word.ofList xs ≤ w → P.accepts (Word.ofList xs)
  limitClosed : ∀ (xs : Nat → List Act), Monotone (fun n => Word.ofList (xs n)) →
    (∀ n, P.accepts (Word.ofList (xs n))) →
    ∀ {w}, IsLUB (Set.range (fun n => Word.ofList (xs n))) w → P.accepts w
```

#### IsLive

Each finite word over the signature has an accepted extension. Equality is allowed, which also covers the empty signature.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L48)

```lean
/-- Every finite admissible word extends to a member. The extension may be the word itself. -/
def IsLive (P : TraceProperty Act) : Prop :=
  ∀ xs, (Word.ofList xs).Over P.sig.external → ∃ w, P.accepts w ∧ Word.ofList xs ≤ w
```

#### accepts_ofList

Liveness supplies an accepted extension. Safety brings acceptance back to the finite prefix we started with.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L54)

```lean
/-- Take a live extension and keep its original finite prefix. -/
theorem accepts_ofList (safe : P.IsSafety) (live : P.IsLive) (xs : List Act)
    (over : (Word.ofList xs).Over P.sig.external) : P.accepts (Word.ofList xs) := by
  obtain ⟨w, accepted, pre⟩ := live xs over
  exact safe.prefixClosed accepted pre
```

#### accepts_ofStream

The finite argument applies to every finite cut of the stream. Limit closure then admits the stream itself.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L60)

```lean
/-- The increasing finite cuts of the given stream are accepted and have this stream as limit. -/
theorem accepts_ofStream (safe : P.IsSafety) (live : P.IsLive) (f : Nat → Act)
    (over : (Word.ofStream f).Over P.sig.external) : P.accepts (Word.ofStream f) := by
  let w := Word.ofStream f
  have limit := w.isLUB_finiteCuts
  apply safe.limitClosed w.finiteCut w.finiteCut_mono _ limit
  intro n
  exact accepts_ofList safe live _ (Word.over_of_prefix (limit.1 (Set.mem_range_self n)) over)
```

#### accepts_iff_over_of_safety_liveness

An arbitrary word is finite or infinite. Safety and liveness admit either form over the signature. The signature condition on trace properties excludes every word containing an undeclared action.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L69)

```lean
/-- Lynch, Theorem 8.8. Safety and liveness together give exactly all finite and
infinite words over the external signature, for every word of the ambient action type. -/
theorem accepts_iff_over_of_safety_liveness (safe : P.IsSafety) (live : P.IsLive) (w : Word Act) :
    P.accepts w ↔ w.Over P.sig.external := by
  refine ⟨P.accepts_over, fun over => ?_⟩
  rcases w.eq_ofList_or_ofStream with ⟨xs, rfl⟩ | ⟨f, rfl⟩
  · exact accepts_ofList safe live xs over
  · exact accepts_ofStream safe live f over
```

<a id="ioa-trace-property-decomposition"></a>

## §8.5.3 · Theorem 8.9 · Decomposing a trace property · How can a safety condition and a liveness condition together specify exactly the original traces?

Suppose some trace satisfies the specification. A finite observation can already make satisfaction impossible, or it can still be continued to a satisfying trace. That distinction determines the two factors. Consider a specification that accepts any finite number of inputs followed by one completion output. An endless stream of inputs satisfies the safety factor because each finite prefix can still finish. The liveness factor rejects that stream. A completion followed by another input has the opposite behavior. The liveness factor accepts that finite word and the safety factor excludes every continuation of it.

#### exists_stage_of_ofList_le_isLUB

For a nonempty prefix, choose a stage containing its last letter. A word has no gaps, and the stage agrees with the limit at every occupied position. The empty prefix already fits at stage zero.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L9)

```lean
/-- A finite prefix of the limit of an increasing chain occurs in a single stage. -/
theorem exists_stage_of_ofList_le_isLUB {c : Nat → Word α} (inc : Monotone c)
    {w : Word α} (limit : IsLUB (Set.range c) w) {xs : List α} (pre : ofList xs ≤ w) :
    ∃ n, ofList xs ≤ c n := by
  cases xs with
  | nil =>
    refine ⟨0, ?_⟩
    intro i a ha
    simp [ofList] at ha
  | cons x xs =>
    -- A stage containing the last letter has every earlier position as well.
    have last : xs.length < (x :: xs).length := Nat.lt_succ_self _
    obtain ⟨n, hn⟩ := (get?_iff_of_isLUB inc limit xs.length _).1
      (pre (i := xs.length) (List.getElem?_eq_getElem last))
    refine ⟨n, ?_⟩
    intro i a ha
    have hi : i < (x :: xs).length := (List.getElem?_eq_some_iff.mp ha).1
    cases hb : (c n).get? i with
    | none =>
      rw [(c n).none_of_le hb (Nat.le_of_lt_succ hi)] at hn
      contradiction
    | some b => exact (limit.1 (Set.mem_range_self n) hb).symm.trans (pre ha)
```

#### HasExtension

A finite observation has an extension if some accepted word begins with it. The accepted word may end at the observation itself.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L36)

```lean
/-- An accepted word extends the given finite prefix, possibly by zero letters. -/
def HasExtension (P : TraceProperty Act) (xs : List Act) : Prop :=
  ∃ w, P.accepts w ∧ Word.ofList xs ≤ w
```

#### safetyClosure

Each finite prefix must have an accepted extension. Different prefixes of an infinite word can use different extensions.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L40)

```lean
/-- A word belongs to the safety closure if each of its finite prefixes extends
to a word of the original property. -/
def safetyClosure (P : TraceProperty Act) : TraceProperty Act where
  sig := P.sig
  accepts w := ∀ xs, Word.ofList xs ≤ w → P.HasExtension xs
  accepts_over := by
    intro w prefixes i a ha
    obtain ⟨v, accepted, pre⟩ := prefixes (w.finiteCut (i+1))
      (w.isLUB_finiteCuts.1 (Set.mem_range_self (i+1)))
    apply P.accepts_over accepted i a
    apply pre
    simpa [Word.ofList, Word.get?_finiteCut] using ha
```

#### safetyClosure_accepts_ofList_iff

For a finite word it suffices to find one accepted extension of the whole word. That extension also works for every shorter prefix.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L58)

```lean
/-- For a finite word, it suffices to test the word itself. -/
theorem safetyClosure_accepts_ofList_iff (xs : List Act) :
    P.safetyClosure.accepts (Word.ofList xs) ↔ P.HasExtension xs := by
  refine ⟨fun h => h xs le_rfl, ?_⟩
  rintro ⟨w, hw, ext⟩ ys pre
  exact ⟨w, hw, pre.trans ext⟩
```

#### safetyClosure_isSafety

An original member witnesses nonemptiness. Prefix closure follows by taking a shorter observation. For an increasing chain, any finite observation of its limit already occurs at one stage, where it has an accepted extension.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L65)

```lean
theorem safetyClosure_isSafety (nonempty : ∃ w, P.accepts w) : P.safetyClosure.IsSafety where
  nonempty := nonempty.imp (fun _ => safetyClosure_contains)
  prefixClosed hw pre := (safetyClosure_accepts_ofList_iff _).2 (hw _ pre)
  limitClosed _ inc accepted _ limit := by
    intro ys pre
    obtain ⟨n, hn⟩ := Word.exists_stage_of_ofList_le_isLUB inc limit pre
    exact accepted n ys hn
```

#### safetyClosure_least

Any safety language containing the specification must keep the finite cuts of each word in the closure. They are prefixes of original members, and their least upper bound is the word itself.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L73)

```lean
/-- Every safety language containing the original property contains its safety
closure. Each actual finite cut lies below an accepted extension, and the cuts
increase to the given word, including when it is finite. -/
theorem safetyClosure_least {Q : TraceProperty Act} (safe : Q.IsSafety)
    (contains : ∀ w, P.accepts w → Q.accepts w) {w : Word Act}
    (hw : P.safetyClosure.accepts w) : Q.accepts w := by
  apply safe.limitClosed w.finiteCut w.finiteCut_mono _ w.isLUB_finiteCuts
  intro n
  obtain ⟨v, accepted, ext⟩ := hw (w.finiteCut n) (w.isLUB_finiteCuts.1 (Set.mem_range_self n))
  exact safe.prefixClosed (contains v accepted) ext
```

#### livenessComponent

Keep every original member. Add exactly the finite words over the interface for which no original member begins with that word.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L84)

```lean
/-- Add precisely the finite words over the signature that have no accepted extension. -/
def livenessComponent (P : TraceProperty Act) : TraceProperty Act where
  sig := P.sig
  accepts w := P.accepts w ∨
    ∃ xs, w = Word.ofList xs ∧ w.Over P.sig.external ∧ ¬ P.HasExtension xs
  accepts_over := by
    rintro w (hw | ⟨_, _, over, _⟩)
    · exact P.accepts_over hw
    · exact over
```

#### livenessComponent_isLive

Use an original extension when one exists. Otherwise the finite observation is one of the added members and serves as its own extension.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L94)

```lean
theorem livenessComponent_isLive (P : TraceProperty Act) : P.livenessComponent.IsLive := by
  intro xs over
  by_cases ext : P.HasExtension xs
  · obtain ⟨w, hw, pre⟩ := ext
    exact ⟨w, Or.inl hw, pre⟩
  · exact ⟨Word.ofList xs, Or.inr ⟨xs, rfl, over, ext⟩, le_rfl⟩
```

#### accepts_iff_safetyClosure_and_livenessComponent

Every original word passes both tests. A finite extra member of the liveness factor cannot pass the safety test, since that would supply the original extension it lacks.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L101)

```lean
theorem accepts_iff_safetyClosure_and_livenessComponent (P : TraceProperty Act) (w : Word Act) :
    P.accepts w ↔ P.safetyClosure.accepts w ∧ P.livenessComponent.accepts w := by
  refine ⟨fun hw => ⟨safetyClosure_contains hw, Or.inl hw⟩, ?_⟩
  rintro ⟨hs, hw | ⟨xs, rfl, _, dead⟩⟩
  · exact hw
  · exact (dead ((safetyClosure_accepts_ofList_iff xs).1 hs)).elim
```

#### exists_safety_liveness_decomposition

The two factors have exactly the original input and output signature. For every ambient word, acceptance in the original language is equivalent to acceptance by both factors.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyDecomposition.lean#L108)

```lean
/-- Lynch, Theorem 8.9. The two properties have the original input and output
roles, and their intersection agrees with the property on every ambient word. -/
theorem exists_safety_liveness_decomposition (P : TraceProperty Act) (nonempty : ∃ w, P.accepts w) :
    ∃ S L : TraceProperty Act, S.sig = P.sig ∧ L.sig = P.sig ∧ S.IsSafety ∧ L.IsLive ∧
      ∀ w, P.accepts w ↔ S.accepts w ∧ L.accepts w :=
  ⟨P.safetyClosure, P.livenessComponent, rfl, rfl, safetyClosure_isSafety nonempty,
    livenessComponent_isLive P, accepts_iff_safetyClosure_and_livenessComponent P⟩
```

<a id="ioa-trace-property-composition"></a>

## §8.5.4 · Theorem 8.10 · Composing trace guarantees · When does checking each component establish a guarantee for the whole system?

Give each component a trace property with the same inputs and outputs as the component. For a word over the product interface, each property reads the subsequence of actions on its own interface. The product property requires all of these local checks to pass. In the checked example, the sender outputs a send action and the receiver takes it as input. An ordinary execution sends once and then takes receiver ticks forever. The sender sees just one event. Its send task is always enabled, so every fair trace contains infinitely many sends. A separate check shows that both components can erase a foreign action and accept the empty projection while the product rejects the original singleton.

#### familyCompatible_of_matches

Each output has at most one owner. Only finitely many components see any one action. Both facts pass from the automata to the matching external signatures.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L25)

```lean
/-- Filter the finite automaton support to remove owners of hidden actions. -/
theorem familyCompatible_of_matches {s : ι → ExternalSignature Act}
    (h : IOA.FamilyCompatible A) (m : ∀ i, (s i).Matches (A i)) : FamilyCompatible s where
  disjoint_outputs i j ne a hi hj :=
    (h.pairwise i j ne a).1 (((m i).2 a).1 hi) (((m j).2 a).1 hj)
  finite_participation a := by
    obtain ⟨participants, mem⟩ := h.finite_participation a
    refine ⟨participants.filter (fun i => (s i).external a), fun i => ?_⟩
    rw [List.mem_filter, mem]
    refine ⟨And.right, fun visible => ⟨?_, visible⟩⟩
    rw [(m i).external_eq] at visible
    intro absent
    simp [IOA.external, absent] at visible
```

#### product_output_iff

An action is a product output exactly when some component declares it as an output. Other components may receive it as an input.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L47)

```lean
theorem product_output_iff (s : ι → ExternalSignature Act) (a : Act) :
    (product s).role a = .output ↔ ∃ i, (s i).role a = .output := by
  classical
  simp only [product]
  split <;> rename_i out
  · simp [out]
  · split <;> simp [out]
```

#### product_input_iff

An action is a product input when at least one component lists it as an input and no component owns it as an output.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L55)

```lean
theorem product_input_iff (s : ι → ExternalSignature Act) (a : Act) :
    (product s).role a = .input ↔
      (∃ i, (s i).role a = .input) ∧ ¬ ∃ i, (s i).role a = .output := by
  classical
  simp only [product]
  split <;> rename_i out
  · simp [out]
  · split <;> rename_i inp <;> simp [inp, out]
```

#### product_matches

Match the input roles and the output roles separately. A private internal action of one automaton cannot also be an input of another.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L64)

```lean
/-- Private automaton actions cannot mask an input of another component.
Thus both external roles of the two products agree. -/
theorem product_matches {s : ι → ExternalSignature Act}
    (h : IOA.FamilyCompatible A) (m : ∀ i, (s i).Matches (A i)) :
    (product s).Matches (familyProduct A h) := by
  classical
  have role (a : Act) (r : Role) (ext : r = .input ∨ r = .output) :
      (product s).role a = r ↔ familyRole A a = r := by
    simp only [product, familyRole, exists_congr (fun i => (m i).1 a),
      exists_congr (fun i => (m i).2 a)]
    by_cases hidden : ∃ i, (A i).role a = .internal
    · have noInput : ¬ ∃ j, (A j).role a = .input := by
        obtain ⟨i, hi⟩ := hidden
        rintro ⟨j, hj⟩
        by_cases eq : i = j
        · subst j
          simp [hi] at hj
        · simp [(h.pairwise i j eq a).2.1 hi] at hj
      by_cases out : ∃ i, (A i).role a = .output
      · simp [out]
      · rcases ext with rfl | rfl <;> simp [out, noInput, hidden]
    · simp [hidden]
  exact ⟨fun a => role a _ (Or.inl rfl), fun a => role a _ (Or.inr rfl)⟩
```

#### product_accepts_iff

Check that every letter is globally visible and that each component accepts its own projection. A foreign letter can disappear from every projection.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L110)

```lean
theorem product_accepts_iff (h : ExternalSignature.FamilyCompatible fun i => (P i).sig)
    (w : Word Act) : (product P h).accepts w ↔
      w.Over (product P h).sig.external ∧ ∀ i, (P i).accepts (w.filter (P i).sig.external) :=
  Iff.rfl
```

#### product_accepts_iff_of_over

For a word over the product interface, a component’s full automaton signature retains exactly the same subsequence as its external property signature.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L117)

```lean
/-- On a globally observable word, filtering by a matching property's alphabet
gives the same subsequence as the full local automaton signature. This works
also when the word is infinite and only finitely many letters survive. -/
theorem product_accepts_iff_of_over (h : FamilyCompatible A)
    (m : ∀ i, (P i).sig.Matches (A i)) {w : Word Act} (over : w.Over (external (familyProduct A h))) :
    (product P (ExternalSignature.familyCompatible_of_matches h m)).accepts w ↔
      ∀ i, (P i).accepts (w.filter (signature (A i))) := by
  rw [product_accepts_iff]
  change (w.Over (ExternalSignature.product fun i => (P i).sig).external ∧ _) ↔ _
  rw [(ExternalSignature.product_matches h m).external_eq, and_iff_right over]
  exact forall_congr' fun i => by rw [(m i).external_eq, family_external_word_filter h over i]
```

#### satisfies_product

Start with a trace of the composition. Its projection is a trace of each component by Theorem 8.1. Each local guarantee therefore applies to the corresponding subsequence.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L129)

```lean
/-- Lynch, Theorem 8.10, all-traces clause, by trace projection (Theorem 8.1). -/
theorem satisfies_product (h : FamilyCompatible A) (sat : ∀ i, (P i).Satisfies (A i)) :
    (product P (ExternalSignature.familyCompatible_of_matches h (fun i => (sat i).1))).Satisfies
      (familyProduct A h) := by
  refine ⟨ExternalSignature.product_matches h (fun i => (sat i).1), ?_⟩
  intro w hw
  have over : w.Over (external (familyProduct A h)) := by
    obtain ⟨r, _, rfl⟩ := hw
    exact r.actions.over_filter _
  apply (product_accepts_iff_of_over h (fun i => (sat i).1) over).2
  exact fun i => (sat i).2 _ (family_trace_projection h hw i)
```

#### fairSatisfies_product

Give the countable family its inherited task partition. Theorem 8.4 projects a fair trace to a fair trace of each component, so the local fair-trace guarantees suffice.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L141)

```lean
/-- Lynch, Theorem 8.10, fair-traces clause, by fair trace projection
(Theorem 8.4) for the task classes inherited from the components. -/
theorem fairSatisfies_product [Countable ι] (h : FamilyCompatible A)
    (tasks : ∀ i, TaskPartition (A i)) (sat : ∀ i, (P i).FairSatisfies (tasks i)) :
    (product P (ExternalSignature.familyCompatible_of_matches h (fun i => (sat i).1))).FairSatisfies
      (familyTaskPartition h tasks) := by
  refine ⟨ExternalSignature.product_matches h (fun i => (sat i).1), ?_⟩
  intro w hw
  have over : w.Over (external (familyProduct A h)) := by
    obtain ⟨r, _, rfl⟩ := hw
    exact r.actions.over_filter _
  apply (product_accepts_iff_of_over h (fun i => (sat i).1) over).2
  exact fun i => (sat i).2 _ (family_fair_trace_projection h tasks hw i)
```

<a id="ioa-safety-property-preservation"></a>

## §8.5.4 · Theorem 8.11 · Preserving a safety property · How can each component check just its own outputs?

Suppose a finite history has respected a safety property so far. A component preserves the property if each output it can produce next keeps the projected history legal. The history may contain events outside the component’s interface. The component sees its own projection, and the property sees a different projection. A source can output grant and accept tick as an input. It preserves the grant-only rule, yet the environment can issue a tick immediately. In the closed example, tick is an output outside the property alphabet. One grant followed by ticks forever projects to the accepted one-letter word. The full stream fails the rule at its second letter.

#### IsClosed

A closed automaton has no input actions. Its visible steps must be outputs.

[Lean source](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L8)

```lean
/-- A closed automaton has no inputs. It can still have internal actions. -/
def Automaton.IsClosed (A : Automaton S Act) : Prop := ∀ a, A.role a ≠ .input
```

#### Preserves

A finite history may contain foreign actions. Exclude the automaton’s internal actions, then compare the extended history projected to the automaton with its projection to the property.

[Lean source](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L13)

```lean
/-- Property actions exclude automaton internals, and property inputs exclude
automaton outputs. Preservation tests each possible next output against a finite
ambient history. The history may contain actions absent from either signature
and must exclude the automaton's internal actions. -/
structure Preserves (P : TraceProperty Act) (A : Automaton S Act) : Prop where
  excludesInternal : ∀ a, P.sig.external a = true → A.role a ≠ .internal
  excludesOutput : ∀ a, P.sig.role a = .input → A.role a ≠ .output
  nextOutput : ∀ (history : List Act) (a : Act),
    (∀ b ∈ history, A.role b ≠ .internal) → A.role a = .output →
    P.accepts ((Word.ofList history).filter P.sig.external) →
    IsTrace A ((Word.ofList (history ++ [a])).filter (signature A)) →
    P.accepts ((Word.ofList (history ++ [a])).filter P.sig.external)
```

#### preserves_familyProduct

Trace projection supplies a legal local trace at the component that produced the output. Its preservation test applies to the same ambient history.

[Lean source](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L40)

```lean
/-- Theorem 8.11, part 1. The owner can apply its own test to the same
ambient history. Theorem 8.1 supplies the required ordinary component trace. -/
theorem preserves_familyProduct (h : FamilyCompatible A) (pres : ∀ i, P.Preserves (A i)) :
    P.Preserves (familyProduct A h) where
  excludesInternal a visible hidden := by
    obtain ⟨i, hi⟩ := familyRole_owner (Or.inr rfl) hidden
    exact (pres i).excludesInternal a visible hi
  excludesOutput a input output := by
    obtain ⟨i, hi⟩ := familyRole_owner (Or.inl rfl) output
    exact (pres i).excludesOutput a input hi
  nextOutput history a clear output accepted tr := by
    obtain ⟨i, hi⟩ := familyRole_owner (Or.inl rfl) output
    refine (pres i).nextOutput history a ?_ hi accepted ?_
    · intro b hb hidden
      apply clear b hb
      change familyRole A b = .internal
      simpa only [hidden] using familyRole_of_participant A h i b
    · have projected := family_trace_projection h tr i
      rw [Word.filter_filter] at projected
      have absorb (b : Act) :
          (signature (familyProduct A h) b && signature (A i) b) = signature (A i) b := by
        by_cases absent : familyRole A b = .absent
        · simp [signature, (familyRole_absent_iff A b).1 absent i]
        · simp [signature, familyProduct, absent]
      simpa only [absorb] using projected
```

#### accepts_filter_of_preserves

Induction justifies each finite execution prefix. The filtered prefixes have the projected word as their limit, even when it has only finitely many actions.

[Lean source](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L175)

```lean
/-- Theorem 8.11, part 2. Every ordinary trace of a closed preserving automaton
projects to a member of the safety language. The limit of its projected finite
cuts may itself be finite. -/
theorem accepts_filter_of_preserves {B : Automaton T Act} (safe : P.IsSafety)
    (pres : P.Preserves B) (closed : B.IsClosed)
    (contained : ∀ a, P.sig.external a = true → external B a = true)
    {w : Word Act} (tr : IsTrace B w) : P.accepts (w.filter P.sig.external) := by
  obtain ⟨r, run, rfl⟩ := tr
  let f := fun e : Act × T => Option.guard P.sig.external e.1
  have project (q : Path T Act) : (q.observable B).filter P.sig.external = q.events.filterMap f := by
    have both : (fun a => external B a && P.sig.external a) = P.sig.external := by
      funext a
      cases hp : P.sig.external a with
      | false => simp
      | true => simp [contained a hp]
    rw [Path.observable, Word.filter_filter, both, Path.actions, Word.filter, Word.filterMap_filterMap]
    rfl
  rw [project]
  apply accepts_filterMap_of_cuts safe
  intro n
  let q := Path.ofList r.start (r.events.finiteCut n)
  rw [← Word.filterMap_ofList]
  change P.accepts (q.events.filterMap f)
  rw [← project q, q.observable_of_finite B rfl]
  exact accepts_cut safe pres closed run n
```

#### accepts_of_preserves

When the external and property alphabets agree, filtering retains every visible action. Projected acceptance gives acceptance of the original word.

[Lean source](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L201)

```lean
/-- Theorem 8.11, part 3. Equality of the two action alphabets makes projection
the identity on traces. The equality concerns visibility alone. -/
theorem accepts_of_preserves {B : Automaton T Act} (safe : P.IsSafety)
    (pres : P.Preserves B) (closed : B.IsClosed) (alphabet : P.sig.external = external B)
    {w : Word Act} (tr : IsTrace B w) : P.accepts w := by
  obtain ⟨r, run, rfl⟩ := tr
  have projected := accepts_filter_of_preserves safe pres closed (fun _ => alphabet ▸ id)
    (w := r.observable B) ⟨r, run, rfl⟩
  simpa only [alphabet, Path.observable, Word.filter_filter, Bool.and_self] using projected
```

#### family_safety_preservation

Local preservation gives product preservation. Closing the product gives projected or full trace inclusion, according to its alphabet.

[Lean source](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L211)

```lean
/-- The three clauses of Theorem 8.11 applied to one compatible product. -/
theorem family_safety_preservation (h : FamilyCompatible A) (safe : P.IsSafety)
    (pres : ∀ i, P.Preserves (A i)) :
    let B := familyProduct A h
    P.Preserves B ∧ (B.IsClosed → ∀ ⦃w⦄, IsTrace B w →
      ((∀ a, P.sig.external a = true → external B a = true) → P.accepts (w.filter P.sig.external)) ∧
      (P.sig.external = external B → P.accepts w)) := by
  have productPreserves := preserves_familyProduct h pres
  exact ⟨productPreserves, fun closed _ tr =>
    ⟨fun sub => accepts_filter_of_preserves safe productPreserves closed sub tr,
     fun eq => accepts_of_preserves safe productPreserves closed eq tr⟩⟩
```

<a id="ioa-simulation-execution-correspondence"></a>

## §8.5.5 · Theorems 8.12–8.13 · Matching an execution by simulation · How can one implementation step correspond to several specification steps?

Choose a related specification start state. At each implementation step, use the simulation to choose a finite legal specification fragment from the current boundary. The visible actions of that fragment must agree with the visible part of the implementation step. Its final state supplies the starting point for the next match. In the checked automata, one implementation send requires the specification to prepare and then send. Hidden spinning can match an empty execution. This empty trace is fair for the implementation. Every specification execution with that trace ends with either preparation or sending enabled, so none is fair.

#### Reachable

A finite execution from a start state reaches this state.

[Lean source](../DistributedAlgorithms/IOA/Simulation.lean#L9)

```lean
/-- Reachability by a finite initialized execution. -/
def Automaton.Reachable (A : Automaton S Act) (t : S) : Prop :=
  ∃ s as, InitialExecution A s as t
```

#### IsSimulation

Every implementation start has a related specification start. From related reachable states, match each step by a finite fragment with the same visible actions.

[Lean source](../DistributedAlgorithms/IOA/Simulation.lean#L13)

```lean
/-- A forward simulation between automata with the same inputs and outputs.
The step obligation applies to each related pair of reachable prestates. -/
structure IsSimulation (A : Automaton S Act) (B : Automaton T Act) (R : S → T → Prop) : Prop where
  inputs : ∀ a, A.role a = .input ↔ B.role a = .input
  outputs : ∀ a, A.role a = .output ↔ B.role a = .output
  start : ∀ s, A.initial s → ∃ u, B.initial u ∧ R s u
  step : ∀ {s a t u}, A.Reachable s → A.step s a t → B.Reachable u → R s u →
    ∃ as v, Execution B u as v ∧ R t v ∧ trace B as = trace A [a]
```

#### ExecutionCorrespondence

A nondecreasing index map starts at zero. Every target position lies at or before a mapped boundary. States at matched boundaries are related, and each intervening segment has the required trace.

[Lean source](../DistributedAlgorithms/IOA/SimulationCorrespondence.lean#L31)

```lean
/-- A witness relates the states at the indicated boundaries. Its segment law
splits the actual target event prefix (with poststates) at the previous boundary. -/
structure ExecutionCorrespondence (A : Automaton S Act) (B : Automaton T Act)
    (R : S → T → Prop) (r : Path S Act) (q : Path T Act) where
  index : r.Occurrence → q.Occurrence
  zero : index r.first = q.first
  nondecreasing : ∀ i j, i.val ≤ j.val → (index i).val ≤ (index j).val
  cofinal : ∀ j : q.Occurrence, ∃ i, j.val ≤ (index i).val
  related : ∀ i, R (r.stateAt i.val) (q.stateAt (index i).val)
  segment : ∀ {n a t} (hit : r.events.get? n = some (a,t)),
    ∃ block : List (Act × T),
      q.events.finiteCut (index (r.afterEvent hit)).val =
        q.events.finiteCut (index (r.beforeEvent hit)).val ++ block ∧
      trace B (block.map Prod.fst) = trace A [a]
```

#### execution_correspondence

Theorem 8.13. Choose successive legal fragments and take the union of their growing prefixes. Every event of the resulting specification execution belongs to a chosen fragment.

[Lean source](../DistributedAlgorithms/IOA/Simulation.lean#L160)

```lean
/-- Theorem 8.13. Choose successive matching finite fragments and take the
union of their accumulated event words. A bounded union has a terminal state,
even when the source runs forever. -/
theorem execution_correspondence (sim : IsSimulation A B R) (run : r.IsExecution A) :
    ∃ q : Path T Act, q.IsExecution B ∧ Nonempty (ExecutionCorrespondence A B R r q) := by
  obtain ⟨u, init, rel⟩ := sim.start r.start run.1
  let firstStage : Stage B R r u 0 :=
    ⟨[], fun n _ _ h => by simp [Path.ofList, Word.ofList] at h, rel⟩
  let x := Nat.rec (motive := fun n => Stage B R r u n) firstStage
    (fun n prev => (extend sim run init n prev).choose)
  exact assemble init x rfl (fun n => (extend sim run init n (x n)).choose_spec)
```

#### finite_target_iff

The specification execution is finite exactly when the matching boundary indices have a common upper bound. An infinite implementation can keep taking hidden steps at the same specification boundary.

[Lean source](../DistributedAlgorithms/IOA/SimulationCorrespondence.lean#L51)

```lean
/-- Bounded matching boundaries characterize exactly the finite targets. -/
theorem finite_target_iff (c : ExecutionCorrespondence A B R r q) :
    (∃ xs, q.events = Word.ofList xs) ↔ ∃ K, ∀ i, (c.index i).val ≤ K := by
  constructor
  · rintro ⟨xs, finite⟩
    refine ⟨xs.length, fun i => ?_⟩
    by_contra! lt
    have present := (c.index i).property xs.length lt
    simp [finite, Word.ofList] at present
  · rintro ⟨K, bound⟩
    rcases q.events.eq_ofList_or_ofStream with finite | ⟨f, stream⟩
    · exact finite
    · have hit : q.events.get? K = some (f K) := by rw [stream]; rfl
      obtain ⟨i, hi⟩ := c.cofinal (q.afterEvent hit)
      exact False.elim ((Nat.not_succ_le_self K) (hi.trans (bound i)))
```

#### observable_eq_of_correspondence

Equal observations on each matching segment give the same complete observable word. Exhaustion ensures that no target event falls beyond all the matched prefixes.

[Lean source](../DistributedAlgorithms/IOA/SimulationCorrespondence.lean#L183)

```lean
/-- Cofinality ensures every event of either observable word is already
accounted for at a corresponding pair of finite boundaries. -/
theorem observable_eq_of_correspondence (c : ExecutionCorrespondence A B R r q) :
    r.observable A = q.observable B := by
  apply Word.ext
  funext k
  apply Option.ext fun b => ?_
  rw [observable_hit_iff r A id (fun j => ⟨j, Nat.le_refl _⟩),
    observable_hit_iff q B c.index c.cofinal]
  simp only [c.trace_prefix, id_eq]
```

#### trace_inclusion

Theorem 8.12. Pick an implementation execution for any given trace. Its matching specification execution witnesses that very trace.

[Lean source](../DistributedAlgorithms/IOA/Simulation.lean#L172)

```lean
/-- Theorem 8.12. Every ordinary implementation trace is a specification trace. -/
theorem trace_inclusion (sim : IsSimulation A B R) {w : Word Act} (hw : IsTrace A w) :
    IsTrace B w := by
  obtain ⟨r, run, rfl⟩ := hw
  obtain ⟨q, legal, ⟨c⟩⟩ := sim.execution_correspondence run
  exact ⟨q, legal, c.observable_eq_of_correspondence.symm⟩
```

<a id="ioa-reachable-state-invariants"></a>

## §8.5.1 · Reachable-state invariants and observed histories · How can a state record whether each decision had a matching input?

An invariant must hold initially and survive every step from a reachable state. This lets a later proof use facts already established about those states. Every state visited by an initialized execution is reachable, even when the execution continues forever. Example 8.5.2 allows repeated decisions after a matching input. A decision followed by the first matching input already violates the property at the decision.

#### IsInvariant

A state predicate holds at every endpoint reachable from a start state.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L11)

```lean
/-- A state predicate holds at every endpoint of an initialized finite execution. -/
def IsInvariant (A : Automaton S Act) (P : S → Prop) : Prop :=
  ∀ s, A.Reachable s → P s
```

#### isInvariant_of_step

Check every initial state and preserve the predicate from each reachable prestate. Reachability allows previously proved invariants to be used in the step.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L21)

```lean
/-- Induct over individual transitions. Reachability of the prestate lets the
preservation proof use any previously established invariant there. -/
theorem isInvariant_of_step (start : ∀ s, A.initial s → P s)
    (preserve : ∀ {s a t}, A.Reachable s → P s → A.step s a t → P t) : A.IsInvariant P := by
  suffices advance : ∀ {s xs t}, Execution A s xs t → A.Reachable s → P s → P t by
    exact fun _ ⟨s, _, init, run⟩ => advance run ⟨s, [], init, .nil s⟩ (start s init)
  intro s xs t run
  induction run with
  | nil => exact fun _ hs => hs
  | cons st _ ih => exact fun reach hs => ih (reach.step st) (preserve reach hs st)
```

#### reachable_at

The first n transitions of an initialized path witness reachability of the state there. Beyond a finite path the endpoint repeats.

[Lean source](../DistributedAlgorithms/IOA/Simulation.lean#L30)

```lean
/-- Each finite prefix of an initialized path ends in a reachable state. -/
theorem Path.IsExecution.reachable_at (run : r.IsExecution A) (n : Nat) : A.Reachable (r.stateAt n) := by
  induction n with
  | zero => exact ⟨_, [], run.1, .nil _⟩
  | succ n ih =>
    cases he : r.events.get? n with
    | none => simpa [Path.stateAt, he] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      obtain ⟨s, xs, init, path⟩ := ih
      exact ⟨s, xs ++ [a], init, by simpa [Path.stateAt, he] using path.snoc (run.2 n a t he)⟩
```

#### withHistory

Pair the state with an initially empty list. Each transition appends its visible contribution.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L37)

```lean
/-- Lift a step on the original state and append its visible contribution.
The history starts empty, and the action roles are inherited from the automaton. -/
def withHistory (A : Automaton S Act) : Automaton (S × List Act) Act where
  role := A.role
  initial p := A.initial p.1 ∧ p.2 = []
  step p a q := A.step p.1 a q.1 ∧ q.2 = p.2 ++ trace A [a]
  initialized := by
    obtain ⟨s, hs⟩ := A.initialized
    exact ⟨(s, []), hs, rfl⟩
  step_labeled st := A.step_labeled st.1
  input_enabled p a input := by
    obtain ⟨t, st⟩ := A.input_enabled p.1 a input
    exact ⟨(t, p.2 ++ trace A [a]), st, rfl⟩
```

#### withHistory_enabled_iff

At any state and for any history, the augmented machine enables exactly the same actions as the original state.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L51)

```lean
/-- The observer preserves enablement at every state/history pair. -/
theorem withHistory_enabled_iff (s : S) (h : List Act) (a : Act) :
    (∃ q, A.withHistory.step (s, h) a q) ↔ ∃ t, A.step s a t :=
  ⟨fun ⟨q, st⟩ => ⟨q.1, st.1⟩, fun ⟨t, st⟩ => ⟨(t, h ++ trace A [a]), st, rfl⟩⟩
```

#### exists_reachable_withHistory_iff

A list occurs in some reachable augmented state exactly when it is a finite trace of the original automaton.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L78)

```lean
/-- A history is reachable at some original endpoint exactly when it is a finite trace. -/
theorem exists_reachable_withHistory_iff (h : List Act) :
    (∃ s, A.withHistory.Reachable (s, h)) ↔ FiniteTrace A h := by
  constructor
  · rintro ⟨t, p, xs, ⟨init, empty⟩, run⟩
    obtain ⟨original, history⟩ := execution_withHistory_iff.mp run
    exact ⟨p.1, t, xs, init, original, by simpa [empty] using history.symm⟩
  · rintro ⟨s, t, xs, init, run, rfl⟩
    exact ⟨t, (s, []), xs, ⟨init, rfl⟩, execution_withHistory_iff.mpr ⟨run, rfl⟩⟩
```

#### finiteTrace_iff_all_traces

For safety properties, project finite execution prefixes, then take their limit to obtain the full observation.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L159)

```lean
/-- A safety property holds on all ordinary traces iff it holds on the finite
ones. Project the increasing finite execution prefixes before taking their
limit, so an infinite execution may also yield a finite observable word. -/
theorem TraceProperty.finiteTrace_iff_all_traces {P : TraceProperty Act} (safe : P.IsSafety)
    (A : Automaton S Act) :
    (∀ xs, FiniteTrace A xs → P.accepts (Word.ofList xs)) ↔ ∀ w, IsTrace A w → P.accepts w := by
  constructor
  · rintro finite _ ⟨r, run, rfl⟩
    let f (e : Act × S) := Option.guard (external A) e.1
    have obs (q : Path S Act) : q.events.filterMap f = q.observable A := by
      unfold Path.observable Path.actions Word.filter
      rw [Word.filterMap_filterMap]
      rfl
    have stage n : (Word.ofList (r.events.finiteCut n)).filterMap f =
        Word.ofList (trace A ((r.events.finiteCut n).map Prod.fst)) :=
      (obs (Path.ofList r.start _)).trans (Path.observable_of_finite _ A rfl)
    refine safe.limitClosed _ ?_ (fun n => finite _ (run.finiteTrace_cut n)) ?_
    · intro n m le
      simpa only [stage] using Word.filterMap_mono f (r.events.finiteCut_mono le)
    · simpa only [stage, obs r] using
        Word.isLUB_filterMap f r.events.finiteCut_mono r.events.isLUB_finiteCuts
  · exact fun allTraces xs tr => allTraces _ ((isTrace_ofList_iff_finiteTrace A xs).2 tr)
```

#### EarlierInput

For each decision of v at position i, find an input of v at a strictly smaller index.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L202)

```lean
/-- Every decision has a strictly earlier input carrying the same value. -/
def EarlierInput (w : Word (Action V)) : Prop :=
  ∀ i v, w.get? i = some (.decide v) → ∃ j < i, w.get? j = some (.init v)
```

#### property_isSafety

An accepted prefix retains the input that justifies each decision in it. A decision in a chain limit already occurs at a finite stage.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L215)

```lean
/-- A prefix containing a decision also contains its earlier witness. In a
chain limit the decision appears at a finite stage, which supplies the witness. -/
theorem property_isSafety (V : Type) : (property V).IsSafety where
  nonempty := ⟨Word.ofList [], accepts_nil V⟩
  prefixClosed := by
    rintro xs w ⟨over, valid⟩ pre
    refine ⟨Word.over_of_prefix pre over, fun i v hit => ?_⟩
    obtain ⟨j, before, input⟩ := valid i v (pre hit)
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((Word.ofList xs).noHoles before (by simp [hit]))
    exact ⟨j, before, ha.trans ((pre ha).symm.trans input)⟩
  limitClosed xs inc accepted w limit := by
    constructor
    · intro i a hit
      obtain ⟨n, hn⟩ := (Word.get?_iff_of_isLUB inc limit i a).1 hit
      exact (accepted n).1 i a hn
    · intro i v hit
      obtain ⟨n, hn⟩ := (Word.get?_iff_of_isLUB inc limit i (.decide v)).1 hit
      obtain ⟨j, before, input⟩ := (accepted n).2 i v hn
      exact ⟨j, before, limit.1 (Set.mem_range_self n) input⟩
```

#### satisfies_iff_invariant

With matching external signatures, the automaton satisfies validity exactly when every reachable history is accepted.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L242)

```lean
/-- With matching signatures, that same state invariant characterizes
satisfaction of the validity specification on all ordinary traces. -/
theorem satisfies_iff_invariant {A : Automaton S (Action V)} (roles : (signature V).Matches A) :
    (property V).Satisfies A ↔
      A.withHistory.IsInvariant (fun p => (property V).accepts (Word.ofList p.2)) := by
  have both := (TraceProperty.finiteTrace_iff_all_traces (property_isSafety V) A).symm.trans
    (finiteTrace_iff_invariant A)
  exact ⟨fun sat => both.mp sat.2, fun inv => ⟨roles, both.mpr inv⟩⟩
```

#### satisfies_of_step

The empty history satisfies validity. For a particular automaton, prove that each reachable step preserves it to obtain validity on all ordinary traces.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L251)

```lean
/-- To prove validity for a particular automaton it suffices to preserve it
at one transition from a reachable observer state. Initialization is automatic. -/
theorem satisfies_of_step {A : Automaton S (Action V)} (roles : (signature V).Matches A)
    (preserve : ∀ {s h a t}, A.withHistory.Reachable (s, h) → (property V).accepts (Word.ofList h) →
      A.step s a t → (property V).accepts (Word.ofList (h ++ trace A [a]))) :
    (property V).Satisfies A := by
  apply (satisfies_iff_invariant roles).2
  apply Automaton.isInvariant_of_step
  · rintro ⟨s, h⟩ ⟨_, rfl⟩
    exact accepts_nil V
  · rintro ⟨s, h⟩ a ⟨t, k⟩ reach valid ⟨st, history⟩
    change k = h ++ trace A [a] at history
    subst k
    exact preserve reach valid st
```

<a id="ioa-asynchronous-task-deadlines"></a>

## §8.6 · Time bounds for asynchronous tasks · How soon must everyone decide after the last first input?

A fair execution fixes the event order. Assign nondecreasing timestamps to those same events, starting the clock at zero before the first event. Events may share a timestamp. On an infinite execution the clock must eventually exceed every finite time. If a task is enabled, its finite deadline includes the time up to the event that performs it or leaves it disabled. Let ℓ bound each process task and d bound each channel task. After the last first input, every directed send task stays enabled. Within ℓ each sender can supply each neighbor. A nonempty channel must deliver within d. Here every message is a process value, so delivering its head fills the slot for that sender. A process whose vector is full must decide within a further ℓ. The sends and deliveries on different links can meet their deadlines concurrently. The bound for everyone is d + 2ℓ.

#### Admissible

Time starts at zero. Every finite deadline includes the event that serves or disables the task. Infinite paths require divergent time.

[Lean source](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L25)

```lean
/-- Boundary zero precedes all events. Boundary `j+1` bears the timestamp of
event `j`. Values past a finite word are never observed. -/
structure Admissible (r : Path S Act) (P : TaskPartition A)
    (bound : P.Task → Option Duration) (time : ℕ → ℝ≥0) : Prop where
  origin : time 0 = 0
  mono : Monotone time
  diverges : (∀ n, (r.events.get? n).isSome) → ∀ b, ∃ n, b ≤ time (n+1)
  wait : ∀ c n b, bound c = some b → P.Enabled c (r.stateAt n) →
    ∃ j, n ≤ j ∧ r.Closes P c j ∧ time (j+1) ≤ time n + b.val
```

#### firstClose

Choose the earliest closing event. Its timestamp lies within the deadline even when adjacent events share a time.

[Lean source](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L221)

```lean
/-- Monotonicity makes the earliest closing event timely, including its
incoming time gap from the preceding event or the initial boundary. -/
theorem Admissible.firstClose {bound : P.Task → Option Duration} {time} (clock : r.Admissible P bound time)
    {c n b} (hb : bound c = some b) (on : P.Enabled c (r.stateAt n)) :
    ∃ j, n ≤ j ∧ r.Closes P c j ∧ time (j+1) ≤ time n + b.val ∧
      ∀ i, n ≤ i → i < j → ¬ r.Closes P c i := by
  classical
  obtain ⟨k, nk, close, due⟩ := clock.wait c n b hb on
  have existsClose : ∃ i, n ≤ i ∧ r.Closes P c i := ⟨k, nk, close⟩
  have first := Nat.find_spec existsClose
  have le := Nat.find_min' existsClose (And.intro nk close)
  exact ⟨_, first.1, first.2, (clock.mono (Nat.succ_le_succ le)).trans due,
    fun _ lo lt h => Nat.find_min existsClose lt ⟨lo,h⟩⟩
```

#### timeUntil

For a present event, take its latest possible timestamp as a supremum over the clocks of the fixed execution.

[Lean source](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L41)

```lean
/-- Worst absolute time of a present event, measured from boundary zero. -/
noncomputable def timeUntil (_domain : Nonempty (Clock run bound)) (e : r.EventOccurrence) : ℝ≥0∞ :=
  ⨆ T : Clock run bound, (T.val (e.val+1) : ℝ≥0∞)
```

#### timeBetween

For each clock take the nonnegative difference between the two timestamps. The supremum of those differences may be infinite.

[Lean source](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L45)

```lean
/-- Worst elapsed time between two designated occurrences. Truncated subtraction
also covers a target already observed at the reference boundary. -/
noncomputable def timeBetween (_domain : Nonempty (Clock run bound))
    (start finish : r.EventOccurrence) : ℝ≥0∞ :=
  ⨆ T : Clock run bound, ((T.val (finish.val+1) - T.val (start.val+1) : ℝ≥0) : ℝ≥0∞)
```

#### timeBetween_le_iff

A bound on the elapsed time is equivalent to the same bound for every admissible clock on this execution.

[Lean source](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L51)

```lean
theorem timeBetween_le_iff (domain : Nonempty (Clock run bound))
    (e f : r.EventOccurrence) (B : ℝ≥0∞) :
    timeBetween run bound domain e f ≤ B ↔ ∀ T : Clock run bound,
      ((T.val (f.val+1) - T.val (e.val+1) : ℝ≥0) : ℝ≥0∞) ≤ B :=
  iSup_le_iff
```

#### clock_nonempty_of_finite_tasks

Divide a fair path into finite blocks in which each task acts or is disabled. A wait starting inside one block closes by the end of the next.

[Lean source](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L152)

```lean
/-- Every fair path with finitely many tasks admits a divergent clock if two
ticks fit in each finite deadline. An epoch ends after a chance for every task.
An obligation beginning inside one epoch closes by the end of the next. -/
theorem clock_nonempty_of_finite_tasks [Fintype P.Task] (tick : Duration)
    (fits : ∀ c b, bound c = some b → tick.val + tick.val ≤ b.val) :
    Nonempty (Clock run bound) := by
  classical
  choose next _ block using fair_block run.2
  obtain ⟨time, base, window⟩ := clock_for_windows r P next tick
  refine ⟨⟨time, base.origin, base.mono, base.diverges, ?_⟩⟩
  intro c n b hb on
  obtain ⟨m, after, inside, chance⟩ := block n c
  obtain ⟨j, nj, jm, closes⟩ := close_of_chance after on chance
  exact ⟨j, nj, closes, (base.mono (Nat.succ_le_of_lt (jm.trans_lt inside))).trans
    ((window n).trans (add_le_add_right (fits c b hb) _))⟩
```

#### Step

An input overwrites the process’s own entry. A send appends that value to a queue. Delivery removes the head. A full vector permits a decision without consuming any value.

[Lean source](../DistributedAlgorithms/IOA/DecisionNetwork.lean#L50)

```lean
/-- Both init and delivery can overwrite a previously filled slot. Sending
reads the current own entry. Neither sending nor deciding consumes an entry. -/
inductive Step (f : (I → V) → Y) (s : State I V) : Action I V Y → State I V → Prop
  | init (i v) : Step f s (.init i v) (s.write (i,i) v)
  | send (e : Channel I) (v) (own : s.entry (e.val.1, e.val.1) = some v) :
      Step f s (.send e v) (s.enqueue e v)
  | deliver (e v tail) (head : s.queue e = v :: tail) :
      Step f s (.deliver e v) (s.receive e v tail)
  | decide (i) (x : I → V) (complete : ∀ j, s.entry (i,j) = some (x j)) :
      Step f s (.decide i (f x)) s
```

#### tasks

Each directed edge has a send task and a delivery task. Each process has a decision task. Inputs have no task deadline.

[Lean source](../DistributedAlgorithms/IOA/DecisionNetwork.lean#L81)

```lean
/-- Inputs have no task. Each directed send, each FIFO head delivery and
each process decision has its own class, independent of the value carried. -/
def tasks [Fintype I] [Nonempty V] (f : (I → V) → Y) : TaskPartition (automaton f) where
  Task := Task I
  member c a := owner a = some c
  nonempty := by
    let v := Classical.choice ‹Nonempty V›
    rintro (e | e | i)
    · exact ⟨.send e v, rfl⟩
    · exact ⟨.deliver e v, rfl⟩
    · exact ⟨.decide i (f fun _ => v), rfl⟩
  covers := by
    intro a
    cases a <;> simp [LocallyControlled, automaton, owner]
  disjoint := fun ha hb => Option.some.inj (ha.symm.trans hb)
```

#### clock_nonempty

Advance time by half the smaller deadline per block. This supplies an admissible clock for any positive ℓ and d.

[Lean source](../DistributedAlgorithms/IOA/TimeToDecide.lean#L30)

```lean
/-- Finite positive process and channel deadlines are compatible with every
fixed fair path, regardless of the sizes of its gaps in event count. -/
theorem clock_nonempty (run : r.IsFairExecution (tasks f)) (ℓ d : Duration) :
    Nonempty (Path.Clock run (bounds ℓ d)) := by
  let small := min ℓ.val d.val
  let tick : Duration := ⟨small / 2, half_pos (lt_min ℓ.property d.property)⟩
  apply Path.clock_nonempty_of_finite_tasks run (bounds ℓ d) tick
  intro c b hb
  have sum : tick.val + tick.val = small := add_halves _
  rw [sum]
  rcases c with e | e | i
  · cases hb; exact min_le_left ..
  · cases hb; exact min_le_right ..
  · cases hb; exact min_le_left ..
```

#### lastFirstInit

Select each process’s first input and use the latest of those event positions as the common reference.

[Lean source](../DistributedAlgorithms/IOA/TimeToDecide.lean#L24)

```lean
noncomputable def lastFirstInit [Nonempty I] (inputs : AllInitialized r) : r.EventOccurrence :=
  Path.latestOccurrence fun i => Path.firstOccurrence (inputs i)
```

#### peer_filled_by

A sender with a filled own entry can send within ℓ. Within a further d, the receiver has a value from that sender, including when an older message was first in the queue.

[Lean source](../DistributedAlgorithms/IOA/TimeToDecide.lean#L94)

```lean
/-- Starting with a filled own slot, one send deadline and one FIFO deadline
suffice to fill the peer slot. The delivery may pop any older head. -/
theorem peer_filled_by (T : Path.Clock run (bounds ℓ d)) (e : Channel I) (n : ℕ)
    (own : Filled (r.stateAt n) (e.val.1,e.val.1)) :
    ∃ m, n ≤ m ∧ Filled (r.stateAt m) (e.val.2,e.val.1) ∧
      T.val m ≤ T.val n + ℓ.val + d.val := by
  obtain ⟨j, nj, ⟨a,s,he,member⟩, sent⟩ := T.property.service
    (c := Task.send e) (b := ℓ) rfl (fun m le => send_enabled (filled_later run.1.2 le own))
  have queued : (r.stateAt (j+1)).queue e ≠ [] := by
    rw [Path.poststate he]
    exact queued_send (run.1.2 _ _ _ he) member
  obtain ⟨k, jk, ⟨b,t,hk,close⟩, delivered⟩ := T.property.wait
    (.deliver e) (j+1) d rfl (deliver_enabled queued)
  refine ⟨k+1, (nj.trans (Nat.le_succ j)).trans (jk.trans (Nat.le_succ k)), ?_,
    delivered.trans (add_le_add_left sent _)⟩
  rw [Path.poststate hk]
  rcases close with member | off
  · exact filled_delivery (run.1.2 _ _ _ hk) member
  · have invariant : WaitingOrReceived (r.stateAt (k+1)) e :=
      Path.preserves_from run.1.2 (fun st => waitingOrReceived_step st)
        (jk.trans (Nat.le_succ _)) (Or.inl queued : WaitingOrReceived _ e)
    rw [Path.poststate hk] at invariant
    exact invariant.resolve_left fun h => off (deliver_enabled h)
```

#### ready_by

For each receiver take the latest of its finitely many filling events. Earlier entries stay filled, so the receiver is ready within ℓ + d.

[Lean source](../DistributedAlgorithms/IOA/TimeToDecide.lean#L118)

```lean
/-- For each receiver choose the latest of the finitely many filling
boundaries. The own entry needs no channel, including in a singleton system. -/
theorem ready_by (T : Path.Clock run (bounds ℓ d)) (i : I) :
    ∃ m, (∀ j, Filled (r.stateAt m) (i,j)) ∧
      T.val m ≤ T.val ((lastFirstInit inputs).val+1) + ℓ.val + d.val := by
  let n := (lastFirstInit inputs).val + 1
  have arrives (j : I) : ∃ m, Filled (r.stateAt m) (i,j) ∧
      T.val m ≤ T.val n + ℓ.val + d.val := by
    by_cases eq : j = i
    · subst j
      exact ⟨n, own_at_reference run inputs i, (le_self_add).trans le_self_add⟩
    · let e : Channel I := ⟨(j,i), eq⟩
      obtain ⟨m, _, value, due⟩ := peer_filled_by run T e n (own_at_reference run inputs j)
      exact ⟨m, value, due⟩
  choose filledAt filled due using arrives
  obtain ⟨j, _, latest⟩ := Finset.univ.exists_max_image filledAt Finset.univ_nonempty
  exact ⟨filledAt j, fun k => filled_later run.1.2 (latest k (Finset.mem_univ k)) (filled k), due j⟩
```

#### decision_by

A complete vector keeps the decision task enabled. Its next service costs at most one additional process deadline ℓ.

[Lean source](../DistributedAlgorithms/IOA/TimeToDecide.lean#L136)

```lean
/-- At least one actual decision per process by the three-stage bound,
on every admissible assignment to the given execution. -/
theorem decision_by (T : Path.Clock run (bounds ℓ d)) (i : I) :
    ∃ k, r.EventAt (IsDecision i) k ∧
      T.val (k+1) ≤ T.val ((lastFirstInit inputs).val+1) + (d.val + 2 * ℓ.val) := by
  obtain ⟨m, full, ready⟩ := ready_by run inputs T i
  obtain ⟨k, _, acts, due⟩ := T.property.service (c := Task.decide i) (b := ℓ) rfl
    (fun _ le => decide_enabled fun j => filled_later run.1.2 le (full j))
  refine ⟨k, acts, (due.trans (add_le_add_left ready ℓ.val)).trans_eq ?_⟩
  rw [two_mul]
  ac_rfl
```

#### allDecided

Choose one admissible clock and apply the service bound to each process. The resulting decision occurrences belong to the underlying execution.

[Lean source](../DistributedAlgorithms/IOA/TimeToDecide.lean#L149)

```lean
/-- First decisions exist on the path itself. Use one admissible clock to
prove occurrence, then forget that clock before taking the supremum. -/
theorem allDecided : AllDecided r := by
  let one : Duration := ⟨1, zero_lt_one⟩
  obtain ⟨T⟩ := clock_nonempty run one one
  intro i
  obtain ⟨k, seen, _⟩ := decision_by run inputs T i
  exact ⟨k, seen⟩
```

#### lastFirstDecision

Select each process’s first decision, then take the latest event position among them.

[Lean source](../DistributedAlgorithms/IOA/TimeToDecide.lean#L27)

```lean
noncomputable def lastFirstDecision [Nonempty I] (seen : AllDecided r) : r.EventOccurrence :=
  Path.latestOccurrence fun i => Path.firstOccurrence (seen i)
```

#### timeToDecide_le

On a fair execution of the finite nonempty network, once every process has an input, the worst elapsed time between these endpoints is at most d + 2ℓ.

[Lean source](../DistributedAlgorithms/IOA/TimeToDecide.lean#L158)

```lean
/-- Example 8.6.1. Both endpoints are selected in event order on this path.
An early first decision contributes zero truncated delay. -/
theorem timeToDecide_le (ℓ d : Duration) :
    Path.timeBetween run (bounds ℓ d) (clock_nonempty run ℓ d)
      (lastFirstInit inputs) (lastFirstDecision (allDecided run inputs)) ≤
      ((d.val + 2 * ℓ.val : ℝ≥0) : ℝ≥0∞) := by
  apply (Path.timeBetween_le_iff ..).2
  intro T
  obtain ⟨i,hi⟩ := (Path.latestOccurrence_spec
    (fun j => Path.firstOccurrence (allDecided run inputs j))).1
  change lastFirstDecision (allDecided run inputs) = _ at hi
  rw [hi, ENNReal.coe_le_coe, tsub_le_iff_right]
  obtain ⟨k,seen,due⟩ := decision_by run inputs T i
  have le := Path.firstOccurrence_le (allDecided run inputs i) seen
  exact (T.property.mono (Nat.succ_le_succ le)).trans (due.trans_eq (add_comm ..))
```

<a id="ioa-local-execution-indistinguishability"></a>

## §8.7 · Indistinguishable executions · When do two schedules look the same to one component?

Choose an automaton A that participates in both systems. Project each execution onto A, keeping its initial state and every action in its signature together with the resulting local state. A recorder takes a sample and then inspects it. A neighboring clock can tick first. The recorder reaches the same sampled state after two global steps in one system and one in the other.

#### IndistinguishableTo

The coordinate maps locate the same automaton in the two system states. Equality includes its starting state and every retained action and successor state.

[Lean source](../DistributedAlgorithms/IOA/Indistinguishability.lean#L21)

```lean
/-- Two executions are indistinguishable to `A` when their projections through
the respective component coordinates give the same local execution. -/
def IndistinguishableTo (A : Automaton Local Act)
    (leftCoord : Left → Local) (rightCoord : Right → Local)
    (left : Path Left Act) (right : Path Right Act) : Prop :=
  left.project A leftCoord = right.project A rightCoord
```

#### observable_eq

Keeping only external action labels in two equal local paths gives the same word.

[Lean source](../DistributedAlgorithms/IOA/Indistinguishability.lean#L33)

```lean
/-- Erasing the internal actions and states gives equal local external traces. -/
theorem observable_eq (same : IndistinguishableTo A leftCoord rightCoord left right) :
    (left.project A leftCoord).observable A = (right.project A rightCoord).observable A :=
  congrArg (fun r => r.observable A) same
```

#### filtered_observable_eq

When each composition’s visibility agrees with the component’s on its signature, filtering both global traces to that signature yields equal words.

[Lean source](../DistributedAlgorithms/IOA/Indistinguishability.lean#L38)

```lean
/-- Restricting each composition's trace to the common signature also gives
equal words when its visibility agrees with the component's on that signature. -/
theorem filtered_observable_eq {L : Automaton Left Act} {R : Automaton Right Act}
    (same : IndistinguishableTo A leftCoord rightCoord left right)
    (leftVisibility : ∀ a, (external L a && signature A a) = external A a)
    (rightVisibility : ∀ a, (external R a && signature A a) = external A a) :
    (left.observable L).filter (signature A) = (right.observable R).filter (signature A) := by
  rw [left.project_observable L A leftCoord leftVisibility,
      right.project_observable R A rightCoord rightVisibility]
  exact same.observable_eq
```

#### coordinate_eq_of_localCount_eq

In legal runs, each product step follows the component’s participation rule. At boundaries with the same count of component events, both coordinates give the state at that position in the common local path.

[Lean source](../DistributedAlgorithms/IOA/Indistinguishability.lean#L49)

```lean
/-- Global boundaries `m` and `n` are at the same local time when equally
many component events precede them. This includes boundaries in silent tails
and beyond the end of a finite path. Each participation law comes from the
corresponding composition's step rule. -/
theorem coordinate_eq_of_localCount_eq {L : Automaton Left Act} {R : Automaton Right Act}
    (same : IndistinguishableTo A leftCoord rightCoord left right)
    (leftLegal : left.Legal L) (rightLegal : right.Legal R)
    (leftParticipant : ∀ {s a t}, L.step s a t → Participates A (leftCoord s) a (leftCoord t))
    (rightParticipant : ∀ {s a t}, R.step s a t → Participates A (rightCoord s) a (rightCoord t))
    (m n : Nat) (counts : left.localCount A m = right.localCount A n) :
    leftCoord (left.stateAt m) = rightCoord (right.stateAt n) := by
  rw [← project_stateAt leftLegal leftParticipant m, ← project_stateAt rightLegal rightParticipant n,
      counts, show left.project A leftCoord = right.project A rightCoord from same]
```

<a id="ioa-probabilistic-executions"></a>

## §8.8 · Randomized executions · What does a fair scheduler have to guarantee before the next random draw?

At each step the scheduler selects an action and a distribution using the execution history so far. The next state is sampled from that distribution. A fair coin is tossed once. Heads disables the only output task and the scheduler stops. Tails leaves that task enabled, but the scheduler supplies input ticks forever. Both paths follow the same policy, so the tails path suffices to disprove its fairness.

#### ordinary

Keep the initial states and action roles. Each successor with positive mass in an available transition gives an ordinary step.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L32)

```lean
/-- N(A) preserves roles and initial states and admits exactly the supported steps. -/
def ordinary (A : ProbAutomaton S Act) : Automaton S Act where
  role := A.role
  initial := A.initial
  step s a t := ∃ μ, A.transition s a μ ∧ t ∈ μ.support
  initialized := A.initialized
  step_labeled := fun ⟨_, h, _⟩ => A.labeled h
  input_enabled s a ha := by
    obtain ⟨μ, hμ⟩ := A.input_enabled s a ha
    obtain ⟨t, ht⟩ := μ.support_nonempty
    exact ⟨t, μ, hμ, ht⟩
```

#### pointMass_step

Putting a point mass at the destination of every ordinary edge recovers exactly the original step relation.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L55)

```lean
@[simp] theorem pointMass_step (B : Automaton S Act) (s : S) (a : Act) (t : S) :
    (pointMass B).ordinary.step s a t ↔ B.step s a t := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, ht⟩
    exact (PMF.mem_support_pure_iff _ _ |>.mp ht) ▸ hu
  · intro ht
    exact ⟨_, ⟨t, ht, rfl⟩, (PMF.mem_support_pure_iff _ _).2 rfl⟩
```

#### Resolves

The path starts at the chosen initial state. At each boundary its event must match the selected action and a supported outcome. A finite path ends only when the scheduler chooses to stop.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L116)

```lean
/-- Match the same pattern at every boundary, including the terminal boundary. -/
structure Resolves (σ : Scheduler A) (r : Path S Act) : Prop where
  start_eq : r.start = σ.start
  stage : ∀ n, Outcome (σ.choose (history r n)) (r.events.get? n)
```

#### isExecution

Initialization and the choices at individual boundaries imply that the whole path is an execution of the ordinary automaton.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L121)

```lean
theorem Resolves.isExecution {σ : Scheduler A} {r : Path S Act} (hr : σ.Resolves r) :
    r.IsExecution A.ordinary := by
  refine ⟨hr.start_eq ▸ σ.initial, ?_⟩
  intro n a t he
  have stage := hr.stage n
  rw [he] at stage
  rw [← history_last]
  exact stage.step
```

#### finiteExecution

For a finite resolution, keeping the actions gives an initialized ordinary execution ending at the state after its last event.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L130)

```lean
/-- Forgetting the sampled states of a finite resolution leaves an initialized
ordinary execution whose endpoint is the state after its last real event. -/
theorem Resolves.finiteExecution {σ : Scheduler A} {r : Path S Act} (hr : σ.Resolves r)
    {xs : List (Act × S)} (finite : r.events = Word.ofList xs) :
    InitialExecution A.ordinary r.start (xs.map Prod.fst) (r.stateAt xs.length) :=
  ⟨hr.isExecution.1, Path.toExecution hr.isExecution.2 finite⟩
```

#### exists_resolution

Every selected distribution has a possible successor. Choosing one at each step constructs a resolution, including the case where the scheduler stops.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L137)

```lean
/-- Every pattern has a resolution. Choose a support witness at each selected
transition and retain the same history on stopping. -/
theorem exists_resolution (σ : Scheduler A) : ∃ r, σ.Resolves r := by
  let event (h : History S Act) := (σ.choose h).map fun c =>
    (c.action, c.law.support_nonempty.choose)
  let advance (h : History S Act) := match event h with
    | none => h
    | some (a,t) => h.snoc a t
  let past : Nat → History S Act := Nat.rec (.start σ.start) (fun _ => advance)
  have frozen {i j : Nat} (hi : event (past i) = none) (le : i ≤ j) : past j = past i := by
    induction le with
    | refl => rfl
    | @step m _ ih =>
      change advance (past m) = past i
      rw [ih]
      simp only [advance, hi]
  let r : Path S Act := ⟨σ.start, ⟨fun i => event (past i), by
    intro i j lt hj
    cases hi : event (past i) with
    | some _ => rfl
    | none => simp [frozen hi lt.le, hi] at hj⟩⟩
  have histories (n : Nat) : history r n = past n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (match event (past n) with
        | some (a,t) => (history r n).snoc a t
        | none => history r n) = advance (past n)
      rw [ih]
      cases he : event (past n) <;> simp [advance, he]
  refine ⟨r, rfl, fun n => ?_⟩
  rw [histories]
  change Outcome (σ.choose (past n)) (event (past n))
  unfold event
  cases σ.choose (past n) with
  | none => exact .stop
  | some c => exact .sample c c.law.support_nonempty.choose_spec
```

#### fair_iff

A scheduler satisfies task fairness exactly when every supported resolution is an initialized fair execution of its ordinary automaton.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L179)

```lean
theorem fair_iff (σ : Scheduler A) (P : TaskPartition A.ordinary) :
    σ.Fair P ↔ ∀ r, σ.Resolves r → r.IsFairExecution P :=
  ⟨fun fair r hr => ⟨hr.isExecution, fair r hr⟩, fun fair r hr => (fair r hr).2⟩
```

<a id="ioa-serial-fifo"></a>

## §8.5.5 · Example 8.5.6 · Two FIFO channels in series · Why can C stand still when B hands a message to A?

Imagine cutting one FIFO into two queues. Moving their dividing point past one message leaves the delivery order intact. Follow x and y through the cut, test a receive while y is still upstream, then use the same queue equation for an arbitrary execution.

#### Port

Pair a message with send, pass, or receive. Participation depends only on the port, so choosing a channel never requires a comparison of message values.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L8)

```lean
/-- Each action carries a port and a message. Only the port determines participation. -/
inductive Port where
  | send | pass | receive
  deriving DecidableEq
```

#### channel

The only start queue is empty. Any input can append one message. An output carrying m can take a queue to t exactly when the old queue is m followed by t.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L15)

```lean
/-- The input appends a message and the output removes a matching head.
All other ports are absent. -/
def channel (M : Type) (i o : Port) (distinct : i ≠ o) : Automaton (List M) (Port × M) where
  role a := if a.1 = i then .input else if a.1 = o then .output else .absent
  initial q := q = []
  step q a t := if a.1 = i then t = q ++ [a.2] else a.1 = o ∧ q = a.2 :: t
  initialized := ⟨[], rfl⟩
  step_labeled := by
    rintro q ⟨p, m⟩ t st
    by_cases h : p = i
    · simp [h]
    · obtain ⟨rfl, _⟩ := show p = o ∧ q = m :: t by simpa [h] using st
      simp [Ne.symm distinct]
  input_enabled := by
    rintro q ⟨p, m⟩ h
    by_cases eq : p = i
    · exact ⟨q ++ [m], by simp [eq]⟩
    · simp only [ite_eq_right eq] at h
      split at h <;> contradiction
```

#### upstream

B accepts send and offers its head on pass. A receive takes no step at B.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L36)

```lean
abbrev upstream (M : Type) := channel M send pass (by decide)
```

#### downstream

A accepts the message on pass and offers its oldest message on receive.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L35)

```lean
abbrev downstream (M : Type) := channel M pass receive (by decide)
```

#### single

C uses send for input and receive for output. Its signature contains no pass, so its execution can match a handoff by staying in place.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L37)

```lean
abbrev single (M : Type) := channel M send receive (by decide)
```

#### compatible

B owns the pass output and A takes it as input. Each other port belongs to one component. Checking these three cases proves compatibility for every message.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L39)

```lean
/-- The only shared port is the output of B and the input of A. -/
theorem compatible (M : Type) : Compatible (downstream M) (upstream M) := by
  rintro ⟨p, m⟩
  cases p <;> exact of_decide_eq_true rfl
```

#### series

Form the product in state order (A, B). A single pass step requires both local transitions. Hiding every pass preserves those steps and makes their labels internal.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L44)

```lean
/-- A is the first state coordinate, although messages enter B first. -/
def series (M : Type) : Automaton (List M × List M) (Port × M) :=
  hide (product (downstream M) (upstream M) (compatible M)) (fun a => a.1 == pass)
```

#### Represents

Read A from head to tail, then B from head to tail. When both hold messages, every message at A crossed the shared port before any message still at B.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L48)

```lean
/-- Messages already at A precede all messages waiting at B. -/
def Represents (s : List M × List M) (q : List M) : Prop := q = s.1 ++ s.2
```

#### twoMessagePath

After two sends the whole queue is at B. The first pass leaves [x] at A and [y] at B. The second puts both at A in their original order.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L83)

```lean
/-- Two sends, two passes, then two receives, with both queue contents at each boundary. -/
def twoMessagePath (x y : M) : Path (List M × List M) (Port × M) :=
  Path.ofList ([], [])
    [((send, x), ([], [x])), ((send, y), ([], [x, y])),
     ((pass, x), ([x], [y])), ((pass, y), ([x, y], [])),
     ((receive, x), ([y], [])), ((receive, y), ([], []))]
```

#### twoMessage_execution

Both queues start empty. At each listed event the poststate satisfies the product step, including both participants at each pass.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L90)

```lean
/-- The displayed path is initialized and every event is a step of the hidden product. -/
theorem twoMessage_execution (x y : M) : (twoMessagePath x y).IsExecution (series M) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro n a t hit
  rcases n with _ | _ | _ | _ | _ | _ | n
  all_goals cases hit
  all_goals exact ⟨of_decide_eq_true rfl, by repeat constructor, by repeat constructor⟩
```

#### twoMessage_refusal

Choose distinct x and y. In state ([x], [y]), receiving y would require y to be the head of [x]. Hence there is no possible successor for that output.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L98)

```lean
/-- After the first pass, the second message is still upstream and cannot be received. -/
theorem twoMessage_refusal {x y : M} (different : x ≠ y) (t : List M × List M) :
    ¬ (series M).step ([x], [y]) (receive, y) t := by
  intro st
  have head : [x] = y :: t.1 := st.2.1.2
  exact different (List.cons.inj head).1
```

#### twoMessage_observable

Project the six events of that path through the external signature of the hidden product. The word contains send(x), send(y), receive(x), receive(y), in that order.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L105)

```lean
/-- Hiding both passes leaves the two sends and their receives in FIFO order. -/
theorem twoMessage_observable (x y : M) :
    (twoMessagePath x y).observable (series M) =
      Word.ofList [(send, x), (send, y), (receive, x), (receive, y)] := by
  rw [Path.observable_of_finite (twoMessagePath x y) (series M) rfl]
  rfl
```

#### simulation

Send appends at the far end of the concatenation. Receive removes its first element. A pass changes A ++ (m :: tail) into (A ++ [m]) ++ tail, the same list. Its match in C is the empty execution at that list.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L51)

```lean
/-- Match a send or receive with one step and a shared pass with zero steps. -/
theorem simulation (M : Type) : IsSimulation (series M) (single M) Represents where
  inputs := by rintro ⟨p, m⟩; cases p <;> exact of_decide_eq_true rfl
  outputs := by rintro ⟨p, m⟩; cases p <;> exact of_decide_eq_true rfl
  start := by
    intro s init
    change s.1 = [] ∧ s.2 = [] at init
    exact ⟨[], rfl, by simp [Represents, init.1, init.2]⟩
  step := by
    rintro s ⟨p, m⟩ t q _ st _ (rfl : q = s.1 ++ s.2)
    cases p with
    | send =>
      have stay : t.1 = s.1 := st.2.1
      have enqueue : t.2 = s.2 ++ [m] := st.2.2
      exact ⟨[(send, m)], (s.1 ++ s.2) ++ [m], .cons rfl (.nil _),
        by simp [Represents, stay, enqueue], rfl⟩
    | pass =>
      have enqueue : t.1 = s.1 ++ [m] := st.2.1
      have head : s.2 = m :: t.2 := st.2.2.2
      exact ⟨[], _, .nil _, by simp [Represents, head, enqueue], rfl⟩
    | receive =>
      have head : s.1 = m :: t.1 := st.2.1.2
      have stay : t.2 = s.2 := st.2.2
      refine ⟨[(receive, m)], t.1 ++ s.2, .cons ?_ (.nil _), by rw [Represents, stay], rfl⟩
      exact ⟨rfl, by rw [head]; rfl⟩
```

#### trace_inclusion

Apply the existing simulation theorem to the channel relation. Given an initialized execution of the series, the single FIFO admits its complete observable word, whether finite or infinite.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L77)

```lean
/-- Every initialized observable word of the series, finite or infinite, is a
trace of the single channel (Theorem 8.12 applied to Example 8.5.6). -/
theorem trace_inclusion {w : Word (Port × M)} (hw : IsTrace (series M) w) :
    IsTrace (single M) w :=
  (simulation M).trace_inclusion hw
```

<a id="ioa-decision-liveness"></a>

## §8.5.3 · Example 8.5.3 · Decisions after an input · How can one more decision suffice for one rule while the other needs infinitely many?

Take any admissible finite prefix. If it contains an input, use that input’s value for the new outputs. If it contains no input, both implications already hold, even when the value type is empty.

#### signature

The signature admits init(v) as input and decide(v) as output. The ambient label other is absent.

[Lean source](../DistributedAlgorithms/IOA/Invariants.lean#L195)

```lean
def signature (V : Type) : ExternalSignature (Action V) where
  role
    | .init _ => .input
    | .decide _ => .output
    | .other => .absent
  noInternal a := by cases a <;> intro h <;> cases h
```

#### IsLive

Each finite word over the signature has an accepted extension. Equality is allowed, which also covers the empty signature.

[Lean source](../DistributedAlgorithms/IOA/TraceProperty.lean#L48)

```lean
/-- Every finite admissible word extends to a member. The extension may be the word itself. -/
def IsLive (P : TraceProperty Act) : Prop :=
  ∀ xs, (Word.ofList xs).Over P.sig.external → ∃ w, P.accepts w ∧ Word.ofList xs ≤ w
```

#### singleDecision

For an input at i, choose a decision position j strictly greater than i. Its value d is quantified independently of the input value.

[Lean source](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L9)

```lean
/-- Each input has some decision strictly after it. -/
def singleDecision (V : Type) : TraceProperty (Action V) where
  sig := Validity.signature V
  accepts w := w.Over (Validity.signature V).external ∧
    ∀ i v, w.get? i = some (.init v) → ∃ j > i, ∃ d, w.get? j = some (.decide d)
  accepts_over := And.left
```

#### singleDecision_isLive

For a prefix of length n containing an input, append a decision at n. Every input lies before n, so the same output answers all of them.

[Lean source](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L24)

```lean
/-- One final output answers every input in the finite prefix. -/
theorem singleDecision_isLive (V : Type) : (singleDecision V).IsLive := by
  intro xs over
  by_cases hasInput : ∃ v, Action.init v ∈ xs
  · obtain ⟨d, _⟩ := hasInput
    let ys := xs ++ [.decide d]
    refine ⟨Word.ofList ys, ⟨?_, ?_⟩, (Word.ofList_le_ofList_iff ..).2 ⟨_, rfl⟩⟩
    · apply (Word.over_ofList_iff ..).2
      intro a ha
      rcases List.mem_append.mp ha with old | last
      · exact (Word.over_ofList_iff ..).1 over a old
      · obtain rfl := List.mem_singleton.mp last
        rfl
    · intro i v hit
      have last : (Word.ofList ys).get? xs.length = some (.decide d) := by
        simp [ys, Word.ofList]
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (show ys[i]? = _ from hit)
      have bound : i < xs.length + 1 := by simpa [ys] using hi
      have ne : i ≠ xs.length := by
        rintro rfl
        cases last.symm.trans hit
      exact ⟨xs.length, by omega, d, last⟩
  · exact ⟨Word.ofList xs, ⟨over, fun _ v hit =>
      (hasInput ⟨v, List.mem_of_getElem? hit⟩).elim⟩, le_rfl⟩
```

#### recurringDecision

Given an input position i and any bound k, find a decision beyond both. Choosing k at the last observed decision forces a later one.

[Lean source](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L16)

```lean
/-- After each input, decision positions exceed every proposed bound. -/
def recurringDecision (V : Type) : TraceProperty (Action V) where
  sig := Validity.signature V
  accepts w := w.Over (Validity.signature V).external ∧
    ∀ i v, w.get? i = some (.init v) → ∀ k : Nat,
      ∃ j > max i k, ∃ d, w.get? j = some (.decide d)
  accepts_over := And.left
```

#### recurringDecision_isLive

Keep the first n letters and put the same decision at every position from n onward. For any i and k, position n + max(i, k) + 1 lies in the tail and exceeds both bounds.

[Lean source](../DistributedAlgorithms/IOA/DecisionLiveness.lean#L49)

```lean
/-- A constant stream of decisions supplies an output beyond every bound. -/
theorem recurringDecision_isLive (V : Type) : (recurringDecision V).IsLive := by
  intro xs over
  by_cases hasInput : ∃ v, Action.init v ∈ xs
  · obtain ⟨d, _⟩ := hasInput
    let tail := Word.ofStream fun _ => Action.decide d
    refine ⟨Word.prepend xs tail, ⟨?_, ?_⟩, ?_⟩
    · intro i a hit
      by_cases hi : i < xs.length
      · rw [Word.prepend_get?_lt _ _ hi] at hit
        exact over i a hit
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
        rw [Word.prepend_get?_add] at hit
        cases hit
        rfl
    · intro i _ _ k
      exact ⟨xs.length + (max i k + 1), by omega, d, Word.prepend_get?_add ..⟩
    · intro i a hit
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp (show xs[i]? = some a from hit)
      exact (Word.prepend_get?_lt _ _ hi).trans hit
  · exact ⟨Word.ofList xs, ⟨over, fun _ v hit =>
      (hasInput ⟨v, List.mem_of_getElem? hit⟩).elim⟩, le_rfl⟩
```

<a id="ioa-fair-output-traces"></a>

## §8.5.2 · Example 8.5.1 · Which actions can fairness guarantee? · Why can every fair trace contain 1 while a fair trace can omit 0?

Start at the only state and stop. The empty word is an ordinary trace, and contains neither letter. Now emit 1 forever. The resulting fair trace contains 1 at position 0 and has no input at any position. To see why every matching automaton admits a fair trace without 0, choose the empty input word in Theorem 8.7.

#### Action

A separate type supplies any additional labels an automaton may use internally.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L9)

```lean
inductive Action (Hidden : Type) where
  | zero | one | two
  | other (label : Hidden)
```

#### interface

The property assigns input to 0 and output to both 1 and 2. Every other label is absent from its signature.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L15)

```lean
/-- Exactly the three named actions are external. -/
def interface : ExternalSignature (Action Hidden) where
  role
    | .zero => .input
    | .one | .two => .output
    | .other _ => .absent
  noInternal a := by cases a <;> intro h <;> cases h
```

#### contains

Every occupied position must carry an external action. At least one position must carry the specified letter. This test applies to finite and infinite words.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L23)

```lean
/-- A finite or infinite external word has the specified letter at some position. -/
def contains (letter : Action Hidden) : TraceProperty (Action Hidden) where
  sig := interface
  accepts w := w.Over interface.external ∧ ∃ i, w.get? i = some letter
  accepts_over h := h.1
```

#### containsOne

An occurrence of 1 anywhere in the external word suffices.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L29)

```lean
abbrev containsOne : TraceProperty (Action Hidden) := contains .one
```

#### containsZero

An occurrence of 0 anywhere in the external word suffices.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L30)

```lean
abbrev containsZero : TraceProperty (Action Hidden) := contains .zero
```

#### emitter

Its only state is initial. Input 0 and output 1 each have a self-loop. Output 2 belongs to the signature and has no transition.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L32)

```lean
/-- At the single start state, either accept 0 or emit 1 and return to that state. -/
def emitter : Automaton Unit (Action Empty) where
  role := interface.role
  initial _ := True
  step _ a _ := a = .zero ∨ a = .one
  initialized := ⟨(), trivial⟩
  step_labeled := by rintro _ _ _ (rfl | rfl) <;> decide
  input_enabled := by
    intro _ a h
    cases a <;> first | exact ⟨(), Or.inl rfl⟩ | contradiction
```

#### tasks

The two tasks cover the locally controlled actions. A step of the task for 1 can only emit 1.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L43)

```lean
/-- Each output has its own task. Only the task indexed by true can take a step. -/
def tasks : TaskPartition emitter where
  Task := Bool
  member c a := a = (if c then .one else .two)
  nonempty c := ⟨_, rfl⟩
  covers a := by
    cases a <;> simp [LocallyControlled, emitter, interface, Bool.exists_bool]
  disjoint := by
    intro c d a hc hd
    cases c <;> cases d <;> simp_all
```

#### fairly_satisfies_one

Task {1} is enabled at every state. Fairness therefore supplies an occurrence, which survives the external projection. A finite path cannot end with all tasks disabled.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L66)

```lean
/-- Clause 1. The dedicated task stays enabled, even at a finite terminal state. -/
theorem fairly_satisfies_one : containsOne.FairSatisfies tasks := by
  refine ⟨⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩, ?_⟩
  rintro _ ⟨r, ⟨_, fair⟩, rfl⟩
  refine ⟨r.actions.over_filter (external emitter), ?_⟩
  have enabled (s : Unit) : tasks.Enabled true s := ⟨.one, (), rfl, Or.inr rfl⟩
  rcases fair true with acts | disabled
  · obtain ⟨n, _, a, t, event, member⟩ := acts 0
    change a = .one at member
    subst a
    apply (occurs_filter_iff r.actions (external emitter) .one).2
    exact ⟨⟨n, by simp [Path.actions, Word.get?_filterMap_some, event]⟩, rfl⟩
  · obtain ⟨n, _, off⟩ := disabled 0
    exact False.elim (off (enabled _))
```

#### empty_trace

Choose an initial state using Automaton.initialized. The execution of length zero there has the empty observable word.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L81)

```lean
/-- The zero-step execution exists at any chosen start. -/
theorem empty_trace (A : Automaton S (Action Hidden)) : IsTrace A (Word.ofList []) := by
  obtain ⟨s, hs⟩ := A.initialized
  exact (isTrace_ofList_iff_finiteTrace A []).2 ⟨s, s, [], hs, .nil s, rfl⟩
```

#### not_satisfies_one

Ordinary satisfaction tests the empty trace too. That word has no position witnessing an output 1.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L86)

```lean
/-- Clause 2. Ordinary satisfaction includes the empty trace. -/
theorem not_satisfies_one (A : Automaton S (Action Hidden)) : ¬ containsOne.Satisfies A := by
  intro sat
  obtain ⟨i, hi⟩ := (sat.2 _ (empty_trace A)).2
  simp [Word.ofList] at hi
```

#### exists_suffix

From any state, interleave the prescribed input occurrences with turns for the countably many tasks. The packed events form a legal, fair path fragment with exactly those inputs.

[Lean source](../DistributedAlgorithms/IOA/FairExtensionSchedule.lean#L216)

```lean
/-- A fragment may start at any join state. Only its tasks need be countable. -/
theorem exists_suffix (start : S) (hw : InputWord A w) :
    ∃ s : Path S Act, s.start = start ∧ s.Legal A ∧ s.Fair P ∧ s.inputs A = w := by
  obtain ⟨visit, recur⟩ := visits P.Task
  exact ⟨suffix P w visit start, rfl, suffix_legal P w visit start, suffix_fair P w visit start recur,
    suffix_inputs P w visit start hw⟩
```

#### fair_execution_without_inputs

Apply the suffix construction at an initial state with the empty input word. TaskPartition.countable supplies the scheduling assumption. The resulting legal fair path starts at the chosen state.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L92)

```lean
/-- Theorem 8.7 with an empty prescribed input word, scheduled from a start state. -/
theorem fair_execution_without_inputs {A : Automaton S (Action Hidden)} (P : TaskPartition A) :
    ∃ r : Path S (Action Hidden), r.IsFairExecution P ∧ r.inputs A = Word.ofList [] := by
  obtain ⟨s, hs⟩ := A.initialized
  obtain ⟨r, start, legal, fair, inputs⟩ := FairExtension.exists_suffix P (Word.ofList []) s
    (fun i _ hi => by simp [Word.ofList] at hi)
  exact ⟨r, ⟨⟨start ▸ hs, legal⟩, fair⟩, inputs⟩
```

#### not_fairly_satisfies_zero

A visible 0 in this execution would come from an action labeled 0. Matching the input roles would retain it in the input projection, whose word is empty.

[Lean source](../DistributedAlgorithms/IOA/FairOutputTraces.lean#L100)

```lean
/-- Clause 3. Even with hidden steps, a visible 0 would survive the input filter. -/
theorem not_fairly_satisfies_zero {A : Automaton S (Action Hidden)} (P : TaskPartition A) :
    ¬ containsZero.FairSatisfies P := by
  intro sat
  obtain ⟨r, fair, noInputs⟩ := fair_execution_without_inputs P
  have tr : IsFairTrace P (r.observable A) := ⟨r, fair, rfl⟩
  have visible := (sat.2 _ tr).2
  have source := ((occurs_filter_iff r.actions (external A) .zero).1 visible).1
  have input := (sat.1.1 .zero).1 rfl
  obtain ⟨i, hi⟩ := (occurs_filter_iff r.actions (inputRole A) .zero).2
    ⟨source, by simp [inputRole, input]⟩
  change (r.inputs A).get? i = _ at hi
  simp [noInputs, Word.ofList] at hi
```

<a id="ioa-handshake-preservation"></a>

## §8.5.4 · Example 8.5.5 · Alternating handshake · Why can the responder preserve alternation even though it can emit b twice?

Consider the local trace aabb. The second a arrives on turn b and sets the error flag. Both following outputs are enabled. Now take a history that is a prefix of abab… and follow its execution from the initial state. At which turn can the responder append an output? In the product each visible action has an owner to which this local argument applies.

#### Action

Both automata participate in a and b. Each letter names a turn as well as an action.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L7)

```lean
inductive Action where
  | a | b
  deriving DecidableEq
```

#### other

After a comes b, and after b comes a.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L13)

```lean
def other : Action → Action
  | a => b
  | b => a
```

#### letter

Position zero carries the starting turn. To read position n + 1, switch turns and read position n.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L17)

```lean
/-- The letter at position n when the first turn is p. -/
def letter (p : Action) : Nat → Action
  | 0 => p
  | n+1 => letter (other p) n
```

#### alternating

Both letters are property outputs. A word is accepted exactly when every position it occupies agrees with the stream beginning a, b, a, b.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L22)

```lean
/-- The prefix order includes the empty word and the full infinite stream. -/
def alternating : TraceProperty Action where
  sig := { role := fun _ => .output, noInternal := fun _ => by decide }
  accepts w := w ≤ Word.ofStream (letter a)
  accepts_over := fun _ _ _ _ => rfl
```

#### alternating_isSafety

The empty word is a prefix. Transitivity gives prefix closure. The alternating stream bounds each stage of an increasing chain, so it bounds their least upper bound.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L28)

```lean
theorem alternating_isSafety : alternating.IsSafety where
  nonempty := ⟨Word.ofList [], by intro i x hit; simp [Word.ofList] at hit⟩
  prefixClosed accepted pre := le_trans pre accepted
  limitClosed _ _ accepted _ lub := lub.2 (by rintro _ ⟨n, rfl⟩; exact accepted n)
```

#### initiator

Initially the turn is a. Output a requires this turn and changes it to b. Input b sets the turn to a from either state.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L33)

```lean
/-- Input b resets the initiator at every turn. -/
def initiator : Automaton Action Action where
  role | .a => .output | .b => .input
  initial s := s = a
  step s x t := match x with
    | .a => s = a ∧ t = b
    | .b => t = a
  initialized := ⟨a, rfl⟩
  step_labeled := by intro _ x _ _; cases x <;> decide
  input_enabled := by
    intro _ x h
    cases x with
    | a => contradiction
    | b => exact ⟨a, rfl⟩
```

#### responder

The responder starts healthy on turn a. A healthy input a sets the turn to b and records whether it was already b. A healthy output b requires turn b and restores turn a. In error both letters are enabled self-loops.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L48)

```lean
/-- State coordinates are (turn, error). In error every action is a self-loop. -/
def responder : Automaton (Action × Bool) Action where
  role | .a => .input | .b => .output
  initial s := s = (a, false)
  step s x t := if s.2 then t = s else
    match x with
    | .a => t = (b, s.1 == b)
    | .b => s.1 = b ∧ t = (a, false)
  initialized := ⟨(a, false), rfl⟩
  step_labeled := by intro _ x _ _; cases x <;> decide
  input_enabled := by
    intro s x h
    cases x with
    | a => cases s with | mk p err => cases err <;> exact ⟨_, rfl⟩
    | b => contradiction
```

#### cons_prefix

For a nonempty list to match the stream starting at p, its head must equal p and its tail must match the stream starting at the opposite turn.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L64)

```lean
private theorem cons_prefix (x p : Action) (xs : List Action) :
    Word.ofList (x :: xs) ≤ Word.ofStream (letter p) ↔
    x = p ∧ Word.ofList xs ≤ Word.ofStream (letter (other p)) := by
  constructor
  · intro h
    exact ⟨(Option.some.inj (h (i := 0) rfl)).symm, fun {i y} hit => h (i := i+1) hit⟩
  · rintro ⟨rfl, tail⟩ i y hit
    cases i with
    | zero => exact hit
    | succ i => exact tail (i := i) hit
```

#### extend_output

Read the history along its local execution. Each matching letter advances the local state to the state for the opposite turn. Once the history is exhausted, apply the output guard to the remaining step.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L75)

```lean
/-- Follow an accepted history from its prescribed turn. At the boundary the
local output guard decides which one-letter extension is possible. -/
private theorem extend_output (A : Automaton S Action) (ready : Action → S)
    (advance : ∀ p t, A.step (ready p) p t → t = ready (other p))
    (guarded : ∀ p x t, A.role x = .output → A.step (ready p) x t → x = p)
    (xs : List Action) (p x : Action) (t : S) (out : A.role x = .output)
    (pre : Word.ofList xs ≤ Word.ofStream (letter p))
    (run : Execution A (ready p) (xs ++ [x]) t) :
    Word.ofList (xs ++ [x]) ≤ Word.ofStream (letter p) := by
  induction xs generalizing p with
  | nil =>
    cases run with
    | cons step _ =>
      apply (cons_prefix ..).2
      exact ⟨guarded _ _ _ out step, by intro i y hit; simp [Word.ofList] at hit⟩
  | cons y ys ih =>
    obtain ⟨rfl, tail⟩ := (cons_prefix ..).1 pre
    cases run with
    | cons step rest =>
      rw [advance _ _ step] at rest
      exact (cons_prefix ..).2 ⟨rfl, ih _ tail rest⟩
```

#### preserves_of_guards

The signature filters retain every letter. The trace premise therefore supplies an initialized execution of the history followed by the output. Prefix membership is assumed only for the history.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L97)

```lean
/-- Both letters are external to each component, so the finite trace premise
of nextOutput supplies an execution of the entire one-letter extension. -/
private theorem preserves_of_guards (A : Automaton S Action) (ready : Action → S)
    (start : ∀ s, A.initial s → s = ready a)
    (roles : ∀ x, A.role x = .input ∨ A.role x = .output)
    (advance : ∀ p t, A.step (ready p) p t → t = ready (other p))
    (guarded : ∀ p x t, A.role x = .output → A.step (ready p) x t → x = p) :
    alternating.Preserves A where
  excludesInternal x _ := by rcases roles x with h | h <;> simp [h]
  excludesOutput _ h := by contradiction
  nextOutput xs x _ out pre tr := by
    have full (ys : List Action) : ys.filter (signature A) = ys := by
      apply List.filter_eq_self.mpr
      intro y _
      rcases roles y with h | h <;> simp [signature, h]
    have propertyFilter (ys : List Action) : ys.filter alternating.sig.external = ys :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    rw [Word.filter_ofList, full] at tr
    rw [Word.filter_ofList, propertyFilter] at pre ⊢
    obtain ⟨s, t, events, init, run, obs⟩ := (isTrace_ofList_iff_finiteTrace ..).1 tr
    have visible : trace A events = events := by
      apply List.filter_eq_self.mpr
      intro y _
      rcases roles y with h | h <;> simp [external, h]
    rw [visible] at obs
    rw [start _ init, obs] at run
    exact extend_output A ready advance guarded xs a x t out pre run
```

#### initiator_preserves

Along an accepted history the initiator’s state is the expected turn. Its only output a requires that turn to be a.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L125)

```lean
theorem initiator_preserves : alternating.Preserves initiator := by
  apply preserves_of_guards initiator id (fun _ h => h)
  · intro x; cases x <;> decide
  · intro p t step
    cases p with
    | a => exact step.2
    | b => exact step
  · intro p x t out step
    cases x with
    | a => exact step.1.symm
    | b => contradiction
```

#### responder_preserves

From a healthy state on the expected turn, either matching letter advances the turn and keeps the flag clear. At the end of such a history the output b therefore requires turn b.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L137)

```lean
theorem responder_preserves : alternating.Preserves responder := by
  apply preserves_of_guards responder (fun p => (p, false)) (fun _ h => h)
  · intro x; cases x <;> decide
  · intro p t step
    cases p with
    | a => exact step
    | b => exact step.2
  · intro p x t out step
    cases x with
    | a => contradiction
    | b => exact step.1.symm
```

#### LocalState

The initiator stores a turn. The responder stores a turn and a Boolean error flag.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L149)

```lean
def LocalState : Bool → Type
  | false => Action
  | true => Action × Bool
```

#### component

The false coordinate selects the initiator and the true coordinate selects the responder.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L153)

```lean
def component : (i : Bool) → Automaton (LocalState i) Action
  | false => initiator
  | true => responder
```

#### compatible

Both coordinates participate in each action. Each output has a unique owner and neither component has internal actions.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L157)

```lean
theorem compatible : FamilyCompatible component where
  pairwise := by
    intro i j ne x
    cases i <;> cases j <;> cases x <;> first | exact (ne rfl).elim | decide
  finite_participation x := by
    refine ⟨[false, true], fun i => ?_⟩
    cases x <;> cases i <;> decide
```

#### handshake

The family product takes a shared action by stepping both coordinates on that letter.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L165)

```lean
noncomputable abbrev handshake := familyProduct component compatible
```

#### output_role

For a, use the initiator’s role in the family. For b, use the responder’s role. Both actions have output role in the product.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L167)

```lean
theorem output_role (x : Action) : handshake.role x = .output := by
  cases x with
  | a => exact familyRole_of_participant component compatible false a
  | b => exact familyRole_of_participant component compatible true b
```

#### closed

Every action already has output role, so the product has no inputs.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L172)

```lean
theorem closed : handshake.IsClosed := fun x => by simp [output_role]
```

#### alphabet

The property and the product retain both a and b. Their Boolean visibility predicates agree at every letter.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L174)

```lean
theorem alphabet : alternating.sig.external = external handshake := by
  funext x
  simp [external, output_role, alternating, ExternalSignature.external]
```

#### signature_matches

The property and the product have the same input set and the same output set.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L178)

```lean
theorem signature_matches : alternating.sig.Matches handshake := by
  constructor <;> intro x <;> simp [output_role, alternating]
```

#### family_safety_preservation

Local preservation gives product preservation. Closing the product gives projected or full trace inclusion, according to its alphabet.

[Lean source](../DistributedAlgorithms/IOA/SafetyPreservation.lean#L211)

```lean
/-- The three clauses of Theorem 8.11 applied to one compatible product. -/
theorem family_safety_preservation (h : FamilyCompatible A) (safe : P.IsSafety)
    (pres : ∀ i, P.Preserves (A i)) :
    let B := familyProduct A h
    P.Preserves B ∧ (B.IsClosed → ∀ ⦃w⦄, IsTrace B w →
      ((∀ a, P.sig.external a = true → external B a = true) → P.accepts (w.filter P.sig.external)) ∧
      (P.sig.external = external B → P.accepts w)) := by
  have productPreserves := preserves_familyProduct h pres
  exact ⟨productPreserves, fun closed _ tr =>
    ⟨fun sub => accepts_filter_of_preserves safe productPreserves closed sub tr,
     fun eq => accepts_of_preserves safe productPreserves closed eq tr⟩⟩
```

#### trace_alternates

Supply the two local proofs to the compatible-family theorem. Closure and alphabet equality select its unfiltered conclusion for any ordinary trace w.

[Lean source](../DistributedAlgorithms/IOA/HandshakePreservation.lean#L181)

```lean
/-- The third clause of Theorem 8.11 applies to the ordinary word itself. -/
theorem trace_alternates {w : Word Action} (tr : IsTrace handshake w) :
    w ≤ Word.ofStream (letter a) := by
  have localProof (i : Bool) : alternating.Preserves (component i) := by
    cases i with
    | false => exact initiator_preserves
    | true => exact responder_preserves
  exact ((TraceProperty.family_safety_preservation compatible alternating_isSafety localProof).2
    closed tr).2 alphabet
```

<a id="ioa-process-channel-safety"></a>

## §8.5.4 · Example 8.5.4 · Process and channel safety · Which earlier events justify a decision or a receive in the composite trace?

Stop just after a decision at process i. Which input could have filled slot i in its vector? Now stop after a receive on edge e and write down the FIFO contents. The remaining queue identifies exactly how much of the send history is still pending. Follow these two local arguments through Theorem 8.10 and recover their witnesses at global positions.

#### Action

An initialization carries a process value. A channel event carries either an embedded process value or an extra message. Decisions may have a different result type.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L14)

```lean
inductive Action (I V E Y : Type) where
  | init (i : I) (v : V)
  | decide (i : I) (y : Y)
  | send (e : Channel I) (m : V ⊕ E)
  | receive (e : Channel I) (m : V ⊕ E)
  deriving DecidableEq
```

#### Step

An input overwrites the process’s own entry. A send appends that value to a queue. Delivery removes the head. A full vector permits a decision without consuming any value.

[Lean source](../DistributedAlgorithms/IOA/DecisionNetwork.lean#L50)

```lean
/-- Both init and delivery can overwrite a previously filled slot. Sending
reads the current own entry. Neither sending nor deciding consumes an entry. -/
inductive Step (f : (I → V) → Y) (s : State I V) : Action I V Y → State I V → Prop
  | init (i v) : Step f s (.init i v) (s.write (i,i) v)
  | send (e : Channel I) (v) (own : s.entry (e.val.1, e.val.1) = some v) :
      Step f s (.send e v) (s.enqueue e v)
  | deliver (e v tail) (head : s.queue e = v :: tail) :
      Step f s (.deliver e v) (s.receive e v tail)
  | decide (i) (x : I → V) (complete : ∀ j, s.entry (i,j) = some (x j)) :
      Step f s (.decide i (f x)) s
```

#### ProcessStep

Initialization overwrites the process’s own slot. A receive overwrites the sender’s slot. A send reads the current own value. A decision chooses a complete vector x matching the stored entries and emits f(x).

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L44)

```lean
/-- A process stores the last value from each source. Only an initialization
writes its own slot, since incoming edges have distinct endpoints. -/
inductive ProcessStep (f : (I → V) → Y) (i : I) (s : I → Option V) :
    Act → (I → Option V) → Prop where
  | init (v) : ProcessStep f i s (.init i v) (Function.update s i (some v))
  | receive (e : Channel I) (dst : e.val.2 = i) (v) :
      ProcessStep f i s (.receive e (.inl v)) (Function.update s e.val.1 (some v))
  | send (e : Channel I) (src : e.val.1 = i) (v) (own : s i = some v) :
      ProcessStep f i s (.send e (.inl v)) s
  | decide (x : I → V) (full : ∀ j, s j = some (x j)) :
      ProcessStep f i s (.decide i (f x)) s
```

#### process

Every slot starts absent. Both kinds of input have a successor for every vector, including one in which the affected slot is already filled.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L56)

```lean
def process (f : (I → V) → Y) (i : I) : Automaton (I → Option V) Act where
  role := (interface (.inl i)).role
  initial s := s = fun _ => none
  step := ProcessStep f i
  initialized := ⟨_, rfl⟩
  step_labeled := by
    intro s a t h
    cases h <;> simp_all [interface, producer, listener]
  input_enabled := by
    intro s a h
    cases a with
    | init j v =>
      simp [interface, producer, listener] at h
      subst j
      exact ⟨_, .init v⟩
    | receive e m =>
      cases m with
      | inl v =>
        exact ⟨_, .receive e (by simpa [interface, producer, listener] using h) v⟩
      | inr => simp [interface, producer, listener] at h
    | send e m => cases m <;> simp [interface, producer, listener] at h; split at h <;> contradiction
    | decide => simp [interface, producer, listener] at h; split at h <;> contradiction
```

#### channel

The only start queue is empty. Any input can append one message. An output carrying m can take a queue to t exactly when the old queue is m followed by t.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L15)

```lean
/-- The input appends a message and the output removes a matching head.
All other ports are absent. -/
def channel (M : Type) (i o : Port) (distinct : i ≠ o) : Automaton (List M) (Port × M) where
  role a := if a.1 = i then .input else if a.1 = o then .output else .absent
  initial q := q = []
  step q a t := if a.1 = i then t = q ++ [a.2] else a.1 = o ∧ q = a.2 :: t
  initialized := ⟨[], rfl⟩
  step_labeled := by
    rintro q ⟨p, m⟩ t st
    by_cases h : p = i
    · simp [h]
    · obtain ⟨rfl, _⟩ := show p = o ∧ q = m :: t by simpa [h] using st
      simp [Ne.symm distinct]
  input_enabled := by
    rintro q ⟨p, m⟩ h
    by_cases eq : p = i
    · exact ⟨q ++ [m], by simp [eq]⟩
    · simp only [ite_eq_right eq] at h
      split at h <;> contradiction
```

#### fifo

The edge’s send and receive translate to the two ports of SerialFIFO.single. Its empty initial queue, unconditional append and matching-head removal give the local transition relation.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L85)

```lean
def fifo (e : Channel I) : Automaton (List (V ⊕ E)) Act where
  role := (interface (.inr e)).role
  initial := (SerialFIFO.single _).initial
  step s a t := ∃ p, port e a = some p ∧ (SerialFIFO.single _).step s p t
  initialized := ⟨[], rfl⟩
  step_labeled := by
    rintro s a t ⟨p, hit, _⟩
    cases a with
    | init | decide => simp [port] at hit
    | send d m | receive d m =>
      by_cases eq : d = e
      · cases m <;> simp [eq, interface, producer, listener]
      · simp [port, eq] at hit
  input_enabled := by
    intro s a h
    cases a with
    | init | decide => simp [interface, producer, listener] at h
    | receive d m =>
      cases m <;> simp [interface, producer, listener] at h <;> split at h <;> contradiction
    | send d m =>
      have eq : d = e := by cases m <;> simpa [interface, producer, listener] using h
      exact ⟨_, (.send, m), by simp [port, eq], rfl⟩
```

#### family

A process coordinate stores one vector. A directed edge between distinct processes stores one message list. The dependent product has a separate coordinate for each of these components.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L112)

```lean
def family (f : (I → V) → Y) (c : Component I) : Automaton (LocalState V E c) Act :=
  match c with
  | .inl i => process f i
  | .inr e => fifo e
```

#### compatible

An action names at most one producer. The interfaces contain no internal actions. Filtering the finite set of components supplies the participant list even when some coordinates have no role in an event.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L120)

```lean
theorem compatible [Fintype I] (f : (I → V) → Y) : FamilyCompatible (family (E := E) f) where
  pairwise i j ne a := by
    rw [family_role, family_role]
    refine ⟨?_, fun h => ((interface i).noInternal a h).elim,
      fun h => ((interface j).noInternal a h).elim⟩
    simp [interface]
    grind
  finite_participation a := by
    classical
    exact ⟨(Finset.univ.filter (fun c => (family f c).role a ≠ .absent)).toList, by simp⟩
```

#### network

The product uses all process and channel coordinates at once. A shared label steps every participant; a coordinate whose signature omits it keeps its old state.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L273)

```lean
noncomputable abbrev network (f : (I → V) → Y) :=
  familyProduct (family (E := E) f) (compatible f)
```

#### network_role

An embedded send synchronizes its process with the FIFO. An extra send enters as an environment input. The FIFO owns both kinds of receive, and only an embedded receive updates a process.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L276)

```lean
/-- Extra sends are environment inputs to the channel. Extra receives still
have an output owner. Every ambient action is observable in this product. -/
theorem network_role (f : (I → V) → Y) (a : Act) :
    (network f).role a = if (producer a).isSome then .output else .input := by
  change familyRole _ _ = _
  cases hp : producer a with
  | some c =>
    have out : ∃ d, (family f d).role a = .output :=
      ⟨c, by simp [family_role, interface, hp]⟩
    simp [familyRole, out]
  | none =>
    have ls : ∃ c, listener a = some c := by
      cases a with
      | init => exact ⟨_, rfl⟩
      | send e m => exact ⟨_, rfl⟩
      | decide | receive => contradiction
    obtain ⟨c, hc⟩ := ls
    have inp : ∃ d, (family f d).role a = .input :=
      ⟨c, by simp [family_role, interface, hp, hc]⟩
    have noOut : ¬ ∃ d, (family f d).role a = .output := by
      rintro ⟨d, hd⟩
      simp [family_role, interface, hp] at hd
      split at hd <;> contradiction
    have noInt : ¬ ∃ d, (family f d).role a = .internal := by
      rintro ⟨d, hd⟩
      exact (interface d).noInternal a (family_role f d ▸ hd)
    simp [familyRole, noOut, noInt, inp]
```

#### merged_step

Read row i of DecisionNetwork.State as process i’s vector and embed each queue element. On a delivery the FIFO and receiver step together. Every merged transition lifts this way, with other coordinates fixed.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L330)

```lean
/-- Each merged step of the timing example is a synchronized family step
on the embedded values. Coordinates outside its interface stay fixed. -/
theorem merged_step {f : (I → V) → Y} {s t a} (st : DecisionNetwork.Step f s a t) :
    (network (E := E) f).step (coordinates s) (embed a) (coordinates t) := by
  refine ⟨?_, fun c => ?_⟩
  · change (network f).role (embed a) ≠ .absent
    rw [network_role]
    split <;> decide
  · cases st with
    | init i v =>
      cases c with
      | inl k =>
        by_cases h : k = i
        · subst k
          simpa [Participates, family, process, embed, interface, producer, listener,
            coordinates, write_row] using (ProcessStep.init (E := E) (f := f) (i := i) (s := fun j => s.entry (i,j)) v)
        · simp [Participates, family, process, embed, interface, producer, listener,
            coordinates, write_row, h, Ne.symm h]
          rfl
      | inr e => rfl
    | send e v own =>
      cases c with
      | inl k =>
        by_cases h : e.val.1 = k
        · subst k
          simpa [Participates, family, process, embed, interface, producer, coordinates,
            DecisionNetwork.State.enqueue] using
            (ProcessStep.send (E := E) (f := f) (s := fun j => s.entry (e.val.1,j)) e rfl v own)
        · simp [Participates, family, process, embed, interface, producer, listener,
            coordinates, DecisionNetwork.State.enqueue, h]
          rfl
      | inr d =>
        by_cases h : d = e
        · subst d
          rw [Participates, ite_eq_right (by simp [family_role, embed, interface, producer, listener])]
          exact ⟨(.send, .inl v), by simp [embed, port], by simp [SerialFIFO.single,
            SerialFIFO.channel, coordinates, DecisionNetwork.State.enqueue]⟩
        · simp [Participates, family, fifo, embed, interface, producer, listener,
            coordinates, DecisionNetwork.State.enqueue, h, Ne.symm h]
          rfl
    | deliver e v tail head =>
      cases c with
      | inl k =>
        by_cases h : k = e.val.2
        · subst k
          simpa [Participates, family, process, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, write_row] using
            (ProcessStep.receive (E := E) (f := f) (s := fun j => s.entry (e.val.2,j)) e rfl v)
        · simp [Participates, family, process, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, write_row, h, Ne.symm h]
          rfl
      | inr d =>
        by_cases h : d = e
        · subst d
          rw [Participates, ite_eq_right (by simp [family_role, embed, interface, producer, listener])]
          exact ⟨(.receive, .inl v), by simp [embed, port],
            rfl, by simp [coordinates, DecisionNetwork.State.receive, head]⟩
        · simp [Participates, family, fifo, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, h, Ne.symm h]
          rfl
    | decide i x full =>
      cases c with
      | inl k =>
        by_cases h : i = k
        · subst k
          simpa [Participates, family, process, embed, interface, producer, coordinates] using
            (ProcessStep.decide (E := E) (f := f) (i := i) (s := fun j => s.entry (i,j)) x full)
        · simp [Participates, family, process, embed, interface, producer, listener, h]
      | inr e => rfl
```

#### sent

Keep the payload of every send on the selected directed edge. Each occurrence contributes one element, even when successive payloads coincide.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L131)

```lean
/-- Strip the port and keep exactly the messages sent or received on this edge. -/
def sent (e : Channel I) : Act → Option (V ⊕ E)
  | .send d m => if d = e then some m else none
  | _ => none
```

#### received

Select receives on that same directed edge using the same message type. The resulting word can be finite even if the original history continues forever.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L136)

```lean
def received (e : Channel I) : Act → Option (V ⊕ E)
  | .receive d m => if d = e then some m else none
  | _ => none
```

#### boundary

If the last process event is a decision, search the preceding list for an initialization of that process. For an edge, retain message values in order and require the receive list to prefix the send list.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L140)

```lean
/-- A test at a finite boundary. For a process only a final decision needs a
new witness. At a channel the ordered receive list must prefix the send list. -/
def boundary : Component I → List Act → Prop
  | .inl i, xs => ∀ h y, xs = h ++ [.decide i y] → ∃ v, Action.init i v ∈ h
  | .inr e, xs => xs.filterMap (received e) <+: xs.filterMap (sent e)
```

#### property

Acceptance requires the local alphabet and a successful boundary test on every finite prefix. A matched pair of complete lists alone could hide a receive that preceded its send.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L146)

```lean
def property (c : Component I) : TraceProperty Act where
  sig := interface c
  accepts w := w.Over (interface c).external ∧ ∀ xs, Word.ofList xs ≤ w → boundary c xs
  accepts_over := And.left
```

#### property_isSafety

The empty observation passes. Every finite prefix of a prefix is still a prefix of the original word. At a chain limit any proposed finite test fits inside one stage, where it has already passed.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L151)

```lean
/-- Every finite prefix checked at a limit already lies in one chain member.
This includes the case where the observable chain eventually stops growing. -/
theorem property_isSafety (c : Component I) : (property (V := V) (E := E) (Y := Y) c).IsSafety where
  nonempty := by
    refine ⟨Word.ofList [], (Word.over_ofList_iff ..).2 (by simp), fun xs pre => ?_⟩
    have hx := (Word.ofList_le_ofList_iff ..).1 pre
    obtain rfl : xs = [] := by simpa using hx
    cases c <;> simp [boundary]
  prefixClosed := fun ⟨over, cuts⟩ pre =>
    ⟨Word.over_of_prefix pre over, fun xs h => cuts xs (h.trans pre)⟩
  limitClosed xs inc accepted w limit := by
    constructor
    · intro i a hit
      obtain ⟨n, hn⟩ := (Word.get?_iff_of_isLUB inc limit i a).1 hit
      exact (accepted n).1 i a hn
    · intro h pre
      obtain ⟨n, hn⟩ := Word.exists_stage_of_ofList_le_isLUB inc limit pre
      exact (accepted n).2 h hn
```

#### own_slot_origin

From a filled own slot at the end of a fragment, either the slot was filled at its start or an initialization occurs in the fragment. An incoming edge comes from a distinct process and writes another slot.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L181)

```lean
/-- Read a finite execution backwards from a filled own slot. A receive can
overwrite a different slot, while sends and decisions leave the vector alone. -/
theorem own_slot_origin {f : (I → V) → Y} {i s t xs}
    (run : Execution (process (E := E) f i) s xs t) (filled : t i ≠ none) :
    s i ≠ none ∨ ∃ v, Action.init i v ∈ xs := by
  induction run with
  | nil => exact Or.inl filled
  | @cons s t u a xs step _ ih =>
    rcases ih filled with prev | ⟨v, mem⟩
    · cases step with
      | init v => exact Or.inr ⟨v, List.mem_cons_self⟩
      | receive e dst v =>
        have ne : i ≠ e.val.1 := dst ▸ Ne.symm e.property
        exact Or.inl (by simpa [Function.update_of_ne ne] using prev)
      | send | decide => exact Or.inl prev
    · exact Or.inr ⟨v, List.mem_cons_of_mem _ mem⟩
```

#### process_boundary

Split off the final decision. Its guard requires the own slot to be filled in the preceding state. At the initial state the slot was empty, so the earlier fragment contains the required initialization.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L198)

```lean
theorem process_boundary {f : (I → V) → Y} {i s t xs}
    (start : (process (E := E) f i).initial s) (run : Execution (process (E := E) f i) s xs t) :
    boundary (.inl i) xs := by
  intro h y eq
  subst xs
  obtain ⟨u, before, after⟩ := split_execution run
  cases after with
  | cons step _ =>
    cases step with
    | decide x full =>
      exact (own_slot_origin before (by simp [full])).resolve_left (by simp [show s = _ from start])
```

#### queue_balance

For a fragment h from queue q to queue t, q ++ sent(h) = received(h) ++ t. Induction moves the sent value to the tail or the received head to the other side of the equation. With q empty, t witnesses list prefix.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L210)

```lean
/-- Conservation for an arbitrary fragment, including the queue at each end.
This equation records the exact sequence of labels with duplicates. -/
theorem queue_balance {e : Channel I} {s t xs}
    (run : Execution (fifo (V := V) (E := E) (Y := Y) e) s xs t) :
    s ++ xs.filterMap (sent e) = xs.filterMap (received e) ++ t := by
  induction run with
  | nil => simp
  | @cons s u t a xs step _ ih =>
    obtain ⟨p, hit, st⟩ := step
    cases a with
    | init | decide => simp [port] at hit
    | send d m =>
      by_cases eq : d = e
      · obtain rfl : p = _ := (by simpa [port, eq] using hit.symm : p = (.send, m))
        change u = s ++ [m] at st
        simpa [List.filterMap_cons, sent, received, eq, st, List.append_assoc] using ih
      · simp [port, eq] at hit
    | receive d m =>
      by_cases eq : d = e
      · obtain rfl : p = _ := (by simpa [port, eq] using hit.symm : p = (.receive, m))
        have head : s = m :: u := st.2
        simp [List.filterMap_cons, sent, received, eq, head, ih]
      · simp [port, eq] at hit
```

#### interface_matches

For every label, the property and its component give the same input and output roles. This equality includes extra messages on the channel interface.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L234)

```lean
theorem interface_matches (f : (I → V) → Y) (c : Component I) :
    (property c).sig.Matches (family (E := E) f c) := by
  rw [ExternalSignature.Matches, family_role]
  exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
```

#### local_satisfies

All steps of a local execution are visible. Split off its chosen finite prefix and apply the process or FIFO induction there. Safety extends these finite checks to every ordinary local trace.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L239)

```lean
/-- Local ordinary satisfaction from finite transition induction and safety. -/
theorem local_satisfies (f : (I → V) → Y) (c : Component I) :
    (property c).Satisfies (family (E := E) f c) := by
  refine ⟨interface_matches f c, (TraceProperty.finiteTrace_iff_all_traces (property_isSafety c) _).1 ?_⟩
  rintro _ ⟨s, t, xs, start, run, rfl⟩
  have visible : ∀ a ∈ xs, external (family f c) a = true := by
    clear start
    induction run with
    | nil => simp
    | cons step _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · have ha := (family f c).step_labeled step
        rw [family_role] at ha
        have ni := (interface c).noInternal b
        unfold external
        rw [family_role]
        cases hr : (interface c).role b <;> simp_all
      · exact ih b mem
  rw [trace, List.filter_eq_self.mpr visible]
  refine ⟨(Word.over_ofList_iff ..).2 ?_, fun h pre => ?_⟩
  · change ∀ a ∈ xs, (property c).sig.external a = true
    rw [(interface_matches f c).external_eq]
    exact visible
  · obtain ⟨rest, eq⟩ := (Word.ofList_le_ofList_iff ..).1 pre
    obtain ⟨u, left, _⟩ := split_execution (eq ▸ run)
    cases c with
    | inl i => exact process_boundary start left
    | inr e =>
      change s = [] at start
      exact ⟨u, by simpa [start] using (queue_balance left).symm⟩
```

#### satisfies_product

Start with a trace of the composition. Its projection is a trace of each component by Theorem 8.1. Each local guarantee therefore applies to the corresponding subsequence.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyComposition.lean#L129)

```lean
/-- Lynch, Theorem 8.10, all-traces clause, by trace projection (Theorem 8.1). -/
theorem satisfies_product (h : FamilyCompatible A) (sat : ∀ i, (P i).Satisfies (A i)) :
    (product P (ExternalSignature.familyCompatible_of_matches h (fun i => (sat i).1))).Satisfies
      (familyProduct A h) := by
  refine ⟨ExternalSignature.product_matches h (fun i => (sat i).1), ?_⟩
  intro w hw
  have over : w.Over (external (familyProduct A h)) := by
    obtain ⟨r, _, rfl⟩ := hw
    exact r.actions.over_filter _
  apply (product_accepts_iff_of_over h (fun i => (sat i).1) over).2
  exact fun i => (sat i).2 _ (family_trace_projection h hw i)
```

#### product_satisfies

Supply the compatible family and the proved local satisfaction theorems to the ordinary product clause. Each component now accepts its own projection of the same composite trace.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L400)

```lean
/-- Example 8.5.4 uses the ordinary clause of Theorem 8.10. -/
theorem product_satisfies (f : (I → V) → Y) :
    (TraceProperty.product property (ExternalSignature.familyCompatible_of_matches
      (compatible (E := E) f) (interface_matches f))).Satisfies (network f) :=
  TraceProperty.satisfies_product (compatible f) (local_satisfies f)
```

#### projected_boundary

Filtering preserves the prefix order. A finite piece of the composite history therefore supplies a prefix to which the local boundary test applies, even if the complete local observation is finite.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L406)

```lean
/-- Filtering a finite global prefix gives a prefix of that component's word,
even when an infinite global word has a finite projection. -/
theorem projected_boundary {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    (c : Component I) {xs : List Act} (pre : Word.ofList xs ≤ w) :
    boundary c (xs.filter (interface c).external) := by
  have accepted := ((product_satisfies f).2 w tr).2 c
  apply accepted.2
  change Word.ofList (xs.filter (interface c).external) ≤ w.filter (interface c).external
  simpa only [Word.filter_ofList] using
    (show (Word.ofList xs).filter (interface c).external ≤ w.filter (interface c).external from
      Word.filterMap_mono _ pre)
```

#### decision_precedence

Cut immediately after position k and keep its final decision in the process projection. The initialization occurs in the filtered part strictly before k. Its membership gives an index j < k in the original word.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L418)

```lean
/-- Index the decision and its witness in the *unfiltered* observation. -/
theorem decision_precedence {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    (i : I) (k : Nat) (y : Y) (hit : w.get? k = some (.decide i y)) :
    ∃ j < k, ∃ v, w.get? j = some (.init i v) := by
  let xs := w.finiteCut (k+1)
  have cut := w.isLUB_finiteCuts.1 (Set.mem_range_self (k+1))
  have hk : xs[k]? = some (.decide i y) := by simpa [xs, Word.get?_finiteCut] using hit
  obtain ⟨lt, atK⟩ := List.getElem?_eq_some_iff.mp hk
  have pre := (Word.ofList_le_ofList_iff (xs.take (k+1)) xs).2 (List.take_prefix ..)
  have test := projected_boundary tr (.inl i) (pre.trans cut)
  have last : (xs.take (k+1)).filter (interface (.inl i)).external =
      (xs.take k).filter (interface (.inl i)).external ++ [.decide i y] := by
    simp [List.take_succ_eq_append_getElem lt, atK, interface, ExternalSignature.external, producer]
  obtain ⟨v, hv⟩ := test _ y last
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_filter.1 hv).1
  have bound := (List.getElem?_eq_some_iff.mp hj).1
  have before : j < k := lt_of_lt_of_le bound (List.length_take_le ..)
  exact ⟨j, before, v, cut (show xs[j]? = _ from (List.getElem?_take_of_lt before).symm.trans hj)⟩
```

#### decision_at_prefix

A finite prefix containing position k contains every j < k. At the witness position it agrees with the complete word on the process and input value.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L437)

```lean
/-- The same witness is present within any finite prefix containing the decision. -/
theorem decision_at_prefix {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    {xs : List Act} (pre : Word.ofList xs ≤ w) (i : I) (k : Nat) (y : Y)
    (hit : xs[k]? = some (.decide i y)) : ∃ j < k, ∃ v, xs[j]? = some (.init i v) := by
  obtain ⟨j, before, v, init⟩ := decision_precedence tr i k y (pre hit)
  have bound : j < xs.length := before.trans (List.getElem?_eq_some_iff.mp hit).1
  have present := List.getElem?_eq_getElem bound
  exact ⟨j, before, v, present.trans ((pre present).symm.trans init)⟩
```

#### fifo_at_prefix

The channel filter retains both ports for every message on this edge. Removing that redundant filter gives the receive and send lists of the actual global prefix, including repeated values.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L456)

```lean
/-- At every finite global boundary the two lists are taken from that very
prefix. Later sends cannot account for messages already received. -/
theorem fifo_at_prefix {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    (e : Channel I) {xs : List Act} (pre : Word.ofList xs ≤ w) :
    xs.filterMap (received e) <+: xs.filterMap (sent e) := by
  have test := projected_boundary tr (.inr e) pre
  simp only [boundary] at test
  rw [message_filter, message_filter] at test
  · exact test
  · intro a h
    cases a with
    | send d m =>
      obtain rfl : d = e := by simpa [sent] using h
      cases m <;> simp [interface, ExternalSignature.external, producer, listener]
    | _ => simp [sent] at h
  · intro a h
    cases a with
    | receive d m =>
      obtain rfl : d = e := by simpa [received] using h
      cases m <;> simp [interface, ExternalSignature.external, producer, listener]
    | _ => simp [received] at h
```

#### IsPrefix

An extension keeps the letter at each occupied position of the shorter word. This definition also lets a word extend itself.

[Lean source](../DistributedAlgorithms/IOA/TracePropertyPrefix.lean#L7)

```lean
/-- A prefix agrees with the longer word at every position it occupies. -/
def IsPrefix (u w : Word α) : Prop := ∀ ⦃i a⦄, u.get? i = some a → w.get? i = some a
```

#### fifo_complete

The complete send word bounds the received projection of every finite cut. Their least upper bound is the complete receive word, including when infinitely many global actions leave only finitely many edge events.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L478)

```lean
/-- The projected receive word is the least upper bound of the projected
finite cuts. Every one is bounded by the same complete send word. -/
theorem fifo_complete {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w)
    (e : Channel I) : w.filterMap (received e) ≤ w.filterMap (sent e) := by
  apply (Word.isLUB_filterMap (received e) w.finiteCut_mono w.isLUB_finiteCuts).2
  rintro _ ⟨n, rfl⟩
  have pre := w.isLUB_finiteCuts.1 (Set.mem_range_self n)
  have lists := (Word.ofList_le_ofList_iff ..).2 (fifo_at_prefix tr e pre)
  exact (by simpa only [Word.filterMap_ofList] using lists :
    (Word.ofList (w.finiteCut n)).filterMap (received e) ≤
      (Word.ofList (w.finiteCut n)).filterMap (sent e)).trans (Word.filterMap_mono _ pre)
```

#### trace_safety

Every decision position has an earlier initialization of its own process. For every edge the receive list prefixes the send list at every finite cut, and the complete receive word prefixes the complete send word in the positional order.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L490)

```lean
/-- Example 8.5.4, stated on the actual positions and message subsequences of
an ordinary product trace. An infinite left prefix agrees everywhere. -/
theorem trace_safety {f : (I → V) → Y} {w : Word Act} (tr : IsTrace (network f) w) :
    (∀ i k y, w.get? k = some (.decide i y) → ∃ j < k, ∃ v, w.get? j = some (.init i v)) ∧
    (∀ e xs, Word.ofList xs ≤ w → xs.filterMap (received e) <+: xs.filterMap (sent e)) ∧
    (∀ e, Word.IsPrefix (w.filterMap (received e)) (w.filterMap (sent e))) :=
  ⟨decision_precedence tr, fun e _ => fifo_at_prefix tr e, fifo_complete tr⟩
```

<a id="ioa-fifo-executions"></a>

## §§8.1, 8.3 · Examples 8.1.3 and 8.3.1 · Executions of a single FIFO · Which of the three FIFO executions are fair?

Compare the queue after the last event of each finite path. On the infinite path, pick any boundary after the first send and check both the enabled task and the event that actually occurs.

#### single

C uses send for input and receive for output. Its signature contains no pass, so its execution can match a handoff by staying in place.

[Lean source](../DistributedAlgorithms/IOA/SerialFIFO.lean#L37)

```lean
abbrev single (M : Type) := channel M send receive (by decide)
```

#### Message

The constructors one and two distinguish the two messages that cross the fixed directed link.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L12)

```lean
/-- The two distinct message symbols 1 and 2. -/
inductive Message where
  | one | two
  deriving DecidableEq
```

#### receiveTask

One task owns both receive outputs. Sends are inputs and can occur while a receive is enabled.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L19)

```lean
/-- The single locally controlled task contains every receive on this link. -/
def receiveTask : TaskPartition (single Message) where
  Task := Unit
  member _ a := a.1 = receive
  nonempty _ := ⟨(receive, one), rfl⟩
  covers := by
    rintro ⟨p, m⟩
    cases p <;> simp [LocallyControlled, single, SerialFIFO.channel]
  disjoint := fun _ _ => Subsingleton.elim _ _
```

#### enabled_iff

A receive step requires the old queue to consist of its message followed by its poststate. Every nonempty queue supplies both witnesses.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L29)

```lean
/-- A task witness supplies a matching head. Conversely any head can be received. -/
theorem enabled_iff (q : List Message) : receiveTask.Enabled () q ↔ q ≠ [] := by
  constructor
  · rintro ⟨⟨p, m⟩, t, (rfl : p = receive), step⟩ rfl
    cases (show [] = m :: t from step.2)
  · intro pending
    cases q with
    | nil => exact (pending rfl).elim
    | cons m t => exact ⟨(receive, m), t, rfl, rfl, rfl⟩
```

#### IsExecution

The path starts in an initial state, and every recorded event takes a legal step from its boundary state to its stated poststate.

[Lean source](../DistributedAlgorithms/IOA/ExecutionPath.lean#L25)

```lean
def IsExecution (r : Path S Act) (A : Automaton S Act) : Prop :=
  A.initial r.start ∧ r.Legal A
```

#### drained

From the empty queue, send 1 leaves [1], receive 1 leaves [], send 2 leaves [2], and receive 2 leaves [].

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L39)

```lean
/-- Send 1, receive 1, send 2, receive 2, recording each resulting queue. -/
def drained : Path (List Message) (Port × Message) :=
  Path.ofList [] [((send, one), [one]), ((receive, one), []),
                  ((send, two), [two]), ((receive, two), [])]
```

#### drained_execution

The start is empty. Each send appends its label and each receive removes exactly the head. The word ends after the second receive.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L48)

```lean
theorem drained_execution : drained.IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro n a t hit
  rcases n with _ | _ | _ | _ | n <;> cases hit <;> repeat constructor
```

#### pending

The first three events have the same labels and poststates as the four-event run. Its final queue is [2].

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L44)

```lean
/-- The same execution stopped just after the send of 2. -/
def pending : Path (List Message) (Port × Message) :=
  Path.ofList [] [((send, one), [one]), ((receive, one), []), ((send, two), [two])]
```

#### pending_execution

The prefix starts empty, and each of its three steps follows the FIFO rules. A legal finite execution may end with a receive enabled.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L53)

```lean
theorem pending_execution : pending.IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro n a t hit
  rcases n with _ | _ | _ | n <;> cases hit <;> repeat constructor
```

#### sends

Event n sends 1 and records a queue of n + 1 copies. The stream has an event at every natural-number index.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L58)

```lean
/-- At position n a send of 1 leaves n+1 copies in the queue. -/
def sends : Path (List Message) (Port × Message) :=
  ⟨[], Word.ofStream fun n => ((send, one), List.replicate (n+1) one)⟩
```

#### sends_stateAt

Before event n the queue contains exactly n copies of 1. Boundary zero uses the initial queue and each later boundary uses the preceding poststate.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L62)

```lean
theorem sends_stateAt (n : Nat) : sends.stateAt n = List.replicate n one := by
  cases n <;> rfl
```

#### sends_execution

At any index n, appending one more 1 to n copies gives the recorded poststate of n + 1 copies. This verifies the transition at every index.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L65)

```lean
theorem sends_execution : sends.IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro n a t hit
  cases hit
  change List.replicate (n+1) one = sends.stateAt n ++ [one]
  rw [sends_stateAt, List.replicate_succ']
```

#### Fair

For each task, its actions must occur arbitrarily late or the path must visit states disabling that task arbitrarily late. After the last event the state stays fixed.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L20)

```lean
/-- On the clock of this path, each task acts unboundedly often or is disabled
unboundedly often. After a finite word ends, `stateAt` repeats the terminal state. -/
def Fair : Prop :=
  ∀ c, UnboundedlyOften (r.TaskOccurs P c) ∨ UnboundedlyOften (fun n => ¬ P.Enabled c (r.stateAt n))
```

#### fair_iff_of_finite

A finite path is fair exactly when its final state disables every task.

[Lean source](../DistributedAlgorithms/IOA/FairProjection.lean#L33)

```lean
/-- Finite fairness is exactly disablement of every task at the final state. -/
theorem fair_iff_of_finite {xs : List (Act × S)} (finite : r.events = Word.ofList xs) :
    r.Fair P ↔ ∀ c, ¬ P.Enabled c (r.stateAt xs.length) := by
  have stop : r.events.get? xs.length = none := by simp [finite, Word.ofList]
  constructor
  · intro fair c
    rcases fair c with acts | disabled
    · obtain ⟨m, le, a, t, he, _⟩ := acts xs.length
      rw [r.events.none_of_le stop le] at he
      contradiction
    · obtain ⟨m, le, off⟩ := disabled xs.length
      rwa [r.stateAt_of_end stop le] at off
  · intro terminal c
    right
    intro n
    refine ⟨max n xs.length, Nat.le_max_left .., ?_⟩
    change ¬ P.Enabled c (r.stateAt (max n xs.length))
    rw [r.stateAt_of_end stop (Nat.le_max_right n xs.length)]
    exact terminal c
```

#### drained_fair

At boundary 4 there is no head to receive. The finite fairness criterion holds for the only task.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L72)

```lean
/-- At the fourth boundary the queue is empty, disabling the sole task. -/
theorem drained_fair : drained.Fair receiveTask := by
  apply (drained.fair_iff_of_finite receiveTask rfl).2
  intro () enabled
  exact (enabled_iff _).1 enabled rfl
```

#### pending_unfair

At boundary 3 a receive of 2 can still take a step to the empty queue. Fairness of this finite path would require the receive task to be disabled there.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L78)

```lean
/-- At the third boundary the head 2 still enables a receive. -/
theorem pending_unfair : ¬ pending.Fair receiveTask := by
  intro fair
  have disabled := (pending.fair_iff_of_finite receiveTask rfl).1 fair ()
  exact disabled ((enabled_iff _).2 (by decide))
```

#### sends_enabled

At boundary n + 1 the queue has a head for every n. Receiving 1 could therefore take a step at any of these boundaries.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L84)

```lean
theorem sends_enabled (n : Nat) : receiveTask.Enabled () (sends.stateAt (n+1)) := by
  rw [enabled_iff, sends_stateAt, List.replicate_succ]
  exact List.cons_ne_nil _ _
```

#### sends_no_receive

Every event uses the send port. Membership in the task would require that same event to use the receive port.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L88)

```lean
theorem sends_no_receive (n : Nat) : ¬ sends.TaskOccurs receiveTask () n := by
  rintro ⟨a, t, hit, member⟩
  cases hit
  cases (show send = receive from member)
```

#### sends_unfair

No index witnesses a receive. From boundary 1 onward no boundary witnesses a disabled task. Thus neither alternative of path fairness holds.

[Lean source](../DistributedAlgorithms/IOA/FIFOExecutions.lean#L93)

```lean
/-- No task occurrence witnesses horizon zero, and no disabled boundary
witnesses horizon one. Both alternatives in path fairness therefore fail. -/
theorem sends_unfair : ¬ sends.Fair receiveTask := by
  intro fair
  rcases fair () with occurs | disabled
  · obtain ⟨n, _, hit⟩ := occurs 0
    exact sends_no_receive n hit
  · obtain ⟨n, hn, off⟩ := disabled 1
    cases n with
    | zero => cases hn
    | succ k => exact off (sends_enabled k)
```

<a id="ioa-two-process-addition"></a>

## §8.2.1 · Example 8.2.1 · Adding stored values · Why does P1 decide 5 and P2 decide 2?

Read each vector in source order (P1, P2). A dash marks an absent entry. Each row gives the state after the named event.

| Event | P1 vector | P2 vector | P1 → P2 | P2 → P1 |
| --- | --- | --- | --- | --- |
| Initial state | (–, –) | (–, –) | [] | [] |
| P1 initializes 2 | (2, –) | (–, –) | [] | [] |
| P2 initializes 1 | (2, –) | (–, 1) | [] | [] |
| P1 sends 2 to P2 | (2, –) | (–, 1) | [2] | [] |
| P2 receives 2 | (2, –) | (2, 1) | [] | [] |
| P2 sends 1 to P1 | (2, –) | (2, 1) | [] | [1] |
| P1 receives 1 | (2, 1) | (2, 1) | [] | [] |
| P1 initializes 4 | (4, 1) | (2, 1) | [] | [] |
| P2 initializes 0 | (4, 1) | (2, 0) | [] | [] |
| P1 decides 5 | (4, 1) | (2, 0) | [] | [] |
| P2 decides 2 | (4, 1) | (2, 0) | [] | [] |

Lynch, Distributed Algorithms, Example 8.2.1, pp. 209–210.

#### message

Every natural number has one message label. The inverse map recovers its value, and the empty summand contributes no other messages.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L14)

```lean
/-- In the product alphabet the extra summand is empty. -/
def message : Nat ≃ Nat ⊕ Empty := (Equiv.sumEmpty Nat Empty).symm
```

#### addition

Evaluate the vector at P1 and P2 and add the two entries. The process rule supplies this vector from the deciding process’s own storage.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L18)

```lean
def addition (x : Bool → Nat) := x p₁ + x p₂
```

#### system

The two Boolean indices name P1 and P2. Each ordered pair of distinct indices has its own FIFO.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L19)

```lean
noncomputable abbrev system := network (E := Empty) addition
```

#### history

P1 sends 2 and P2 receives it. Then P2 sends 1 and P1 receives it. The later inputs 4 and 0 arrive after both deliveries.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L22)

```lean
/-- Both messages are received before either process replaces its own input. -/
def history : List Label :=
  [.init p₁ 2, .init p₂ 1, .send forward (message 2), .receive forward (message 2),
   .send backward (message 1), .receive backward (message 1), .init p₁ 4, .init p₂ 0,
   .decide p₁ 5, .decide p₂ 2]
```

#### visible_history

Every label has an input or output role in the product. Filtering an arbitrary schedule for external actions preserves the whole list.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L28)

```lean
/-- Filtering the product schedule keeps every shared send and receive. -/
theorem visible_history (xs : List Label) : trace system xs = xs := by
  apply List.filter_eq_self.mpr
  intro a _
  cases hp : producer a <;> simp [external, network_role, hp]
```

#### exchanged

Each receive removes the sole message on its edge and writes it into the receiver’s slot for the sender. The final two inputs overwrite only the diagonal entries.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L34)

```lean
/-- Apply the eight updates before the two read-only decisions. -/
def exchanged : DecisionNetwork.State Bool Nat := Id.run do
  let s := DecisionNetwork.empty Bool Nat
  let s := (s.write (p₁, p₁) 2).write (p₂, p₂) 1
  let s := (s.enqueue forward 2).receive forward 2 []
  let s := (s.enqueue backward 1).receive backward 1 []
  return (s.write (p₁, p₁) 4).write (p₂, p₂) 0
```

#### merged_step

Read row i of DecisionNetwork.State as process i’s vector and embed each queue element. On a delivery the FIFO and receiver step together. Every merged transition lifts this way, with other coordinates fixed.

[Lean source](../DistributedAlgorithms/IOA/ProcessChannelSafety.lean#L330)

```lean
/-- Each merged step of the timing example is a synchronized family step
on the embedded values. Coordinates outside its interface stay fixed. -/
theorem merged_step {f : (I → V) → Y} {s t a} (st : DecisionNetwork.Step f s a t) :
    (network (E := E) f).step (coordinates s) (embed a) (coordinates t) := by
  refine ⟨?_, fun c => ?_⟩
  · change (network f).role (embed a) ≠ .absent
    rw [network_role]
    split <;> decide
  · cases st with
    | init i v =>
      cases c with
      | inl k =>
        by_cases h : k = i
        · subst k
          simpa [Participates, family, process, embed, interface, producer, listener,
            coordinates, write_row] using (ProcessStep.init (E := E) (f := f) (i := i) (s := fun j => s.entry (i,j)) v)
        · simp [Participates, family, process, embed, interface, producer, listener,
            coordinates, write_row, h, Ne.symm h]
          rfl
      | inr e => rfl
    | send e v own =>
      cases c with
      | inl k =>
        by_cases h : e.val.1 = k
        · subst k
          simpa [Participates, family, process, embed, interface, producer, coordinates,
            DecisionNetwork.State.enqueue] using
            (ProcessStep.send (E := E) (f := f) (s := fun j => s.entry (e.val.1,j)) e rfl v own)
        · simp [Participates, family, process, embed, interface, producer, listener,
            coordinates, DecisionNetwork.State.enqueue, h]
          rfl
      | inr d =>
        by_cases h : d = e
        · subst d
          rw [Participates, ite_eq_right (by simp [family_role, embed, interface, producer, listener])]
          exact ⟨(.send, .inl v), by simp [embed, port], by simp [SerialFIFO.single,
            SerialFIFO.channel, coordinates, DecisionNetwork.State.enqueue]⟩
        · simp [Participates, family, fifo, embed, interface, producer, listener,
            coordinates, DecisionNetwork.State.enqueue, h, Ne.symm h]
          rfl
    | deliver e v tail head =>
      cases c with
      | inl k =>
        by_cases h : k = e.val.2
        · subst k
          simpa [Participates, family, process, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, write_row] using
            (ProcessStep.receive (E := E) (f := f) (s := fun j => s.entry (e.val.2,j)) e rfl v)
        · simp [Participates, family, process, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, write_row, h, Ne.symm h]
          rfl
      | inr d =>
        by_cases h : d = e
        · subst d
          rw [Participates, ite_eq_right (by simp [family_role, embed, interface, producer, listener])]
          exact ⟨(.receive, .inl v), by simp [embed, port],
            rfl, by simp [coordinates, DecisionNetwork.State.receive, head]⟩
        · simp [Participates, family, fifo, embed, interface, producer, listener, coordinates,
            DecisionNetwork.State.receive, h, Ne.symm h]
          rfl
    | decide i x full =>
      cases c with
      | inl k =>
        by_cases h : i = k
        · subst k
          simpa [Participates, family, process, embed, interface, producer, coordinates] using
            (ProcessStep.decide (E := E) (f := f) (i := i) (s := fun j => s.entry (i,j)) x full)
        · simp [Participates, family, process, embed, interface, producer, listener, h]
      | inr e => rfl
```

#### initialized_execution

Start with all entries absent and both FIFOs empty. Lift each legal update into the product. At the decisions the complete-row witnesses supply 4 + 1 at P1 and 2 + 0 at P2.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L42)

```lean
/-- Each shared label takes one synchronized product step. The send and FIFO
guards and both complete decision vectors are discharged at their actual states. -/
theorem initialized_execution :
    InitialExecution system (coordinates (DecisionNetwork.empty Bool Nat)) history
      (coordinates exchanged) := by
  refine ⟨empty_initial addition, ?_⟩
  refine Execution.cons (merged_step (.init p₁ 2)) ?_
  refine Execution.cons (merged_step (.init p₂ 1)) ?_
  refine Execution.cons (merged_step (.send forward 2 rfl)) ?_
  refine Execution.cons (merged_step (.deliver forward 2 [] rfl)) ?_
  refine Execution.cons (merged_step (.send backward 1 rfl)) ?_
  refine Execution.cons (merged_step (.deliver backward 1 [] rfl)) ?_
  refine Execution.cons (merged_step (.init p₁ 4)) ?_
  refine Execution.cons (merged_step (.init p₂ 0)) ?_
  refine Execution.cons (merged_step (.decide p₁ (fun j => if j then 1 else 4)
    (by intro j; cases j <;> rfl))) ?_
  refine Execution.cons (merged_step (.decide p₂ (fun j => if j then 0 else 2)
    (by intro j; cases j <;> rfl))) (.nil _)
```

#### step_unique

A nonparticipant keeps its state. For a participating process the label fixes the row update. For a participating FIFO the port fixes the append or the tail of the matching head.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L71)

```lean
/-- Product determinacy for a given label follows coordinate by coordinate.
A channel either appends the message or removes the uniquely matching head. -/
theorem step_unique {s t u : ProductState} {a} (ht : system.step s a t)
    (hu : system.step s a u) : t = u := by
  funext c
  have left := ht.2 c
  have right := hu.2 c
  unfold Participates at left right
  split at left
  · rename_i absent
    rw [ite_eq_left absent] at right
    exact left.trans right.symm
  · rename_i present
    rw [ite_eq_right present] at right
    cases c with
    | inl i => exact (process_update left).trans (process_update right).symm
    | inr e =>
      obtain ⟨p, hp, st⟩ := left
      obtain ⟨q, hq, su⟩ := right
      obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
      obtain ⟨port, m⟩ := p
      cases port <;> first
        | exact st.trans su.symm
        | exact (List.cons.inj (st.2.symm.trans su.2)).2
```

#### endpoint_unique

Initialization fixes every coordinate in both runs. At each label the two successors agree, so induction reaches equal endpoints.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L96)

```lean
/-- Product initialization fixes every coordinate, and determinacy propagates
along the entire action list. -/
theorem endpoint_unique {s s' t u : ProductState} {xs}
    (left : InitialExecution system s xs t) (right : InitialExecution system s' xs u) :
    t = u := by
  have start : s = s' := by
    funext c
    cases c with
    | inl i => exact (left.1 (.inl i)).trans (right.1 (.inl i)).symm
    | inr e => exact (left.1 (.inr e)).trans (right.1 (.inr e)).symm
  subst s'
  obtain ⟨init, run⟩ := left
  obtain ⟨init', other⟩ := right
  clear init init'
  induction run generalizing u with
  | nil => cases other; rfl
  | cons st _ ih =>
    cases other with
    | cons st' tail =>
      cases step_unique st st'
      exact ih tail
```

#### finalContents

Read each row in source order P1, P2. P1 holds (4, 1), P2 holds (2, 0), and each directed FIFO holds the empty list.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L118)

```lean
/-- The four stored entries, in source order, and the contents of both FIFOs. -/
def finalContents (t : ProductState) : Prop :=
  t (.inl p₁) p₁ = some 4 ∧ t (.inl p₁) p₂ = some 1 ∧
  t (.inl p₂) p₁ = some 2 ∧ t (.inl p₂) p₂ = some 0 ∧
  t (.inr forward) = [] ∧ t (.inr backward) = []
```

#### addition_trace

The checked run witnesses existence. Any initialized run producing this trace has the same action list, so its endpoint equals the witness endpoint in all six coordinates.

[Lean source](../DistributedAlgorithms/IOA/TwoProcessAddition.lean#L124)

```lean
/-- The visible word occurs, and every initialized execution producing it has
the same stored values and empty queues. -/
theorem addition_trace : FiniteTrace system history ∧
    ∀ {s xs t}, InitialExecution system s xs t → trace system xs = history → finalContents t := by
  refine ⟨⟨_, _, history, initialized_execution.1, initialized_execution.2, visible_history _⟩, ?_⟩
  intro s xs t run obs
  rw [visible_history] at obs
  subst xs
  rw [endpoint_unique run initialized_execution]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
```

<a id="ioa-clock-request-fairness"></a>

## §8.3 · Example 8.3.2 · Fairness of a clock with requests · Why can ticking forever leave a task waiting?

Follow the pending flag across the request and the reply. Internal ticks advance the reading even when the visible history has only one input.

| Execution | Event sequence | Visible word | Fair? |
| --- | --- | --- | --- |
| (a) | tick, tick, … | [] | Yes |
| (b) | tick, tick, tick | [] | No |
| (c) | tick, tick, request, tick, tick, clock(4), tick, tick, … | [request, clock(4)] | Yes |
| (d) | tick, tick, request, tick, tick, … | [request] | No |

Lynch, Distributed Algorithms, Example 8.3.2, printed pp. 213–214.

#### system

The initial state is (0, false). A request sets the flag. A tick advances the counter by one. A clock output must carry the current counter while the flag is set, and its step clears the flag.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L12)

```lean
/-- A request sets the flag even if a previous request is still pending. -/
def system : Automaton State Action where
  role
    | .request => .input
    | .tick => .internal
    | .clock _ => .output
  initial s := s = (0, false)
  step s a t := match a with
    | .request => t = (s.1, true)
    | .tick => t = (s.1 + 1, s.2)
    | .clock v => s.2 = true ∧ v = s.1 ∧ t = (s.1, false)
  initialized := ⟨_, rfl⟩
  step_labeled := by intro s a t _; cases a <;> intro absent <;> cases absent
  input_enabled := by
    intro s a input
    cases a with
    | request => exact ⟨_, rfl⟩
    | tick | clock => contradiction
```

#### tasks

The internal tick forms one task. Every clock(v) belongs to the other task, for every natural number v. The environment supplies requests.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L38)

```lean
/-- The value carried by a clock output has no bearing on its task membership. -/
def tasks : TaskPartition system where
  Task := Task
  member c a := match a with
    | .request => False
    | .tick => c = .ticks
    | .clock _ => c = .replies
  nonempty c := by
    cases c with
    | ticks => exact ⟨.tick, rfl⟩
    | replies => exact ⟨.clock 0, rfl⟩
  covers := by
    intro a
    cases a <;> simp [LocallyControlled, system]
  disjoint := by
    intro c d a hc hd
    cases a <;> first | contradiction | exact hc.trans hd.symm
```

#### tick_enabled

From (v, p) a tick always reaches (v + 1, p). This witnesses enabledness even at the last boundary of a finite execution.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L56)

```lean
theorem tick_enabled (s : State) : tasks.Enabled .ticks s :=
  ⟨.tick, (s.1 + 1, s.2), rfl, rfl⟩
```

#### reply_enabled_iff

When a request is pending, the label clock(v) at counter v witnesses enabledness of the reply task. Conversely, any step in that task requires the flag to be true.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L59)

```lean
theorem reply_enabled_iff (s : State) : tasks.Enabled .replies s ↔ s.2 = true := by
  constructor
  · rintro ⟨a, t, member, step⟩
    cases a <;> first | contradiction | exact step.1
  · intro pending
    exact ⟨.clock s.1, (s.1, false), rfl, pending, rfl, rfl⟩
```

#### ticking

Starting at (v, p), event n has label tick and poststate (v + n + 1, p). The stream supplies an event at every index.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L66)

```lean
/-- Ticking from any boundary preserves its flag throughout the infinite suffix. -/
def ticking (s : State) : Path State Action :=
  ⟨s, Word.ofStream fun n => (.tick, (s.1 + n + 1, s.2))⟩
```

#### ticking_state

Just before event n the counter is v + n. Boundary zero uses the start state, and each successor boundary reads the preceding poststate.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L70)

```lean
theorem ticking_state (s : State) (n : Nat) : (ticking s).stateAt n = (s.1 + n, s.2) := by
  cases n <;> rfl
```

#### ticking_legal

At each index the recorded poststate adds one to the boundary counter and keeps the flag. This checks the whole suffix from any starting state.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L73)

```lean
theorem ticking_legal (s : State) : (ticking s).Legal system := by
  intro n a t hit
  cases hit
  rw [ticking_state]
  rfl
```

#### ticking_fair

With the flag initially clear, every index witnesses a tick and every boundary witnesses a disabled reply task. Each witness can be chosen as late as required.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L79)

```lean
theorem ticking_fair (v : Nat) : (ticking (v, false)).Fair tasks := by
  intro c
  cases c with
  | ticks => exact Or.inl fun n => ⟨n, le_rfl, .tick, _, rfl, rfl⟩
  | replies =>
    right
    intro n
    exact ⟨n, le_rfl, by simp [reply_enabled_iff, ticking_state]⟩
```

#### ticks_forever_fair

Start the fair tick suffix at (0, false). Its first state is initial and every tick is legal, giving an initialized fair execution.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L88)

```lean
/-- (a) From the initial state every event is an internal tick. -/
theorem ticks_forever_fair : (ticking (0, false)).IsFairExecution tasks :=
  ⟨⟨rfl, ticking_legal _⟩, ticking_fair 0⟩
```

#### finite_unfair

Finite fairness requires all tasks to be disabled after the last event. The tick successor at that very boundary rules out fairness for every finite execution, including the empty one.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L92)

```lean
/-- Finite fairness would disable the tick task at the terminal boundary. -/
theorem finite_unfair {r : Path State Action} {xs} (finite : r.events = Word.ofList xs) :
    ¬ r.Fair tasks :=
  fun fair => (r.fair_iff_of_finite tasks finite).1 fair .ticks (tick_enabled _)
```

#### threeTicks

The three recorded ticks leave counters 1, 2 and 3 with the flag clear throughout. The finite word ends there.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L97)

```lean
def threeTicks : Path State Action :=
  Path.ofList (0, false) [(.tick, (1, false)), (.tick, (2, false)), (.tick, (3, false))]
```

#### three_ticks_unfair

All three increments follow the step rule from the initial state. The general terminal-state argument applies at (3, false).

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L100)

```lean
/-- (b) The finite path may stop, but its terminal state admits another tick. -/
theorem three_ticks_unfair : threeTicks.IsExecution system ∧ ¬ threeTicks.Fair tasks := by
  refine ⟨⟨rfl, ?_⟩, finite_unfair rfl⟩
  intro n a t hit
  rcases n with _ | _ | _ | n <;> cases hit <;> rfl
```

#### requestPrefix

Two ticks bring the counter to 2. The request preserves that value and leaves the flag set at boundary 3.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L106)

```lean
/-- The common prefix ends just after the request, while the counter still reads two. -/
def requestPrefix : List (Action × State) :=
  [(.tick, (1, false)), (.tick, (2, false)), (.request, (2, true))]
```

#### replyPrefix

Two more ticks move through (3, true) to (4, true). The next output carries 4 and leaves (4, false).

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L110)

```lean
def replyPrefix : List (Action × State) :=
  requestPrefix ++ [(.tick, (3, true)), (.tick, (4, true)), (.clock 4, (4, false))]
```

#### answered

Join the six recorded events to infinite ticking from (4, false). The join keeps both the reply event and the boundary from which ticking resumes.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L113)

```lean
def answered : Path State Action :=
  (Path.ofList (0, false) replyPrefix).join replyPrefix (ticking (4, false))
```

#### answered_fair

Check the six steps from the initial state. At the join the flag is clear, so the tick suffix supplies arbitrarily late fairness witnesses for both tasks.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L116)

```lean
/-- (c) Check the reply guard on the sixth event, then use the fair suffix. -/
theorem answered_fair : answered.IsFairExecution tasks := by
  have legal : (Path.ofList (0, false) replyPrefix).Legal system := by
    intro n a t hit
    rcases n with _ | _ | _ | _ | _ | _ | n <;> cases hit <;> repeat constructor
  exact ⟨⟨rfl, Path.join_legal legal rfl rfl (ticking_legal _)⟩,
    Path.join_fair tasks rfl rfl (ticking_fair 4)⟩
```

#### unanswered

Join the first three events to ticks from (2, true). The flag that was set by the request persists as the counter advances.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L124)

```lean
def unanswered : Path State Action :=
  (Path.ofList (0, false) requestPrefix).join requestPrefix (ticking (2, true))
```

#### unanswered_execution

The request is legal after two ticks. Its poststate matches the start of the legal suffix, so every recorded transition belongs to the automaton.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L127)

```lean
theorem unanswered_execution : unanswered.IsExecution system := by
  have legal : (Path.ofList (0, false) requestPrefix).Legal system := by
    intro n a t hit
    rcases n with _ | _ | _ | n <;> cases hit <;> rfl
  exact ⟨rfl, Path.join_legal legal rfl rfl (ticking_legal _)⟩
```

#### unanswered_suffix

At boundary 3 + n the counter reads 2 + n and the flag is true. The enabled output is clock(2 + n), while the event at that index is a tick.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L133)

```lean
/-- At successive boundaries the enabled reply carries 2, 3, 4, and so on. -/
theorem unanswered_suffix (n : Nat) :
    unanswered.stateAt (3 + n) = (2 + n, true) ∧
    unanswered.events.get? (3 + n) = some (.tick, (2 + n + 1, true)) := by
  exact ⟨(Path.join_state_add _ _ (xs := requestPrefix) rfl rfl n).trans
    (ticking_state (2, true) n), Word.prepend_get?_add requestPrefix _ n⟩
```

#### unanswered_unfair

A fairness witness at or beyond boundary 3 would require a reply occurrence or a disabled reply task. Every later event is a tick, and the current reading supplies an enabled reply at every such boundary.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L140)

```lean
/-- (d) Past the request each event is a tick and each boundary enables the reply task. -/
theorem unanswered_unfair : ¬ unanswered.Fair tasks := by
  intro fair
  rcases fair .replies with occurs | disabled
  · obtain ⟨m, hm, a, t, hit, member⟩ := occurs 3
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [(unanswered_suffix n).2] at hit
    cases hit
    contradiction
  · obtain ⟨m, hm, off⟩ := disabled 3
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact off ((reply_enabled_iff _).2 (by rw [(unanswered_suffix n).1]))
```

#### clock_executions

The first and third executions are fair. The second stops with the tick task enabled. The fourth takes ticks forever with a request pending, so its reply task stays enabled without acting.

[Lean source](../DistributedAlgorithms/IOA/ClockRequestFairness.lean#L153)

```lean
/-- The four clauses use the same automaton, partition and path fairness predicate. -/
theorem clock_executions :
    (ticking (0, false)).IsFairExecution tasks ∧
    (threeTicks.IsExecution system ∧ ¬ threeTicks.Fair tasks) ∧
    answered.IsFairExecution tasks ∧ (unanswered.IsExecution system ∧ ¬ unanswered.Fair tasks) :=
  ⟨ticks_forever_fair, three_ticks_unfair, answered_fair, unanswered_execution, unanswered_unfair⟩
```

<a id="ioa-fair-network-progress"></a>

## §8.3 · Example 8.3.3 · Fair progress in the process and channel network · Which receive belongs to the second send of 7?

Let x be an extra channel letter. The environment sends x and an initialized source then sends 7 twice. All three messages count toward the FIFO ordinal. Receiving x leaves the destination’s slots unchanged. The second 7 is receive number two, counting from zero.

| Event | Send history | Receive history | Queue |
| --- | --- | --- | --- |
| send x | [x] | [] | [x] |
| send 7 | [x, 7] | [] | [x, 7] |
| send 7 | [x, 7, 7] | [] | [x, 7, 7] |
| receive x | [x, 7, 7] | [x] | [7, 7] |
| receive 7 | [x, 7, 7] | [x, 7] | [7] |
| receive 7 | [x, 7, 7] | [x, 7, 7] | [] |

Lynch, Distributed Algorithms, Example 8.3.3, printed p. 215.

#### classOf

On each directed edge the source owns one send task for all process values. Sending an extra letter is a channel-only input. The channel owns one receive task for both kinds of message. Each process owns one decision task for all its results.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L18)

```lean
/-- Classify controlled labels by directed edge and port, or by deciding process. -/
def classOf : Act → Option (DecisionNetwork.Task I)
  | .init .. => none
  | .send e (.inl _) => some (.send e)
  | .send _ (.inr _) => none
  | .receive e _ => some (.deliver e)
  | .decide i _ => some (.decide i)
```

#### localTasks

A class enters the local partition when the component produces at least one label in it. Initialization and extra-letter sends have no producer, so neither can satisfy a task fairness obligation.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L26)

```lean
/-- At each component retain precisely the nonempty classes it owns. -/
def localTasks (f : (I → V) → Y) (c : Component I) :
    TaskPartition (family (E := E) f c) where
  Task := {g : DecisionNetwork.Task I // ∃ a : Act, producer a = some c ∧ classOf a = some g}
  member g a := producer a = some c ∧ classOf a = some g.val
  nonempty g := g.property
  covers a := by
    have controlled : LocallyControlled (family f c) a ↔ producer a = some c := by
      simp only [LocallyControlled, family_role, interface]
      split <;> simp_all
      split <;> simp
    rw [controlled]
    refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
    have tagged : ∃ g, classOf a = some g := by
      cases a with
      | send _ m => cases m <;> simp_all [producer, classOf]
      | _ => simp_all [producer, classOf]
    obtain ⟨g,hg⟩ := tagged
    exact ⟨⟨g, a, h, hg⟩, h, hg⟩
  disjoint := fun h k => Subtype.ext (Option.some.inj (h.2.symm.trans k.2))
```

#### tasks

The compatible family product takes the union of the local classes. Input enabling at the other participants lets an enabled action at its owner run in the product.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L47)

```lean
abbrev tasks (f : (I → V) → Y) : TaskPartition (network (E := E) f) :=
  familyTaskPartition (compatible f) (localTasks f)
```

#### receiveTask

The sent message itself witnesses that this edge has a receive action. Two different witnesses identify the same receive task. This also covers a channel whose alphabet consists entirely of extra letters.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L55)

```lean
/-- The message witnesses that the edge has a receive action. The FIFO and edge
identify the task, so every witness gives the same task. -/
def receiveTask (f : (I → V) → Y) (e : Channel I) (m : V ⊕ E) : (tasks (E := E) f).Task :=
  ⟨.inr e, .deliver e, .receive e m, rfl, rfl⟩
```

#### history

At boundary n, select the sends or the receives among the first n event positions. The length of this list gives the zero-based ordinal of the next selected event.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L166)

```lean
/-- Selected labels strictly before a global boundary, in execution order. -/
def history (r : Path St Act) (g : Act → Option M) : Nat → List M
  | 0 => []
  | n+1 => history r g n ++ ((r.events.get? n).bind (fun ev => g ev.1)).toList
```

#### balance

The send history equals the receive history followed by the current queue. This equality counts every message, including duplicates and extra letters. Each send appends one message and each receive removes the matching head.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L178)

```lean
private theorem balance (run : r.IsExecution (network f)) (e : Channel I) (n : Nat) :
    history r (sent e) n = history r (received e) n ++ queue (r.stateAt n) e := by
  induction n with
  | zero => exact (run.1 (.inr e) : queue r.start e = []).symm
  | succ n ih =>
    cases he : r.events.get? n with
    | none => simpa [history, Path.stateAt, he] using ih
    | some ev =>
      obtain ⟨a,t⟩ := ev
      simpa [history, Path.stateAt, he, ih, List.append_assoc] using
        congrArg (history r (received e) n ++ ·) (queue_step (run.2 _ _ _ he) e)
```

#### fifo_delivery

Fix send number k. If the receive task acts arbitrarily late, its history eventually has more than k entries. If it is disabled arbitrarily late, take a later empty queue. Conservation in either case identifies receive number k and places it strictly after the send.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L234)

```lean
/-- Each send has a strictly later receive with its value and its ordinal on the link.
Two equal-valued sends at distinct positions therefore require distinct ordered receives. -/
theorem fifo_delivery (run : r.IsFairExecution (tasks f)) {e : Channel I} {n m}
    (send : At r n (.send e m)) :
    ∃ j > n, At r j (.receive e m) ∧
      (history r (received e) j).length = (history r (sent e) n).length := by
  obtain ⟨t,hit⟩ := send
  let k := (history r (sent e) n).length
  have atSend : (history r (sent e) (n+1))[k]? = some m := by simp [history,hit,sent,k]
  have later : ∃ b ≥ n+1, k < (history r (received e) b).length := by
    rcases run.2 (receiveTask f e m) with acts | disabled
    · obtain ⟨b,hb⟩ := receive_growth e m acts (k+1)
      exact ⟨max b (n+1), Nat.le_max_right .., lt_of_lt_of_le hb
        (history_prefix (r := r) (received e) (Nat.le_max_left b (n+1))).length_le⟩
    · obtain ⟨b,le,off⟩ := disabled (n+1)
      have empty : queue (r.stateAt b) e = [] := by
        by_contra ne
        exact off (receive_enabled m ne)
      have eq := balance run.1 e b
      rw [empty,List.append_nil] at eq
      exact ⟨b,le, eq ▸ lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atSend).1
        (history_prefix (r := r) (sent e) le).length_le⟩
  obtain ⟨b,le,lt⟩ := later
  obtain ⟨tail,ext⟩ := history_prefix (r := r) (sent e) le
  have atB : (history r (sent e) b)[k]? = some m := by
    rw [← ext,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atSend).1]
    exact atSend
  rw [balance run.1 e b, List.getElem?_append_left lt] at atB
  obtain ⟨j,_,a,hj,sel,rank⟩ := history_occurrence (received e) b atB
  have isReceive : a = .receive e m := by
    cases a <;> simp_all [received]
  refine ⟨j, ?_, isReceive ▸ hj, rank⟩
  by_contra! early
  have ne : j ≠ n := by
    rintro rfl
    obtain ⟨u,hu⟩ := hj
    simp [hit,isReceive] at hu
  have hlen := (history_prefix (r := r) (received e) (show j+1 ≤ n by omega)).length_le
  have hbal := congrArg List.length (balance run.1 e n)
  obtain ⟨u,hu⟩ := hj
  simp [history,hu,isReceive,received,rank] at hlen
  simp [k] at hlen
  simp at hbal
  omega
```

#### ordered_delivery

Two sends on the same link in strict order have strictly increasing send ordinals. Their matched receive ordinals have the same order, so the first receive precedes the second even when both labels carry 7.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L279)

```lean
/-- Reading two sends in strict order gives receives in strict order, including
when both sends carry the same value. -/
theorem ordered_delivery (run : r.IsFairExecution (tasks f)) {e : Channel I} {n₁ n₂ x y}
    (order : n₁ < n₂) (first : At r n₁ (.send e x)) (second : At r n₂ (.send e y)) :
    ∃ j₁ > n₁, ∃ j₂ > n₂, j₁ < j₂ ∧ At r j₁ (.receive e x) ∧ At r j₂ (.receive e y) := by
  obtain ⟨j₁,after₁,recv₁,rank₁⟩ := fifo_delivery run first
  obtain ⟨j₂,after₂,recv₂,rank₂⟩ := fifo_delivery run second
  refine ⟨j₁,after₁,j₂,after₂,?_,recv₁,recv₂⟩
  by_contra! reversed
  have before := (history_prefix (r := r) (received e) reversed).length_le
  rw [rank₁,rank₂] at before
  obtain ⟨t,hit⟩ := first
  have after := (history_prefix (r := r) (sent e) (show n₁+1 ≤ n₂ from order)).length_le
  simp [history,hit,sent] at after
  omega
```

#### recurring_sends

An input fills the sender’s own slot. Later steps may overwrite a value but preserve occupancy. At each subsequent boundary the current value enables the same per-link send task, so it sends beyond every cutoff.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L320)

```lean
/-- Once its source has an input, a directed link sends a process value beyond every boundary. -/
theorem recurring_sends (run : r.IsFairExecution (tasks f)) (e : Channel I)
    (init : Initialized r e.val.1) :
    UnboundedlyOften (fun n => ∃ v, At r n (.send e (.inl v))) := by
  let _ : Nonempty V := ⟨init.choose_spec.choose⟩
  obtain ⟨n,own⟩ := own_eventually run.1 init
  have acts := often_of_enabled run.2 (sendTask f e) (n := n) (fun _ le =>
    send_enabled (persists run.1.2 (fun st => filled_step st) le own))
  intro b
  obtain ⟨j,le,a,t,hit,mem⟩ := acts b
  have eq := mem.2
  refine ⟨j,le,?_⟩
  cases a with
  | send d m =>
    cases m with
    | inl v =>
      obtain rfl : d = e := by simpa [classOf,sendTask,DecisionNetwork.Task.send] using eq
      exact ⟨v,t,hit⟩
    | inr => cases eq
  | _ => cases eq
```

#### slot_eventually

For a diagonal entry use the input itself. For distinct source and destination, take an actual send from the initialized source and its matching receive. The receive transition writes the destination’s slot for that source.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L341)

```lean
private theorem slot_eventually (run : r.IsFairExecution (tasks f)) (i j : I)
    (init : Initialized r j) : ∃ n, Filled (r.stateAt n) i j := by
  by_cases eq : j = i
  · subst j
    exact own_eventually run.1 init
  let e : Channel I := ⟨(j,i),eq⟩
  obtain ⟨n,_,v,send⟩ := recurring_sends run e init 0
  obtain ⟨m,_,⟨t,hit⟩,_⟩ := fifo_delivery run send
  exact ⟨m+1, by simpa only [Path.stateAt,hit] using receive_fills (run.1.2 m _ t hit)⟩
```

#### recurring_decisions

For a fixed process take the maximum of its finitely many slot-filling boundaries. From then on its complete vector enables a decision. Deciding leaves the vector full, so fairness supplies decisions beyond every cutoff.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L351)

```lean
/-- Finitely many slot-filling boundaries have a common upper bound. After it the
decision task stays enabled through every overwrite, send, and decision. -/
theorem recurring_decisions (run : r.IsFairExecution (tasks f)) (init : ∀ j, Initialized r j)
    (i : I) : UnboundedlyOften (fun n => ∃ y, At r n (.decide i y)) := by
  let _ : Nonempty V := ⟨(init i).choose_spec.choose⟩
  choose b filled using fun j => slot_eventually run i j (init j)
  have acts := often_of_enabled run.2 (decisionTask f i) (n := Finset.univ.sup b)
    (fun _ le => decide_enabled (fun j => persists run.1.2 (fun st => filled_step st)
      ((Finset.le_sup (f := b) (Finset.mem_univ j)).trans le) (filled j)))
  intro cutoff
  obtain ⟨n,le,a,t,hit,mem⟩ := acts cutoff
  have eq := mem.2
  refine ⟨n,le,?_⟩
  cases a with
  | decide j y =>
    obtain rfl : j = i := by simpa [classOf,decisionTask,DecisionNetwork.Task.decide] using eq
    exact ⟨y,t,hit⟩
  | send _ m => cases m <;> cases eq
  | _ => cases eq
```

#### no_finite_all_initialized

Choose any process in a nonempty population. A finite event list has no event at or beyond its length, whereas decision recurrence gives an actual decision there or later. This also covers a single process with no links.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L371)

```lean
/-- For a nonempty population, every all-initialized fair execution is infinite,
including the one-process case where there are no links. -/
theorem no_finite_all_initialized [Nonempty I] (run : r.IsFairExecution (tasks f))
    (init : ∀ i, Initialized r i) (xs) : r.events ≠ Word.ofList xs := by
  intro finite
  obtain ⟨n,le,y,t,hit⟩ := recurring_decisions run init (Classical.choice ‹Nonempty I›) xs.length
  simp [finite, Word.ofList,List.getElem?_eq_none le] at hit
```

#### Missing

For a source j still awaiting input, every process has an empty slot for j. Each FIFO leaving j excludes process values and may contain extra letters supplied by the environment.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L379)

```lean
/-- While an init is missing, its column stays empty. Its outgoing FIFOs can
carry extra letters throughout, but cannot contain any process value. -/
private def Missing (s : St) (j : I) : Prop :=
  (∀ i, s (.inl i) j = none) ∧ ∀ e : Channel I, e.val.1 = j → ∀ v : V, Sum.inl v ∉ queue s e
```

#### missing_step

A value send would require a filled slot at the source. FIFO balance therefore excludes process values from both the next queue and any reception on the edge. Receiving an extra letter leaves every process slot unchanged.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L392)

```lean
private theorem missing_step {j : I} (old : Missing s j) (step : (network f).step s a t)
    (skip : ∀ v, a ≠ .init j v) : Missing t j := by
  have excluded (e : Channel I) (src : e.val.1 = j) (v : V) :
      Sum.inl v ∉ (received e a).toList ++ queue t e := by
    rw [← queue_step step e, List.mem_append]
    rintro (queued | appended)
    · exact old.2 e src v queued
    · cases a with
      | send d m =>
        by_cases eq : d = e
        · subst d
          obtain rfl : Sum.inl v = m := by simpa [sent] using appended
          have own := send_guard step
          rw [src, old.1] at own
          contradiction
        · simp [sent, eq] at appended
      | _ => cases appended
  refine ⟨fun i => ?_, fun e src v mem => excluded e src v (List.mem_append_right _ mem)⟩
  rcases process_part step i with h | stay
  · have prev := old.1 i
    generalize hs : s (.inl i) = u at h prev
    generalize ht : t (.inl i) = w at h ⊢
    cases h with
    | init v =>
      have ne : j ≠ i := by rintro rfl; exact skip v rfl
      exact (Function.update_of_ne ne _ _).trans prev
    | receive e _ v =>
      have ne : j ≠ e.val.1 := by
        intro eq
        exact excluded e eq.symm v (by simp [received])
      exact (Function.update_of_ne ne _ _).trans prev
    | send | decide => exact prev
  · rw [stay,old.1]
```

#### missing_init_no_decision

A decision transition reads a full vector. Its entry for the missing source is empty at every boundary of the initialized execution. This argument uses only the executed transitions.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L426)

```lean
/-- An absent input prevents every decision, already on ordinary initialized executions. -/
theorem missing_init_no_decision (run : r.IsExecution (network f)) {j : I}
    (missing : ¬ Initialized r j) (n : Nat) (i : I) (y : Y) : ¬ At r n (.decide i y) := by
  have inv (b : Nat) : Missing (r.stateAt b) j := by
    induction b with
    | zero =>
      exact ⟨fun k => congrFun (run.1 (.inl k) : r.start (.inl k) = fun _ => none) j,
        fun e _ v => by simp [queue, show r.start (.inr e) = [] from run.1 (.inr e), Path.stateAt]⟩
    | succ b ih =>
      cases he : r.events.get? b with
      | none => simpa [Path.stateAt,he] using ih
      | some ev =>
        obtain ⟨a,t⟩ := ev
        simpa [Path.stateAt,he] using missing_step ih (run.2 b a t he)
          (fun v eq => missing ⟨b,v,t,eq ▸ he⟩)
  rintro ⟨t,hit⟩
  have h := process_step_of_present (run.2 n _ t hit) i (by simp [interface,producer])
  have absent := (inv n).1 i
  generalize hs : (r.stateAt n) (.inl i) = u at h absent
  generalize ht : t (.inl i) = w at h
  cases h with
  | decide x full => simp [full] at absent
```

#### fair_network_progress

On a fair execution, every message is received at its send ordinal on that FIFO. If every process gets an input, every edge sends process values infinitely often and every process decides infinitely often. If any process never gets an input, no process decides.

[Lean source](../DistributedAlgorithms/IOA/FairNetworkProgress.lean#L449)

```lean
/-- Example 8.3.3 on the inherited family partition, for either shape of event word. -/
theorem fair_network_progress (run : r.IsFairExecution (tasks f)) :
    (∀ e n m, At r n (.send e m) → ∃ j > n, At r j (.receive e m) ∧
      (history r (received e) j).length = (history r (sent e) n).length) ∧
    ((∀ i, Initialized r i) →
      (∀ e, UnboundedlyOften (fun n => ∃ v, At r n (.send e (.inl v)))) ∧
      (∀ i, UnboundedlyOften (fun n => ∃ y, At r n (.decide i y)))) ∧
    ((∃ j, ¬ Initialized r j) → ∀ n i y, ¬ At r n (.decide i y)) :=
  ⟨fun _ _ _ => fifo_delivery run,
   fun init => ⟨fun e => recurring_sends run e (init _), recurring_decisions run init⟩,
   fun ⟨_, missing⟩ => missing_init_no_decision run.1 missing⟩
```

## Supporting definitions and lemmas

#### clock_for_windows

For each boundary s, choose a finite index that covers the events due from s. Each epoch passes the chosen indices for every start through its first boundary. A start inside one epoch is therefore covered by the end of the next.

[Lean source](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L110)

```lean
/-- Retiming finite windows on a fixed path. From each epoch boundary take a
cut beyond that boundary and all windows opened so far. A window starting
inside an epoch then ends within two ticks, however many events it contains. -/
theorem clock_for_windows (r : Path S Act) (P : TaskPartition A) (finish : ℕ → ℕ)
    (tick : Duration) : ∃ time, r.Admissible P (fun _ => none) time ∧
      ∀ n, time (finish n) ≤ time n + (tick.val + tick.val) := by
  classical
  let next (e : ℕ) := max e ((Finset.range (e+1)).sup finish) + 1
  have advances e : e < next e := Nat.lt_succ_of_le (le_max_left ..)
  let epoch : ℕ → ℕ := Nat.rec 0 (fun _ e => next e)
  have grows : StrictMono epoch := strictMono_nat_of_lt_succ fun k => advances (epoch k)
  have lower (k : ℕ) : k ≤ epoch k := grows.id_le k
  let dec (n : ℕ) : DecidablePred (fun k => epoch k ≤ n) := fun k => Nat.decLe (epoch k) n
  let completed : ℕ → ℕ := fun n => @Nat.findGreatest (fun k => epoch k ≤ n) (dec n) n
  have reached (n : ℕ) : epoch (completed n) ≤ n :=
    @Nat.findGreatest_spec 0 _ (dec n) n (Nat.zero_le n) (show epoch 0 ≤ n from Nat.zero_le n)
  have counts {k n : ℕ} (h : epoch k ≤ n) : k ≤ completed n :=
    @Nat.le_findGreatest k _ (dec n) n ((lower k).trans h) h
  have mono : Monotone completed := fun _ _ h => counts ((reached _).trans h)
  have before (n : ℕ) : n < epoch (completed n + 1) :=
    lt_of_not_ge fun h => Nat.not_succ_le_self _ (counts h)
  have exactCount (k : ℕ) : completed (epoch k) = k :=
    le_antisymm (grows.le_iff_le.mp (reached _)) (counts le_rfl)
  let time (n : ℕ) : ℝ≥0 := completed n * tick.val
  have ordered : Monotone time := fun i j h =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mono h)) (zero_le : 0 ≤ tick.val)
  refine ⟨time, ⟨?_, ordered, ?_, by simp⟩, ?_⟩
  · simp [time, completed]
  · intro _ b
    obtain ⟨k, hk⟩ := exists_nat_ge (b / tick.val)
    refine ⟨epoch k, le_trans ?_ (ordered (Nat.le_succ _))⟩
    simpa [time, exactCount] using (div_le_iff₀ tick.property).mp hk
  · intro n
    let k := completed n
    have mem : n ∈ Finset.range (epoch (k+1) + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_lt (before n))
    have endBound : finish n ≤ epoch (k+2) :=
      (Finset.le_sup (f := finish) mem).trans ((le_max_right ..).trans (Nat.le_succ _))
    apply (ordered endBound).trans
    change (completed (epoch (k+2)) : ℝ≥0) * tick.val ≤ (k : ℝ≥0) * tick.val + _
    rw [exactCount (k+2), Nat.cast_add, add_mul, Nat.cast_ofNat, two_mul]
```

#### Scheduler

Fix an initial state. At each finite history choose an enabled action and its law at the last state, or stop.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L93)

```lean
/-- A pattern fixes an initial state and either stops or chooses an available
transition before the next outcome is sampled. Stopping is a scheduling choice.
Ordinary finite fairness separately tests for disabled tasks at that endpoint. -/
structure Scheduler (A : ProbAutomaton S Act) where
  start : S
  initial : A.initial start
  choose : (h : History S Act) → Option (Choice A h.last)
```

#### Fair

For the chosen partition of the ordinary automaton, each path that resolves this scheduler must satisfy ordinary task fairness.

[Lean source](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L175)

```lean
/-- Every supported resolution of this one pattern must satisfy task fairness. -/
def Fair (σ : Scheduler A) (P : TaskPartition A.ordinary) : Prop :=
  ∀ r, σ.Resolves r → r.Fair P
```

#### Role

Each action has exactly one role; absent means outside the signature.

[Lean source](../DistributedAlgorithms/IOA.lean#L7)

```lean
inductive Role where
  | input | output | internal | absent
  deriving DecidableEq, Repr
```

#### combinedRole

Output takes precedence, then internal, then input without a producer; both absent gives absent.

[Lean source](../DistributedAlgorithms/IOA.lean#L24)

```lean
def combinedRole : Role → Role → Role
  | .output, _ => .output
  | _, .output => .output
  | .internal, _ => .internal
  | _, .internal => .internal
  | .input, _ => .input
  | _, .input => .input
  | _, _ => .absent
```

#### execution_hide_iff

The same schedule and endpoints execute before and after hiding.

[Lean source](../DistributedAlgorithms/IOA/Hide.lean#L30)

```lean
theorem execution_hide_iff (A : Automaton S Act) (H : Act → Bool)
    (s t : S) (as : List Act) :
    Execution (hide A H) s as t ↔ Execution A s as t := by
  constructor <;> intro run <;> induction run with
  | nil => exact .nil _
  | cons st _ ih => exact .cons st ih
```

#### external

Inputs and outputs are visible; internal and absent actions are not.

[Lean source](../DistributedAlgorithms/IOA.lean#L75)

```lean
def external (A : Automaton S Act) (a : Act) : Bool :=
  A.role a == .input || A.role a == .output
```

#### finiteTrace_product_forward

Start with an initialized execution witnessing the global trace and filter its schedule to each component.

[Lean source](../DistributedAlgorithms/IOA/FiniteTrace.lean#L6)

```lean
/-- Every finite product trace projects to finite component traces. -/
theorem finiteTrace_product_forward (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (w : List Act)
    (hw : FiniteTrace (product A B h) w) :
    FiniteTrace A (w.filter (external A)) ∧ FiniteTrace B (w.filter (external B)) := by
  obtain ⟨s,t,as,init,run,tr⟩ := hw
  constructor
  · refine ⟨s.1,t.1,as.filter (signature A),init.1,project_left A B h run,?_⟩
    rw [← tr]
    exact (trace_project_left A B h as).symm
  · refine ⟨s.2,t.2,as.filter (signature B),init.2,project_right A B h run,?_⟩
    rw [← tr]
    exact (trace_project_right A B h as).symm
```

#### initialExecution_product_iff

Adds initial states to schedule equivalence.

[Lean source](../DistributedAlgorithms/IOA/Composition.lean#L75)

```lean
theorem initialExecution_product_iff (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (s t : S × T) (w : List Act) :
    InitialExecution (product A B h) s w t ↔
      (∀ a ∈ w, signature A a = true ∨ signature B a = true) ∧
      InitialExecution A s.1 (w.filter (signature A)) t.1 ∧
      InitialExecution B s.2 (w.filter (signature B)) t.2 := by
  simp only [InitialExecution, execution_product_iff, product_initial_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hp, la, lb⟩; exact ⟨hp, ⟨ha, la⟩, hb, lb⟩
  · rintro ⟨hp, ⟨ha, la⟩, hb, lb⟩; exact ⟨⟨ha, hb⟩, hp, la, lb⟩
```

#### signature

Selects actions in a component signature.

[Lean source](../DistributedAlgorithms/IOA.lean#L74)

```lean
def signature (A : Automaton S Act) (a : Act) : Bool := A.role a != .absent
```

#### trace_hide

The hidden trace deletes selected labels from the old trace.

[Lean source](../DistributedAlgorithms/IOA/Hide.lean#L37)

```lean
theorem trace_hide (A : Automaton S Act) (H : Act → Bool) (as : List Act) :
    trace (hide A H) as = (trace A as).filter (fun a => !H a) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases hr : A.role a <;> cases hh : H a <;>
      simp_all [trace, external, hide]
```
