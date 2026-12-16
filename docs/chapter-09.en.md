# Chapter 9 · Processes sharing memory

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Atomic access and the state visible to each process determine which executions it can distinguish.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 230 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[§9.1 · Atomic access and fair traces](#section-9-1) · [§9.2 · Closing the agreement system](#section-9-2) · [§§9.1–9.3 · Step locality and state indistinguishability](#section-9-3) · [§9.4 · Typed variables and split register access](#section-9-4) · [§9.4 · Representing atomic agreement by read-modify-write](#section-9-5) · [§9.4 · Four restrictions of read-modify-write](#section-9-6) · [§9.4 · From type executions to legal register traces](#section-9-7) · [§9.4 · Composing named variable types](#section-9-8) · [§9.5 · Measuring time and shared space](#section-9-9) · [§9.6 · Stopping failures](#section-9-10) · [§9.7 · Steps of an open probabilistic shared-memory algorithm](#section-9-11) · [§9.8 · Four ways to read the shared-memory model](#section-9-12) · [§9.9 · Exercise evidence](#section-9-13)

<a id="section-9-1"></a>

## §9.1 · Atomic access and fair traces

Lynch, Distributed Algorithms (1996), Example 9.1.1, pp. 240–241. Exercise 9.1(a) concerns n processes over any value set V. The atomic shared variable x starts empty, and every process starts idle with unknown input and output. Every init(i,v) replaces the local input. An idle process moves to access and every other phase stays put. The internal access(i) tests only the access phase. In one step it fills an empty x from the current input, keeps an existing x, copies the result to the local output, and enters decide. The visible decide(i,v) requires the decide phase and a matching output, then enters done. Each step preserves all other local records.

Each process owns one task containing access and every decision value. The environment may withhold input. A finite fair path ends with all tasks disabled. On an infinite fair path each task acts infinitely often or is disabled infinitely often. Repeated inputs alone can keep a process in access forever on an unfair path. On a fair path the first input is followed by a decision. An input in done leaves that decision as the only one. The additional specifications in Exercise 9.1(b) remain open. Section 9.2 closes the system by supplying one user per process.

[Follow the overwrite example](#atomic-first-agreement) · [Locate fair trace inclusion in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.AtomicFirstAgreement.fair_satisfies) · [Terminal condition for finite paths](../DistributedAlgorithms/IOA/FairProjection.lean#L33) · [Task condition for infinite paths](../DistributedAlgorithms/IOA/FairProjection.lean#L53)

<a id="section-9-2"></a>

## §9.2 · Closing the agreement system

Lynch, Distributed Algorithms, Example 9.2.1, pp. 241–243, with the proof assigned in Exercise 9.2. A user starts in request with an empty decision slot. Sending a proposal moves it to wait. The matching decision fills the slot and moves it to done. In the open user, an unexpected decision sets a sticky error bit. From then on the user may spend every turn on dummy. That infinite execution satisfies its one task and supplies no input.

Closing the system synchronizes each delivery with a process that has already accessed the register. At every reachable boundary the user is requesting exactly while the process is idle, waiting through access and decide, and finished after delivery. This excludes error on ordinary prefixes. If a user never supplies a value, its task stays enabled because V is nonempty. A finite fair run cannot stop there, and on an infinite fair run that task must act. Its only reachable action is a proposal. Fair projection onto the algorithm then supplies the decision. For arbitrary n, Q requires exactly one proposal followed by exactly one decision at each process. All decisions carry the same value, and an earlier proposal supplied that value. Projection preserves the visible positions witnessing these claims. Exercise 9.3 gives a separate invariant problem.

[Follow the two-user execution](#closed-user-agreement) · [Fair inclusion in Q](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.ClosedUserAgreement.fair_satisfies) · [Task enabledness in a product](../DistributedAlgorithms/IOA/TaskPartition.lean#L103) · [Projecting a fair execution](../DistributedAlgorithms/IOA/FairProjection.lean#L117) · [First-input progress in Example 9.1.1](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L411)

<a id="section-9-3"></a>

## §§9.1–9.3 · Step locality and state indistinguishability

Lynch, Distributed Algorithms (1996), §§9.1–9.3, printed pp. 239–244. Choose a process i. In §9.1 its port and variable-free internal actions inspect its process state. An access is enabled by that state alone. Once enabled, it can read the named variable, choose an allowed pair of new values for the process and variable, and install both atomically. In §9.2 a port synchronizes with user i. The receiving endpoint accepts every input. A private user action leaves the algorithm fixed, and an internal algorithm action leaves all users fixed.

Section 9.3 defines when two states are indistinguishable to i. Compare the state of process i, the state of user i and the values of every shared variable. A later solo step might name a different variable from the first. Section 8.7 compares two executions by projecting their histories onto a common component. The state comparison here needs only the two current boundaries.

To derive replay, fix one allowed step in the first state. Its primitive rules see the same arguments in the second state, so choose the same outcome and retain the second state’s other process and user records. The successor views agree. Induction repeats this argument for any finite fragment whose labels all belong to i, beginning at any pair of equal views. This reasoning uses neither reachability nor fairness.

[Compare the three changes](#shared-memory-local-replay) · [§9.3 state equality](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L265) · [§8.7 execution projection](../DistributedAlgorithms/IOA/Indistinguishability.lean#L21) · [One-step replay](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L267) · [Finite replay in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.LocalReplay.replay_fragment)

<a id="section-9-4"></a>

## §9.4 · Typed variables and split register access

Nancy A. Lynch, Distributed Algorithms (Morgan Kaufmann, 1996), §9.4, Example 9.4.1, printed pp. 244–247. A variable type specifies one initial value and a total operation on each invocation and old value. The operation returns a response and installs the next value in one step. A process can select an enabled invocation using its local state. Its local update may admit several successors for the same response.

In this protocol each process starts idle. Every proposal replaces its input, and the first moves it to read. An empty read saves the current input as output and leaves a write pending. A populated read saves the returned data and goes straight to decide. If another proposal arrives while a write is pending, the write stores the new input and the decision still emits the saved output.

On p. 246, consider process 0 just after it receives u in the original atomic algorithm. The cell is empty. If process 1 then receives v and takes its atomic access, the cell holds v. In both states process 0 is ready for access with input u and no output. A register invocation chosen from this process record is the same in both cases. A read leaves the empty cell empty, where the atomic access would install u. A write would have to store u in the first case and v in the second. For u ≠ v, no single write argument works in both.

Let processes 0 and 1 propose 4 and 9. Both can read the empty cell before either writes. The observable trace is init(0,4), init(1,9), decide(0,4), decide(1,9). This finite prefix violates agreement. Example 9.1.1 performs its test and update in one access, and its agreement theorem excludes this trace. The comparison concerns these two transition systems. The proof uses ordinary finite executions and requires no fairness hypothesis. This trace supplies the concrete disagreement requested in Exercise 9.4. Its stronger characterization remains open. [Example 9.4.5](#section-9-8) composes two named registers.

[Publisher’s record](https://www.educate.elsevier.com/book/details/9781558603486) · [Follow both saved outputs](#split-register-agreement) · [Typed transition](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L30) · [Local access guard](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L162) · [Initialized schedule](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L192) · [Observable trace](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L203) · [Atomic agreement](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L230) · [Disagreement in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.SplitRegisterAgreement.reachable_disagreement) · [One invocation on two reachable cells](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L230) · [Single-invocation proof in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.SplitRegisterAgreement.single_invocation_mismatch)

<a id="section-9-5"></a>

## §9.4 · Representing atomic agreement by read-modify-write

Lynch, Distributed Algorithms (1996), §9.4, Example 9.4.2, pp. 247–248. Take a variable with values X and initial value x₀. Any function h from X to X is a legal invocation. On contents x the variable returns x and installs h(x) in one transition. For example, Boolean negation on false returns false and leaves true in the cell.

For Example 9.1.1 take X = Option V and start empty. A process whose current input is v selects the function that fills an empty cell with v and leaves an occupied cell alone. The choice depends only on the input slot. The variable applies that function to its actual contents. If the process receives the empty marker, it saves its input as output. If it receives an occupied value, it saves that value. In both cases it enters decide. Even if V itself contains an empty option, the outer option still distinguishes a stored datum from a vacant cell.

Why does the phase guard suffice? In an initialized execution a ready process holds a value from an earlier input to that process. A later input can replace the first before access. Lean also defines the function on a missing input slot, where an empty cell stays empty. This makes the comparison exact even for unreachable records admitted by the original phase guard.

For arbitrary n and V, compare the successors for access(i). The cell and process i agree in each case, and every peer retains its record. This identifies the entire successor in both directions. The same labels, ports and initial state then give equal automata. Every ordinary trace inherits safety. With the original process tasks, the fair trace languages coincide and the four agreement clauses follow, including a unique decision for a process with exactly one input.

[Trace both accesses](#read-modify-write-agreement) · [Variable interface](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L11) · [Input at a reachable ready state](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L474) · [Whole successor](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L45) · [Fair specification](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L132) · [Automaton equality in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.ReadModifyWriteAgreement.system_eq)

<a id="section-9-6"></a>

## §9.4 · Four restrictions of read-modify-write

Lynch, Distributed Algorithms (1996), §9.4, Example 9.4.3, pp. 248–249. Suppose a cell starts at v₀ and currently holds x. In Example 9.4.2 the caller can supply any function h on V and receive x as the cell changes to h(x). Here an invocation selects h from a prescribed family. The initial value, the response type V and the rule for applying h all carry over.

CAS(expected, replacement) compares x with expected. On a match it returns x and stores replacement. On a miss it returns x and leaves x in place. Thus CAS(4, 9) returns 4 on a cell holding 4 and returns 7 on a cell holding 7. Only CAS needs an equality test. For swap(u) the chosen function is constant at u, so the caller takes away x and leaves u. Test-and-set fixes the constant when the variable is defined. Its sole invocation takes no data, returns x and writes the distinguished element 1 of V.

For fetch-and-add(u), form h(x) by adding u on the right of x. The response is x. To see why the order matters, use strings with concatenation as addition. With old value “a” and argument “b”, the next cell holds “ab”. The construction accepts any binary operation on V.

These equations describe one atomic access. [Example 9.4.4](#section-9-7) follows a sequence of register accesses. [Example 9.4.5](#section-9-8) composes two named registers.

[Compare the five outcomes](#restricted-read-modify-write) · [CAS](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L29) · [swap](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L37) · [test-and-set](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L43) · [fetch-and-add](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L50) · [RMW specialization in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.RestrictedReadModifyWrite.restrict_apply)

<a id="section-9-7"></a>

## §9.4 · From type executions to legal register traces

Lynch, Distributed Algorithms (1996), §9.4, Example 9.4.4, printed p. 249. The natural-number register starts at 0. A read returns 0 and leaves the cell at 0. Writing 8 returns ack and changes the cell to 8. The next read therefore returns 8. Dropping the four successive states 0, 0, 8, 8 gives the printed trace read/0, write(8)/ack, read/8.

For any deterministic variable type, each invocation and current state determine both the response and the next state. A finite trace is legal exactly when replaying its invocations from the initial state reproduces every response. Changing only the last response to 0 fails that test at the third access. For an infinite invocation stream the same rule determines the state at each finite index, and projection retains one invocation/response pair per index.

These are executions of one variable type. [Example 9.4.5](#section-9-8) composes two named registers.

[Follow the three accesses](#legal-register-traces) · [Finite replay criterion](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L38) · [Infinite projection](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L61) · [Printed trace](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L74) · [Stale final read](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L79) · [Legality proof in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.LegalRegisterTraces.printed_trace) · [Exclusion proof in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.LegalRegisterTraces.stale_read_illegal)

<a id="section-9-8"></a>

## §9.4 · Composing named variable types

Lynch, Distributed Algorithms (1996), §9.4, pp. 249–250. A compatible family has pairwise-disjoint invocation alphabets and pairwise-disjoint response alphabets. Represent each member of either union by its component name and a payload of that component’s type. For an already disjoint family the original symbol determines its unique name, so dropping the tag recovers the original alphabet.

The state is a dependent product. Its i-coordinate starts at the initial value of component i. On invocation (i, a), run i’s transformer on a and the current value at i. Tag its reply with i and install its next value at i. Every j distinct from i retains its old value. This rule uses the index only to select and update a coordinate. It therefore applies to Lynch’s countable family by taking its index set as I.

In Example 9.4.5 the names are x and y. They may have different value types and start at any pair (x₀, y₀). A read of y returns (y, old y) and preserves the pair. A write of v to x returns (x, ack) and leaves (v, old y). Even if both registers already contain v, writing v to x or y produces distinguishable acknowledgments. These are single-access equations and require no fairness assumption. [Section 9.5](#section-9-9) measures time on executions and space from the declared variables.

[Follow the four accesses](#variable-type-composition) · [Distinguishing acknowledgments in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.VariableTypeComposition.write_responses_ne)

| Book location | Lean source |
| --- | --- |
| §9.4 | [Composing a family of variable types](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L11) · [Initial value at each coordinate](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L24) · [Which component owns a call?](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L26) · [Characterizing the whole outcome](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L31) |
| 9.4.5 | [Instantiating the composition](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L58) · [Initial pair](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L65) · [Reading x](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L71) · [Reading y](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L74) · [Writing x](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L77) · [Writing y](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L85) · [Distinguishing two writes of the same value](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L93) |

The four register equations each use the general criterion for a composite outcome.

<a id="section-9-9"></a>

## §9.5 · Measuring time and shared space

Lynch, Distributed Algorithms (1996), §9.5, pp. 250–251. Give each process task an upper bound ℓ on the wait for a step opportunity. In the closed agreement example, input belongs to the user, while access and decision belong to the process. From a boundary where the process task is enabled, a member action or an event that disables the task must occur within ℓ time units. The user still satisfies ordinary task fairness and has no finite deadline here. The model excludes contention overhead when several processes access shared memory.

Fix a fair execution and designate events that occur in it. Admissible clocks start at zero, are nondecreasing, respect the deadlines and diverge along an infinite execution. The worst time of an event is the supremum of its timestamps over those clocks. For elapsed time, read both timestamps on each clock, take their nonnegative difference and then take the supremum. This keeps each pair of observations on the same timing assignment. With one input, one access and one decision, the spacings (1, 1) and (2, 2) both meet a process deadline of 2. The access count is one in both cases, while the elapsed times are 2 and 4. On this execution 4 is the exact worst input-to-decision time. Each of the two enabled process actions can take up to 2 time units, and the slower clock attains both bounds.

For static shared space, count the declared names and record how many values each can hold. One binary cell and one four-valued cell each use one location. Adding a second binary cell gives two locations of capacity two each. A natural-number cell still uses just one location and its capacity is ℵ₀. Neither the number of visited locations nor the size of a process’s private state enters the measurement.

Continue to [stopping failures](#section-9-10).

[Compare the two clocks](#shared-memory-complexity) · [Timing witness in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.Complexity.one_access_two_timings)

| Book passage | Lean source |
| --- | --- |
| §9.5 · Process deadline | [Process and user deadlines](../DistributedAlgorithms/SharedMemory/Complexity.lean#L18) · [What closes an enabled wait?](../DistributedAlgorithms/SharedMemory/Complexity.lean#L24) |
| §9.5 · Event and elapsed time | [An admissible clock for a fair execution](../DistributedAlgorithms/SharedMemory/Complexity.lean#L35) · [Worst time of an event](../DistributedAlgorithms/SharedMemory/Complexity.lean#L50) · [Worst time between two events](../DistributedAlgorithms/SharedMemory/Complexity.lean#L58) |
| §9.5 · Access count and clocks | [Three events and their post-states](../DistributedAlgorithms/SharedMemory/Complexity.lean#L80) · [Fairness of the three-event run](../DistributedAlgorithms/SharedMemory/Complexity.lean#L87) · [Counting register accesses](../DistributedAlgorithms/SharedMemory/Complexity.lean#L66) · [Reading the event clock](../DistributedAlgorithms/SharedMemory/Complexity.lean#L162) · [One access, two elapsed times](../DistributedAlgorithms/SharedMemory/Complexity.lean#L167) · [The exact duration bound on this execution](../DistributedAlgorithms/SharedMemory/Complexity.lean#L176) |
| §9.5 · Shared space | [Names and value domains](../DistributedAlgorithms/SharedMemory/Complexity.lean#L203) · [Reading space from the signature](../DistributedAlgorithms/SharedMemory/Complexity.lean#L208) · [Finite locations and capacities](../DistributedAlgorithms/SharedMemory/Complexity.lean#L212) · [A countably infinite value domain](../DistributedAlgorithms/SharedMemory/Complexity.lean#L218) |

The timing statements use actual events of a fair closed execution. The space statements use the variable declaration alone.

<a id="section-9-10"></a>

## §9.6 · Stopping failures

Lynch, Distributed Algorithms (1996), §9.6, p. 251. The environment can deliver stopᵢ at any time. The input sets process i’s stop flag and can replace its local record with any record of the same type. Every other process keeps its record and flag. The shared heap and all users keep their state. A peer can take the same ordinary action before and after the stop, with the same resulting peer record, peer flag and heap. The two successors can differ at i.

Every task of i is disabled at every later boundary. An ordinary step preserves all stop flags. Another stop at i sets its flag again, and a stop at a peer preserves it. Once the flag is set, i can receive inputs but has no output or internal step. An enabled task would need one such step. This argument applies to finite and infinite legal paths and uses no fairness hypothesis.

The effect of later inputs is a separate choice. In the register example, stopping process 0 changes its input slot from none to some false. A later input carrying true can leave the record alone or change the slot to some true. Even in the read phase with the new proposal saved, process 0’s task stays disabled. Process 1 reads the empty register and enters its write phase.

[§9.7 · Probabilistic shared memory](#section-9-11) · [§9.9 · Exercise evidence](#section-9-13)

[Can a stopped process still receive a proposal?](#shared-memory-stopping-failures) · [Register example in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.StoppingFailures.changing_input_peer_access)

| Book passage | Lean source |
| --- | --- |
| Input and local effects | [Choosing the stop payload](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L22) · [Inputs after a stop](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L26) · [The stopped input frame](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L34) · [A stop and an ordinary step](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L42) · [Receptiveness at every boundary](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L59) |
| Users, the heap and peers | [Composing with the users](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L125) · [What a stop changes](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L138) · [What a peer observes](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L146) · [A peer keeps its step](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L174) |
| All legal suffixes | [Lifting the process task partition](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L259) · [One step preserves a stop](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L189) · [All later boundaries](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L222) · [No later process-controlled step](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L230) · [Every owned task stays disabled](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L236) · [Permanence in the user product](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L242) |
| Reachable register example | [Two outcomes of one later input](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L285) · [A later proposal and a peer read](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L317) |

The port direction and task partition are those of the process automaton.

<a id="section-9-11"></a>

## §9.7 · Steps of an open probabilistic shared-memory algorithm

On p. 251, §9.7 applies the probabilistic I/O automaton of §8.8 to the open shared-memory algorithm of §9.1. For a local action or an input or output port, the acting record determines a set of laws on the next record. Each input port offers at least one law at every record. For an access to x, the old record and the old value of x together determine a set of joint laws on the new record and cell value. The old cell may change which laws are offered. Whether any law is offered depends only on the record. [Rules](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L13) · [access_enabled_iff](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L150)

The open automaton maps each local or port outcome to a state with the new record installed, and each access outcome to a state with both coordinates installed. Keeping the positive-mass successors of every offered law recovers exactly the ordinary §9.1 steps. Every supported resolution is a legal execution. At each sampled event, peer records and every untouched cell retain their values. [supportRules](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L38) · [algorithm](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L120) · [proc_support_iff](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L85) · [access_support_iff](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L100) · [algorithm_step_iff](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L155) · [algorithm_resolution](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L166) · [algorithm_sampled_frame](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L170)

For a variable-free example, start both records at false and select process 0’s input. The chosen law leaves the heap and process 1 fixed. The new record of process 0 is false or true, each with mass 1/2. The example offers the same law for a local step and an output. [Example.variable_free_coin](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L325)

The §8.8 scheduler observes a finite history, then stops or selects an action and its law before the draw. Given a task partition of the ordinary automaton, a scheduler is fair precisely when every supported resolution is ordinary-fair for that partition. [Scheduler](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L93) · [Scheduler.Resolves](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L116) · [Scheduler.Fair](../DistributedAlgorithms/IOA/ProbabilisticExecution.lean#L175)

For the closed example, users have ordinary transitions. At a synchronized port the scheduler fixes a legal user response along with the process law before sampling. This restriction lets us recover the ordinary product from positive support. In the table below the scheduler selects one access from the initial history. Each of its two complete successors has mass 1/2 and both branches then stop. These masses follow directly from the selected law and require no path-space measure, fairness or eventual progress hypothesis. [withUsers](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L187) · [closed_step_iff](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L208) · [resolution_execution](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L223) · [sampled_frame](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L227) · [Example.successor_iff](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L307) · [Example.initialized_access](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L369)

For comparison, Leslie models coin flips at several processes and a subsequent tally. Its agreement_qualitative statement asserts the existence of a positive real number without relating it to an output event. An agreement probability against an adversarial scheduler remains a separate question. [Leslie common-coin example](https://github.com/rupakm/leslie/blob/58e58b2502b2a570e4ce4fdb6b40748c3cb30e5d/Leslie/Examples/Prob/CommonCoin.lean)

[What can one fixed access write?](#shared-memory-probabilistic) · [One-step masses in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/9/DistributedAlgorithms.SharedMemory.Probabilistic.Example.one_step_mass) · [§9.8 · Model references](#section-9-12)

<a id="section-9-12"></a>

## §9.8 · Four ways to read the shared-memory model

The references on pp. 251–252 concern different parts of a model. Use the linked chapter declarations to examine the corresponding choices about communication, operations, cost and randomization.

| Reference | Modelling question | Chapter evidence |
| --- | --- | --- |
| Lynch–Fischer [216] | An instantaneous shared access gives an execution a boundary immediately before the read and another immediately after the update. Processes communicate by observing what another access left in memory, without exchanging external events. In the chapter model, follow the internal access and inspect the heap outside the named location. | [procEffect](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L66) · [heap_frame](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L212) |
| Kruskal–Rudolph–Snir [171] | A variable type specifies what a caller may ask and which response and next value the operation produces. This distinction matters even for one cell. A read can return the old value without installing a proposal, while a read-modify-write invocation can do both in one access. | [VariableType](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L14) · [outcome](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L30) · [system_eq](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L107) |
| Dwork–Herlihy–Waarts [103] | Several processes waiting to access the same location can make that location expensive. A contention-aware analysis therefore needs to say which accesses compete and how they are charged. In §9.5 the example run contains a single access. Two admissible clocks give different elapsed times for that run. Counting competing accesses would require further information. | [accessCount](../DistributedAlgorithms/SharedMemory/Complexity.lean#L66) · [one_access_two_timings](../DistributedAlgorithms/SharedMemory/Complexity.lean#L167) |
| Lynch–Saias–Segala [208] | Separate the scheduler’s control over timing and the choice of transition from the random outcome of that transition. After seeing a write, a scheduler may choose its next action using the stored bit. At the preceding boundary it must already have chosen the law that generated the bit. The two one-step runs exhibit this order. | [Example.selected](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L291) · [Example.one_step_mass](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L341) · [Example.resolves](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L351) |

Bracketed numbers follow Lynch’s bibliography.

<a id="section-9-13"></a>

## §9.9 · Exercise evidence

Read the two 9.4 entries together. The initialized trace witnesses a violation of agreement. Characterizing the other possible behaviors is a separate obligation.

| Exercise | Scope | Status | Proof or reading context |
| --- | --- | --- | --- |
| 9.1(a) | Fair traces of the open atomic algorithm satisfy P. A process with exactly one input decides exactly once. With no input it never decides. Decisions agree and come from earlier inputs. | Proved as assigned | [fair_trace_clauses](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L431) · [fair_satisfies](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L458) |
| 9.1(b) | Additional safety specification for the open algorithm. | Deferred | [Open algorithm and scope of P](#section-9-1) |
| 9.2 | With a nonempty value domain, each user proposes once and later receives one decision. Decisions agree and have an earlier proposal as their source. | Proved as assigned | [fair_trace_outcome](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L365) · [fair_satisfies](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L390) |
| 9.3 | Alternative invariant proofs. | Deferred | [Existing proof for the closed system](#section-9-2) |
| 9.4 | Disagreement witness for the split read/write algorithm. Both processes can read an empty cell and later decide 4 and 9. | Verified witness | [visible_trace](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L203) · [reachable_disagreement](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L214) |
| 9.4 | Stronger characterization of the algorithm’s behavior. | Deferred | [Scope of the split-register example](#section-9-4) |
| 9.5 | Research question about alternative models. | Deferred | [Model references for comparison](#section-9-12) |

For deferred items the final column points to the relevant discussion.

<a id="atomic-first-agreement"></a>

## §9.1 · Example 9.1.1 · Exercise 9.1(a) · Which input wins when the slot changes before access?

Process 0 receives 4 and then 9 before it first accesses the empty shared variable. It installs 9. An input of 11 arrives before the decision, which must still report 9. A final input of 13 changes the slot after the sole decision.

| Action | Phase after action | Local input | Shared x | Local output |
| --- | --- | --- | --- | --- |
| init(0,4) | access | 4 | — | — |
| init(0,9) | access | 9 | — | — |
| access(0) | decide | 9 | 9 | 9 |
| init(0,11) | decide | 11 | 9 | 9 |
| decide(0,9) | done | 11 | 9 | 9 |
| init(0,13) | done | 13 | 9 | 9 |

Only access(0) disappears from the external trace. The finite execution is fair because its terminal task is disabled.

#### start

The register starts empty. Each process is idle with empty input and output slots.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L31)

```lean
def start : State n V := ⟨none, fun _ => ⟨.idle, none, none⟩⟩
```

#### receive

Every init replaces the local input. Only an idle process changes phase.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L37)

```lean
def receive (s : State n V) (i : Fin n) (v : V) : State n V :=
  { s with proc := Function.update s.proc i { s.proc i with phase := nextPhase (s.proc i).phase, input := some v } }
```

#### access

Use the current input when x is empty. Copy the resulting x to the local output and enter decide in the same step.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L40)

```lean
def access (s : State n V) (i : Fin n) : State n V :=
  let x := s.x <|> (s.proc i).input
  ⟨x, Function.update s.proc i { s.proc i with phase := .decide, output := x }⟩
```

#### Step

Access tests only the phase. A decision tests both the phase and the output value, then enters done. Each action preserves every other process’s record.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L47)

```lean
inductive Step : State n V → Action n V → State n V → Prop where
  | init (s i v) : Step s (.init i v) (receive s i v)
  | access (s i) (ready : (s.proc i).phase = .access) : Step s (.access i) (access s i)
  | decide (s i v) (ready : (s.proc i).phase = .decide) (out : (s.proc i).output = some v) :
      Step s (.decide i v) (finish s i)
```

#### tasks

Access and all decision labels of one process belong to its task. The environment controls every init.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L73)

```lean
def tasks : TaskPartition (system (n := n) (V := V)) where
  Task := Fin n
  member i a := owner a = some i
  nonempty i := ⟨.access i, rfl⟩
  covers a := by cases a <;> simp [LocallyControlled, system, owner]
  disjoint h g := Option.some.inj (h.symm.trans g)
```

#### history

Start from the empty state and extend the witnesses at each actual event. Past the end of a finite path the terminal state persists.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L179)

```lean
private theorem history (run : r.IsExecution system) (k : Nat) :
    History (Before r k) (r.stateAt k) := by
  induction k with
  | zero =>
    change History _ r.start
    rw [show r.start = start from run.1]
    exact ⟨(fun _ e => by cases e), fun _ => .idle⟩
  | succ k ih =>
    cases he : r.events.get? k with
    | none =>
      simp only [Path.stateAt, he]
      exact ⟨fun d hx => (ih.origin d hx).imp (fun _ => past_mono (Nat.le_succ k)),
        fun i => (ih.locals i).weaken (fun _ => past_mono (Nat.le_succ k)) (fun _ => id)⟩
    | some e =>
      obtain ⟨a,t⟩ := e
      simp only [Path.stateAt, he]
      exact step_history (run.2 k a t he) ih (fun _ => past_mono (Nat.le_succ k))
        ⟨k, Nat.lt_succ_self _, t, he⟩
```

#### register_stable

Once x contains v, every later boundary of the legal path retains v.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L211)

```lean
theorem register_stable (run : r.Legal system) {k m v} (le : k ≤ m)
    (known : (r.stateAt k).x = some v) : (r.stateAt m).x = some v :=
  propagate (P := fun s => s.x = some v) run (fun st => st.stable) le known
```

#### agreement

Carry both register values to the later of the two decision positions. The register there has one value.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L230)

```lean
theorem agreement (run : r.IsExecution system) {k m i j u v}
    (left : Event r k (.decide i u)) (right : Event r m (.decide j v)) : u = v := by
  have hu := register_stable run.2 (Nat.le_max_left k m) (decision_facts run left).1
  have hv := register_stable run.2 (Nat.le_max_right k m) (decision_facts run right).1
  exact Option.some.inj (hu.symm.trans hv)
```

#### validity

Trace the decision to x and then to the input slot that supplied x. The witnessed input can be an overwrite.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L236)

```lean
theorem validity (run : r.IsExecution system) {k i v} (e : Event r k (.decide i v)) :
    ∃ j, Before r k (.init j v) := (history run k).origin v (decision_facts run e).1
```

#### own_input

Reaching the decision phase requires an earlier input at that process. Its value may differ from the decision.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L239)

```lean
theorem own_input (run : r.IsExecution system) {k i v} (e : Event r k (.decide i v)) :
    ∃ u, Before r k (.init i u) := (decision_facts run e).2.1
```

#### decision_unique

A decision advances the process to done. Its phase can never return to decide, even if another input arrives.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L272)

```lean
theorem decision_unique (run : r.IsExecution system) {k m i u v}
    (left : Event r k (.decide i u)) (right : Event r m (.decide i v)) : k = m := by
  have impossible {a b w z} (earlier : Event r a (.decide i w))
      (later : Event r b (.decide i z)) (lt : a < b) : False := by
    have bound := level_mono run.2 i lt
    rw [(decision_facts run earlier).2.2.2, (decision_facts run later).2.2.1] at bound
    exact (by decide : ¬ 3 ≤ 2) bound
  exact Nat.le_antisymm (Nat.le_of_not_gt (impossible right left)) (Nat.le_of_not_gt (impossible left right))
```

#### fair_reaches_done

Choose a boundary attaining the greatest phase reached after activation. A pending task would stay enabled, and taking it would exceed that maximum.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L294)

```lean
/-- Choose a boundary attaining the greatest phase reached after k. A pending
task there would stay enabled forever, but acting would exceed the maximum. -/
theorem fair_reaches_done (fair : r.IsFairExecution tasks) {k i}
    (active : 0 < level ((r.stateAt k).proc i).phase) :
    ∃ m ≥ k, ((r.stateAt m).proc i).phase = .done := by
  classical
  let reached (b : Nat) := ∃ m ≥ k, level ((r.stateAt m).proc i).phase = b
  have bound (m : Nat) : level ((r.stateAt m).proc i).phase ≤ 3 := by
    cases ((r.stateAt m).proc i).phase <;> decide
  have initial : reached (level ((r.stateAt k).proc i).phase) := ⟨k, le_rfl, rfl⟩
  obtain ⟨m, km, hm⟩ := Nat.findGreatest_spec (P := reached) (bound k) initial
  have steady (j) (mj : m ≤ j) :
      level ((r.stateAt j).proc i).phase = level ((r.stateAt m).proc i).phase := by
    apply Nat.le_antisymm _ (level_mono fair.1.2 i mj)
    rw [hm]
    exact Nat.le_findGreatest (P := reached) (bound j) ⟨j, km.trans mj, rfl⟩
  refine ⟨m, km, ?_⟩
  by_contra unfinished
  have pos := Nat.lt_of_lt_of_le active (level_mono fair.1.2 i km)
  have pending : level ((r.stateAt m).proc i).phase < 3 := by
    cases h : ((r.stateAt m).proc i).phase <;> first | exact (unfinished h).elim | decide
  rcases fair.2 i with acts | disabled
  · obtain ⟨j, mj, a, t, he, member⟩ := acts m
    have strict := (step_level (fair.1.2 j a t he) i).2 member
    have post : r.stateAt (j+1) = t := by simp [Path.stateAt, he]
    rw [← post, steady j mj, steady (j+1) (Nat.le_succ_of_le mj)] at strict
    exact (Nat.lt_irrefl _ strict)
  · obtain ⟨j, mj, off⟩ := disabled m
    exact off (enabled_pending fair.1 (by rwa [steady j mj]) (by rwa [steady j mj]))
```

#### input_has_decision

Every input leaves the process active or finished. Fairness yields a finished state whose history records an actual decision.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L324)

```lean
theorem input_has_decision (fair : r.IsFairExecution tasks) {k i v}
    (e : Event r k (.init i v)) : ∃ m d, Event r m (.decide i d) := by
  obtain ⟨t, he⟩ := e
  have st : Step _ _ _ := fair.1.2 k _ t he
  cases st
  have active : 0 < level ((r.stateAt (k+1)).proc i).phase := by
    simp only [Path.stateAt, he, receive, Function.update_self]
    cases ((r.stateAt k).proc i).phase <;> decide
  obtain ⟨m, _, hm⟩ := fair_reaches_done fair active
  have loc := (history fair.1 m).locals i
  generalize hl : (r.stateAt m).proc i = l at loc hm
  cases loc with
  | done _ _ hd => obtain ⟨j, _, he⟩ := hd; exact ⟨j, _, he⟩
  | idle | access | decide => cases hm
```

#### first_input_progress

Reaching done yields a decision event. Its own earlier input places that event strictly after the first input.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L339)

```lean
theorem first_input_progress (fair : r.IsFairExecution tasks) {k i v}
    (input : Event r k (.init i v)) (first : ∀ u, ¬ Before r k (.init i u)) :
    ∃ m > k, ∃ d, Event r m (.decide i d) := by
  obtain ⟨m, d, hd⟩ := input_has_decision fair input
  obtain ⟨u, j, jm, hj⟩ := own_input fair.1 hd
  exact ⟨m, Nat.lt_of_le_of_lt (Nat.le_of_not_gt fun lt => first u ⟨j, lt, hj⟩) jm, d, hd⟩
```

#### trace_safety

Lift decision positions back to execution events. Counting retained events places each earlier input strictly before its decision in the external word.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L386)

```lean
theorem trace_safety {w : Word (Action n V)} (tr : IsTrace system w) : TraceSafety w := by
  obtain ⟨r, run, rfl⟩ := tr
  constructor
  · intro k m i j u v left right
    obtain ⟨_, _, e⟩ := (observable_iff rfl _).1 left
    obtain ⟨_, _, f⟩ := (observable_iff rfl _).1 right
    exact agreement run e f
  · intro k i v hit
    obtain ⟨j, rfl, e⟩ := (observable_iff rfl _).1 hit
    obtain ⟨p, h⟩ := validity run e
    obtain ⟨m, lt, input⟩ := observable_before rfl h
    exact ⟨m, lt, p, input⟩
  · intro k m i u v left right
    obtain ⟨j, rfl, e⟩ := (observable_iff rfl _).1 left
    obtain ⟨l, rfl, f⟩ := (observable_iff rfl _).1 right
    exact congrArg (visibleCount r) (decision_unique run e f)
  · intro k i v hit
    obtain ⟨j, rfl, e⟩ := (observable_iff rfl _).1 hit
    obtain ⟨u, h⟩ := own_input run e
    obtain ⟨m, lt, input⟩ := observable_before rfl h
    exact ⟨m, lt, u, input⟩
```

#### trace_first_input

Lift the first visible input into the execution and project its later decision back into the word. An input in done leaves the process finished.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L411)

```lean
/-- Fair progress on the external word, even when later inputs overwrite the slot. -/
theorem trace_first_input {w : Word (Action n V)} (tr : IsFairTrace tasks w) {i k}
    (input : InputAt w i k) (first : ∀ j < k, ¬ InputAt w i j) :
    ∃ m > k, DecisionAt w i m := by
  obtain ⟨r, fair, rfl⟩ := tr
  obtain ⟨v, hit⟩ := input
  obtain ⟨j, rfl, e⟩ := (observable_iff rfl _).1 hit
  have firstEvent u (h : Before r j (.init i u)) : False := by
    obtain ⟨m, lt, earlier⟩ := observable_before rfl h
    exact first m lt ⟨u, earlier⟩
  obtain ⟨l, lt, d, dec⟩ := first_input_progress fair e firstEvent
  exact ⟨_, visible_order rfl e lt, d, (observable_iff rfl _).2 ⟨l, rfl, dec⟩⟩
```

#### Clauses

For each process, exactly one input implies exactly one decision, and no input implies no decision. All decisions agree, and each value occurs in a strictly earlier input.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L424)

```lean
/-- The four clauses quantify only over positions and values of the external word. -/
structure Clauses (w : Word (Action n V)) : Prop where
  one : ∀ i, (∃! k, InputAt w i k) → ∃! m, DecisionAt w i m
  none : ∀ i, (¬ ∃ k, InputAt w i k) → ¬ ∃ m, DecisionAt w i m
  agree : ∀ {k m i j u v}, w.get? k = some (.decide i u) → w.get? m = some (.decide j v) → u = v
  valid : ∀ {k i v}, w.get? k = some (.decide i v) → ∃ m < k, ∃ j, w.get? m = some (.init j v)
```

#### fair_trace_clauses

A unique input is the first input. Fair progress supplies a decision and trace safety supplies uniqueness, provenance, and agreement.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L431)

```lean
theorem fair_trace_clauses {w : Word (Action n V)} (tr : IsFairTrace tasks w) : Clauses w := by
  obtain ⟨r, fair, obs⟩ := tr
  have safe := trace_safety ⟨r, fair.1, obs⟩
  refine ⟨?_, ?_, safe.agreement, safe.validity⟩
  · rintro i ⟨k, input, only⟩
    obtain ⟨m, _, dec⟩ := trace_first_input ⟨r, fair, obs⟩ input
      (fun j lt earlier => (Nat.ne_of_lt lt) (only j earlier))
    refine ⟨m, dec, ?_⟩
    rintro j ⟨u, hu⟩
    obtain ⟨v, hv⟩ := dec
    exact safe.unique hu hv
  · rintro i empty ⟨m, v, hv⟩
    obtain ⟨k, _, u, hu⟩ := safe.own_input hv
    exact empty ⟨k, u, hu⟩
```

#### fair_satisfies

The input and output signatures match. Every fair observable word of the automaton belongs to the specification.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L458)

```lean
/-- Exercise 9.1(a). The fair trace language is included in the specification. -/
theorem fair_satisfies : (specification (n := n) (V := V)).FairSatisfies tasks := by
  have matched : (interface (n := n) (V := V)).Matches system := by
    constructor <;> intro a <;> cases a <;> simp [interface, system]
  refine ⟨matched, fun w tr => ⟨?_, fair_trace_clauses tr⟩⟩
  obtain ⟨r, _, rfl⟩ := tr
  rw [matched.external_eq]
  exact r.actions.over_filter (external system)
```

#### fair_trace_transfer

An automaton with matching interface inherits the specification when each of its fair traces is a fair trace here. The proof transfers the same word.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L467)

```lean
/-- Transfer along inclusion of actual fair external words. The implementing
automaton may use different states, hidden steps, and task classes. -/
theorem fair_trace_transfer {S : Type} {B : Automaton S (Action n V)} (P : TaskPartition B)
    (matchesSig : interface.Matches B)
    (included : ∀ w, IsFairTrace P w → IsFairTrace tasks w) : specification.FairSatisfies P :=
  ⟨matchesSig, fun w tr => fair_satisfies.2 w (included w tr)⟩
```

<a id="closed-user-agreement"></a>

## §9.2 · Example 9.2.1 · Exercise 9.2 · How can both users decide 9 when the first proposal is 4?

User 0 sends 4 and user 1 sends 9. Both are waiting when process 1 takes the first atomic access. Follow the user records through the two decision handoffs.

| Event | Shared x | User 0 | User 1 |
| --- | --- | --- | --- |
| init(0,4) | — | wait | request |
| init(1,9) | — | wait | wait |
| access(1) | 9 | wait | wait |
| access(0) | 9 | wait | wait |
| decide(0,9) | 9 | done(9) | wait |
| decide(1,9) | 9 | done(9) | done(9) |

The two access steps disappear from the trace. All four tasks are disabled at the final boundary, so this finite execution is fair.

#### requesting

The user can choose its proposal. Its decision slot is empty and its error bit is clear.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L21)

```lean
def requesting : User V := ⟨.request, none, false⟩
```

#### accept

A waiting user records the delivered value. A delivery in request or done sets the error bit. Once set, the bit and the rest of the state survive every later input.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L25)

```lean
def accept (u : User V) (v : V) : User V :=
  if u.error then u else if u.phase = .wait then ⟨.done, some v, false⟩
  else {u with error := true}
```

#### userStep

All proposal values share the request-or-error guard. A healthy sender moves to wait. In error both an init and a dummy can leave the state as it is.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L38)

```lean
def userStep (u : User V) (a : Action n V) (t : User V) : Prop :=
  match a with
  | .init .. => (u.phase = .request ∨ u.error = true) ∧ t = send u
  | .decide _ v => t = accept u v
  | .dummy .. => u.error = true ∧ t = u
  | .access .. => False
```

#### user

A user participates only in its own init, decide and dummy. Every state accepts a decide for this endpoint.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L45)

```lean
def user (i : Fin n) : Automaton (User V) (Action n V) where
  role a := if i = target a then userRole a else .absent
  initial u := u = requesting
  step u a t := i = target a ∧ userStep u a t
  initialized := ⟨_, rfl⟩
  step_labeled := by
    rintro u a t ⟨eq, st⟩
    simp only [eq, ite_true]
    cases a <;> first | exact st.elim | intro e; cases e
  input_enabled := by
    intro u a h
    split at h
    · rename_i eq
      cases a <;> first | exact ⟨_, eq, rfl⟩ | cases h
    · cases h
```

#### userTasks

There is one task at this user. Executing dummy serves the same fairness obligation as emitting a proposal.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L61)

```lean
def userTasks (i : Fin n) : TaskPartition (user (V := V) i) where
  Task := Unit
  member _ a := LocallyControlled (user i) a
  nonempty _ := ⟨.dummy i, Or.inr (by simp [user, target, userRole])⟩
  covers _ := ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  disjoint _ _ := Subsingleton.elim ..
```

#### errorRun

The open environment delivers a decision at position zero. From the next boundary on, the user takes dummy forever.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L68)

```lean
/-- A premature decision followed by dummy forever. All events after the
first belong to the same user task, although the user never supplies a value. -/
def errorRun (i : Fin n) (v : V) : Path (User V) (Action n V) :=
  let failed := accept requesting v
  ⟨requesting, Word.ofStream fun
    | 0 => (.decide i v, failed)
    | _+1 => (.dummy i, failed)⟩
```

#### open_error_fair

The first step sets error. Every suffix contains a dummy belonging to the user task, and the entire infinite execution contains no init.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L76)

```lean
theorem open_error_fair (i : Fin n) (v : V) :
    (errorRun i v).IsFairExecution (userTasks i) ∧
    (∀ k, ((errorRun i v).stateAt (k+1)).error = true) ∧
    (∀ k u t, (errorRun i v).events.get? k ≠ some (.init i u, t)) := by
  have failed k : (errorRun i v).stateAt (k+1) = accept requesting v := by cases k <;> rfl
  refine ⟨⟨⟨rfl, ?_⟩, ?_⟩, fun k => by rw [failed]; rfl, ?_⟩
  · intro k a t hit
    cases k with
    | zero => cases hit; exact ⟨rfl, rfl⟩
    | succ k => cases hit; rw [failed]; exact ⟨rfl, rfl, rfl⟩
  · intro c
    left
    intro k
    exact ⟨k+1, Nat.le_succ k, .dummy i, _, rfl, Or.inr (by simp [user, target, userRole])⟩
  · intro k u t
    cases k <;> intro h <;> cases h
```

#### component

One coordinate holds the algorithm, including x and all process records. Each remaining coordinate holds a single user.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L98)

```lean
def component : (c : Option (Fin n)) → Automaton (Coordinate V c) (Action n V)
  | none => AtomicFirstAgreement.system
  | some i => user i
```

#### compatible

A user controls its proposal and the algorithm controls the matching decision. Access and dummy each belong to a single signature.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L106)

```lean
theorem compatible : FamilyCompatible (component (n := n) (V := V)) where
  pairwise := by
    intro c d ne a
    cases c with
    | none =>
      cases d with
      | none => exact (ne rfl).elim
      | some j =>
        by_cases hit : j = target a <;> cases a <;>
          simp [component, AtomicFirstAgreement.system, user, hit, userRole]
    | some i =>
      cases d with
      | none =>
        by_cases hit : i = target a <;> cases a <;>
          simp [component, AtomicFirstAgreement.system, user, hit, userRole]
      | some j =>
        by_cases hi : i = target a <;> by_cases hj : j = target a
        · exact (ne (congrArg some (hi.trans hj.symm))).elim
        all_goals cases a <;> simp_all [component, user, userRole]
  finite_participation := by
    intro a
    refine ⟨(none :: (List.finRange n).map some).filter (fun c => signature (component c) a), ?_⟩
    intro c
    cases c <;> simp [signature]
```

#### system

The family product requires all participants to take a shared action together. Every other coordinate keeps its old state.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L132)

```lean
noncomputable abbrev system := familyProduct (component (n := n) (V := V)) compatible
```

#### tasks

A product task names its component and its local class. A process taking access serves its own task. The user at the same index has a separate fairness obligation.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L133)

```lean
abbrev tasks := familyTaskPartition (compatible (n := n) (V := V)) partition
```

#### closed_role

Closing the system makes init an output. Decide remains an output. Both kinds of private step disappear when the observable word is formed.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L136)

```lean
theorem closed_role (a : Action n V) : system.role a =
    match a with
    | .init .. | .decide .. => .output
    | .access .. | .dummy .. => .internal := by
  change familyRole component a = _
  cases a with
  | init i v =>
    simpa [component, user, target, userRole] using
      familyRole_of_participant component compatible (some i) (.init i v)
  | dummy i =>
    simpa [component, user, target, userRole] using
      familyRole_of_participant component compatible (some i) (.dummy i : Action n V)
  | access i => exact familyRole_of_participant component compatible none (.access i)
  | decide i v => exact familyRole_of_participant component compatible none (.decide i v)
```

#### expected

The user waits throughout access and decide. The process already has its local output after access, but the user learns it only when decide is delivered.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L153)

```lean
/-- The user learns its decision on the visible handoff, after the process has accessed the register. -/
def expected (l : Local V) : User V :=
  match l.phase with
  | .idle => requesting
  | .access | .decide => ⟨.wait, none, false⟩
  | .done => ⟨.done, l.output, false⟩
```

#### local_step

Check both participants at the named process. A simultaneous decision reaches a waiting user, and a dummy guard contradicts the healthy state.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L160)

```lean
private theorem local_step {p q : AtomicFirstAgreement.State n V} {u z : User V}
    {a : Action n V} {i : Fin n}
    (alg : Participates AtomicFirstAgreement.system p a q)
    (usr : Participates (user i) u a z) (sync : u = expected (p.proc i)) :
    z = expected (q.proc i) ∧
      (z.phase = .request ↔ u.phase = .request ∧ ∀ v, a ≠ .init i v) := by
  subst u
  cases a with
  | dummy j =>
    change q = p at alg
    subst q
    by_cases same : i = j
    · subst j
      simp [Participates, user, target, userRole, userStep] at usr
      have err := usr.1
      cases hp : (p.proc i).phase <;> simp [expected, hp, requesting] at err
    · simp [Participates, user, target, same] at usr
      simp [usr]
  | init j v =>
    change AtomicFirstAgreement.Step p (.init j v) q at alg
    cases alg
    by_cases same : i = j
    · subst j
      simp [Participates, user, target, userRole, userStep] at usr
      cases hp : (p.proc i).phase <;>
        simp_all [expected, requesting, receive, nextPhase, send]
    · simp [Participates, user, target, same] at usr
      simp [usr, receive, Function.update_of_ne same, Ne.symm same]
  | access j =>
    change AtomicFirstAgreement.Step p (.access j) q at alg
    cases alg with
    | access _ ready =>
      have unchanged : z = expected (p.proc i) := by
        by_cases same : i = j <;> simpa [Participates, user, target, userRole, same] using usr
      by_cases same : i = j
      · subst j
        simp [unchanged, access, expected, ready]
      · simp [unchanged, access, Function.update_of_ne same]
  | decide j v =>
    change AtomicFirstAgreement.Step p (.decide j v) q at alg
    cases alg with
    | decide _ _ ready out =>
      by_cases same : i = j
      · subst j
        simp [Participates, user, target, userRole, userStep] at usr
        simp [usr, ready, out, finish, expected, accept]
      · simp [Participates, user, target, same] at usr
        simp [usr, finish, Function.update_of_ne same]
```

#### reachable_sync

Induction identifies the actual user record and characterizes request by the absence of an earlier init. After the end of a finite execution the final boundary repeats.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L226)

```lean
/-- At every ordinary execution boundary the phase and decision agree with the
process, and request means that no earlier event supplied this user. -/
theorem reachable_sync (run : r.IsExecution system) (k : Nat) (i : Fin n) :
    r.stateAt k (some i) = expected ((r.stateAt k none).proc i) ∧
    ((r.stateAt k (some i)).phase = .request ↔ NoInitBefore r k i) := by
  induction k with
  | zero =>
    have alg : r.start none = AtomicFirstAgreement.start := run.1 none
    have usr : r.start (some i) = requesting := run.1 (some i)
    simp [Path.stateAt, alg, usr, expected, AtomicFirstAgreement.start, requesting, NoInitBefore]
  | succ k ih =>
    rw [noInit_succ]
    cases he : r.events.get? k with
    | none => simpa [Path.stateAt, he, Event, ih.2] using ih.1
    | some e =>
      obtain ⟨a,t⟩ := e
      have st := run.2 k a t he
      have h := local_step (st.2 none) (st.2 (some i)) ih.1
      simpa [Path.stateAt, he, Event, ih.2, eq_comm] using h
```

#### error_free

Every synchronized user record has a clear error bit, including the done record holding the decision.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L246)

```lean
theorem error_free (run : r.IsExecution system) (k : Nat) (i : Fin n) :
    (r.stateAt k (some i)).error = false := by
  rw [(reachable_sync run k i).1]
  cases h : ((r.stateAt k none).proc i).phase <;> simp [expected, h, requesting]
```

#### init_unique

An enabled reachable init requires request. A second init would therefore certify that the first never occurred.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L259)

```lean
theorem init_unique (run : r.IsExecution system) {k m i u v}
    (first : Event r k (.init i u)) (second : Event r m (.init i v)) : k = m :=
  Nat.le_antisymm (Nat.le_of_not_gt fun h => init_first run first m h v second)
    (Nat.le_of_not_gt fun h => init_first run second k h u first)
```

#### decision_order

Deciding requires the process decision phase, so its user is waiting. The prefix characterization supplies a strictly earlier init at that endpoint.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L264)

```lean
/-- Even a finite unfair prefix containing a decision contains its own earlier request. -/
theorem decision_order (run : r.IsExecution system) {k i v} (e : Event r k (.decide i v)) :
    ∃ j < k, ∃ u, Event r j (.init i u) := by
  classical
  by_contra! missing
  have req := (reachable_sync run k i).2.mpr missing
  obtain ⟨t, he⟩ := e
  have alg : AtomicFirstAgreement.Step _ _ _ := (run.2 k _ t he).2 none
  have ready : ((r.stateAt k none).proc i).phase = .decide := by
    generalize t none = q at alg
    cases alg
    assumption
  simp [(reachable_sync run k i).1, expected, ready] at req
```

#### fair_supply

Without any proposal the user remains in request. Choose a value in V to witness enabledness. Fairness forces its task to act, and error exclusion rules out dummy.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L284)

```lean
theorem fair_supply [Nonempty V] (fair : r.IsFairExecution tasks) (i : Fin n) :
    ∃ k v, Event r k (.init i v) := by
  classical
  by_contra! missing
  rcases fair.2 ⟨some i, ()⟩ with acts | disabled
  · obtain ⟨k, _, a, t, he, member⟩ := acts 0
    rcases user_member member with ⟨v, rfl⟩ | rfl
    · exact missing k v ⟨t, he⟩
    · have usr := (fair.1.2 k _ t he).2 (some i)
      simp [Participates, component, user, userRole, target, userStep, error_free fair.1] at usr
  · obtain ⟨k, _, off⟩ := disabled 0
    have req := (reachable_sync fair.1 k i).2.mpr (fun j _ => missing j)
    apply off
    apply (family_task_enabled_iff compatible partition _ (some i) ()).2
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨.init i v, _, Or.inl (by simp [user, target, userRole]), rfl, Or.inl req, rfl⟩
```

#### fair_response

Project the fair run onto the algorithm and apply its response theorem. Lift that decision event back. Its earlier own proposal must be the unique one we started from.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L314)

```lean
theorem fair_response (fair : r.IsFairExecution tasks) {k i u} (input : Event r k (.init i u)) :
    ∃ m > k, ∃ v, Event r m (.decide i v) := by
  have localFair := family_fair_execution_projection compatible partition r fair none
  have hit := (projected_event (a := .init i u) rfl).2 ⟨k, rfl, input⟩
  obtain ⟨p, v, dec⟩ := AtomicFirstAgreement.input_has_decision localFair hit
  obtain ⟨m, _, he⟩ := (projected_event rfl).1 dec
  obtain ⟨j, jm, w, own⟩ := decision_order fair.1 he
  exact ⟨m, init_unique fair.1 own input ▸ jm, v, he⟩
```

#### projected_word

Every visible letter is shared with the algorithm. Filtering the closed word by the algorithm signature therefore retains each letter in order.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L323)

```lean
/-- The algorithm participates in every visible closed event. Projection can
erase dummy events but preserves the entire external word, including its order. -/
theorem projected_word (r : Run n V) :
    (projected r).observable AtomicFirstAgreement.system = r.observable system := by
  change (r.project (component none) (fun s => s none)).observable (component none) = _
  rw [← family_observable_projection compatible r none]
  unfold Path.observable
  rw [Word.filter_filter]
  congr 1
  funext a
  cases a <;> simp [external, closed_role, signature, component, AtomicFirstAgreement.system]
```

#### trace_safety

Projection carries agreement, validity, decision uniqueness and own-input order from the algorithm. Reachable input uniqueness also survives erasure of hidden steps.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L349)

```lean
theorem trace_safety {w : Word (Action n V)} (tr : IsTrace system w) :
    TraceSafety w ∧ ∀ {i k m}, InputAt w i k → InputAt w i m → k = m := by
  obtain ⟨r, run, rfl⟩ := tr
  refine ⟨AtomicFirstAgreement.trace_safety
    ⟨_, family_execution_projection compatible r run none, projected_word r⟩, ?_⟩
  rintro i k m ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨j, rfl, e⟩ := visible_input.mp hu
  obtain ⟨l, rfl, f⟩ := visible_input.mp hv
  rw [init_unique run e f]
```

#### Outcome

For each endpoint the word itself has unique proposal and decision positions in increasing order. Every decision agrees and its value occurred in an earlier proposal.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L359)

```lean
structure Outcome (w : Word (Action n V)) : Prop where
  exchange : ∀ i, ∃ k m, k < m ∧ InputAt w i k ∧ DecisionAt w i m ∧
    (∀ j, InputAt w i j → j = k) ∧ (∀ j, DecisionAt w i j → j = m)
  agreement : ∀ {k m i j u v}, w.get? k = some (.decide i u) → w.get? m = some (.decide j v) → u = v
  validity : ∀ {k i v}, w.get? k = some (.decide i v) → ∃ j < k, ∃ p, w.get? j = some (.init p v)
```

#### fair_trace_outcome

Fair supply gives the unique input position. First-input progress on the projected fair trace gives the later decision, and ordinary safety identifies every other decision witness.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L365)

```lean
theorem fair_trace_outcome [Nonempty V] {w : Word (Action n V)} (tr : IsFairTrace tasks w) :
    Outcome w := by
  obtain ⟨r, fair, rfl⟩ := tr
  obtain ⟨safe, only⟩ := trace_safety ⟨r, fair.1, rfl⟩
  refine ⟨?_, safe.agreement, safe.validity⟩
  intro i
  obtain ⟨j, v, e⟩ := fair_supply fair i
  have input : InputAt (r.observable system) i _ := ⟨v, visible_input.mpr ⟨j, rfl, e⟩⟩
  have trA : IsFairTrace AtomicFirstAgreement.tasks (r.observable system) :=
    ⟨_, family_fair_execution_projection compatible partition r fair none, projected_word r⟩
  obtain ⟨m, lt, d, hd⟩ := AtomicFirstAgreement.trace_first_input trA input
    (fun k hk earlier => (Nat.ne_of_lt hk) (only earlier input))
  exact ⟨_, m, lt, input, ⟨d, hd⟩, fun _ hj => only hj input, fun _ ⟨_, hj⟩ => safe.unique hj hd⟩
```

#### Q

Membership tests the visible alphabet and the ordered exchanges, agreement and validity of the word.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L385)

```lean
def Q : TraceProperty (Action n V) where
  sig := interface
  accepts w := w.Over interface.external ∧ Outcome w
  accepts_over := And.left
```

#### fair_satisfies

The external signatures match. Unpacking an arbitrary fair trace supplies the execution witness used to prove membership in Q.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L390)

```lean
/-- Exercise 9.2. Every actual fair external word belongs to Q. -/
theorem fair_satisfies [Nonempty V] : (Q (n := n) (V := V)).FairSatisfies tasks := by
  have matched : (interface (n := n) (V := V)).Matches system := by
    constructor <;> intro a <;> cases a <;> simp [closed_role, interface]
  refine ⟨matched, fun w tr => ⟨?_, fair_trace_outcome tr⟩⟩
  obtain ⟨r, _, rfl⟩ := tr
  rw [matched.external_eq]
  exact r.actions.over_filter _
```

<a id="shared-memory-local-replay"></a>

## §§9.1–9.3 · Which changes can a solo fragment tolerate?

Process 0 reads a count into its local state. Its user controls a send port. Compare three changes to the starting state, then follow the same labelled steps through the general proof.

| Starting change | Action at process 0 | Consequence |
| --- | --- | --- |
| count changes from 4 to 9 | read count | Enabled in both states. The local result changes from 4 to 9. |
| User 0 changes from true to false | send | The algorithm accepts the input in both states. Only the first user can send. |
| Process 1 changes from 7 to 23 and user 1 from true to false | send, read count, increment | All three labels and all three successor views match. |

The last local action admits both staying at 4 and moving to 5. Replay can match the chosen move to 5.

#### Signature

Each variable has its own value type. Each of the n processes can have distinct process states, user states and action labels.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L15)

```lean
structure Signature (n : Nat) where
  Var : Type
  Value : Var → Type
  Proc : Fin n → Type
  User : Fin n → Type
  Port : Fin n → Direction → Type
  Local : Fin n → Type
  Access : Fin n → Var → Type
  Private : Fin n → Type
```

#### Op

A port carries its direction. An access names one variable, which determines the type of its access label.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L27)

```lean
inductive Op (M : Signature n) (i : Fin n) where
  | port (d : Direction) (a : M.Port i d)
  | internal (a : M.Local i)
  | access (x : M.Var) (a : M.Access i x)
  | user (a : M.Private i)
```

#### Action

The first coordinate of every label gives its unique process index, including for a private user action.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L33)

```lean
abbrev Action (M : Signature n) := (i : Fin n) × Op M i
```

#### Rules

Read the arguments of ready and outcome. Once ready holds, accessTotal supplies at least one outcome for every old value. The two port input clauses make each receiving endpoint receptive.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L43)

```lean
/-- Each primitive sees only its typed arguments. The totality clauses describe
receptive port endpoints and the existence of an outcome for each ready access. -/
structure Rules (M : Signature n) where
  procStart : (i : Fin n) → M.Proc i → Prop
  varStart : (x : M.Var) → M.Value x → Prop
  userStart : (i : Fin n) → M.User i → Prop
  procInit : ∀ i, ∃ p, procStart i p
  varInit : ∀ x, ∃ v, varStart x v
  userInit : ∀ i, ∃ u, userStart i u
  port : {i : Fin n} → {d : Direction} → M.Port i d → M.Proc i → M.Proc i → Prop
  localStep : {i : Fin n} → M.Local i → M.Proc i → M.Proc i → Prop
  ready : {i : Fin n} → {x : M.Var} → M.Access i x → M.Proc i → Prop
  outcome : {i : Fin n} → {x : M.Var} → M.Access i x →
    M.Proc i → M.Value x → M.Proc i → M.Value x → Prop
  accessTotal : ∀ {i x} (a : M.Access i x) p, ready a p →
    ∀ v, ∃ q w, outcome a p v q w
  userPort : {i : Fin n} → {d : Direction} → M.Port i d → M.User i → M.User i → Prop
  privateStep : {i : Fin n} → M.Private i → M.User i → M.User i → Prop
  procInput : ∀ {i} (a : M.Port i .input) p, ∃ q, port a p q
  userInput : ∀ {i} (a : M.Port i .output) u, ∃ v, userPort a u v
```

#### procEffect

A port or local computation preserves the store. An access consults the guard and the relation for its named cell. Every other cell retains its value.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L66)

```lean
/-- A memory access fixes every unnamed variable. A private user action
contributes an identity transition on the algorithm side of the product. -/
def procEffect (op : Op M i) (p : M.Proc i) (h : Heap M) (q : M.Proc i) (k : Heap M) : Prop :=
  match op with
  | .port _ a => R.port a p q ∧ k = h
  | .internal a => R.localStep a p q ∧ k = h
  | .access x a => R.ready a p ∧ R.outcome a p (h x) q (k x) ∧ ∀ y, y ≠ x → k y = h y
  | .user _ => q = p ∧ k = h
```

#### userEffect

The owner’s user participates in both directions of its port. An algorithm-internal event leaves the user at its old state.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L75)

```lean
def userEffect (op : Op M i) (u v : M.User i) : Prop :=
  match op with
  | .port _ a => R.userPort a u v
  | .user a => R.privateStep a u v
  | .internal _ | .access .. => v = u
```

#### closed

Apply the Chapter 8 IOA product to the shared-memory algorithm and its vector of users.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L147)

```lean
def closed := product (system R) (users R) (compatible R)
```

#### initial_iff

Check each process, variable and user against its own start predicate. These choices are independent.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L149)

```lean
theorem initial_iff (s : State M) : (closed R).initial s ↔
    ((∀ i, R.procStart i (s.1.proc i)) ∧ ∀ x, R.varStart x (s.1.heap x)) ∧
    ∀ i, R.userStart i (s.2 i) := Iff.rfl
```

#### closed_step_iff

Product participation reduces to the two framed effects. This also covers a component that stutters because the action is absent.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L190)

```lean
/-- Expand the IOA product. Both port endpoints move, and any side absent
from the label has exactly its identity effect. -/
theorem closed_step_iff {s t : State M} {a : Action M} :
    (closed R).step s a t ↔ systemEffect R s.1 a t.1 ∧ usersEffect R s.2 a t.2 := by
  have present : combinedRole (systemRole a) (usersRole a) ≠ .absent := by
    obtain ⟨i, op⟩ := a
    cases op with
    | port d b => cases d <;> simp [combinedRole, systemRole, usersRole]
    | _ => simp [combinedRole, systemRole, usersRole]
  exact (and_iff_right present).trans (and_congr (system_participates ..) (users_participate ..))
```

#### other_actor_frame

At every other process index both the algorithm record and user record persist.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L203)

```lean
theorem other_actor_frame {s t : State M} {a : Action M} (step : (closed R).step s a t)
    {j} (other : j ≠ a.1) : t.1.proc j = s.1.proc j ∧ t.2 j = s.2 j := by
  obtain ⟨sys, usr⟩ := (closed_step_iff R).mp step
  exact ⟨sys.2 j other, usr.2 j other⟩
```

#### heap_frame

An access fixes each cell except its named one. For all other actions the condition holds at every cell.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L212)

```lean
theorem heap_frame {s t : State M} {i} {op : Op M i} (step : (closed R).step s ⟨i,op⟩ t)
    {y} (other : touched op ≠ some y) : t.1.heap y = s.1.heap y := by
  have effect := ((closed_step_iff R).mp step).1.1
  cases op with
  | access x a => exact effect.2.2 y (fun eq => other (congrArg some eq.symm))
  | _ => exact congrFun effect.2 y
```

#### access_enabled_iff

To construct a step, take an outcome for the current value and update just the owner and its named variable. Inverting any such step recovers the guard.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L219)

```lean
theorem access_enabled_iff {s : State M} (a : M.Access i x) :
    (∃ t, (closed R).step s ⟨i,.access x a⟩ t) ↔ R.ready a (s.1.proc i) := by
  classical
  constructor
  · rintro ⟨t, st⟩
    exact ((closed_step_iff R).mp st).1.1.1
  · intro ready
    obtain ⟨q,w,out⟩ := R.accessTotal a _ ready (s.1.heap x)
    refine ⟨(⟨Function.update s.1.proc i q, Function.update s.1.heap x w⟩, s.2),
      (closed_step_iff R).mpr ⟨⟨⟨ready, ?_, ?_⟩, ?_⟩, rfl, fun _ _ => rfl⟩⟩
    · simpa using out
    · exact fun _ ne => Function.update_of_ne ne ..
    · exact fun _ ne => Function.update_of_ne ne ..
```

#### port_enabled_iff

Both local transition relations must admit a successor. The input direction on the receiving side always admits one.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L247)

```lean
/-- A synchronized port needs a transition at each endpoint, both at its owner. -/
theorem port_enabled_iff {s : State M} (b : M.Port i d) :
    (∃ t, (closed R).step s ⟨i,.port d b⟩ t) ↔
      (∃ q, R.port b (s.1.proc i) q) ∧ ∃ v, R.userPort b (s.2 i) v := by
  constructor
  · rintro ⟨t, step⟩
    obtain ⟨sys, usr⟩ := (closed_step_iff R).mp step
    exact ⟨⟨_, sys.1.1⟩, _, usr.1⟩
  · rintro ⟨⟨q, hq⟩, v, hv⟩
    refine ⟨(⟨Function.update s.1.proc i q, s.1.heap⟩, Function.update s.2 i v),
      (closed_step_iff R).mpr ⟨⟨⟨?_, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
      ?_, fun _ ne => Function.update_of_ne ne ..⟩⟩
    · simpa using hq
    · simpa [userEffect] using hv
```

#### view

Read the local process, its paired user and the whole dependent tuple of shared values.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L262)

```lean
/-- The §9.3 state view includes the entire dependent tuple of shared values. -/
def view (i : Fin n) (s : State M) := (s.1.proc i, s.2 i, s.1.heap)
```

#### Indistinguishable

Compare the two state views at a fixed index. The definition can be applied at an arbitrary execution boundary.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L265)

```lean
def Indistinguishable (i : Fin n) (s t : State M) := view i s = view i t
```

#### replay_step

Use the original successor’s owner coordinates and store. Keep the second state’s other coordinates. Equality of the initial views supplies the same arguments to each primitive.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L267)

```lean
theorem replay_step {s t u : State M} {a : Action M}
    (same : Indistinguishable a.1 s u) (step : (closed R).step s a t) :
    ∃ v, (closed R).step u a v ∧ Indistinguishable a.1 t v := by
  obtain ⟨proc, user, heap⟩ : s.1.proc a.1 = u.1.proc a.1 ∧ s.2 a.1 = u.2 a.1 ∧
      s.1.heap = u.1.heap := by simpa [Indistinguishable, view] using same
  let v : State M := (⟨Function.update u.1.proc a.1 (t.1.proc a.1), t.1.heap⟩,
    Function.update u.2 a.1 (t.2 a.1))
  obtain ⟨sys, usr⟩ := (closed_step_iff R).mp step
  refine ⟨v, (closed_step_iff R).mpr ⟨⟨?_, fun _ ne => Function.update_of_ne ne ..⟩,
    ⟨?_, fun _ ne => Function.update_of_ne ne ..⟩⟩, ?_⟩
  · simpa [v, ← proc, ← heap] using sys.1
  · simpa [v, ← user] using usr.1
  · simp [Indistinguishable, view, v]
```

#### viewedEvents

Keep each full action label paired with its successor view. Equality of the lists preserves order, length and all intermediate views.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L300)

```lean
/-- Equality of these lists aligns the full labels and the views immediately
after each event, including repeated labels and internal actions. -/
def viewedEvents (i : Fin n) (xs : List (Action M × State M)) :=
  xs.map fun (a,t) => (a, view i t)
```

#### replay_fragment

Induct on the original list of events. The first matching step establishes the view equality needed to replay the particular remaining suffix.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L305)

```lean
/-- Replay this particular legal finite fragment, starting from any state
with the same view. The empty fragment also replays. -/
theorem replay_fragment {i : Fin n} {s u : State M} {xs : List (Action M × State M)}
    (same : Indistinguishable i s u) (legal : (Path.ofList s xs).Legal (closed R))
    (solo : ∀ e ∈ xs, e.1.1 = i) :
    ∃ ys, (Path.ofList u ys).Legal (closed R) ∧ viewedEvents i xs = viewedEvents i ys := by
  induction xs generalizing s u with
  | nil =>
    exact ⟨[], fun k _ _ hit => by simp [Path.ofList, Word.ofList] at hit, rfl⟩
  | cons e xs ih =>
    obtain ⟨a,t⟩ := e
    have owner := solo (a,t) (by simp)
    obtain ⟨step, tail⟩ := legal_cons_iff.mp legal
    obtain ⟨v, matchStep, next⟩ := replay_step (owner ▸ same) step
    obtain ⟨ys, matchTail, views⟩ := ih (owner ▸ next) tail (fun e he => solo e (by simp [he]))
    refine ⟨(a,v)::ys, legal_cons_iff.mpr ⟨matchStep, matchTail⟩, ?_⟩
    exact List.cons_eq_cons.mpr ⟨Prod.ext rfl (owner ▸ next), views⟩
```

<a id="split-register-agreement"></a>

## §9.4 · How can two processes decide differently after reading the same empty register?

Follow the saved outputs across the two writes. Each row shows the state after the action. The symbol ∅ marks an empty slot.

| Action | Register | Output at 0 | Output at 1 |
| --- | --- | --- | --- |
| init(0,4) | ∅ | ∅ | ∅ |
| init(1,9) | ∅ | ∅ | ∅ |
| read(0) | ∅ | 4 | ∅ |
| read(1) | ∅ | 4 | 9 |
| write(0,4) | 4 | 4 | 9 |
| write(1,9) | 9 | 4 | 9 |
| decide(0,4) | 9 | 4 | 9 |
| decide(1,9) | 9 | 4 | 9 |

Only the two inputs and two decisions are visible. By the time 9 replaces 4 in the register, both processes have already saved what they will announce.

#### VariableType

The variable has a designated initial value. Its transformer computes the response and the next contents together for each invocation and old value.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L14)

```lean
/-- A deterministic shared variable specifies a single starting value. -/
structure VariableType where
  Value : Type
  initial : Value
  Invocation : Type
  Response : Type
  apply : Invocation → Value → Response × Value
```

#### AccessRule

The chosen invocation has a local guard. For every possible old value, a ready caller admits a local successor for the response that the variable returns.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L22)

```lean
/-- One labelled access invokes a fixed operation. Its local relation may allow
several successors for the same response. -/
structure AccessRule (T : VariableType) (L : Type) where
  invocation : T.Invocation
  ready : L → Prop
  next : L → T.Response → L → Prop
  total : ∀ p, ready p → ∀ x, ∃ q, next p (T.apply invocation x).1 q
```

#### outcome

The response constrains the local successor. The other projection fixes the new variable value, even when several local successors satisfy the relation.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L30)

```lean
/-- Both projections come from the same invocation on the prestate. -/
def AccessRule.outcome {T L} (a : AccessRule T L) (p : L) (x : T.Value)
    (q : L) (y : T.Value) : Prop :=
  let result := T.apply a.invocation x
  a.next p result.1 q ∧ y = result.2
```

#### enabled_iff

Fix the label and local state. Totality supplies an outcome at any cell value whenever the guard holds.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L36)

```lean
theorem AccessRule.enabled_iff {T L} (a : AccessRule T L) (p : L) (x : T.Value) :
    (∃ q y, a.ready p ∧ a.outcome p x q y) ↔ a.ready p := by
  refine ⟨fun ⟨_, _, h, _⟩ => h, fun h => ?_⟩
  obtain ⟨q, hq⟩ := a.total p h x
  exact ⟨q, _, h, hq, rfl⟩
```

#### register

A read returns the contents and leaves them in place. A write replaces the contents and returns an acknowledgement.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L50)

```lean
def register (X : Type) (initial : X) : VariableType where
  Value := X
  initial := initial
  Invocation := Invocation X
  Response := Response X
  apply
    | .read, x => (.value x, x)
    | .write y, _ => (.ack, y)
```

#### afterRead

An empty read saves the current input and enters write. A populated read saves the returned datum and enters decide.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L77)

```lean
def afterRead (p : Local V) : Option V → Local V
  | none => { p with phase := .write, output := p.input }
  | some v => { p with phase := .decide, output := some v }
```

#### accessRule

The write label carries a datum. Its guard compares that datum with the current input. The acknowledgement changes only the phase.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L81)

```lean
def accessRule : Access V → AccessRule (cell V) (Local V)
  | .read => {
      invocation := .read
      ready := fun p => p.phase = .read
      next := fun p r q => match r with
        | .value x => q = afterRead p x
        | .ack => False
      total := fun _ _ _ => ⟨_, rfl⟩ }
  | .write v => {
      invocation := .write (some v)
      ready := fun p => p.phase = .write ∧ p.input = some v
      next := fun p r q => r = .ack ∧ q = { p with phase := .decide }
      total := fun _ _ _ => ⟨_, rfl, rfl⟩ }
```

#### rules

LocalReplay obtains its access guard and outcome directly from the typed rule. Initialization fixes the contents and every idle record.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L113)

```lean
def rules (n : Nat) (V : Type) : LocalReplay.Rules (signature n V) where
  procStart := fun _ p => p = ⟨.idle, none, none⟩
  varStart := fun _ x => x = (cell V).initial
  userStart := fun _ _ => True
  procInit := fun _ => ⟨_, rfl⟩
  varInit := fun _ => ⟨_, rfl⟩
  userInit := fun _ => ⟨(), trivial⟩
  port := fun {_ d} => port d
  localStep := fun a => nomatch a
  ready := fun a => (accessRule a).ready
  outcome := fun a => (accessRule a).outcome
  accessTotal := fun a p h x => ((accessRule a).enabled_iff p x).2 h |>.elim
    fun q ⟨y, _, hy⟩ => ⟨q, y, hy⟩
  userPort := fun _ _ _ => True
  privateStep := fun a => nomatch a
  procInput := fun _ _ => ⟨_, rfl⟩
  userInput := fun _ _ => ⟨(), trivial⟩
```

#### access_enabled_iff

A global step exposes its local guard. In the other direction, install a permitted local successor and cell value while preserving the other process records.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L162)

```lean
/-- Existence of a global access step depends only on the owner's local guard. -/
theorem access_enabled_iff (s : State n V) (i : Fin n) (a : Access V) :
    (∃ t, (system n V).step s ⟨i, .access () a⟩ t) ↔ (accessRule a).ready (s.proc i) := by
  refine ⟨fun ⟨_, st⟩ => st.2.1.1, fun h => ?_⟩
  obtain ⟨q, y, _, out⟩ := ((accessRule a).enabled_iff (s.proc i) (s.heap ())).2 h
  exact ⟨_, access_step s i a q y h out⟩
```

#### schedule

Give each process a proposal, let both inspect the empty cell, then execute both pending writes before delivering the decisions.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L187)

```lean
def schedule (u v : V) : List (Action 2 V) :=
  [init 0 u, init 1 v, read 0, read 1, write 0 u, write 1 v, decide 0 u, decide 1 v]
```

#### initialized_execution

Compose the eight legal steps from the idle start. At the endpoint both processes are done, and the cell holds the second proposal.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L192)

```lean
/-- The second write wins the register while each reader keeps its saved output. -/
theorem initialized_execution (u v : V) :
    ∃ t, InitialExecution (system 2 V) start (schedule u v) t ∧ t.heap () = some v ∧
      t.proc 0 = ⟨.done, some u, some u⟩ ∧ t.proc 1 = ⟨.done, some v, some v⟩ := by
  have run : Execution (system 2 V) start (schedule u v) _ :=
    .cons (init_step _ 0 u) <| .cons (init_step _ 1 v) <|
    .cons (read_step _ 0 rfl) <| .cons (read_step _ 1 rfl) <|
    .cons (write_step _ 0 u rfl rfl) <| .cons (write_step _ 1 v rfl rfl) <|
    .cons (decide_step _ 0 u rfl rfl) <| .cons (decide_step _ 1 v rfl rfl) (.nil _)
  exact ⟨_, ⟨⟨fun _ => rfl, fun _ => rfl⟩, run⟩, rfl, rfl, rfl⟩
```

#### visible_trace

Use the initialized execution as the witness for FiniteTrace. Filtering its schedule removes the reads and writes.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L203)

```lean
theorem visible_trace (u v : V) : FiniteTrace (system 2 V) (visible u v) := by
  obtain ⟨t, run, _⟩ := initialized_execution u v
  exact ⟨start, t, schedule u v, run.1, run.2, rfl⟩
```

#### disagreement

Instantiate the agreement condition at the two decisions in the visible list. Equality of their data contradicts the hypothesis.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L210)

```lean
theorem disagreement {u v : V} (ne : u ≠ v) :
    FiniteTrace (system 2 V) (visible u v) ∧ ¬ Agrees (visible u v) := by
  refine ⟨visible_trace u v, fun h => ne (h 0 1 u v ?_ ?_)⟩ <;> simp [visible]
```

#### reachable_disagreement

The finished records contain 4 and 9, the final register contains 9, and both differing decisions occur in the finite trace.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L214)

```lean
/-- A reachable pair of finished processes and the corresponding safety violation. -/
theorem reachable_disagreement :
    (∃ t, (system 2 Nat).Reachable t ∧ t.heap () = some 9 ∧
      t.proc 0 = ⟨.done, some 4, some 4⟩ ∧ t.proc 1 = ⟨.done, some 9, some 9⟩) ∧
    FiniteTrace (system 2 Nat) (visible 4 9) ∧ ¬ Agrees (visible (V := Nat) 4 9) := by
  obtain ⟨t, run, values⟩ := initialized_execution (V := Nat) 4 9
  exact ⟨⟨t, ⟨start, schedule 4 9, run⟩, values⟩, disagreement (by decide : (4 : Nat) ≠ 9)⟩
```

#### atomic_excludes_trace

For Example 9.1.1 the finite trace would give an observable word. Its decisions at positions 2 and 3 violate the established atomic trace safety theorem.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L222)

```lean
/-- The same four external events in the alphabet of Example 9.1.1. -/
theorem atomic_excludes_trace {u v : V} (ne : u ≠ v) :
    ¬ FiniteTrace (AtomicFirstAgreement.system (n := 2))
      [.init 0 u, .init 1 v, .decide 0 u, .decide 1 v] := by
  intro tr
  have safe := AtomicFirstAgreement.trace_safety ((isTrace_ofList_iff_finiteTrace _ _).2 tr)
  exact ne (safe.agreement (k := 2) (m := 3) (i := 0) (j := 1) rfl rfl)
```

#### single_invocation_mismatch

With input u, process 0 must install u in an empty cell and keep v in an occupied cell. Reading leaves the empty cell empty. Writing installs the same argument in both cells, but the required results differ when u ≠ v.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L230)

```lean
/-- On p. 246, process 0 is ready for its atomic access in both states. Any
register invocation chosen from its local record misses one of the two cell updates. -/
theorem single_invocation_mismatch {u v : V} (ne : u ≠ v) :
    ∃ empty full : AtomicFirstAgreement.State 2 V,
      AtomicFirstAgreement.system.Reachable empty ∧ AtomicFirstAgreement.system.Reachable full ∧
      empty.x = none ∧ full.x = some v ∧
      empty.proc 0 = ⟨.access, some u, none⟩ ∧ full.proc 0 = empty.proc 0 ∧
      ∀ choose : AtomicFirstAgreement.Local V → (cell V).Invocation,
        ¬ (((cell V).apply (choose (empty.proc 0)) empty.x).2 = (AtomicFirstAgreement.access empty 0).x ∧
           ((cell V).apply (choose (full.proc 0)) full.x).2 = (AtomicFirstAgreement.access full 0).x) := by
  let empty := AtomicFirstAgreement.receive (AtomicFirstAgreement.start (n := 2)) 0 u
  let pending := AtomicFirstAgreement.receive empty 1 v
  let full := AtomicFirstAgreement.access pending 1
  have first : InitialExecution AtomicFirstAgreement.system AtomicFirstAgreement.start
      [.init 0 u] empty := ⟨rfl, .cons (.init _ 0 u) (.nil _)⟩
  refine ⟨empty, full, ⟨_, _, first⟩, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · exact ⟨_, _, first.1, (first.2.snoc (.init empty 1 v)).snoc (.access pending 1 rfl)⟩
  · intro choose
    let op := choose (empty.proc 0)
    change ¬ (((cell V).apply op none).2 = some u ∧ ((cell V).apply op (some v)).2 = some v)
    cases op with
    | read => exact fun ⟨h, _⟩ => nomatch h
    | write w => exact fun ⟨hu, hv⟩ => ne (Option.some.inj (hu.symm.trans hv))
```

<a id="read-modify-write-agreement"></a>

## §9.4 · 9.4.2 · How can the first process save 9 when the cell returns empty?

Process 0 receives 4 and then 9 before it accesses the cell. Process 1 has proposed 7. Follow what crosses the variable interface on each access, then lift the two cases to arbitrary executions.

| Access | Current input | Old value returned | New cell | Saved output |
| --- | --- | --- | --- | --- |
| access(0) | 9 | ∅ | 9 | 9 |
| access(1) | 7 | 9 | 9 | 9 |

Each row is one internal step. The other process keeps its entire local record.

#### rmw

Each function on X is an invocation. Applying h to x yields the response x and installs h x in the same access.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L11)

```lean
/-- Invoke any endofunction on the cell. The response and new contents are the
two components of one result. -/
def rmw (X : Type) (x₀ : X) : VariableType where
  Value := X
  initial := x₀
  Invocation := X → X
  Response := X
  apply h x := (x, h x)
```

#### ready_input

At an initialized execution boundary, the access case of local history supplies both the current value and its earlier input event.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L474)

```lean
/-- The input used by a ready process on an initialized execution was proposed
to that process earlier. This includes proposals that replaced an earlier input. -/
theorem ready_input (run : r.IsExecution system) {k i}
    (ready : ((r.stateAt k).proc i).phase = .access) :
    ∃ v, ((r.stateAt k).proc i).input = some v ∧ Before r k (.init i v) := by
  have loc := (history run k).locals i
  generalize hl : (r.stateAt k).proc i = l at loc ready ⊢
  cases loc with
  | access hv => exact ⟨_, rfl, hv⟩
  | idle | decide | done => cases ready
```

#### offer

Fix the proposal before inspecting the cell. The resulting function fills an empty cell and preserves any value already present.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L22)

```lean
/-- Capture the current input slot when selecting the invocation. -/
def offer (input : Option V) : Option V → Option V
  | none => input
  | some v => some v
```

#### afterReturn

An empty response tells the process to save its current input. An occupied response supplies the value to save. Both branches enter decide.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L27)

```lean
/-- The process sees its own record and the response from the cell. -/
def afterReturn (p : Local V) (old : Option V) : Local V :=
  { p with phase := .decide, output := match old with
    | none => p.input
    | some v => some v }
```

#### accessRule

The phase and the matching input enable the rule. Its invocation acts on the cell, and its local relation applies afterReturn to the response.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L33)

```lean
def accessRule (input : Option V) : AccessRule (rmw (Option V) none) (Local V) where
  invocation := offer input
  ready p := p.phase = .access ∧ p.input = input
  next p old q := q = afterReturn p old
  total _ _ _ := ⟨_, rfl⟩
```

#### Access

Select the rule using process i’s current input. The typed outcome constrains the actor and cell together. Every other process retains its full local record.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L39)

```lean
/-- Apply the selected typed rule to the named cell and frame every peer. -/
def Access (s : State n V) (i : Fin n) (t : State n V) : Prop :=
  let rule := accessRule (s.proc i).input
  rule.ready (s.proc i) ∧ rule.outcome (s.proc i) s.x (t.proc i) t.x ∧
    ∀ j, j ≠ i → t.proc j = s.proc j
```

#### access_iff

Compare both components on an empty and on an occupied cell. Equality at the actor and at each peer identifies the whole process vector. The reverse direction verifies that the original successor satisfies each constraint.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L45)

```lean
/-- Both directions fix the complete successor, even for a ready record
outside the set of initialized executions. -/
theorem access_iff (s t : State n V) (i : Fin n) :
    Access s i t ↔ (s.proc i).phase = .access ∧ t = AtomicFirstAgreement.access s i := by
  have cell : offer (s.proc i).input s.x = (s.x <|> (s.proc i).input) := by
    cases s.x <;> rfl
  have actor : afterReturn (s.proc i) s.x =
      { s.proc i with phase := .decide, output := s.x <|> (s.proc i).input } := by
    cases s.x <;> rfl
  constructor
  · rintro ⟨⟨ready, _⟩, ⟨hq, hx⟩, peers⟩
    refine ⟨ready, ?_⟩
    have hp : t.proc = (AtomicFirstAgreement.access s i).proc := by
      funext j
      by_cases eq : j = i
      · subst j
        simpa only [AtomicFirstAgreement.access, Function.update_self] using hq.trans actor
      · simpa only [AtomicFirstAgreement.access, Function.update_of_ne eq] using peers j eq
    exact congrArg₂ State.mk (hx.trans cell) hp
  · rintro ⟨ready, rfl⟩
    refine ⟨⟨ready, rfl⟩, ⟨?_, cell.symm⟩, fun _ ne => Function.update_of_ne ne ..⟩
    change (AtomicFirstAgreement.access s i).proc i = afterReturn (s.proc i) s.x
    simpa only [AtomicFirstAgreement.access, Function.update_self] using actor.symm
```

#### Step

Input replaces the indicated slot, access uses the typed rule, and a matching decision finishes the process. The private user label has no algorithm step.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L69)

```lean
/-- Use the same labels and port actions as Example 9.1.1. -/
def Step (s : State n V) : Action n V → State n V → Prop
  | .init i v, t => t = AtomicFirstAgreement.receive s i v
  | .access i, t => Access s i t
  | .decide i v, t => (s.proc i).phase = .decide ∧ (s.proc i).output = some v ∧
      t = AtomicFirstAgreement.finish s i
  | .dummy _, _ => False
```

#### step_iff

Use access_iff at the internal label and inspect the original constructors for the port actions. Both relations accept exactly the same source, label and target triples.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L77)

```lean
theorem step_iff {s t : State n V} {a : Action n V} :
    Step s a t ↔ AtomicFirstAgreement.Step s a t := by
  constructor
  · cases a with
    | init i v => rintro rfl; exact .init ..
    | access i =>
      intro h
      obtain ⟨ready, rfl⟩ := (access_iff ..).mp h
      exact .access _ _ ready
    | decide i v => rintro ⟨ready, out, rfl⟩; exact .decide _ _ _ ready out
    | dummy i => exact False.elim
  · intro st
    cases st with
    | init => rfl
    | access i ready => exact (access_iff ..).mpr ⟨ready, rfl⟩
    | decide i v ready out => exact ⟨ready, out, rfl⟩
```

#### start

Initialize the shared cell from the variable type and give each process empty input and output slots.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L94)

```lean
def start : State n V :=
  ⟨(rmw (Option V) none).initial, fun _ => ⟨.idle, none, none⟩⟩
```

#### system

Combine these steps with the original roles. The access carries a process index and is internal.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L97)

```lean
def system : Automaton (State n V) (Action n V) where
  initial s := s = start
  role := AtomicFirstAgreement.system.role
  step := Step
  initialized := ⟨start, rfl⟩
  step_labeled h := AtomicFirstAgreement.system.step_labeled (step_iff.mp h)
  input_enabled s a h := by
    obtain ⟨t, st⟩ := AtomicFirstAgreement.system.input_enabled s a h
    exact ⟨t, step_iff.mpr st⟩
```

#### system_eq

Their initial predicates and roles coincide. Extensionality on source, label and target lifts the step theorem to equality of automata.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L107)

```lean
theorem system_eq : system (n := n) (V := V) = AtomicFirstAgreement.system := by
  unfold system AtomicFirstAgreement.system
  congr 1
  funext s a t
  exact propext step_iff
```

#### tasks

Transport the original partition along system equality. A process owns its access and all of its decision labels.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L113)

```lean
/-- Keep the task of each process along the equality of automata. -/
def tasks : TaskPartition (system (n := n) (V := V)) :=
  system_eq.symm ▸ AtomicFirstAgreement.tasks
```

#### trace_iff

Rewrite the automaton in the initialized execution that witnesses an external word. This works in both directions.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L117)

```lean
theorem trace_iff {w : Word (Action n V)} :
    IsTrace system w ↔ IsTrace AtomicFirstAgreement.system w := by rw [system_eq]
```

#### fair_trace_iff

Transporting the task partition along equality preserves the fair trace predicate for every external word.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L120)

```lean
theorem fair_trace_iff {w : Word (Action n V)} :
    IsFairTrace tasks w ↔ IsFairTrace AtomicFirstAgreement.tasks w := by
  have transport {A B : Automaton (State n V) (Action n V)} (e : A = B) (P : TaskPartition A) :
      IsFairTrace (e ▸ P : TaskPartition B) w ↔ IsFairTrace P w := by
    subst B
    rfl
  exact transport system_eq.symm AtomicFirstAgreement.tasks
```

#### trace_safety

Apply the safety theorem of Example 9.1.1 to the same word. It gives agreement, prior validity, uniqueness of each decision and a prior input at the deciding process.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L128)

```lean
theorem trace_safety {w : Word (Action n V)} (tr : IsTrace system w) :
    AtomicFirstAgreement.TraceSafety w :=
  AtomicFirstAgreement.trace_safety (trace_iff.mp tr)
```

#### fair_satisfies

Fair trace equivalence supplies the inclusion required by the original specification transfer theorem. The process-task fairness hypothesis is the same one used in Example 9.1.1.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L132)

```lean
theorem fair_satisfies :
    (AtomicFirstAgreement.specification (n := n) (V := V)).FairSatisfies tasks := by
  apply AtomicFirstAgreement.fair_trace_transfer tasks
  · rw [system_eq]
    exact AtomicFirstAgreement.fair_satisfies.1
  · exact fun _ => fair_trace_iff.mp
```

<a id="restricted-read-modify-write"></a>

## §9.4 · 9.4.3 · What does CAS return when the expected value is missing?

Try the same invocation on two cells. Read each row as an independent access, then compare the two columns on the right for the other three operations.

| Invocation | Old cell | Response | Next cell |
| --- | --- | --- | --- |
| CAS(4, 9) | 4 | 4 | 9 |
| CAS(4, 9) | 7 | 7 | 7 |
| swap(9) | 7 | 7 | 9 |
| test-and-set() | 0 | 0 | 1 |
| fetch-and-add("b") | "a" | "a" | "ab" |

For the final row, addition on strings means concatenation in operand order.

#### rmw

Each function on X is an invocation. Applying h to x yields the response x and installs h x in the same access.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadModifyWriteAgreement.lean#L11)

```lean
/-- Invoke any endofunction on the cell. The response and new contents are the
two components of one result. -/
def rmw (X : Type) (x₀ : X) : VariableType where
  Value := X
  initial := x₀
  Invocation := X → X
  Response := X
  apply h x := (x, h x)
```

#### restrict

The caller supplies an argument of type I. Its interpretation selects a function on V, and the general RMW variable applies that function to the actual cell contents.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L12)

```lean
/-- Give the general cell a restricted invocation type. Both components of
the result come from applying the selected function through the RMW interface. -/
def restrict (v₀ : V) (update : I → V → V) : VariableType :=
  { rmw V v₀ with
    Invocation := I
    apply := fun i => (rmw V v₀).apply (update i) }
```

#### restrict_initial

Changing the invocation type preserves the supplied initial value for every choice of update function.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L19)

```lean
theorem restrict_initial (v₀ : V) (update : I → V → V) :
    (restrict v₀ update).initial = v₀ := rfl
```

#### restrict_apply

For any argument and old cell, unfolding the restriction gives the same response and successor together as the selected RMW invocation.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L22)

```lean
theorem restrict_apply (v₀ : V) (update : I → V → V) (i : I) (old : V) :
    (restrict v₀ update).apply i old = (rmw V v₀).apply (update i) old := rfl
```

#### compareAndSwap

The first argument is the expected value. The second supplies a replacement when the equality test succeeds.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L25)

```lean
/-- Invoke CAS with an expected value and its proposed replacement. -/
def compareAndSwap [DecidableEq V] (v₀ : V) : VariableType :=
  restrict v₀ fun (args : V × V) old => if old = args.1 then args.2 else old
```

#### compareAndSwap_apply

The comparison selects only the second component of the pair. The first always records the value observed before the comparison.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L29)

```lean
theorem compareAndSwap_apply [DecidableEq V] (v₀ old expected replacement : V) :
    (compareAndSwap v₀).apply (expected, replacement) old =
      (old, if old = expected then replacement else old) := rfl
```

#### swap

Supplying u selects the function that installs u on every old cell value.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L33)

```lean
/-- The argument selects a constant function on the cell. -/
def swap (v₀ : V) : VariableType :=
  restrict v₀ fun (u : V) _ => u
```

#### swap_apply

The caller receives old and the next access finds u in the cell.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L37)

```lean
theorem swap_apply (v₀ old u : V) : (swap v₀).apply u old = (old, u) := rfl
```

#### testAndSet

Choose the element of V designated as one when defining the variable. The caller then supplies the unique Unit argument.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L39)

```lean
/-- The sole invocation installs the distinguished value designated as one. -/
def testAndSet (v₀ one : V) : VariableType :=
  restrict v₀ fun (_ : Unit) _ => one
```

#### testAndSet_apply

The operation returns the previous value even when the cell already contains one.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L43)

```lean
theorem testAndSet_apply (v₀ one old : V) :
    (testAndSet v₀ one).apply () old = (old, one) := rfl
```

#### fetchAndAdd

The argument u selects the function that takes an old cell x to add x u. The variable needs only a binary operation on V.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L46)

```lean
/-- Fix the right operand when selecting the invocation. -/
def fetchAndAdd (v₀ : V) (add : V → V → V) : VariableType :=
  restrict v₀ fun u old => add old u
```

#### fetchAndAdd_apply

The first component is the old cell. In the second component the old cell is the left operand and the invocation supplies the right operand.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedReadModifyWrite.lean#L50)

```lean
theorem fetchAndAdd_apply (v₀ : V) (add : V → V → V) (old u : V) :
    (fetchAndAdd v₀ add).apply u old = (old, add old u) := rfl
```

<a id="legal-register-traces"></a>

## §9.4 · 9.4.4 · Why must the last read return 8?

Start the register at 0. Follow the current value down the table, then read only the invocation and response columns.

| Prestate | Invocation | Response | Poststate |
| --- | --- | --- | --- |
| 0 | read | 0 | 0 |
| 0 | write(8) | ack | 8 |
| 8 | read | 8 | 8 |

The write returns ack to the caller and leaves 8 in the register for the next read.

#### register

A read returns the contents and leaves them in place. A write replaces the contents and returns an acknowledgement.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L50)

```lean
def register (X : Type) (initial : X) : VariableType where
  Value := X
  initial := initial
  Invocation := Invocation X
  Response := Response X
  apply
    | .read, x => (.value x, x)
    | .write y, _ => (.ack, y)
```

#### Event

The variable type supplies both types in the pair. For a register, a read carries a value response and a write carries an acknowledgement in a legal trace.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L11)

```lean
abbrev Event (T : VariableType) := T.Invocation × T.Response
```

#### step

Apply the invocation to the current state once. Its response labels the event and its new value becomes the state for the next call.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L13)

```lean
/-- Label the transition with the invocation and the response from this prestate. -/
def step (T : VariableType) (s : T.Value) (i : T.Invocation) : Event T × T.Value :=
  let (r, t) := T.apply i s
  ((i, r), t)
```

#### replay

The empty list contributes no events. For a nonempty list, record the first labelled step and replay the tail from its poststate.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L18)

```lean
/-- Replay a finite suffix, carrying the poststate into the next invocation. -/
def replay (T : VariableType) (s : T.Value) : List T.Invocation → List (Event T × T.Value)
  | [] => []
  | i :: is =>
    let e := step T s i
    e :: replay T e.2 is
```

#### finiteExecution

Attach the type’s initial state to the replayed events. This also represents the empty execution, which has just its initial state.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L25)

```lean
def finiteExecution (T : VariableType) (calls : List T.Invocation) : Path T.Value (Event T) :=
  Path.ofList T.initial (replay T T.initial calls)
```

#### LegalFiniteTrace

A list of pairs is legal if some invocation list generates a path whose action word is exactly that list of pairs.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L28)

```lean
/-- A finite trace is the projection of an initialized execution. -/
def LegalFiniteTrace (T : VariableType) (w : List (Event T)) : Prop :=
  ∃ calls, (finiteExecution T calls).actions = Word.ofList w
```

#### replay_invocations

Erase the poststates, then erase the responses. Induction on the invocation list recovers every original call in order.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L32)

```lean
theorem replay_invocations (T : VariableType) (s : T.Value) (calls : List T.Invocation) :
    ((replay T s calls).map Prod.fst).map Prod.fst = calls := by
  induction calls generalizing s with
  | nil => rfl
  | cons i is ih => exact congrArg (i :: ·) (ih (step T s i).2)
```

#### legalFiniteTrace_iff_replay

Any witness must use the calls visible in the trace. Replay those calls from the initial state. Equality with the proposed trace is necessary, and the same replay supplies the witness when equality holds.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L38)

```lean
/-- The observed invocations determine the only candidate execution. -/
theorem legalFiniteTrace_iff_replay (T : VariableType) (w : List (Event T)) :
    LegalFiniteTrace T w ↔ (replay T T.initial (w.map Prod.fst)).map Prod.fst = w := by
  have project calls := Path.actions_of_finite (finiteExecution T calls)
    (xs := replay T T.initial calls) rfl
  constructor
  · rintro ⟨calls, h⟩
    have eq := IOA.Word.ofList_injective ((project calls).symm.trans h)
    rw [← eq, replay_invocations]
  · exact fun h => ⟨_, (project _).trans (congrArg Word.ofList h)⟩
```

#### streamState

At index zero the cell holds its initial value. At the next index it holds the poststate computed for the preceding invocation.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L49)

```lean
/-- The state just before call n of an infinite invocation stream. -/
def streamState (T : VariableType) (calls : Nat → T.Invocation) : Nat → T.Value
  | 0 => T.initial
  | n + 1 => (step T (streamState T calls n) (calls n)).2
```

#### infiniteExecution

Position n records the invocation, response and poststate obtained from the state before call n.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L54)

```lean
def infiniteExecution (T : VariableType) (calls : Nat → T.Invocation) : Path T.Value (Event T) :=
  ⟨T.initial, Word.ofStream fun n => step T (streamState T calls n) (calls n)⟩
```

#### infiniteExecution_stateAt

The state stored at every path boundary agrees with the recursive calculation from the stream of calls.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L57)

```lean
theorem infiniteExecution_stateAt (T : VariableType) (calls : Nat → T.Invocation) (n : Nat) :
    (infiniteExecution T calls).stateAt n = streamState T calls n := by
  cases n <;> rfl
```

#### infiniteExecution_trace

Every index survives projection. At index n the word pairs the nth call with the response computed from the state at that boundary.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L61)

```lean
theorem infiniteExecution_trace (T : VariableType) (calls : Nat → T.Invocation) :
    (infiniteExecution T calls).actions =
      Word.ofStream fun n => (calls n, (T.apply (calls n) (streamState T calls n)).1) :=
  IOA.Word.filterMap_ofStream _ _ _ (fun _ => rfl)
```

#### read_write_read_iff

For any register value type, the first read must return the initial value. The write is acknowledged, and the last read must return the written value. Those responses also suffice.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L66)

```lean
/-- A read on either side of a write observes the corresponding register value. -/
theorem read_write_read_iff {V : Type} (initial written first last : V) :
    LegalFiniteTrace (register V initial)
      [(.read, .value first), (.write written, .ack), (.read, .value last)] ↔
      first = initial ∧ last = written := by
  rw [legalFiniteTrace_iff_replay]
  simp [replay, step, register, eq_comm]
```

#### printed_trace

Specialize the two-read criterion to initial value 0 and written value 8. Both observed reads agree with replay.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L74)

```lean
theorem printed_trace :
    LegalFiniteTrace (register Nat 0)
      [(.read, .value 0), (.write 8, .ack), (.read, .value 8)] :=
  (read_write_read_iff ..).2 ⟨rfl, rfl⟩
```

#### stale_read_illegal

A final response of 0 would require the written value 8 to equal 0. Thus every execution with these calls excludes this response sequence.

[Lean source](../DistributedAlgorithms/SharedMemory/LegalRegisterTraces.lean#L79)

```lean
theorem stale_read_illegal :
    ¬ LegalFiniteTrace (register Nat 0)
      [(.read, .value 0), (.write 8, .ack), (.read, .value 0)] := by
  intro h
  exact (by decide : (0 : Nat) ≠ 8) ((read_write_read_iff ..).1 h).2
```

<a id="variable-type-composition"></a>

## §9.4 · 9.4.5 · Which register replied, and what is the whole post-state?

Let x hold a natural number and y a string. Start at (4, "red") and use each post-state as the prestate for the next call.

| Prestate (x, y) | Invocation | Tagged response | Poststate (x, y) |
| --- | --- | --- | --- |
| (4, "red") | read-x | (x, 4) | (4, "red") |
| (4, "red") | read-y | (y, "red") | (4, "red") |
| (4, "red") | write-x(8) | (x, ack) | (8, "red") |
| (8, "red") | write-y("blue") | (y, ack) | (8, "blue") |

Each read reports the addressed value. Each write changes just its coordinate, and its acknowledgment carries that coordinate’s name.

#### VariableType

The variable has a designated initial value. Its transformer computes the response and the next contents together for each invocation and old value.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L14)

```lean
/-- A deterministic shared variable specifies a single starting value. -/
structure VariableType where
  Value : Type
  initial : Value
  Invocation : Type
  Response : Type
  apply : Invocation → Value → Response × Value
```

#### register

A read returns the contents and leaves them in place. A write replaces the contents and returns an acknowledgement.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L50)

```lean
def register (X : Type) (initial : X) : VariableType where
  Value := X
  initial := initial
  Invocation := Invocation X
  Response := Response X
  apply
    | .read, x => (.value x, x)
    | .write y, _ => (.ack, y)
```

#### compose

A state gives one value for each index. The invocation tag selects the transformer, and its two outputs supply the tagged reply and the new value at that index.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L11)

```lean
/-- Tagging both alphabets realizes disjoint unions. An access only compares
indices for equality, so the construction applies in particular to countable I. -/
noncomputable def compose : VariableType := by
  classical
  exact {
    Value := (i : I) → (T i).Value
    initial := fun i => (T i).initial
    Invocation := (i : I) × (T i).Invocation
    Response := (i : I) × (T i).Response
    apply := fun ⟨i, a⟩ s =>
      let result := (T i).apply a (s i)
      (⟨i, result.1⟩, Function.update s i result.2) }
```

#### compose_initial

Projecting the product’s initial state at i gives the initial value specified by component i.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L24)

```lean
theorem compose_initial (i : I) : (compose T).initial i = (T i).initial := rfl
```

#### unique_owner

The first projection of a tagged invocation recovers its owner. Any other representation of that invocation must have the same first projection.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L26)

```lean
/-- Every tagged invocation belongs to exactly one component alphabet. -/
theorem unique_owner (op : (compose T).Invocation) :
    ∃! i, ∃ a : (T i).Invocation, op = ⟨i, a⟩ := by
  exact ⟨op.1, ⟨op.2, rfl⟩, fun _ ⟨_, h⟩ => (congrArg Sigma.fst h).symm⟩
```

#### apply_eq_iff

Run the owner’s transformer on its coordinate of the prestate. Its reply must carry the owner’s tag, its next value must occupy that coordinate, and every other coordinate must agree with the prestate. Together these conditions determine the outcome.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L31)

```lean
/-- A proposed response and whole post-state are correct exactly when the
selected component supplies the local result and every other value is preserved. -/
theorem apply_eq_iff (op : (compose T).Invocation) (s : (compose T).Value)
    (r : (compose T).Response) (t : (compose T).Value) :
    (compose T).apply op s = (r, t) ↔
      r = ⟨op.1, ((T op.1).apply op.2 (s op.1)).1⟩ ∧
      t op.1 = ((T op.1).apply op.2 (s op.1)).2 ∧
      ∀ j, j ≠ op.1 → t j = s j := by
  classical
  cases op with
  | mk i a =>
    change (_, Function.update s i _) = (r, t) ↔ _
    constructor
    · intro h
      exact ⟨(congrArg Prod.fst h).symm, Function.eq_update_iff.mp (congrArg Prod.snd h).symm⟩
    · rintro ⟨hr, hi, hj⟩
      exact Prod.ext hr.symm (Function.eq_update_iff.mpr ⟨hi, hj⟩).symm
```

#### Name

The two constructors x and y identify the registers even when both store the same type of value.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L49)

```lean
inductive Name where
  | x | y
```

#### components

At x use a register over X with initial value x₀. At y use a register over Y with initial value y₀.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L54)

```lean
def components : Name → VariableType
  | .x => register X x₀
  | .y => register Y y₀
```

#### twoRegisters

Apply the family construction to these two named register types. Each register contributes its existing read and write operations.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L58)

```lean
noncomputable def twoRegisters : VariableType := compose (components x₀ y₀)
```

#### pairState

Supply the value at x and the value at y in that order. Case analysis on the register name gives the dependent function representing this pair.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L60)

```lean
/-- Write a dependent two-coordinate state in the order (x, y). -/
def pairState (x : X) (y : Y) : (twoRegisters x₀ y₀).Value
  | .x => x
  | .y => y
```

#### twoRegisters_initial

Pointwise initialization fixes both coordinates, so the whole initial state is (x₀, y₀).

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L65)

```lean
theorem twoRegisters_initial : (twoRegisters x₀ y₀).initial = pairState x₀ y₀ x₀ y₀ := by
  funext i
  exact (compose_initial (components x₀ y₀) i).trans (by cases i <;> rfl)
```

#### read_x

The result is the current value at x tagged with x, together with the entire incoming state.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L71)

```lean
theorem read_x : (twoRegisters x₀ y₀).apply ⟨.x, .read⟩ s = (⟨.x, .value (s .x)⟩, s) :=
  (apply_eq_iff (components x₀ y₀) _ _ _ _).2 ⟨rfl, rfl, fun _ _ => rfl⟩
```

#### read_y

A read addressed to y returns y’s tagged value and preserves both coordinates.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L74)

```lean
theorem read_y : (twoRegisters x₀ y₀).apply ⟨.y, .read⟩ s = (⟨.y, .value (s .y)⟩, s) :=
  (apply_eq_iff (components x₀ y₀) _ _ _ _).2 ⟨rfl, rfl, fun _ _ => rfl⟩
```

#### write_x

Writing v to x returns x’s acknowledgment and produces the state (v, old y).

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L77)

```lean
theorem write_x (v : X) : (twoRegisters x₀ y₀).apply ⟨.x, .write v⟩ s =
    (⟨.x, .ack⟩, pairState x₀ y₀ v (s .y)) := by
  refine (apply_eq_iff (components x₀ y₀) _ _ _ _).2 ⟨rfl, rfl, ?_⟩
  intro j h
  cases j with
  | x => exact (h rfl).elim
  | y => rfl
```

#### write_y

Writing v to y returns y’s acknowledgment and produces the state (old x, v).

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L85)

```lean
theorem write_y (v : Y) : (twoRegisters x₀ y₀).apply ⟨.y, .write v⟩ s =
    (⟨.y, .ack⟩, pairState x₀ y₀ (s .x) v) := by
  refine (apply_eq_iff (components x₀ y₀) _ _ _ _).2 ⟨rfl, rfl, ?_⟩
  intro j h
  cases j with
  | x => rfl
  | y => exact (h rfl).elim
```

#### write_responses_ne

Apply the two write equations to the same prestate and payload. Equality of their responses would imply equality of the names x and y.

[Lean source](../DistributedAlgorithms/SharedMemory/VariableTypeComposition.lean#L93)

```lean
/-- Even when both writes carry the same value, their responses identify
different registers. -/
theorem write_responses_ne (u₀ v₀ v : X) (t : (twoRegisters u₀ v₀).Value) :
    ((twoRegisters u₀ v₀).apply ⟨.x, .write v⟩ t).1 ≠
      ((twoRegisters u₀ v₀).apply ⟨.y, .write v⟩ t).1 := by
  rw [write_x, write_y]
  intro h
  exact Name.noConfusion (congrArg Sigma.fst h)
```

<a id="shared-memory-complexity"></a>

## §9.5 · How long can the same three events take?

Start both clocks at zero. The user supplies the input at the first event. Only the middle event accesses the register.

| Event | Accesses so far | Time with d = 1 | Time with d = 2 |
| --- | --- | --- | --- |
| init | 0 | 0 | 0 |
| access | 1 | 1 | 2 |
| decide | 1 | 2 | 4 |

Read from input to decision down each time column. The two clocks give durations of 2 and 4 under the same process deadline ℓ = 2.

#### bounds

The algorithm coordinate has one task per process, bounded by ℓ. The user coordinate has its own fair task with no finite deadline.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L18)

```lean
/-- Only the algorithm coordinate carries the process deadline. Each user
coordinate keeps its fairness task without a finite time bound. -/
def bounds (ℓ : Duration) : (tasks (n := n) (V := V)).Task → Option Duration
  | ⟨none, _⟩ => some ℓ
  | ⟨some _, _⟩ => none
```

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

#### process_opportunity

From an enabled boundary, find a real event by time T(k) + ℓ. Its action belongs to the process task or its post-state disables that task.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L24)

```lean
/-- An enabled process gets a step opportunity by its deadline. The closing
event can be a process step (access or decision) or leave the task disabled. -/
theorem process_opportunity (run : r.IsFairExecution tasks) (ℓ : Duration)
    (T : Path.Clock run (bounds ℓ)) (i : Fin n) (k : ℕ)
    (on : tasks.Enabled ⟨none, i⟩ (r.stateAt k)) :
    ∃ j ≥ k, ∃ a s, r.events.get? j = some (a, s) ∧
      (AtomicFirstAgreement.owner a = some i ∨ ¬ tasks.Enabled ⟨none, i⟩ s) ∧
      T.val (j+1) ≤ T.val k + ℓ.val := by
  obtain ⟨j, after, ⟨a, s, hit, close⟩, due⟩ := T.property.wait ⟨none, i⟩ k ℓ rfl on
  exact ⟨j, after, a, s, hit, close, due⟩
```

#### clock_nonempty

Both kinds of tasks form a finite family. Apply the §8.6 clock construction with a tick of ℓ/2.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L35)

```lean
/-- The closed product has finitely many process and user tasks. Half a
process deadline fits twice in every bounded task's waiting interval. -/
theorem clock_nonempty (run : r.IsFairExecution tasks) (ℓ : Duration) :
    Nonempty (Path.Clock run (bounds ℓ)) := by
  let fibers (c : Option (Fin n)) : Fintype ((partition (V := V) c).Task) := by
    cases c with
    | none => exact inferInstanceAs (Fintype (Fin n))
    | some _ => exact inferInstanceAs (Fintype Unit)
  let _ : Fintype (tasks (n := n) (V := V)).Task := Sigma.instFintype
  apply Path.clock_nonempty_of_finite_tasks run (bounds ℓ) ⟨ℓ.val / 2, half_pos ℓ.property⟩
  rintro ⟨_ | i, c⟩ b hit
  · cases hit
    exact (add_halves ℓ.val).le
  · cases hit
```

#### timeUntil

For a present event, take its latest possible timestamp as a supremum over the clocks of the fixed execution.

[Lean source](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L41)

```lean
/-- Worst absolute time of a present event, measured from boundary zero. -/
noncomputable def timeUntil (_domain : Nonempty (Clock run bound)) (e : r.EventOccurrence) : ℝ≥0∞ :=
  ⨆ T : Clock run bound, (T.val (e.val+1) : ℝ≥0∞)
```

#### event_time_isLUB

Choose a present event. Its worst time is the least upper bound of its timestamps over the admissible clocks of the fixed run.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L50)

```lean
/-- Worst event time is the least upper bound of the timestamps assigned to
that occurrence by the clocks of this one fair execution. -/
theorem event_time_isLUB (run : r.IsFairExecution tasks) (ℓ : Duration)
    (e : r.EventOccurrence) :
    IsLUB (Set.range fun T : Path.Clock run (bounds ℓ) => (T.val (e.val+1) : ℝ≥0∞))
      (Path.timeUntil run (bounds ℓ) (clock_nonempty run ℓ) e) :=
  isLUB_iSup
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

#### elapsed_time_isLUB

On each admissible clock subtract the reference timestamp from the target timestamp, truncating at zero. Take the least upper bound of these durations.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L58)

```lean
/-- Subtract within each clock, then take the supremum over clocks. -/
theorem elapsed_time_isLUB (run : r.IsFairExecution tasks) (ℓ : Duration)
    (start finish : r.EventOccurrence) :
    IsLUB (Set.range fun T : Path.Clock run (bounds ℓ) =>
        ((T.val (finish.val+1) - T.val (start.val+1) : ℝ≥0) : ℝ≥0∞))
      (Path.timeBetween run (bounds ℓ) (clock_nonempty run ℓ) start finish) :=
  isLUB_iSup
```

#### accessCount

Count the access labels among the first k event positions. The input and decision each contribute zero.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L66)

```lean
/-- Access events through a boundary, counted on the untimed execution. -/
def accessCount (r : Run n V) : ℕ → ℕ :=
  r.events.count fun e => match e.1 with
    | .access _ => some ()
    | _ => none
```

#### exampleEvents

The user supplies the sole input, the process accesses the empty cell, and the process decides the stored value.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L80)

```lean
def exampleEvents : List (Action 1 Unit × State 1 Unit) :=
  [(.init 0 (), snapshot received), (.access 0, snapshot accessed), (.decide 0 (), snapshot decided)]
```

#### exampleRun

Begin in the closed product's initial state and follow the three specified events in order.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L83)

```lean
/-- One user supplies its input, the process accesses the cell, and the user
receives the decision. Each event carries its actual product post-state. -/
def exampleRun : Run 1 Unit := Path.ofList (snapshot AtomicFirstAgreement.start) exampleEvents
```

#### example_fair

Check the algorithm and user transitions at each event. In the terminal state both tasks are disabled, which gives fairness for this finite execution.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L87)

```lean
theorem example_fair : exampleRun.IsFairExecution tasks := by
  constructor
  · constructor
    · intro c
      cases c <;> rfl
    · intro k a t hit
      have present : familyRole component a ≠ .absent := by
        change system.role a ≠ .absent
        rw [closed_role]
        cases a <;> intro h <;> cases h
      rcases k with _ | _ | _ | k <;> cases hit
      all_goals
        refine ⟨present, ?_⟩
        intro c
        cases c with
        | none =>
          first | exact AtomicFirstAgreement.Step.init ..
                | exact AtomicFirstAgreement.Step.access _ _ rfl
                | exact AtomicFirstAgreement.Step.decide _ _ _ rfl rfl
        | some i =>
          obtain rfl := Subsingleton.elim i 0
          first | rfl | exact ⟨rfl, Or.inl rfl, rfl⟩ | exact ⟨rfl, rfl⟩
  · apply (exampleRun.fair_iff_of_finite tasks (xs := exampleEvents) rfl).2
    rintro ⟨c, task⟩ enabled
    have on := (family_task_enabled_iff compatible partition _ c task).1 enabled
    cases c with
    | none =>
      obtain ⟨a, t, member, st⟩ := on
      change AtomicFirstAgreement.Step decided a t at st
      cases st with
      | init => cases member
      | access i ready | decide i _ ready =>
        obtain rfl := Subsingleton.elim i 0
        cases ready
    | some i =>
      obtain rfl := Subsingleton.elim i 0
      obtain ⟨a, t, member, st⟩ := on
      cases task
      rcases user_member member with ⟨v, rfl⟩ | rfl
      · obtain ⟨_, h | h, _⟩ := st <;> cases h
      · obtain ⟨_, h, _⟩ := st
        cases h
```

#### exampleDeadline

Both example clocks give the process the same positive deadline of two time units.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L130)

```lean
def exampleDeadline : Duration := ⟨2, by norm_num⟩
```

#### exampleClock

Place the input at time zero, the access at d and the decision at 2d. Any nonnegative d at most two satisfies the process deadline.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L136)

```lean
/-- Give init time zero and separate each successive process step by d time
units. The clock beyond the final event is immaterial. -/
noncomputable def exampleClock (d : ℝ≥0) (fits : d ≤ 2) :
    Path.Clock example_fair (bounds exampleDeadline) := by
  refine ⟨exampleTime d, rfl, monotone_nat_of_le_succ ?_, ?_, ?_⟩
  · intro k
    cases k with
    | zero => exact zero_le
    | succ k => exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) zero_le
  · intro infinite
    exact (Bool.false_ne_true (infinite 3)).elim
  · rintro ⟨_ | i, task⟩ k b hb on
    · cases hb
      change Fin 1 at task
      obtain rfl := Subsingleton.elim task (0 : Fin 1)
      rcases k with _ | _ | _ | k
      · exact ⟨1, by decide, ⟨_, _, rfl, Or.inl rfl⟩, by simpa [exampleTime, exampleDeadline] using fits⟩
      · exact ⟨1, le_rfl, ⟨_, _, rfl, Or.inl rfl⟩, by simpa [exampleTime, exampleDeadline] using fits⟩
      · refine ⟨2, le_rfl, ⟨_, _, rfl, Or.inl rfl⟩, ?_⟩
        simpa [exampleTime, exampleDeadline, two_mul] using add_le_add_left fits d
      · obtain ⟨T⟩ := clock_nonempty example_fair exampleDeadline
        obtain ⟨j, after, ⟨a, s, hit, _⟩, _⟩ := T.property.wait _ _ _ rfl on
        rw [exampleRun.events.none_of_le (i := 3) rfl (by omega)] at hit
        contradiction
    · cases hb
```

#### exampleClock_stamp

Event k carries the timestamp at boundary k + 1. On this clock the timestamp is k times the spacing d.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L162)

```lean
/-- Timestamp of event k on the example clock (observed for k = 0, 1, 2). -/
theorem exampleClock_stamp (d : ℝ≥0) (fits : d ≤ 2) (k : ℕ) :
    (exampleClock d fits).val (k+1) = k * d := by
  simp [exampleClock, exampleTime]
```

#### one_access_two_timings

Keep the complete closed execution fixed. Spacings of one and two give input-to-decision durations of two and four time units.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L167)

```lean
/-- Measure from input (event 0) through decision (event 2). The very same
three-event execution has one access and admits both elapsed durations. -/
theorem one_access_two_timings :
    accessCount exampleRun 3 = 1 ∧
    ∃ fast slow : Path.Clock example_fair (bounds exampleDeadline),
      fast.val 3 - fast.val 1 = 2 ∧ slow.val 3 - slow.val 1 = 4 := by
  refine ⟨rfl, exampleClock 1 (by norm_num), exampleClock 2 le_rfl, ?_, ?_⟩
  all_goals norm_num [exampleClock_stamp]
```

#### example_elapsed_time

The enabled access and decision each occur within two time units of the preceding event. The slower clock attains their combined bound of four.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L176)

```lean
/-- The slower clock attains the worst input-to-decision duration on this
particular execution. Each of the two enabled process steps costs at most ℓ. -/
theorem example_elapsed_time :
    Path.timeBetween example_fair (bounds exampleDeadline) (clock_nonempty example_fair exampleDeadline)
      ⟨0, rfl⟩ ⟨2, rfl⟩ = 4 := by
  have lub := elapsed_time_isLUB example_fair exampleDeadline ⟨0, rfl⟩ ⟨2, rfl⟩
  apply le_antisymm
  · apply lub.2
    rintro _ ⟨T, rfl⟩
    have next_due (k : ℕ) (a : Action 1 Unit) (member : AtomicFirstAgreement.owner a = some 0)
        (hit : ∃ s, exampleRun.events.get? k = some (a, s)) : T.val (k+1) ≤ T.val k + 2 := by
      obtain ⟨s, hs⟩ := hit
      have enabled : tasks.Enabled ⟨none, (0 : Fin 1)⟩ (exampleRun.stateAt k) :=
        ⟨a, s, member, example_fair.1.2 k a s hs⟩
      obtain ⟨j, after, _, _, _, _, due⟩ :=
        process_opportunity example_fair exampleDeadline T 0 k enabled
      exact (T.property.mono (Nat.succ_le_succ after)).trans due
    have access := next_due 1 (.access 0) rfl ⟨_, rfl⟩
    have decision := next_due 2 (.decide 0 ()) rfl ⟨_, rfl⟩
    have total : T.val 3 ≤ 4 + T.val 1 := calc
      _ ≤ (T.val 1 + 2) + 2 := decision.trans (add_le_add_left access 2)
      _ = _ := by rw [add_assoc, add_comm (T.val 1)]; norm_num
    exact ENNReal.coe_le_coe.mpr (tsub_le_iff_right.mpr total : T.val 3 - T.val 1 ≤ 4)
  · obtain ⟨_, _, slow, _, span⟩ := one_access_two_timings
    apply lub.1
    exact ⟨slow, by simpa using congrArg (fun d : ℝ≥0 => (d : ℝ≥0∞)) span⟩
```

#### sharedSpace

Count the variable names and retain a separate cardinal for the value domain at every name.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L203)

```lean
/-- Static shared space records the number of names and, at each name, the
cardinality of its value domain. Both components can be infinite. -/
def sharedSpace {Name : Type} (Value : Name → Type) : Cardinal × (Name → Cardinal) :=
  (Cardinal.mk Name, fun x => Cardinal.mk (Value x))
```

#### signatureSpace

The two fields Var and Value determine the entire space measurement. It applies before any heap value or process state has been chosen.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L208)

```lean
/-- Read the shared declaration from the Chapter 9 model. Neither a process
state nor a heap valuation or execution is an argument. -/
def signatureSpace (M : LocalReplay.Signature n) := sharedSpace M.Value
```

#### finite_space

A declaration with m names and q possible values at each name has m locations, each of capacity q.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L212)

```lean
/-- Vary the number of cells and their individual capacities independently. -/
theorem finite_space (locations values : ℕ) :
    sharedSpace (fun _ : Fin locations => Fin values) =
      ((locations : Cardinal), fun _ => (values : Cardinal)) := by
  simp [sharedSpace]
```

#### nat_cell_space

A single natural-number cell uses one name and can hold countably infinitely many different values.

[Lean source](../DistributedAlgorithms/SharedMemory/Complexity.lean#L218)

```lean
theorem nat_cell_space : sharedSpace (fun _ : Unit => ℕ) = (1, fun _ => Cardinal.aleph0) := by
  simp [sharedSpace, Cardinal.mk_nat]
```

<a id="shared-memory-stopping-failures"></a>

## §9.6 · Can a stopped process still receive a proposal?

Follow process 0’s input slot. The stop chooses some false. A later input can keep that record or replace the slot with some true, as shown here.

| Event | Process 0 input | Process 0 stopped | Process 1 phase |
| --- | --- | --- | --- |
| init₁(false) | none | false | read |
| stop₀ | some false | true | read |
| init₀(true) | some true | true | read |
| read₁ | some true | true | write |

The shared register is empty. Reading it moves process 1 to its write phase.

#### halt

Choose any new local record for the addressed process and set its stop flag. Keeping the old record is also a possible choice.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L22)

```lean
/-- One possible stop outcome for each replacement payload, including on a repeated stop. -/
def halt (s : State M) (i : Fin n) (p : M.Proc i) : State M :=
  ⟨{ s.data with proc := Function.update s.data.proc i p }, Function.update s.stopped i true⟩
```

#### LaterInput

Choose a receptive relation on the receiving process’s payload. Several outcomes for one input are allowed.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L26)

```lean
/-- A choice left to the model instance by §9.6. Only the input label and the
owner's payload are available to the handler. -/
structure LaterInput (M : Signature n) where
  effect : {i : Fin n} → M.Port i .input → M.Proc i → M.Proc i → Prop
  receptive : ∀ {i} (b : M.Port i .input) p, ∃ q, effect b p q
```

#### afterStop

An input may change the addressed payload. Every other payload and the shared heap keep their values.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L34)

```lean
/-- Reuse the Chapter 9 input frame, substituting the stopped input handler
for the ordinary one. Output and internal rules are unavailable here. -/
def afterStop (s : SystemState M) (a : LocalReplay.Action M) (t : SystemState M) : Prop :=
  match a with
  | ⟨i, .port .input b⟩ => I.effect b (s.proc i) (t.proc i) ∧ t.heap = s.heap ∧
      ∀ j, j ≠ i → t.proc j = s.proc j
  | _ => False
```

#### Step

A stop can choose any payload for its owner and sets its flag. An ordinary event copies all flags and uses the owner’s flag to select its transition rule.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L42)

```lean
def Step (s : State M) : Action M → State M → Prop
  | .stop i, t => ∃ p, t = halt s i p
  | .ordinary a, t => t.stopped = s.stopped ∧
      if s.stopped a.1 then afterStop I s.data a t.data
      else (LocalReplay.system R).step s.data a t.data
```

#### system

A stop always has a successor. The ordinary input at a stopped process gets its successor from the chosen handler.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L59)

```lean
def system : Automaton (State M) (Action M) where
  role := role
  initial s := (LocalReplay.system R).initial s.data ∧ ∀ i, s.stopped i = false
  initialized := by
    obtain ⟨s, hs⟩ := (LocalReplay.system R).initialized
    exact ⟨⟨s, fun _ => false⟩, hs, fun _ => rfl⟩
  step := Step R I
  step_labeled := by
    intro s a t st
    cases a with
    | stop => simp [role]
    | ordinary a =>
      obtain ⟨_, h⟩ := st
      split at h
      · rw [show role (.ordinary a) = .input from afterStop_input I h]
        decide
      · exact (LocalReplay.system R).step_labeled h
  input_enabled := by
    intro s a ha
    cases a with
    | stop i => exact ⟨_, s.data.proc i, rfl⟩
    | ordinary a =>
      by_cases stopped : s.stopped a.1 = true
      · obtain ⟨i, op⟩ := a
        cases op with
        | port d b =>
          cases d with
          | input =>
            obtain ⟨q, hq⟩ := I.receptive b (s.data.proc i)
            refine ⟨⟨⟨Function.update s.data.proc i q, s.data.heap⟩, s.stopped⟩, rfl, ?_⟩
            rw [ite_eq_left stopped]
            exact ⟨by simpa using hq, rfl, fun _ ne => Function.update_of_ne ne ..⟩
          | output => cases ha
        | _ => cases ha
      · obtain ⟨t, ht⟩ := (LocalReplay.system R).input_enabled s.data a ha
        exact ⟨⟨t, s.stopped⟩, rfl, by rwa [ite_eq_right stopped]⟩
```

#### withUsers

Use the IOA product for ordinary port synchronization and private user steps. The stop input belongs only to the process side.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L125)

```lean
def withUsers := product (system R I) (users R) (by
  intro a
  cases a with
  | ordinary b => exact LocalReplay.compatible R b
  | stop => simp [system, role, users])
```

#### stop_frame

Each stop sets the owner’s flag and may replace its payload. It preserves every other record and flag, the shared heap and all users. The same rule governs repeated stops.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L138)

```lean
/-- Any product stop sets the owner's flag and frames every other process,
the shared heap, and every user. -/
theorem stop_frame {s t} {i : Fin n} (st : (withUsers R I).step s (.stop i) t) :
    t.1.stopped i = true ∧ t.1.data.heap = s.1.data.heap ∧ t.2 = s.2 ∧
      ∀ j, j ≠ i → t.1.data.proc j = s.1.data.proc j ∧ t.1.stopped j = s.1.stopped j := by
  obtain ⟨p, hp⟩ : ∃ p, t.1 = halt s.1 i p := st.2.1
  exact hp ▸ ⟨stop_sets .., rfl, st.2.2, fun _ ne => stop_other _ p ne⟩
```

#### peerView

The acting process sees its own record, its stop flag and the shared heap.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L146)

```lean
/-- The information available to an ordinary process step, including the stop flag. -/
def peerView (j : Fin n) (s : State M) := (s.data.proc j, s.stopped j, s.data.heap)
```

#### peer_opportunity

For each ordinary peer action, the same resulting peer records, flags and heaps are possible before and after the stop. Each successor retains its own copy of the stopped process’s payload.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L174)

```lean
/-- Across any stop at i, a peer can take the same label with the same
resulting local record, flag and heap in either direction. -/
theorem peer_opportunity {s u : State M} {i} (stop : (system R I).step s (.stop i) u)
    (a : LocalReplay.Action M) (other : a.1 ≠ i) (view : M.Proc a.1 × Bool × Heap M) :
    (∃ t, (system R I).step s (.ordinary a) t ∧ peerView a.1 t = view) ↔
      ∃ v, (system R I).step u (.ordinary a) v ∧ peerView a.1 v = view := by
  obtain ⟨p, rfl⟩ := stop
  have same : peerView a.1 s = peerView a.1 (halt s i p) := by
    simp [peerView, halt, Function.update_of_ne other]
  constructor <;> rintro ⟨t, step, obs⟩
  · obtain ⟨v, st, eq⟩ := replay_peer R I same step
    exact ⟨v, st, eq.symm.trans obs⟩
  · obtain ⟨v, st, eq⟩ := replay_peer R I same.symm step
    exact ⟨v, st, eq.symm.trans obs⟩
```

#### stopped_step

An ordinary event copies the flag. A stop at the same process sets it again, and a stop elsewhere leaves it alone.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L189)

```lean
theorem stopped_step {s t : State M} {a i} (st : (system R I).step s a t)
    (old : s.stopped i = true) : t.stopped i = true := by
  cases a with
  | ordinary => exact (congrFun st.1 i).trans old
  | stop j =>
    obtain ⟨p, rfl⟩ := st
    by_cases same : i = j
    · subst j; exact stop_sets ..
    · exact (stop_other s p same).2.trans old
```

#### stopped_after_stop

Start at the poststate of the stop and carry its flag across a legal suffix of any length. The path may be finite or infinite.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L222)

```lean
theorem stopped_after_stop {r : Path (State M) (Action M)} (legal : r.Legal (system R I))
    {k m i t} (hit : r.events.get? k = some (.stop i, t)) (later : k < m) :
    (r.stateAt m).stopped i = true := by
  apply Path.preserves_from legal (Q := fun s => s.stopped i = true) (stopped_step R I) later
  obtain ⟨p, eq⟩ := legal k _ t hit
  rw [Path.poststate hit, eq]
  exact stop_sets ..
```

#### no_controlled_step

The stopped rule accepts only process inputs. Its role cannot be the output or internal role of a locally controlled step.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L199)

```lean
theorem no_controlled_step {s t : State M} {a : LocalReplay.Action M}
    (off : s.stopped a.1 = true) (ctrl : LocallyControlled (LocalReplay.system R) a) :
    ¬ (system R I).step s (.ordinary a) t := by
  rintro ⟨_, h⟩
  rw [ite_eq_left off] at h
  have inp := afterStop_input I h
  change systemRole a = .output ∨ systemRole a = .internal at ctrl
  rw [inp] at ctrl
  rcases ctrl with h | h <;> cases h
```

#### no_controlled_after_stop

At any later boundary, permanence of the flag rules out every successor for an output or internal action owned by the stopped process.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L230)

```lean
theorem no_controlled_after_stop {r : Path (State M) (Action M)} (legal : r.Legal (system R I))
    {k m t} {a : LocalReplay.Action M} (hit : r.events.get? k = some (.stop a.1, t))
    (later : k < m) (ctrl : LocallyControlled (LocalReplay.system R) a) (u : State M) :
    ¬ (system R I).step (r.stateAt m) (.ordinary a) u :=
  no_controlled_step R I (stopped_after_stop R I legal hit later) ctrl
```

#### liftTasks

Keep each original task and its member actions. The new stop input belongs to no task.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L259)

```lean
/-- Keep the original process task classes when adding the new input labels. -/
def liftTasks (P : TaskPartition (LocalReplay.system R)) : TaskPartition (system R I) where
  Task := P.Task
  member c
    | .ordinary a => P.member c a
    | .stop _ => False
  nonempty c := by
    obtain ⟨a, h⟩ := P.nonempty c
    exact ⟨.ordinary a, h⟩
  covers a := by
    cases a with
    | ordinary b => exact P.covers b
    | stop => simp [LocallyControlled, system, role]
  disjoint := by
    intro c d a h g
    cases a with
    | ordinary => exact P.disjoint h g
    | stop => exact h.elim
```

#### task_disabled

An enabled task would supply a member with a transition. Task partition membership makes it locally controlled, and ownership identifies the stopped process.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L214)

```lean
theorem task_disabled (P : TaskPartition (system R I)) {c i} (own : Owned R I P c i)
    {s : State M} (off : s.stopped i = true) : ¬ P.Enabled c s := by
  rintro ⟨a, t, member, st⟩
  have ctrl := P.controlled member
  cases a with
  | ordinary b => exact no_controlled_step R I (by rw [own b member, off]) ctrl st
  | stop => rcases ctrl with eq | eq <;> cases eq
```

#### tasks_disabled_after_stop

Apply the disabled-task lemma at each later boundary. The proof permits any partition of the process’s controlled actions into tasks.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L236)

```lean
theorem tasks_disabled_after_stop {r : Path (State M) (Action M)} (legal : r.Legal (system R I))
    {k m i t} (hit : r.events.get? k = some (.stop i, t)) (later : k < m)
    (P : TaskPartition (system R I)) {c} (own : Owned R I P c i) :
    ¬ P.Enabled c (r.stateAt m) :=
  task_disabled R I P own (stopped_after_stop R I legal hit later)
```

#### closed_tasks_disabled_after_stop

In a legal product path, a user-private event stutters on the process side. Participating process steps preserve the flag by the same one-step lemma.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L242)

```lean
/-- The same boundary argument in the product includes private user steps,
where the whole process side stutters. -/
theorem closed_tasks_disabled_after_stop {r} (legal : Path.Legal r (withUsers R I))
    {k m i t} (hit : r.events.get? k = some (.stop i, t)) (later : k < m)
    (P : TaskPartition (system R I)) {c} (own : Owned R I P c i) :
    ¬ P.Enabled c (r.stateAt m).1 := by
  apply task_disabled R I P own
  refine Path.preserves_from legal (Q := fun s => s.1.stopped i = true) ?_ later ?_
  · intro s a u st old
    have part := st.2.1
    unfold Participates at part
    split at part
    · rw [part]; exact old
    · exact stopped_step R I part old
  · rw [Path.poststate hit]
    exact (stop_frame R I (legal k _ t hit)).1
```

#### handler

The stopped receiver may save the proposal or keep its existing record. Both outcomes preserve the stop flag.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L285)

```lean
/-- One allowed handler can either keep the record or receive the proposal. -/
def handler : LaterInput sig where
  effect b p q := q = p ∨ q = receive p b
  receptive _ _ := ⟨_, Or.inl rfl⟩
```

#### changing_input_peer_access

Process 1 receives false. The stop at process 0 sets its empty input slot to some false. A later input changes the slot to some true. Process 0 stays disabled while process 1 reads the empty register and reaches its write phase.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingFailures.lean#L317)

```lean
/-- From the initial state, both the stop and the later input change process 0.
Its task remains disabled while process 1 reads the empty register. -/
theorem changing_input_peer_access :
    InitialExecution algorithm start [.ordinary (SplitRegisterAgreement.init 1 false)] ready ∧
    algorithm.step ready (.stop 0) halted ∧
    algorithm.step halted (.ordinary (SplitRegisterAgreement.init 0 true)) delivered ∧
    (ready.data.proc 0).input = none ∧ (halted.data.proc 0).input = some false ∧
    (delivered.data.proc 0).input = some true ∧ ¬ tasks.Enabled (0 : Fin 2) delivered ∧
    ∃ t, algorithm.step delivered (.ordinary (SplitRegisterAgreement.read 1)) t ∧
      (t.data.proc 1).phase = .write ∧ (t.data.proc 0).input = some true := by
  have recv := SplitRegisterAgreement.init_step start.data 1 false
  refine ⟨⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩,
    .cons ((live_step_iff rules handler (t := ready) rfl).2 ⟨rfl, recv⟩) (.nil _)⟩,
    ⟨_, rfl⟩, ⟨rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
  · change afterStop handler halted.data (SplitRegisterAgreement.init 0 true) delivered.data
    exact ⟨Or.inr rfl, rfl, fun _ ne => Function.update_of_ne ne ..⟩
  · exact task_disabled rules handler tasks (fun _ h => h.1) rfl
  · have peer := SplitRegisterAgreement.read_step delivered.data 1 (by rfl)
    let t : State sig := ⟨SplitRegisterAgreement.update delivered.data 1
      (SplitRegisterAgreement.afterRead (delivered.data.proc 1) none) none,
      delivered.stopped⟩
    exact ⟨t, (live_step_iff rules handler (s := delivered) (t := t) rfl).2 ⟨rfl, peer⟩, rfl, rfl⟩
```

<a id="shared-memory-probabilistic"></a>

## §9.7 · What can one fixed access write?

In this closed example with ordinary users, both process records start false, both users start true, and each cell holds its Boolean name. At the empty event history the scheduler selects process 0’s access to cell false.

| Cell false | Mass | Process 0 | Cell true | Process 1 |
| --- | --- | --- | --- | --- |
| false | 1/2 | true | true | false |
| true | 1/2 | true | true | false |

Each row describes a complete successor. Both users still hold true and the scheduler stops after either row.

#### Rules

Local actions and ports offer laws on the next record. An access offers joint laws at the old record and cell. Their existence depends only on the record.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L13)

```lean
/-- Primitive laws of the open algorithm. At a ready record, each old cell
value has its own nonempty set of joint laws. -/
structure Rules (M : Signature n) where
  procStart : (i : Fin n) → M.Proc i → Prop
  varStart : (x : M.Var) → M.Value x → Prop
  procInit : ∀ i, ∃ p, procStart i p
  varInit : ∀ x, ∃ v, varStart x v
  port : {i : Fin n} → {d : Direction} → M.Port i d → M.Proc i → Set (PMF (M.Proc i))
  localStep : {i : Fin n} → M.Local i → M.Proc i → Set (PMF (M.Proc i))
  procInput : ∀ {i} (a : M.Port i .input) p, (port a p).Nonempty
  ready : {i : Fin n} → {x : M.Var} → M.Access i x → M.Proc i → Prop
  access : {i : Fin n} → {x : M.Var} → M.Access i x → M.Proc i → M.Value x →
    Set (PMF (M.Proc i × M.Value x))
  access_enabled : ∀ {i x} (a : M.Access i x) p v, (access a p v).Nonempty ↔ ready a p
```

#### installProc

A local or port outcome replaces the acting record at i and carries the entire old heap into the successor.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L63)

```lean
def installProc (s : SystemState M) (i : Fin n) (q : M.Proc i) : SystemState M :=
  ⟨Function.update s.proc i q, s.heap⟩
```

#### install

Two dependent updates write the record at i and the value at x in one successor state.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L66)

```lean
noncomputable def install (s : SystemState M) (i : Fin n) (x : M.Var)
    (z : M.Proc i × M.Value x) : SystemState M := by
  classical
  exact ⟨Function.update s.proc i z.1, Function.update s.heap x z.2⟩
```

#### lifted

Choose a primitive distribution and map each outcome to the state obtained by installing it.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L71)

```lean
/-- Choose one offered law and push it through the coordinate update. -/
def lifted {α S : Type} (laws : Set (PMF α)) (update : α → S) (μ : PMF S) : Prop :=
  ∃ ν ∈ laws, μ = ν.map update
```

#### supportRules

Take the union of the positive supports of the offered laws. Unit total mass supplies a successor for each receptive input and each ready access.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L38)

```lean
/-- Take the union of supports separately for each action and prestate.
The §9.1 interface also carries the ordinary user rules for composition. -/
def supportRules : LocalReplay.Rules M where
  procStart := R.procStart
  varStart := R.varStart
  procInit := R.procInit
  varInit := R.varInit
  port a p q := ∃ ν ∈ R.port a p, q ∈ ν.support
  localStep a p q := ∃ ν ∈ R.localStep a p, q ∈ ν.support
  procInput a p := by
    obtain ⟨ν, hν⟩ := R.procInput a p
    obtain ⟨q, hq⟩ := ν.support_nonempty
    exact ⟨q, ν, hν, hq⟩
  ready := R.ready
  outcome a p v q w := ∃ ν ∈ R.access a p v, (q,w) ∈ ν.support
  accessTotal a p ready v := by
    obtain ⟨ν, hν⟩ := (R.access_enabled a p v).2 ready
    obtain ⟨⟨q,w⟩, h⟩ := ν.support_nonempty
    exact ⟨q, w, ν, hν, h⟩
  userStart := U.userStart
  userInit := U.userInit
  userPort := U.userPort
  privateStep := U.privateStep
  userInput := U.userInput
```

#### proc_support_iff

A supported successor supplies the new record at i. In the converse direction that record and the frame reconstruct the complete successor.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L85)

```lean
theorem proc_support_iff (s t : SystemState M) (i : Fin n) (laws : Set (PMF (M.Proc i))) :
    (∃ μ, lifted laws (installProc s i) μ ∧ t ∈ μ.support) ↔
      ((∃ ν ∈ laws, t.proc i ∈ ν.support) ∧ t.heap = s.heap) ∧
        ∀ j, j ≠ i → t.proc j = s.proc j := by
  rw [lifted_support]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨by simpa [installProc] using hq, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩
  · rintro ⟨⟨hq, heap⟩, proc⟩
    refine ⟨_, hq, SystemState.ext ?_ heap.symm⟩
    funext j
    by_cases eq : j = i
    · subst j; exact Function.update_self ..
    · exact (Function.update_of_ne eq ..).trans (proc j eq).symm
```

#### access_support_iff

In one direction a supported pair supplies both updates. Conversely, read the pair back from the proposed successor and use its frame to reconstruct the entire state.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L100)

```lean
theorem access_support_iff (s t : SystemState M) {i x} (a : M.Access i x) :
    (∃ μ, lifted (R.access a (s.proc i) (s.heap x)) (install s i x) μ ∧ t ∈ μ.support) ↔
      systemEffect (supportRules R U) s ⟨i,.access x a⟩ t := by
  classical
  rw [lifted_support]
  constructor
  · rintro ⟨⟨q,w⟩, ⟨ν, hν, h⟩, rfl⟩
    refine ⟨⟨(R.access_enabled a _ _).1 ⟨ν, hν⟩, ⟨ν, hν, ?_⟩,
      fun _ ne => Function.update_of_ne ne ..⟩, fun _ ne => Function.update_of_ne ne ..⟩
    simpa [install] using h
  · rintro ⟨⟨_, h, heap⟩, proc⟩
    refine ⟨(t.proc i,t.heap x), h, ?_⟩
    apply SystemState.ext <;> funext j
    · by_cases eq : j = i
      · subst j; exact Function.update_self ..
      · exact (Function.update_of_ne eq ..).trans (proc j eq).symm
    · by_cases eq : j = x
      · subst j; exact Function.update_self ..
      · exact (Function.update_of_ne eq ..).trans (heap j eq).symm
```

#### algorithm

Local and port draws replace one record. An access draw replaces a record and a cell together. Receptiveness provides a law at every input port.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L120)

```lean
/-- The open probabilistic IOA. User-private labels are absent. -/
noncomputable def algorithm : ProbAutomaton (SystemState M) (Action M) where
  role := systemRole
  initial s := (∀ i, R.procStart i (s.proc i)) ∧ ∀ x, R.varStart x (s.heap x)
  initialized := by
    obtain ⟨p, hp⟩ := Classical.skolem.mp R.procInit
    obtain ⟨h, hh⟩ := Classical.skolem.mp R.varInit
    exact ⟨⟨p,h⟩, hp, hh⟩
  transition s a μ := match a with
    | ⟨i,.port _ b⟩ => lifted (R.port b (s.proc i)) (installProc s i) μ
    | ⟨i,.internal b⟩ => lifted (R.localStep b (s.proc i)) (installProc s i) μ
    | ⟨i,.access x b⟩ => lifted (R.access b (s.proc i) (s.heap x)) (install s i x) μ
    | ⟨_,.user _⟩ => False
  labeled := by
    rintro s ⟨i, op⟩ μ h
    cases op with
    | port d b => cases d <;> intro eq <;> cases eq
    | user b => exact h.elim
    | _ => intro eq; cases eq
  input_enabled := by
    rintro s ⟨i, op⟩ h
    cases op with
    | port d a =>
      cases d with
      | input =>
        obtain ⟨ν, hν⟩ := R.procInput a (s.proc i)
        exact ⟨_, ν, hν, rfl⟩
      | output => cases h
    | _ => cases h
```

#### access_enabled_iff

Existence of a global transition is equivalent to readiness of the acting record, even when the old cell changes which joint laws are available.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L150)

```lean
theorem access_enabled_iff (s : SystemState M) {i x} (a : M.Access i x) :
    (∃ μ, (algorithm R).transition s ⟨i,.access x a⟩ μ) ↔ R.ready a (s.proc i) := by
  rw [← R.access_enabled a _ (s.heap x)]
  exact ⟨fun ⟨_, ν, hν, _⟩ => ⟨ν, hν⟩, fun ⟨ν, hν⟩ => ⟨_, ν, hν, rfl⟩⟩
```

#### algorithm_step_iff

The positive-support edges coincide with the ordinary system built from the local support rules, for every action label.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L155)

```lean
theorem algorithm_step_iff (s t : SystemState M) (a : Action M) :
    (algorithm R).ordinary.step s a t ↔ (LocalReplay.system (supportRules R U)).step s a t := by
  obtain ⟨i, op⟩ := a
  cases op with
  | port d b =>
    have present : systemRole ⟨i,.port d b⟩ ≠ .absent := by cases d <;> intro eq <;> cases eq
    exact (proc_support_iff s t i _).trans (and_iff_right present).symm
  | internal b => exact (proc_support_iff s t i _).trans (and_iff_right (by intro eq; cases eq)).symm
  | access x b => exact (access_support_iff R U s t b).trans (and_iff_right (by intro eq; cases eq)).symm
  | user b => exact ⟨fun ⟨_, h, _⟩ => False.elim h, fun h => False.elim (h.1 rfl)⟩
```

#### algorithm_resolution

Each sampled edge of a resolved path satisfies the open algorithm’s ordinary rule at the same boundary.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L166)

```lean
theorem algorithm_resolution {σ : (algorithm R).Scheduler} {r} (hr : σ.Resolves r) :
    r.IsExecution (LocalReplay.system (supportRules R U)) :=
  ⟨hr.isExecution.1, fun k a t hit => (algorithm_step_iff R U _ _ _).mp (hr.isExecution.2 k a t hit)⟩
```

#### algorithm_sampled_frame

At event k every peer record is fixed. A local or port step preserves the heap, and an access preserves every cell except the named one.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L170)

```lean
theorem algorithm_sampled_frame {σ : (algorithm R).Scheduler} {r} (hr : σ.Resolves r)
    {k i} {op : Op M i} {t} (hit : r.events.get? k = some (⟨i,op⟩,t)) :
    (∀ j, j ≠ i → t.proc j = (r.stateAt k).proc j) ∧
    ∀ y, touched op ≠ some y → t.heap y = (r.stateAt k).heap y := by
  classical
  obtain ⟨μ, law, ht⟩ := hr.isExecution.2 k _ _ hit
  cases op with
  | port d b | internal b =>
    have effect := (proc_support_iff _ t i _).1 ⟨μ, law, ht⟩
    exact ⟨effect.2, fun y _ => congrFun effect.1.2 y⟩
  | access x b =>
    obtain ⟨ν, _, rfl⟩ := law
    obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
    exact ⟨fun _ ne => Function.update_of_ne ne ..,
      fun _ other => Function.update_of_ne (fun eq => other (congrArg some eq.symm)) ..⟩
  | user b => exact law.elim
```

#### rules

Local and port actions store the bit in the record. A ready access marks that record true and stores the bit in the addressed cell.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L256)

```lean
noncomputable def rules : Rules sig where
  procStart _ p := p = false
  varStart x v := v = x
  procInit _ := ⟨_, rfl⟩
  varInit _ := ⟨_, rfl⟩
  port _ _ := {coin}
  localStep _ _ := {coin}
  procInput _ _ := ⟨coin, rfl⟩
  ready _ p := p = false
  access _ p _ := {ν | p = false ∧ ν = coin.map (fun b => (true,b))}
  access_enabled _ _ _ := ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ⟨_, hp, rfl⟩⟩
```

#### variable_free_coin

At the initial state, process 0 can take an internal step, input or output with the displayed law. Reading back its record distinguishes the two half-mass successors.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L325)

```lean
/-- At the open initial state the same two-outcome law is offered for an
internal step and each port direction. Only process 0 receives the bit. -/
theorem variable_free_coin :
    ∃ μ, (algorithm rules).transition start.1 ⟨0,.internal ()⟩ μ ∧
      (∀ d, (algorithm rules).transition start.1 ⟨0,.port d ()⟩ μ) ∧
      ∀ b : Bool, μ (installProc start.1 0 b) = 1 / 2 ∧
        (installProc start.1 0 b).proc 0 = b ∧
        (installProc start.1 0 b).proc 1 = start.1.proc 1 ∧
        (installProc start.1 0 b).heap = start.1.heap := by
  refine ⟨coin.map (installProc start.1 0), ⟨coin, rfl, rfl⟩, fun d => ⟨coin, rfl, rfl⟩, ?_⟩
  have inj : Function.Injective (installProc start.1 0) := by
    intro x y h
    simpa [installProc] using congrArg (fun s : SystemState sig => s.proc 0) h
  intro b
  exact ⟨coin_image_mass _ inj b, by simp [installProc], by simp [installProc], rfl⟩
```

#### UserRules

Each port response or private move specifies a possible next user state. Users can receive every algorithm output.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L28)

```lean
/-- Ordinary user endpoints for the optional closed product. -/
structure UserRules (M : Signature n) where
  userStart : (i : Fin n) → M.User i → Prop
  userInit : ∀ i, ∃ u, userStart i u
  userPort : {i : Fin n} → {d : Direction} → M.Port i d → M.User i → M.User i → Prop
  privateStep : {i : Fin n} → M.Private i → M.User i → M.User i → Prop
  userInput : ∀ {i} (a : M.Port i .output) u, ∃ v, userPort a u v
```

#### withUsers

On a port the scheduler selects a legal user response and a process law together. The user successor is then fixed across all samples.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L187)

```lean
/-- Close with ordinary users. A synchronized choice fixes the user's response
before sampling the algorithm law. A user-private step alone is a point mass. -/
noncomputable def withUsers : ProbAutomaton (State M) (Action M) where
  role := (LocalReplay.closed (supportRules R U)).role
  initial := (LocalReplay.closed (supportRules R U)).initial
  initialized := (LocalReplay.closed (supportRules R U)).initialized
  transition s a μ := if systemRole a = .absent then
    (ProbAutomaton.pointMass (LocalReplay.closed (supportRules R U))).transition s a μ
    else ∃ ν, (algorithm R).transition s.1 a ν ∧ ∃ us, usersEffect (supportRules R U) s.2 a us ∧
      μ = ν.map (fun t => (t,us))
  labeled := by
    rintro s ⟨i, op⟩ μ h
    cases op with
    | port d b => cases d <;> intro eq <;> cases eq
    | _ => intro eq; cases eq
  input_enabled := by
    rintro s ⟨i, op⟩ h
    cases op with
    | port d b => cases d <;> cases h
    | _ => cases h
```

#### closed_step_iff

Pair each positive-support algorithm successor with the chosen user response. Conversely, read those two components from a legal product edge.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L208)

```lean
theorem closed_step_iff (s t : State M) (a : Action M) :
    (withUsers R U).ordinary.step s a t ↔ (LocalReplay.closed (supportRules R U)).step s a t := by
  by_cases absent : systemRole a = .absent
  · simpa only [ProbAutomaton.ordinary, withUsers, ↓reduceIte, absent] using
      ProbAutomaton.pointMass_step (LocalReplay.closed (supportRules R U)) s a t
  · simp only [ProbAutomaton.ordinary, withUsers, ↓reduceIte, absent, LocalReplay.closed_step_iff]
    constructor
    · rintro ⟨_, ⟨ν, law, us, user, rfl⟩, hit⟩
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).mp hit
      exact ⟨((algorithm_step_iff R U ..).1 ⟨ν, law, hv⟩).2, user⟩
    · rintro ⟨sys, user⟩
      obtain ⟨ν, law, hv⟩ := (algorithm_step_iff R U ..).2 ⟨absent, sys⟩
      exact ⟨_, ⟨ν, law, t.2, user, rfl⟩, (PMF.mem_support_map_iff ..).2 ⟨t.1, hv, rfl⟩⟩
```

#### resolution_execution

Use the initial state fixed by the scheduler and translate each observed positive-support edge to a legal step of the ordinary shared-memory product.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L223)

```lean
theorem resolution_execution {σ : Scheduler (withUsers R U)} {r} (hr : σ.Resolves r) :
    r.IsExecution (LocalReplay.closed (supportRules R U)) :=
  ⟨hr.isExecution.1, fun k a t hit => (closed_step_iff R U _ _ _).mp (hr.isExecution.2 k a t hit)⟩
```

#### sampled_frame

At position k the legal step fixes every other process and user and each unnamed cell. For an internal access it fixes the acting user as well.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L227)

```lean
/-- Inspect the actual event at boundary k. For a non-access action every
cell is framed. An access also leaves the acting process's user unchanged. -/
theorem sampled_frame {σ : (withUsers R U).Scheduler} {r} (hr : σ.Resolves r)
    {k i} {op : Op M i} {t} (hit : r.events.get? k = some (⟨i,op⟩,t)) :
    (∀ j, j ≠ i → t.1.proc j = (r.stateAt k).1.proc j ∧ t.2 j = (r.stateAt k).2 j) ∧
    (∀ y, touched op ≠ some y → t.1.heap y = (r.stateAt k).1.heap y) ∧
    (systemRole ⟨i,op⟩ = .internal → t.2 = (r.stateAt k).2) := by
  have step := (resolution_execution R U hr).2 k _ _ hit
  exact ⟨fun _ ne => other_actor_frame step ne, fun _ ne => heap_frame step ne,
    fun h => internal_users_stutter h step⟩
```

#### scheduler

At the initial history the policy selects process 0 and cell false. Every history containing a sampled event leads to a stop.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L283)

```lean
/-- At a fresh ready record select one access; after observing the result stop. -/
noncomputable def scheduler : Scheduler (withUsers rules users) where
  start := start
  initial := ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
  choose
    | .start s => if h : s.1.proc 0 = false then some (choice s h) else none
    | .snoc .. => none
```

#### selected

At the specified initial state, the ready test selects the same action and law for both possible runs.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L291)

```lean
theorem selected : scheduler.choose (.start start) = some (choice start rfl) := by
  rfl
```

#### post_frame

Process 0 has finished and cell false contains the sample. Cell true, process 1 and all users keep their initial values.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L294)

```lean
theorem post_frame (b : Bool) :
    (post b).1.heap false = b ∧ (post b).1.proc 0 = true ∧
    (post b).1.heap true = start.1.heap true ∧ (post b).1.proc 1 = start.1.proc 1 ∧
    (post b).2 = start.2 := by
  simp [post, install, sig]
```

#### chosen_law

Push the fair Boolean law through the complete update, including the user coordinates.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L300)

```lean
/-- The scheduler's first law is the image of the fair bit under the full state update. -/
theorem chosen_law : (choice start rfl).law = coin.map post := by
  change ((coin.map (fun v => (true,v))).map (install start.1 0 false)).map
    (fun t => (t,start.2)) = _
  rw [PMF.map_comp, PMF.map_comp]
  rfl
```

#### successor_iff

A full state has positive mass exactly when it is the update for false or the update for true.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L307)

```lean
theorem successor_iff (t : State sig) :
    t ∈ (choice start rfl).law.support ↔ t = post false ∨ t = post true := by
  rw [chosen_law, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨b, _, rfl⟩
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false, by change (1 / 2 : ENNReal) ≠ 0; simp, rfl⟩
    · exact ⟨true, by change (1 / 2 : ENNReal) ≠ 0; simp, rfl⟩
```

#### one_step_mass

Reading cell false recovers the sampled bit. Each complete successor has just one preimage under the update and inherits its mass of one half.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L341)

```lean
/-- Mass of a complete successor state under the one choice at the initial history. -/
theorem one_step_mass (b : Bool) : (choice start rfl).law (post b) = 1 / 2 := by
  rw [chosen_law]
  apply coin_image_mass
  intro a b eq
  exact (post_frame a).1.symm.trans ((congrArg (fun s : State sig => s.1.heap false) eq).trans
    (post_frame b).1)
```

#### resolves

Both one-event paths start in the fixed initial state, match the selected law at the first boundary and match the stop at every later boundary.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L351)

```lean
theorem resolves (b : Bool) : scheduler.Resolves (run b) := by
  have ended (k : Nat) : (run b).events.get? (k+1) = none := by simp [run, Path.ofList, Word.ofList]
  have past (k : Nat) : history (run b) (k+1) = .snoc (.start start) access (post b) := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [history, ended] using ih
  refine ⟨rfl, ?_⟩
  intro k
  cases k with
  | zero =>
    change Scheduler.Outcome (scheduler.choose (.start start)) (some (access,post b))
    rw [selected]
    apply Scheduler.Outcome.sample
    simp [PMF.mem_support_iff, one_step_mass]
  | succ k =>
    rw [past, ended]
    exact .stop
```

#### initialized_access

For either bit, the resolved path supplies the fixed initial state and a single ordinary edge with the same access label.

[Lean source](../DistributedAlgorithms/SharedMemory/Probabilistic.lean#L369)

```lean
theorem initialized_access (b : Bool) :
    InitialExecution (LocalReplay.closed (supportRules rules users)) start [access] (post b) := by
  have legal := resolution_execution rules users (resolves b)
  exact ⟨legal.1, .cons (legal.2 0 access (post b) rfl) (.nil _)⟩
```

## Supporting definitions and lemmas

#### History

A filled register has an input witness. The same past supplies the phase-specific evidence for every process.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L102)

```lean
private structure History (past : Action n V → Prop) (s : State n V) : Prop where
  origin : ∀ v, s.x = some v → ∃ i, past (.init i v)
  locals : ∀ i, LocalHistory past i s.x (s.proc i)
```

#### LocalHistory

An active process has a source for its current input. In decide and done its output agrees with x. A finished process also has a past decision.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L91)

```lean
/-- Prefix evidence for one process. Every active process has received the value
in its current input slot. Decision-ready and finished processes also know x. -/
private inductive LocalHistory (past : Action n V → Prop) (i : Fin n) (x : Option V) :
    Local V → Prop where
  | idle : LocalHistory past i x ⟨.idle, none, none⟩
  | access {v} : past (.init i v) → LocalHistory past i x ⟨.access, some v, none⟩
  | decide {v d} : past (.init i v) → x = some d →
      LocalHistory past i x ⟨.decide, some v, some d⟩
  | done {v d} : past (.init i v) → x = some d → past (.decide i d) →
      LocalHistory past i x ⟨.done, some v, some d⟩
```

#### owner

An access or decision has one process owner. An input belongs to no task.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L69)

```lean
def owner : Action n V → Option (Fin n)
  | .init .. | .dummy .. => none
  | .access i | .decide i _ => some i
```

#### step_history

On the first access, use the current slot’s input witness. Later accesses reuse the register’s witness. An overwrite supplies a new witness for its slot.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L124)

```lean
private theorem step_history {s t : State n V} {a} {p q : Action n V → Prop}
    (st : Step s a t) (h : History p s) (more : ∀ b, p b → q b) (now : q a) :
    History q t := by
  have carry i := (h.locals i).weaken more (fun _ => st.stable)
  cases st with
  | init i v =>
    refine ⟨fun d hx => (h.origin d hx).imp (fun _ => more _), ?_⟩
    intro j
    by_cases eq : j = i
    · subst j
      simp only [receive, Function.update_self]
      have loc := h.locals i
      generalize hl : s.proc i = l at loc ⊢
      cases loc with
      | idle | access => exact .access now
      | decide _ hx => exact .decide now hx
      | done _ hx hd => exact .done now hx (more _ hd)
    · simpa [receive, Function.update_of_ne eq] using carry j
  | access i ready =>
    generalize hl : s.proc i = l at ready
    have loc := h.locals i
    rw [hl] at loc
    cases loc with
    | access hv =>
      rename_i v
      obtain ⟨d, hx, orig⟩ : ∃ d, (access s i).x = some d ∧ ∃ j, q (.init j d) := by
        cases old : s.x with
        | none => exact ⟨v, by simp [access, old, hl], i, more _ hv⟩
        | some d => exact ⟨d, by simp [access, old], (h.origin d old).imp (fun _ => more _)⟩
      refine ⟨fun w hw => (Option.some.inj (hx.symm.trans hw)) ▸ orig, ?_⟩
      intro j
      by_cases eq : j = i
      · subst j
        simp only [access, Function.update_self]
        change LocalHistory q i _ ⟨.decide, (s.proc i).input, (access s i).x⟩
        rw [hl, hx]
        exact .decide (more _ hv) (by simpa [access, hl] using hx)
      · simpa [access, Function.update_of_ne eq] using carry j
    | idle | decide | done => cases ready
  | decide i v ready out =>
    refine ⟨fun d hx => (h.origin d hx).imp (fun _ => more _), ?_⟩
    intro j
    by_cases eq : j = i
    · subst j
      simp only [finish, Function.update_self]
      generalize hl : s.proc i = l at ready out ⊢
      have loc := h.locals i
      rw [hl] at loc
      cases loc with
      | decide hv hx => cases out; exact .done (more _ hv) hx now
      | idle | access | done => cases ready
    · simpa [finish, Function.update_of_ne eq] using carry j
```

#### system

The automaton starts at the specified empty state. Every init is an enabled input, access is internal, and decide is an output.

[Lean source](../DistributedAlgorithms/SharedMemory/AtomicFirstAgreement.lean#L53)

```lean
def system : Automaton (State n V) (Action n V) where
  initial s := s = start
  role
    | .init .. => .input
    | .access .. => .internal
    | .decide .. => .output
    | .dummy .. => .absent
  step := Step
  initialized := ⟨_, rfl⟩
  step_labeled := by intro s a t st; cases st <;> intro e <;> cases e
  input_enabled := by
    intro s a h
    cases a with
    | init i v => exact ⟨_, .init s i v⟩
    | _ => cases h
```

#### NoInitBefore

Only positions strictly below the boundary count. An input at the boundary itself can still be the first one.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L211)

```lean
def NoInitBefore (r : Run n V) (k : Nat) (i : Fin n) :=
  ∀ j < k, ∀ v, ¬ Event r j (.init i v)
```

#### init_first

The guard allows either request or error. Reachability excludes the second case, so prefix synchronization excludes every earlier init at this user.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L251)

```lean
private theorem init_first (run : r.IsExecution system) {k i v}
    (e : Event r k (.init i v)) : NoInitBefore r k i := by
  obtain ⟨t, he⟩ := e
  have usr := (run.2 k _ t he).2 (some i)
  apply (reachable_sync run k i).2.mp
  simp [Participates, component, user, target, userRole, userStep, error_free run] at usr
  exact usr.1
```

#### interface

Each init and each decide is a visible output of the closed system. An external word has no access or dummy positions.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L379)

```lean
def interface : ExternalSignature (Action n V) where
  role
    | .init .. | .decide .. => .output
    | .access .. | .dummy .. => .absent
  noInternal a := by cases a <;> intro e <;> cases e
```

#### partition

The algorithm contributes one task per process. Each user contributes one task covering all of its outputs and its dummy.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L102)

```lean
def partition : (c : Option (Fin n)) → TaskPartition (component (V := V) c)
  | none => AtomicFirstAgreement.tasks
  | some i => userTasks i
```

#### visible_input

Count algorithm events up to the closed boundary, then count visible events in that projection. These two counts locate the proposal in the observable word.

[Lean source](../DistributedAlgorithms/SharedMemory/ClosedUserAgreement.lean#L335)

```lean
private theorem visible_input {k i v} :
    (r.observable system).get? k = some (.init i v) ↔
    ∃ j, AtomicFirstAgreement.visibleCount (projected r) (r.localCount (component none) j) = k ∧
      Event r j (.init i v) := by
  rw [← projected_word, AtomicFirstAgreement.observable_iff rfl]
  constructor
  · rintro ⟨p, rank, e⟩
    obtain ⟨j, rfl, hit⟩ := (projected_event rfl).1 e
    exact ⟨j, rank, hit⟩
  · rintro ⟨j, rfl, hit⟩
    exact ⟨_, rfl, (projected_event rfl).2 ⟨j, rfl, hit⟩⟩
```

#### compatible

At a port one side outputs and the other inputs. An internal label of either component is absent from the other component.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L141)

```lean
theorem compatible : Compatible (system R) (users R) := by
  rintro ⟨i, op⟩
  cases op with
  | port d a => cases d <;> simp [system, users, systemRole, usersRole]
  | _ => simp [system, users, systemRole, usersRole]
```

#### enabled_iff_of_view

A witness step transfers along view equality. Symmetry gives the reverse implication.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L281)

```lean
theorem enabled_iff_of_view {s u : State M} {a : Action M} (same : Indistinguishable a.1 s u) :
    (∃ t, (closed R).step s a t) ↔ ∃ v, (closed R).step u a v := by
  constructor <;> rintro ⟨_, st⟩
  · exact (replay_step same st).imp (fun _ h => h.1)
  · exact (replay_step (Eq.symm same) st).imp (fun _ h => h.1)
```

#### internal_users_stutter

Local computations and atomic accesses leave the complete user vector fixed.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L238)

```lean
theorem internal_users_stutter {s t : State M} {a : Action M}
    (internal : systemRole a = .internal) (step : (closed R).step s a t) : t.2 = s.2 := by
  obtain ⟨i, op⟩ := a
  have h := ((closed_step_iff R).mp step).2
  cases op with
  | port d b => cases d <;> cases internal
  | user b => cases internal
  | _ => exact pi_eq h.1 h.2
```

#### legal_cons_iff

Legality of a nonempty IOA path separates into its first transition and legality of the tail from that transition’s poststate.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L287)

```lean
private theorem legal_cons_iff {S A : Type} {B : Automaton S A}
    {s t : S} {a : A} {xs : List (A × S)} :
    (Path.ofList s ((a,t)::xs)).Legal B ↔ B.step s a t ∧ (Path.ofList t xs).Legal B := by
  constructor
  · intro legal
    refine ⟨legal 0 a t rfl, fun k b v hit => ?_⟩
    rw [← Path.stateAt_cons s a t xs k]
    exact legal (k+1) b v hit
  · rintro ⟨step, tail⟩ k b v hit
    cases k with
    | zero => cases Option.some.inj hit; exact step
    | succ k => rw [Path.stateAt_cons]; exact tail k b v hit
```

#### private_system_stutters

A private user action preserves the complete algorithm state, including the owner’s process record.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L233)

```lean
theorem private_system_stutters {s t : State M} (b : M.Private i)
    (step : (closed R).step s ⟨i,.user b⟩ t) : t.1 = s.1 := by
  have h := ((closed_step_iff R).mp step).1
  exact SystemState.ext (pi_eq h.1.1 h.2) h.1.2
```

#### system

Inputs carry the algorithm’s receptive port direction. A private user event is absent from the algorithm signature.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L102)

```lean
def system : Automaton (SystemState M) (Action M) where
  role := systemRole
  initial s := (∀ i, R.procStart i (s.proc i)) ∧ ∀ x, R.varStart x (s.heap x)
  initialized := by
    obtain ⟨p, hp⟩ := Classical.skolem.mp R.procInit
    obtain ⟨h, hh⟩ := Classical.skolem.mp R.varInit
    exact ⟨⟨p,h⟩, hp, hh⟩
  step s a t := systemRole a ≠ .absent ∧ systemEffect R s a t
  step_labeled := fun h => h.1
  input_enabled := by
    rintro s ⟨i, op⟩ h
    cases op with
    | port d a =>
      cases d with
      | input =>
        obtain ⟨q, hq⟩ := R.procInput a (s.proc i)
        exact ⟨⟨Function.update s.proc i q, s.heap⟩, by simp [systemRole],
          ⟨by simpa using hq, rfl⟩, fun _ hj => Function.update_of_ne hj ..⟩
      | output => cases h
    | _ => cases h
```

#### systemEffect

The primitive acts at the owner. The second conjunct fixes all other process coordinates.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L95)

```lean
def systemEffect (s : SystemState M) (a : Action M) (t : SystemState M) : Prop :=
  procEffect R a.2 (s.proc a.1) s.heap (t.proc a.1) t.heap ∧
    ∀ j, j ≠ a.1 → t.proc j = s.proc j
```

#### users

A user receives each algorithm output. Its transition relation sees only its own state and its label.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L123)

```lean
def users : Automaton (Users M) (Action M) where
  role := usersRole
  initial s := ∀ i, R.userStart i (s i)
  initialized := Classical.skolem.mp R.userInit
  step s a t := usersRole a ≠ .absent ∧ usersEffect R s a t
  step_labeled := fun h => h.1
  input_enabled := by
    rintro s ⟨i, op⟩ h
    cases op with
    | port d a =>
      cases d with
      | output =>
        obtain ⟨v, hv⟩ := R.userInput a (s i)
        exact ⟨Function.update s i v, by simp [usersRole],
          by simpa [userEffect] using hv, fun _ hj => Function.update_of_ne hj ..⟩
      | input => cases h
    | _ => cases h
```

#### usersEffect

The owner’s user can move according to its rule. Every other user keeps its state.

[Lean source](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L99)

```lean
def usersEffect (s : Users M) (a : Action M) (t : Users M) : Prop :=
  userEffect R a.2 (s a.1) (t a.1) ∧ ∀ j, j ≠ a.1 → t j = s j
```

#### Agrees

Every pair of decision events in the list must carry equal data.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L207)

```lean
def Agrees (w : List (Action n V)) : Prop :=
  ∀ i j u v, decide i u ∈ w → decide j v ∈ w → u = v
```

#### cell

The outer Option marks an unused cell. A value such as none can itself be a legitimate proposal when the data type is an option.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L70)

```lean
/-- The empty register is distinct even from a datum that is itself an Option.none. -/
abbrev cell (V : Type) := register (Option V) none
```

#### decide_step

A matching decision can be emitted once the process reaches decide. This step marks it done and preserves the register.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L182)

```lean
theorem decide_step (s : State n V) (i : Fin n) (v : V)
    (h : (s.proc i).phase = .decide) (output : (s.proc i).output = some v) :
    (system n V).step s (decide i v) (update s i { s.proc i with phase := .done } (s.heap ())) :=
  port_step s i .output v _ ⟨h, output, rfl⟩
```

#### init_step

Update one process with receive while keeping the old cell. The input has no phase guard.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L169)

```lean
theorem init_step (s : State n V) (i : Fin n) (v : V) :
    (system n V).step s (init i v) (update s i (receive (s.proc i) v) (s.heap ())) :=
  port_step s i .input v _ rfl
```

#### port

An input invokes receive. A decision must name the saved output of a decision-ready process, which then finishes.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L98)

```lean
def port : (d : Direction) → V → Local V → Local V → Prop
  | .input, v, p, q => q = receive p v
  | .output, v, p, q => p.phase = .decide ∧ p.output = some v ∧ q = { p with phase := .done }
```

#### read_step

The phase enables this internal step even when the cell is empty. The old contents select the branch of afterRead.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L173)

```lean
theorem read_step (s : State n V) (i : Fin n) (h : (s.proc i).phase = .read) :
    (system n V).step s (read i) (update s i (afterRead (s.proc i) (s.heap ())) (s.heap ())) :=
  access_step s i .read _ _ h ⟨rfl, rfl⟩
```

#### receive

Every proposal replaces the input. Only an idle process advances to the read phase, and the saved output survives every proposal.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L95)

```lean
def receive (p : Local V) (v : V) : Local V :=
  { p with input := some v, phase := if p.phase = .idle then .read else p.phase }
```

#### signature

The shared-memory signature has n local records and one register. Each process has proposal inputs, decision outputs and internal accesses.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L102)

```lean
/-- One register, one proposal and decision port per value at each process. -/
abbrev signature (n : Nat) (V : Type) : LocalReplay.Signature n where
  Var := Unit
  Value := fun _ => (cell V).Value
  Proc := fun _ => Local V
  User := fun _ => Unit
  Port := fun _ _ => V
  Local := fun _ => Empty
  Access := fun _ _ => Access V
  Private := fun _ => Empty
```

#### system

LocalReplay.system supplies receptive inputs, action roles and the requirement that every other process retains its local record.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L133)

```lean
abbrev system (n : Nat) (V : Type) := LocalReplay.system (rules n V)
```

#### visible

The environment supplies two proposals and receives two decisions in process order.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L190)

```lean
def visible (u v : V) : List (Action 2 V) := [init 0 u, init 1 v, decide 0 u, decide 1 v]
```

#### write_step

The phase and current input justify the labelled write. Install the label value, keep the saved output and move to decide.

[Lean source](../DistributedAlgorithms/SharedMemory/SplitRegisterAgreement.lean#L177)

```lean
theorem write_step (s : State n V) (i : Fin n) (v : V)
    (h : (s.proc i).phase = .write) (input : (s.proc i).input = some v) :
    (system n V).step s (write i v) (update s i { s.proc i with phase := .decide } (some v)) :=
  access_step s i (.write v) _ _ ⟨h, input⟩ ⟨⟨rfl, rfl⟩, rfl⟩
```
