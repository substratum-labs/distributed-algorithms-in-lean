# Chapter 10 · Taking turns in shared memory

[Book outline](README.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Lemma 10.1 derives an enabled action of each trying or exiting process from mutual exclusion’s global progress conditions. Dijkstra’s register algorithm gives global progress under process fairness. The printed peer scan has a singleton boundary.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 239 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[§§10.1–10.2 · Regions, ownership and progress](#section-10-1) · [§10.2 · Lemma 10.1 · An enabled action at every active boundary](#section-10-2) · [Finite fairness and a retaining user](#section-10-3) · [§10.3.1 · Reading turn and scanning flags](#section-10-4) · [§§10.3.2–10.3.3 · Theorem 10.6](#section-10-5) · [One process and the empty scan](#section-10-6) · [§10.3.4 · Time until someone enters](#section-10-7) · [Counting scans that overlap](#section-10-8) · [§10.4 · When does a bypass count?](#section-10-9) · [Where global progress supplies the next grant](#section-10-10) · [From peer grants to individual service](#section-10-11) · [§10.4 · Theorem 10.9 · Putting times on a fair execution](#section-10-12) · [§10.5.1 · Theorem 10.13 · Peterson2P](#section-10-13) · [§10.5.1 · Theorem 10.14 · Peterson2P trying time](#section-10-14) · [§10.5.2 · Lemma 10.15 · PetersonNP mutual exclusion](#section-10-15) · [§10.5.2 · Theorem 10.16 · PetersonNP trying time](#section-10-16) · [§10.5.2 · Theorem 10.17 · PetersonNP lockout freedom](#section-10-17) · [§10.5.3 · Lemma 10.18 · Tournament mutual exclusion](#section-10-18) · [§10.5.3 · Theorem 10.19 · Tournament trying time](#section-10-19) · [§10.5.3 · Theorem 10.20 · Tournament lockout freedom](#section-10-20) · [§10.5.3 · Tournament unbounded bypass](#section-10-21) · [§10.6 · BurnsME with single-writer registers](#section-10-22) · [§10.7 · Bakery with atomic single-writer registers](#section-10-23) · [§10.7 · Bakery doorway ordering](#section-10-24) · [§10.7 · Bakery trying time](#section-10-25) · [§10.7 · Bakery with safe registers](#section-10-26) · [§10.8 · Single-writer register-count lower bound](#section-10-27) · [§10.8.3 · Multi-writer register-count lower bound](#section-10-28) · [§10.9.1 · Theorem 10.38 · TrivialME](#section-10-29) · [§10.9.2 · Theorem 10.39 · QueueME](#section-10-30) · [§10.9.2 · Theorem 10.40 · TicketME](#section-10-31) · [§10.9.2 · Theorem 10.41 · One-cell value lower bound](#section-10-32) · [§10.9.2 · Theorem 10.42 · BufferMainME](#section-10-33) · [§10.9.3 · Theorem 10.43 · Executive](#section-10-34) · [§10.9.3 · Theorem 10.44 · One-cell lockout freedom lower bound](#section-10-35) · [§10.10 · Bibliographic notes](#section-10-36) · [§10.11 · Exercise evidence](#section-10-37)

<a id="section-10-1"></a>

## §§10.1–10.2 · Regions, ownership and progress

Lynch, Distributed Algorithms (1996), §§10.1–10.2. Each user moves from remainder (R) through trying (T), critical (C) and exit (E), then back to R. The user sends try and exit. Its process sends crit and rem. The user may remain in R or C indefinitely. A shared access reads the heap to determine its outcome after its local guard permits the step. All controlled actions of one process form a single weakly fair task. The solution must preserve the cycle and exclusion on every reachable prefix. On a fair execution with someone trying and nobody critical, some crit must occur. If someone is exiting, some rem must occur. A Chapter 9 user may store arbitrary private data. Read its region from its own port history, starting in R. On a well-formed history it must send only the next permitted request. A separate record of the region lets us replay its actual prefix and project the enabled step back to the original user state. [systemEffect](../DistributedAlgorithms/SharedMemory/LocalReplay.lean#L95) · [enabled_at_raw_prefix](../DistributedAlgorithms/MutualExclusion/ObservedUsers.lean#L113)

<a id="section-10-2"></a>

## §10.2 · Lemma 10.1 · An enabled action at every active boundary

Lynch, pp. 264–265. The proof replaces the users while preserving the given prefix’s labels, machine states and regions. At the boundary they have all stopped requesting. Choose a fair extension. A holder that never released would continuously enable its user task, whose only possible action is now release. Count the remaining port transitions as 3 in T, 2 in C, 1 in E and 0 in R. At a minimum count, a holder, a waiter with no holder, or an exiting user would force another decrease. Thus every user is in R there. A disabled process in T or E could never reach this boundary, since no user input can move it and other processes can only change its view of shared memory. [fair_execution_extension](../DistributedAlgorithms/IOA/FairExtension.lean#L50) · [enabled_of_active](../DistributedAlgorithms/MutualExclusion/Enabledness.lean#L72) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.enabled_of_active)

<a id="section-10-3"></a>

## Finite fairness and a retaining user

A finite execution is fair exactly when every task is disabled at its terminal state. In the replacement suffix, all users must then be in R. With an original user willing to keep the resource, even a one-process solution has a fair finite execution ending in C. This is where the quantifier over user collections matters. [fair_terminal_holder](../DistributedAlgorithms/MutualExclusion/RetainingUser.lean#L23) · [Guided proof](#mutual-exclusion-enabledness)

<a id="section-10-4"></a>

## §10.3.1 · Reading turn and scanning flags

Lynch, pp. 265–269. Turn initially names any process, and every flag starts at zero. A contender writes 1 and reads turn. If another process owns it, the contender reads that saved owner’s flag. A zero authorizes a later write to turn, even if turn has since changed. The writer advances straight to the flag-2 instruction. With flag 2 raised, it checks peers one register at a time in any order. Seeing a 2 restarts the attempt. A successful last check enables the critical-entry output. [Move](../DistributedAlgorithms/MutualExclusion/Dijkstra.lean#L56) · [Access.result](../DistributedAlgorithms/MutualExclusion/DijkstraMachine.lean#L45) · [machine](../DistributedAlgorithms/MutualExclusion/DijkstraMachine.lean#L93)

<a id="section-10-5"></a>

## §§10.3.2–10.3.3 · Theorem 10.6

A holder has checked every peer. Two different holders would therefore have checked each other, which the scan invariant excludes. This and cyclic user interactions hold on every reachable prefix. For progress, suppose someone is trying, nobody holds the resource, and nobody ever enters. Eventually the nonempty set of contenders stops changing. Turn reaches a contender; outstanding writes made possible by older reads drain, and turn settles on one owner. The other contenders eventually lower their flags below 2. Each successful check by the final owner consumes a fresh peer. Weak fairness of each process now forces a grant. An exiting process likewise finishes its reset and remainder output. A user may withhold release indefinitely. [reachable_mutex](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L116) · [reachable_cyclic](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L127) · [final_owner](../DistributedAlgorithms/MutualExclusion/DijkstraProgress.lean#L247) · [global_progress](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L137) · [literal_theorem_10_6](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L171) · [How can a waiting process enter while turn keeps changing?](chapter-10.en.md#dijkstra-mutual-exclusion) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Dijkstra.literal_theorem_10_6)

<a id="section-10-6"></a>

## One process and the empty scan

On p. 268 the flag-2 write always starts a scan with the acting process already visited. With one participant the four actions try, write 1, read turn and write 2 leave a pending request and no enabled process step. The closed run can end fairly there. Thus the printed transitions solve the problem for populations of at least two. The loop over other processes on p. 266 has zero iterations at size one. Completing an empty scan at the flag-2 write yields a solution at every positive size. Lean proves equality of the two machines whenever a peer exists. [literal_singleton_not_solves](../DistributedAlgorithms/MutualExclusion/DijkstraLiteralSingleton.lean#L76) · [literal_closed_singleton_fair](../DistributedAlgorithms/MutualExclusion/DijkstraLiteralSingleton.lean#L56) · [machine_eq_with_peers](../DistributedAlgorithms/MutualExclusion/DijkstraMachine.lean#L96) · [vacuous_theorem_10_6](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L175)

<a id="section-10-7"></a>

## §10.3.4 · Time until someone enters

Lynch, pp. 274–276, Theorem 10.7. Start at any execution boundary where someone is trying and nobody holds the resource. Let ℓ bound the wait for each enabled process task. Taking the latest of the opportunities due from the same boundary gives one interval of at most ℓ for all processes. The clock includes user actions and permits tied timestamps. New requests may arrive throughout. [ProcessDeadlines](../DistributedAlgorithms/MutualExclusion/DijkstraTiming.lean#L15) · [deadline_round](../DistributedAlgorithms/MutualExclusion/DijkstraTiming.lean#L52) · [clear](../DistributedAlgorithms/MutualExclusion/DijkstraRounds.lean#L38)

<a id="section-10-8"></a>

## Counting scans that overlap

Before the first grant, allow 2 intervals to finish old exits, n+4 to reach a turn test, 3 to make turn name a contender and 2 to clear pending writes. The other processes can finish their old scans in the same n+3 intervals. The final owner has n+5 more. For n ≥ 2 the total 3n+19 is at most 13n. Thus some user enters within 13nℓ. The constant is independent of the critical residence bound c because the interval starts without a holder and ends at entry. A particular waiting user can still starve. At n = 1 the printed scan can stop with a request outstanding even when all its event times are zero. [testTurn_or_grant](../DistributedAlgorithms/MutualExclusion/DijkstraWindow.lean#L103) · [grant_in_rounds](../DistributedAlgorithms/MutualExclusion/DijkstraWindow.lean#L281) · [grantRounds_eq](../DistributedAlgorithms/MutualExclusion/DijkstraWindow.lean#L197) · [literal_theorem_10_7](../DistributedAlgorithms/MutualExclusion/DijkstraTiming.lean#L80) · [How long can every contender be kept waiting?](chapter-10.en.md#dijkstra-entry-time) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Dijkstra.literal_theorem_10_7)

<a id="section-10-9"></a>

## §10.4 · When does a bypass count?

Lynch, pp. 277–278. Consider two processes running Dijkstra’s algorithm with turn initially pointing to process 1. User 0 requests first. Before process 0 writes its flag, user 1 can request, scan the still-clear flag and enter. This entry falls between user 0’s request and its first controlled step. The printed bound starts counting only once process 0 takes a controlled step from T. From then on, each peer may enter at most k times during that same wait. [TryingStep](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L15) · [bypasses](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L19) · [BoundedBypass](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L23)

<a id="section-10-10"></a>

## Where global progress supplies the next grant

Suppose i stays in T. Lemma 10.1 keeps its process task enabled, so weak fairness forces the first step. Now choose any later boundary. If C is occupied, wait for that holder’s release. Immediately afterwards C is empty and i is still trying, even if new users have arrived. Global entry progress therefore gives a grant beyond the chosen boundary. [HoldersReturn](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L29) · [eventually_trying_step](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L73) · [grants_during_persistent_try](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L106)

<a id="section-10-11"></a>

## From peer grants to individual service

If i never receives a grant, every grant after its first step belongs to a peer. Finitely many peers with at most k positions each give a finite set of positions. Choosing a boundary beyond that set forces one more grant, a contradiction. Exit service is supplied separately for every fair execution, even if a holder keeps the resource. In a completed finite execution, repeated terminal states supply no extra grant or done event. [trying_service_of_bounded_bypass](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L121) · [LockoutFree](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L39) · [theorem_10_8](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L145) · [Guided proof](chapter-10.en.md#bounded-bypass-lockout) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.theorem_10_8)

<a id="section-10-12"></a>

## §10.4 · Theorem 10.9 · Putting times on a fair execution

Lynch, pp. 277–278. Fix a fair execution and a user waiting for a reply. To use a time bound, assign times to the events already on that execution. Event k takes the state from boundary k to k+1 and bears the time at k+1. Timestamps may tie. The elapsed time for trying starts at tryEntry, and the elapsed time for exit starts at release. [Guided proof](chapter-10.en.md#individual-time-bounds) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.theorem_10_9)

| Part of the proof | What the execution must supply | Lean |
| --- | --- | --- |
| Trying | Every process in T or E gets a controlled step within ℓ. Every grant must be followed by the same user’s first release within c. Under these two conditions the trying bound gives that requester a grant. | [FirstFrom](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L20) · [ProcessTiming](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L24) · [TimedReturns](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L32) · [TryingTimeBound](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L43) |
| Exit | Only the process-step bound is needed. A user who has sent release must receive done within the exit bound even if a later holder never releases. | [TimedService](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L37) · [ExitTimeBound](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L47) |
| Clock construction | From each active boundary, Lemma 10.1 and process fairness give a step at a finite position. Record its post-boundary and those of the first releases that occur. At an epoch start, take a cut beyond the recorded positions for the finitely many users and starts seen so far. A wait beginning inside this epoch is covered by the end of the next. | [enabled_of_active](../DistributedAlgorithms/MutualExclusion/Enabledness.lean#L72) · [eventually_active_step](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L93) · [clock_for_windows](../DistributedAlgorithms/IOA/TaskDeadlines.lean#L110) · [fair_process_clock](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L135) |
| Removing the clock | Choose a positive tick with twice its length at most ℓ and c. The time is zero initially and increases by one tick per completed epoch, so an infinite path has unbounded time. A pending user’s entering input has had no matching reply yet. Its timed service therefore identifies a real reply still ahead, including on a finite fair execution. | [pending_request](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L167) · [individual_service_of_timed](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L190) · [theorem_10_9](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L216) |

A process step can be a local computation or a register access. Individual service enters the argument when the time bound supplies the matching output.

<a id="section-10-13"></a>

## §10.5.1 · Theorem 10.13 · Peterson2P

Lynch, pp. 279–283. Exactly two processes share turn and each writes its own flag. Initially both flags are clear and turn may name either process. A waiting process reads the peer’s flag first. If it sees a raised flag, its next check reads turn in a separate step. [Guided proof](chapter-10.en.md#peterson-two-process) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Peterson.theorem_10_13)

| Claim | Argument | Lean |
| --- | --- | --- |
| The printed steps | The entrance writes the flag and turn separately. Leaving the critical region clears the flag before the remainder reply. | [machine](../DistributedAlgorithms/MutualExclusion/PetersonMachine.lean#L78) |
| Mutual exclusion | The flag and turn invariants constrain every reachable prefix. With both processes in C, turn would have to differ from both process indices. | [reachable_mutex](../DistributedAlgorithms/MutualExclusion/PetersonFair.lean#L71) |
| Global progress | Use one weakly fair task per process. While a request waits and nobody enters, a rank counts the remaining stages and favorable reads. Once the rank stops decreasing, some process stays eligible. Fairness gives it an instruction that must decrease the rank or grant the resource. | [entry_progress](../DistributedAlgorithms/MutualExclusion/PetersonProgress.lean#L103) |
| Two-bounded bypass | Count peer grants after the waiting process’s first controlled trying step. After the first peer grant, another peer success requires a fresh turn write by the waiter. The waiter can make that write at most once in this trying episode. | [lemma_10_12](../DistributedAlgorithms/MutualExclusion/PetersonTheorem.lean#L88) |
| Lockout freedom | Every exiting user receives its remainder reply under low-level fairness. Applying Theorem 10.8 gives individual entry when holders return, and individual exit even if another user retains the resource. | [individual_exit](../DistributedAlgorithms/MutualExclusion/PetersonProgress.lean#L28) · [theorem_10_13](../DistributedAlgorithms/MutualExclusion/PetersonTheorem.lean#L113) |

Theorem 10.13 combines the cycle and safety proof, global progress, and individual service. The timed bound in Theorem 10.14 has separate assumptions.

<a id="section-10-14"></a>

## §10.5.1 · Theorem 10.14 · Peterson2P trying time

Lynch §10.5.1 with the time assumptions of §10.3.4. For the split-register Peterson2P machine, a user receives its first grant within c + 13ℓ of its trying request. [Guided proof](chapter-10.en.md#peterson-two-process-timing) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Peterson.theorem_10_14)

| Time charged | What the execution must do | Lean |
| --- | --- | --- |
| Process steps | At each trying or exit boundary, the active process takes a controlled step within ℓ. The waiter raises its flag and writes turn before polling. | [ProcessTiming](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L24) |
| Polling rank | After the waiter writes turn, the rank counts down the peer’s outstanding entry steps and reset, followed by the waiter’s remaining reads and grant. An instruction by either process preserves or lowers the rank until the grant. | [waitRank](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L19) |
| Critical residence | If the peer holds the resource, charge through its first release. Even when the peer’s grant was earlier than the current phase, the remaining time is at most c. | [release_due](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L95) |
| One residence charge | Every deadline phase either reaches the grant or strictly lowers the rank. Only the peer’s residence rank can charge c, and its successor has no residence allowance. | [budget_drop](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L174) |
| Grant | The peer may clear its flag or start a fresh attempt. A fresh turn write favors the waiter until it enters. Separate flag and turn reads and the final grant take only a constant number of further deadlines. | [theorem_10_14](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L233) |

Under the process-step and first-release deadlines, the same requesting user receives its first grant by c + 13ℓ. Events are timed at their post-step boundaries.

<a id="section-10-15"></a>

## §10.5.2 · Lemma 10.15 · PetersonNP mutual exclusion

Lynch’s PetersonNP algorithm guarantees mutual exclusion for every finite population of at least two processes. Each register access is separate and peer flags can be scanned in any order. [Guided proof](chapter-10.en.md#peterson-n-process) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.PetersonNP.lemma_10_15)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Register accesses | A process writes its own flag, then writes the level’s turn. A blocking flag read discards the scan and moves to a separate turn read. | [machine](../DistributedAlgorithms/MutualExclusion/PetersonNPMachine.lean#L174) |
| Saved observations | If a process checking flags has already recorded another current competitor, it no longer owns the turn. A winner sharing the level with another competitor also cannot own the turn. | [assertion_10_5_3](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L75) |
| Turn owner | At a level with any competitors, the turn names a competitor. | [assertion_10_5_4](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L89) |
| Count winners | Competitors at the next level come from the previous level’s winners. If a new level has competitors, its turn owner cannot be a winner when another competitor is present. The number of winners is at most n − k at level k. | [assertion_10_5_5](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L132) |
| Mutual exclusion | A user in the critical region corresponds to a winner at the last level. Its winner bound is one. | [lemma_10_15](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L155) |

The claim holds at every reachable boundary, independently of fairness and process deadlines. Exercises 10.9 and 10.10 supply assertions used in this proof.

<a id="section-10-16"></a>

## §10.5.2 · Theorem 10.16 · PetersonNP trying time

Under a positive process-step deadline ℓ and a bound c from each grant to that holder’s first release, the original requester first enters within 2^(n−1) · (c + (3n + 11)ℓ) for every n ≥ 2. [Guided proof](chapter-10.en.md#peterson-n-process-timing) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.PetersonNP.theorem_10_16)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Existing holder | Find the grant that began the current critical residence. Its first-release deadline still applies when that grant precedes the request. | [current_residence_deadline](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L70) |
| Win a level | If turn changes away from the requester, a polling round suffices. While turn still names the requester, peers already competing can move on and clear their flags. A new blocking flag observed after those peers drain forces a turn write within one more deadline. | [win_level](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L455) |
| Budget the remaining levels | The grant after the final level costs at most ℓ. Each recurrence step budgets at most two next-level intervals, one critical residence and (3n + 10) process-step deadlines. | [service](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L537) |
| First matching grant | Solve the recurrence, then select the earliest grant of the original requester by event index. | [theorem_10_16](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L590) |

Times are taken at event poststates. The proof orders the first grant and the peers’ drain witnesses by their indices, which also works when timestamps tie.

<a id="section-10-17"></a>

## §10.5.2 · Theorem 10.17 · PetersonNP lockout freedom

For every population of at least two processes, PetersonNP solves mutual exclusion and is lockout-free under one weakly fair task per process. Every requester eventually enters if holders return. Every exiting user completes even if a peer retains the resource. [Guided proof](chapter-10.en.md#peterson-n-process-lockout) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.PetersonNP.theorem_10_17)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Enable the process task | At each reachable boundary in trying or exit, the program counter admits an owned step. An active scan still has an unread peer. | [active_iff_enabled](../DistributedAlgorithms/MutualExclusion/PetersonNPTheorem.lean#L10) |
| Bound the same user’s exit | The first matching done occurs within two process-step delays after release, via a reset followed by the done output. | [exit_time_bound](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L678) |
| Use the time bounds on a fair run | A clock constructed from that run and its eventual controlled steps lets the trying and exit bounds produce the corresponding individual service. | [lockoutFree_of_time_bounds](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L197) |
| Establish global entry progress | If all current holders return, any later permanent holder would already witness a later grant. In the absence of a later grant, individual trying service applies. | [entry_progress](../DistributedAlgorithms/MutualExclusion/PetersonNPTheorem.lean#L102) |
| Conclude solution and lockout freedom | Combine reachable exclusion and well-formedness with global progress and separate individual entry and exit service claims. | [theorem_10_17](../DistributedAlgorithms/MutualExclusion/PetersonNPTheorem.lean#L125) |

All claims use the split-register machine and well-formed cyclic users. The solution’s global progress guarantee and individual lockout guarantees quantify over actual outputs on the execution.

<a id="section-10-18"></a>

## §10.5.3 · Lemma 10.18 · Tournament mutual exclusion

The Tournament arranges 2^h processes at the leaves of a complete binary tree. At each ancestor a process raises its own flag, writes its child role to that node’s turn register, and tests one opponent flag at a time. A complete pass observing only lower flags or a read of the opposite turn lets it advance. The proof keeps the observations made before the current step, since an opponent can raise its flag after being scanned. [Guided proof](chapter-10.en.md#tournament-mutual-exclusion) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Tournament.lemma_10_18)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Split the accesses | Flag publication, the turn write, and each read are separate steps. A node’s turn can start in either role. | [machine](../DistributedAlgorithms/MutualExclusion/TournamentMachine.lean#L167) |
| Restrict turn access | A leaf can read or write a turn register exactly when the node is one of its ancestors. | [turn_access_iff](../DistributedAlgorithms/MutualExclusion/TournamentMachine.lean#L208) |
| Track the acting process | A legal register or user action determines one process’s move and preserves the other local states. | [simulate_step](../DistributedAlgorithms/MutualExclusion/TournamentSteps.lean#L90) |
| Read a step at one level | Project a move onto the chosen level, retaining the observable turn update and relevant scan history. | [project_move](../DistributedAlgorithms/MutualExclusion/TournamentLevels.lean#L107) |
| Preserve the history | Each step preserves alignment, the scan invariant and the turn condition at every level. | [reachable_invariant](../DistributedAlgorithms/MutualExclusion/TournamentInvariant.lean#L175) |
| Account for stale reads | A previously observed low flag may now belong to a competitor. The saved observation forces the turn away from the scanner’s own role. | [saved_competitor_turn](../DistributedAlgorithms/MutualExclusion/Tournament.lean#L11) |
| Constrain opposing contenders | When a winner faces an active competitor from the other child, its role differs from the node’s current turn. | [assertion_10_5_7](../DistributedAlgorithms/MutualExclusion/Tournament.lean#L19) |
| Count subtree winners | At each competition there is at most one winner whose victory is still in force. | [assertion_10_5_6](../DistributedAlgorithms/MutualExclusion/TournamentInvariant.lean#L184) |
| Apply root uniqueness | Every critical process still holds its root victory. At height zero, there is only one leaf. | [lemma_10_18](../DistributedAlgorithms/MutualExclusion/Tournament.lean#L37) |

Lemma 10.18 concerns reachable prefixes with arbitrary initial turn values. This argument uses no timing or fairness assumption. The trying-time bound, lockout freedom and unbounded bypass are separate claims in §10.5.3.

<a id="section-10-19"></a>

## §10.5.3 · Theorem 10.19 · Tournament trying time

For n = 2^h processes, Lynch's Tournament theorem bounds entry time by (n − 1)c + O(n²ℓ). Lean gives the explicit bound (n − 1)c + 12n²ℓ. In a fair execution of the printed split-register machine with cyclic users, every active process has a controlled step due within ℓ, and every holder first releases within c of its own grant. The clock uses nonnegative real times. The bound runs from a user's trying entry to that same user's first grant. [Guided proof](chapter-10.en.md#tournament-trying-time) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Tournament.theorem_10_19)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| The next controlled step | Use the actual split-register transition of the active process and its deadline at the current boundary. | [next_change](../DistributedAlgorithms/MutualExclusion/TournamentTimingSteps.lean#L173) |
| Clear a stale polling pass | A poll may start with old flag samples. If all opponents are low or still owe their turn write, within three passes the requester wins this level. | [poll_of_all_lowOrPending](../DistributedAlgorithms/MutualExclusion/TournamentTimingSteps.lean#L788) |
| At most one high opponent | The opposing child contributes at most one process whose flag is already high at this level. This uses the reachable-state invariant. | [high_opponent_unique](../DistributedAlgorithms/MutualExclusion/TournamentTimingSides.lean#L46) |
| Charge the original grant | An opponent already in the critical region must release within c of its own original grant. The release is the first one after that grant. | [timing_current_residence](../DistributedAlgorithms/MutualExclusion/TournamentTimingPorts.lean#L82) |
| Account for a level | Allow one upper-level service bound for a draining opponent and a second for the requester. The remaining cost covers flag and turn accesses, at most one critical residence, and the reset. | [round_step](../DistributedAlgorithms/MutualExclusion/TournamentTiming.lean#L294) |
| Start with one grant step | From the root win, the next controlled action is grant. Induct down the tree with that base case. A singleton starts at this grant instruction. | [service_above](../DistributedAlgorithms/MutualExclusion/TournamentTiming.lean#L317) |
| Bound the original request | Choose the first grant for the same requester by event index, and solve the recurrence over nonnegative real times. | [theorem_10_19](../DistributedAlgorithms/MutualExclusion/TournamentTiming.lean#L333) |

The root costs one grant step. Each lower level contributes twice the upper-level budget, at most one residence c, and at most 11nℓ in overhead. The final bound is uniform in the tree height and the initial turn registers.

<a id="section-10-20"></a>

## §10.5.3 · Theorem 10.20 · Tournament lockout freedom

For a complete binary Tournament with n = 2^h processes, the printed split-register machine solves mutual exclusion and is lockout-free with cyclic users and one weakly fair task per process. Initial turn values are arbitrary. Each trying user eventually receives its own grant when holders return. Each exiting user eventually receives its own done even if another holder keeps the resource. [Guided proof](chapter-10.en.md#tournament-lockout) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Tournament.theorem_10_20)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Find a controlled step | Every reachable trying or exit state enables an action of its own process. During a flag scan the state invariant supplies an unread opponent. | [active_iff_enabled](../DistributedAlgorithms/MutualExclusion/TournamentTheorem.lean#L12) |
| Finish the same user's exit | The release leaves that process at reset. Its next two controlled actions clear its flag and perform its first done, within twice the step deadline. | [exit_time_bound](../DistributedAlgorithms/MutualExclusion/TournamentTheorem.lean#L153) |
| Transfer the bounds to fair executions | Retiming preserves the execution. Theorem 10.19 and the exit bound supply individual service through Theorem 10.9. Entry requires holders to return. Exit also works when a holder keeps the resource. | [lockout_free](../DistributedAlgorithms/MutualExclusion/TournamentTheorem.lean#L158) |
| Combine mutual exclusion and lockout freedom | The invariant supplies mutual exclusion and cyclic behavior. Individual service proves global entry and exit progress and also guarantees eventual service for each user under the corresponding fairness assumptions. | [theorem_10_20](../DistributedAlgorithms/MutualExclusion/TournamentTheorem.lean#L258) |

At height zero there is one process and no competition. Its entry and exit use the same request and reply specification.

<a id="section-10-21"></a>

## §10.5.3 · Tournament unbounded bypass

For a complete binary Tournament with at least four leaves, one peer can receive arbitrarily many grants after another process has taken a controlled trying step. The witness pauses the waiter at its bottom node while the peer repeatedly enters and returns the resource. [Guided proof](chapter-10.en.md#tournament-bypass) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Tournament.not_boundedBypass)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Separate the bottom matches | The waiting leaf is outside the peer’s bottom match. Its flag can be high there without blocking the peer. Higher-level scans treat that same flag as low. | [zeroLeaf_not_mem_opponents_levelZero](../DistributedAlgorithms/MutualExclusion/TournamentBypass.lean#L70) |
| Run one complete cycle | The peer writes its flag and turn separately and completes each flag scan. It obtains the resource, releases it, clears its flag and returns to the remainder region. | [solo_cycle](../DistributedAlgorithms/MutualExclusion/TournamentBypass.lean#L522) |
| Count distinct grants | Repeat the cycle to obtain one more grant than the proposed bound. These positions come after the waiter’s controlled flag write, with that user still trying at each position. | [bypass_witness_finite](../DistributedAlgorithms/MutualExclusion/TournamentBypass.lean#L705) |
| Refute every proposed bound | The witness refutes the per-peer bounded-bypass property at each height of at least two. | [not_boundedBypass](../DistributedAlgorithms/MutualExclusion/TournamentBypass.lean#L783) |

A finite prefix suffices to refute any proposed bypass bound. Weak fairness sets no bound on finite postponement, and upper time bounds impose no minimum duration on a peer's steps.

<a id="section-10-22"></a>

## §10.6 · BurnsME with single-writer registers

BurnsME uses one Boolean register per process and guarantees mutual exclusion in every execution. It guarantees global progress under one weakly fair task per process. [Guided proof](chapter-10.en.md#burns-mutual-exclusion) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Burns.theorem_10_23)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Read one flag at a time | The process can write only its own flag. The two lower scans are separated by the write that raises it. Each read leaves every flag unchanged. | [machine](../DistributedAlgorithms/MutualExclusion/Burns.lean#L292) |
| Rule out two holders | Each holder has sampled the other flag as low since publishing its own. Two current holders would require each to have read the other before the other's publication. | [lemma_10_21](../DistributedAlgorithms/MutualExclusion/Burns.lean#L894) |
| Find a grant or finish exit | In a suffix with no grants, choose the largest contender that reaches the final scan. Its raised flag eventually keeps every larger flag low. Exit requires clearing the flag and emitting done. | [lemma_10_22](../DistributedAlgorithms/MutualExclusion/Burns.lean#L1498) |
| Assemble the solution | Cyclic interactions and exclusion hold at every reachable boundary. The global entry and exit obligations use the actual output events of the weakly fair run. | [theorem_10_23](../DistributedAlgorithms/MutualExclusion/Burns.lean#L1511) |

A failed lower scan returns to the instruction that clears the flag. A failed upper scan restarts with the flag still raised. Entry progress promises a grant to some user when someone is trying and nobody holds the resource.

<a id="section-10-23"></a>

## §10.7 · Bakery with atomic single-writer registers

Lynch, pp. 296–300, Lemmas 10.24–10.27 and Theorem 10.28 in the atomic register model. Each process owns a choosing flag and a natural-number ticket. It takes a ticket using separate peer reads and breaks ties with its index. For each peer it waits separately on the flag and the ticket. Weak process fairness gives global progress, and each waiting user eventually enters when holders return. A releasing user eventually finishes even if another holder retains the resource. [Guided proof](chapter-10.en.md#bakery-mutual-exclusion) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Bakery.theorem_10_28)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Publish a ticket | Raise the choosing flag, read peer tickets one at a time, publish one more than the maximum, then clear the choosing flag. | [machine](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L560) |
| Order the live tickets | A holder precedes every distinct process that has finished choosing and is still waiting or holding. | [lemma_10_24](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L1144) |
| Rule out two holders | Two holders would each have to precede the other in strict lexicographic order. | [lemma_10_25](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L1154) |
| Find a next output | If nobody holds the resource, the permanent contenders in a no-grant suffix finish choosing. The least ticket pair can then pass all peers. A releasing process needs only its own reset and done steps. | [lemma_10_26](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L1971) |
| Serve a particular waiter | After a persistent waiter finishes choosing, a peer that starts again must read its fixed ticket and choose a larger one. Returning holders and global progress rule out endless waiting. | [lemma_10_27](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2194) |
| Assemble correctness | Atomic single-writer Bakery solves mutual exclusion and is lockout-free with cyclic users and one weakly fair task per process. | [theorem_10_28](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2239) |

The printed safe-register extension and trying-time bound require separate arguments. Here the two polling steps read atomic single-writer registers.

<a id="section-10-24"></a>

## §10.7 · Bakery doorway ordering

Lynch §10.7, pp. 296–300. In the atomic Bakery algorithm, a requester finishes its doorway after a bounded number of its own controlled steps, even if every peer stops taking steps. If a later request arrives after that doorway, its process must wait for the earlier requester's grant. At most two grants per peer can bypass a requester after its first controlled trying action. A legal two-process run shows why the request and first-action times alone cannot order grants. [Guided proof](chapter-10.en.md#bakery-doorway-order) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Bakery.fifo_after_doorway)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Bound the doorway | The doorway rank falls on each controlled step of this process until it clears its choosing flag. | [doorway_wait_free](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2360) |
| Check overlapping doorways | A later requester can publish ticket 1 before the earlier requester scans it and takes ticket 2. The later requester receives the first grant. | [early_arrival_inversion](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2777) |
| Count per-peer grants | A peer can pass the choosing poll using an earlier observation. A fresh episode cannot pass again while the flag stays true. After the flag clears, the published ticket bounds the remaining bypasses. | [bounded_bypass](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2665) |
| Order requests after the doorway | A peer still in the remainder region at the doorway boundary must read the waiting process's published ticket in its own next doorway. It cannot receive a grant first. | [fifo_after_doorway](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2442) |

The choosing and ticket polls are distinct shared-memory accesses. The doorway counts the requester's own steps. The result uses atomic single-writer registers.

<a id="section-10-25"></a>

## §10.7 · Bakery trying time

Lynch §10.7, p. 299 and Exercise 10.27. With atomic single-writer registers, a deadline ℓ for each active process's next controlled step, and a bound c from each grant to that holder's first release, Bakery grants the original request within (n−1)c + 25n²ℓ. New requests can arrive during the wait. [Guided proof](chapter-10.en.md#bakery-trying-time) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Bakery.trying_time_bound)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Time the doorway | The door rank decreases whenever the requester takes a controlled step. Its initial value is n+3. | [timedDoorway](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2923) |
| Find a timely state change | When nobody holds the resource, a doorway or exit can advance. If only waiting processes remain active, the least published ticket can advance unless an earlier change has already occurred. | [timedPCChange](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L3100) |
| Count transitions and residences | A fresh peer request cannot enter first. Count the remaining state changes and charge at most one first return per peer, including an ongoing residence. | [timedPostDoorway](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L3532) |
| Bound the original request | Combine the doorway and the later waiting period on the same execution, up to the requester's first grant. | [trying_time_bound](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L3628) |

The clock measures the first grant to this requester from its request. Timestamps may tie. The factor 25 supplies an explicit constant for the textbook's quadratic step term.

<a id="section-10-26"></a>

## §10.7 · Bakery with safe registers

Lynch §10.7, pp. 296–299 and Exercise 10.24. Bakery uses safe single-writer registers. A read with no overlapping write to its register sees the latest completed value. A read that overlaps a write may return any value of the register's type. [Guided proof](chapter-10.en.md#bakery-safe-registers) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.Bakery.Safe.theorem_10_28_safe)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Split each access into two events | A writer marks pending reads of its own register as overlapped. A read starting during a write records that overlap as well. | [Step](../DistributedAlgorithms/MutualExclusion/BakerySafe.lean#L185) |
| Follow an overlapping read | A peer scans a number while its owner writes 1. The scan can return 42 even though the old value is 0 and the new value is 1. | [overlap_read_arbitrary_witness](../DistributedAlgorithms/MutualExclusion/BakerySafe.lean#L400) |
| Check a nonoverlapping read | If that scan starts after the write completes, it can only return 1. | [clean_read_excludes_arbitrary](../DistributedAlgorithms/MutualExclusion/BakerySafe.lean#L448) |
| Rule out simultaneous critical sections | Each critical process has certified its peers. For two critical processes, the resulting strict ticket comparisons would point in both directions. | [mutual_exclusion](../DistributedAlgorithms/MutualExclusion/BakerySafe.lean#L1968) |
| Show that a waiting request is served | If a request stayed pending, later contenders would read its stable ticket. The least permanent contender would eventually finish polling. | [individual_trying_progress](../DistributedAlgorithms/MutualExclusion/BakerySafeProgress.lean#L1449) |
| Combine exclusion and individual service | Cyclic users follow the request, grant, release, and completion protocol. A request cannot starve while holders continue returning the resource. | [theorem_10_28_safe](../DistributedAlgorithms/MutualExclusion/BakerySafeProgress.lean#L1457) |

Safety holds on every legal prefix. Under weak process fairness, exiting users finish, and trying users receive their own grant when every holder eventually releases.

<a id="section-10-27"></a>

## §10.8 · Single-writer register-count lower bound

Lynch §§10.8.1–10.8.2, pp. 300–302, Theorem 10.32. Any solution of basic mutual exclusion for n ≥ 2 processes using atomic single-writer read/write registers needs at least n registers. The number of values each register can hold is unrestricted. [Guided proof](chapter-10.en.md#register-count-single-writer) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.RegisterCount.theorem_10_32)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Solo entry | Start with everyone in the remainder region. Let only the chosen process request. Ordinary progress in a fair continuation forces a grant. | [lemma_10_29](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L419) |
| Replay the local view | If the process state, user state and heap match those at a reachable idle state, replay that state’s solo entry and reach the critical region. | [lemma_10_30](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L493) |
| A write is necessary | A write-free solo entry leaves the heap and all peer states unchanged. Replay a peer continuation while the first process stays critical. | [lemma_10_31](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L676) |
| Count the registers | Choose a register written on each process’s solo path. Fixed owners make the resulting map from processes to registers injective. | [theorem_10_32](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L717) |

As in Lynch §10.2, a process can take protocol steps only in its trying or exit region. The proof uses ordinary progress under weak task fairness.

<a id="section-10-28"></a>

## §10.8.3 · Multi-writer register-count lower bound

Lynch §10.8.3, pp. 302–309. With n ≥ 2 processes, basic mutual exclusion under weak task fairness requires at least n atomic read/write registers, even when several processes may write each register and value types are unrestricted. [Guided proof](chapter-10.en.md#register-count-multi-writer) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.RegisterCount.multi_writer_register_count)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Erase the covered writes | Replay the pending writes from two configurations. Using the same outcomes restores agreement on every covered cell, while noncovered cells keep their old values. | [block_erases_covered_diff](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L980) |
| Find a fresh register | A process outside the covering set can enter alone from an idle view. If it only writes covered cells, the block erases its writes and lets a peer enter while it still holds the resource. Stop before the first write outside the cover. | [exists_poised_outside_cover](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L1043) |
| Return to idle | Let active users finish without allowing new requests. Users already in the remainder region take no steps. | [drain_to_idle](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L743) |
| Extend the cover | Repeat the cover and drain, and find two stages where the outside process would next write the same register. Insert its prefix at the earlier stage, erase its previous writes, and leave it poised through the later stage. | [covering_induction](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L1189) |
| Count the registers | Cover all n processes at once. Their distinct pending write targets give an injection into the set of registers. | [multi_writer_register_count](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L1497) |

The proof uses blind writes. A pending write can replay the same payload and local transition even when the old register value differs.

<a id="section-10-29"></a>

## §10.9.1 · Theorem 10.38 · TrivialME

Lynch §10.9.1, Theorem 10.38, pp. 309–311. TrivialME uses one Boolean read-modify-write cell. With cyclic users and one weakly fair task per process, it guarantees that someone enters when a user is trying and nobody holds the resource, and that an exit completes when a user is exiting. [Guided proof](chapter-10.en.md#trivial-me) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.TrivialME.theorem_10_38)

Lynch §10.9.2 contrasts basic progress with lockout freedom. One initialized infinite two-user execution gives the waiter a failed test every cycle. The peer always releases, and the waiter’s request remains pending forever. [Starvation proof in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.TrivialME.trivialME_not_lockoutFree)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| One atomic cell | A test reads the previous value and updates the bit in one step. The holder grants and resets in later transitions. | [machine](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L83) |
| Track the reservation | The bit is set exactly when a process has reserved the resource, and at most one process can hold the reservation. | [inv_of_reachable](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L335) |
| Someone enters | If no one grants in the suffix, a pending reset can finish and no new holder can appear. A trying process must then test the free bit and reach the grant state. | [trivialME_entryProgress](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L963) |
| An exit completes | Weak process fairness supplies any pending reset and then the separate done action. | [trivialME_exitProgress](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L809) |
| Count repeated bypass | In the legal two-process prefix, the peer repeats its grant while the waiter takes one failed test per cycle and never receives a grant in the prefix. | [repeatedPeerGrantPrefix_counts](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1219) |
| Assemble basic correctness | Exclusion and the cyclic interface hold on all reachable prefixes. Global entry and exit progress use weak process fairness. | [theorem_10_38](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L979) |
| Check fairness at recurring boundaries | Only the peer’s request and the waiter’s test are enabled at the start of each cycle. Both occur in the cycle. Each task either contains one of these recurring actions or is disabled at every cycle boundary. | [starvationRun_fair](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1538) |
| Return every holder | Only the peer enters the critical region, and it releases the resource in each cycle. | [starvationRun_holdersReturn](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1605) |
| Build the infinite starvation execution | The waiter requests at event 0. The peer repeatedly acquires, grants, releases, resets and finishes. The waiter takes its test while the bit is set and remains in trying. | [exists_fair_starvation_execution](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1644) |
| Refute lockout freedom | The waiter is trying at boundary 1 and has no later grant. Its pending request violates individual trying service even though the run is fair and holders return. | [trivialME_not_lockoutFree](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1670) |

A successful test reserves the resource before the separate grant output. Reset releases the reservation before the separate done output.

<a id="section-10-30"></a>

## §10.9.2 · Theorem 10.39 · QueueME

Lynch §10.9.2, Theorem 10.39, pp. 311–312. QueueME keeps the queue in a single atomic read-modify-write cell. With cyclic users and one weakly fair task per process, it solves mutual exclusion. Enqueue order governs entry and each peer can pass a waiter at most once after the waiter takes its first controlled trying step. [Guided proof](chapter-10.en.md#queue-me) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.QueueME.theorem_10_39)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| One atomic queue | The first controlled trying step appends the process. A head test, a grant, and removal on reset are separate steps. | [machine](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L113) |
| Track queue membership | Queued process IDs are distinct. A process ready to grant, holding the resource or awaiting reset must be at the head. | [inv_of_reachable](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L541) |
| Someone enters | When no one holds the resource, weak process fairness lets a pending reset finish and a head process advance to the grant output. | [queueME_entryProgress](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1047) |
| Each exit completes | Weak process fairness supplies any pending reset and then the done output, even if another process subsequently retains the resource. | [queueME_individualExitService](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L755) |
| FIFO from enqueue | A later enqueue joins behind an earlier waiter and cannot receive a grant while that earlier trying episode continues. | [queueME_fifo](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1149) |
| One bypass per peer | A peer already ahead may receive one grant. After its reset, it can only rejoin behind the waiting process. | [queueME_boundedBypass](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1285) |
| Request order can differ | In this legal two-process execution, the first requester joins the queue second and sees the already queued peer receive a grant. | [witness_execution](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1394) |
| Combine the guarantees | The joint theorem proves basic mutual exclusion and the per-peer bound of one for all cyclic user collections. | [theorem_10_39](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1307) |

Exercise 10.34 supplies the proof for this main-text theorem. A peer already ahead when the waiter enqueues can still receive its grant first.

<a id="section-10-31"></a>

## §10.9.2 · Theorem 10.40 · TicketME

Lynch §10.9.2 and §10.9.4, Theorem 10.40 and Lemmas 10.45–10.46. For n positive, TicketME stores two residues modulo n in a single atomic read-modify-write cell. The infinite-ticket reference explains why wrapping the finite counters preserves enqueue order and progress with cyclic users and weak process-task fairness. [Guided proof](chapter-10.en.md#ticket-me) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.TicketME.theorem_10_40)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Issue, test and return tickets | An atomic enqueue takes the current next residue and advances it. The test, grant, reset and done remain distinct actions. | [machine](../DistributedAlgorithms/MutualExclusion/TicketME/Inf.lean#L178) |
| Find the live interval | The unbounded machine maintains exactly one holder for each ticket from granted through next minus one. A process ready to grant, in the critical region or waiting to reset holds the granted ticket. | [lemma_10_45](../DistributedAlgorithms/MutualExclusion/TicketME/Inf.lean#L913) |
| Match the decisions modulo n | The finite and infinite counters agree modulo n. The live interval is small enough that equal residues identify the same current ticket, including the next ticket when an enqueue is enabled. | [lemma_10_46](../DistributedAlgorithms/MutualExclusion/TicketME/Sim.lean#L668) |
| Preserve weak process fairness | The state correspondence preserves process enabledness and the action correspondence preserves the position of every controlled step. | [liftPath_processFair](../DistributedAlgorithms/MutualExclusion/TicketME/Sim.lean#L905) |
| Read the ticket interval as a queue | The reference state lists ticket holders in increasing order. An enqueue appends to the list, a reset removes its head, and a poll makes the same head test. | [toQueueConfig_step](../DistributedAlgorithms/MutualExclusion/TicketME/Sim.lean#L1100) |
| Check the full-window boundary | A one-process execution wraps next to granted while the process still holds a ticket. Counter equality at that boundary cannot be used as an empty-queue test. | [wraparound_full_window_one_process](../DistributedAlgorithms/MutualExclusion/TicketME.lean#L218) |
| Transfer safety, progress and order | The finite algorithm solves basic mutual exclusion with an n² shared alphabet. Entry follows enqueue order and each peer can bypass a waiter at most once. | [theorem_10_40](../DistributedAlgorithms/MutualExclusion/TicketME.lean#L180) |

Exercise 10.43 supplies a step of the main-text simulation. The n² count describes the shared alphabet, independent of the local tickets.

<a id="section-10-32"></a>

## §10.9.2 · Theorem 10.41 · One-cell value lower bound

An n-process solution with one atomic read-modify-write variable and a finite bypass bound needs at least n possible values in that variable. [Guided proof](chapter-10.en.md#rmw-value-lower-bound) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.ValueLowerBound.theorem_10_41)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Build the snapshots | Freeze process 0 in its critical region. Each later process requests entry and takes one controlled step. Mutual exclusion keeps it in trying, and earlier process and user states stay fixed. | [exists_valid_prefix](../DistributedAlgorithms/MutualExclusion/ValueLowerBound.lean#L293) |
| Find repeated grants | After draining to an idle configuration, run process 0 alone through as many entry-and-exit cycles as needed. Each cycle contributes a different grant position. | [solo_cycles](../DistributedAlgorithms/MutualExclusion/ValueLowerBound.lean#L421) |
| Replay after a collision | An equal cell value and equal states for the earlier group allow their exact steps to replay. The new waiter stays in trying while process 0 receives more grants than the bypass bound permits. | [contradict_bounded_bypass](../DistributedAlgorithms/MutualExclusion/ValueLowerBound.lean#L473) |
| Count the values | A collision would violate bounded bypass. The n snapshots therefore give n distinct values of the sole variable. | [theorem_10_41](../DistributedAlgorithms/MutualExclusion/ValueLowerBound.lean#L650) |

Progress finds legal steps at the earlier snapshot. The replay need only be a legal prefix because bounded bypass applies even when the scheduler stops the waiter.

<a id="section-10-33"></a>

## §10.9.2 · Theorem 10.42 · BufferMainME

BufferMainME registers contenders in a buffer and moves them into the main cohort before choosing the next owner. [Guided proof](chapter-10.en.md#buffer-main-me) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.BufferMainME.theorem_10_42)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Count the cell values | A single cell represents idle, one of n + 1 arrival counts, or one of eight tags. | [cellVal_card](../DistributedAlgorithms/MutualExclusion/BufferMainME/Machine.lean#L79) |
| Classify the atomic steps | Registration can temporarily save a message locally. The eventual receiver acknowledges the transfer of each count. | [rmw_effect](../DistributedAlgorithms/MutualExclusion/BufferMainME/Effects.lean#L481) |
| Preserve ownership and counts | Counts stay with the permitted owner and receiver. Reachable states conserve the buffer and main cohorts, and count increments do not overflow. | [inv_of_reachable](../DistributedAlgorithms/MutualExclusion/BufferMainME/Invariant.lean#L871) |
| Prove safety and fair progress | Every reachable prefix respects mutual exclusion. Weak process-task fairness suffices for global entry and for completion of exit under the theorem's respective premises. | [bufferMainME_solves](../DistributedAlgorithms/MutualExclusion/BufferMainME/Progress.lean#L78) |
| Count grants after registration | A peer can pass a registered waiter at most once in the buffer and once in the main cohort. It cannot pass a waiter that is receiving or has received ownership. | [bufferMainME_boundedBypass](../DistributedAlgorithms/MutualExclusion/BufferMainME/Bypass.lean#L332) |
| Combine the guarantees | The theorem combines basic mutual exclusion, a two-grant per-peer bound, and the exact size of the cell alphabet. | [theorem_10_42](../DistributedAlgorithms/MutualExclusion/BufferMainME.lean#L8) |

Lynch §10.9.2, pp. 316–319. Exercise 10.36 supplies the distributed transition details used to prove the main-text theorem. The initialized three-user check follows an interrupted handoff through restoration and the successor's grant.

<a id="section-10-34"></a>

## §10.9.3 · Theorem 10.43 · Executive

When the arrival count wraps, the executive finds the hidden waiters, puts them to sleep and later wakes them into the main area. [Guided proof](chapter-10.en.md#executive-me) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.ExecutiveME.theorem_10_43)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Count the cell values | The single cell holds an idle value, an arrival count from zero to ⌊n/2⌋, or one of eleven control tags. | [cellVal_card](../DistributedAlgorithms/MutualExclusion/ExecutiveME/Machine.lean#L110) |
| Rule out a second wrap | An active executive protects enough requests that a second wrap would require more than n processes. | [no_wrap_while_active](../DistributedAlgorithms/MutualExclusion/ExecutiveME/ExecutiveInvariant.lean#L1492) |
| Finish the STOP sweep | Weak process-task fairness completes the sweep. If the cell becomes free first, the executive reserves it and resolves the remaining hidden requests before a grant. | [finishedSweep](../DistributedAlgorithms/MutualExclusion/ExecutiveME/SweepExit.lean#L55) |
| Move each buffered waiter forward | After STOP, the executive re-registers before a grant. The buffer-draining invariant rules out any waiter staying buffered indefinitely. | [bufferService](../DistributedAlgorithms/MutualExclusion/ExecutiveME/Entry.lean#L100) |
| Serve the main cohort | GO wakes a sleeper directly into the main area. A finite potential bounds the remaining grants while a particular main-area waiter stays there. | [mainService](../DistributedAlgorithms/MutualExclusion/ExecutiveME/MainService.lean#L1536) |
| Combine the guarantees | Executive solves mutual exclusion and gives individual trying and exit service under their respective premises, using one cell with ⌊n/2⌋ + 13 values. | [theorem_10_43](../DistributedAlgorithms/MutualExclusion/ExecutiveME.lean#L56) |

Lynch §10.9.3, pp. 319–320. The construction uses the STOP and GO exchanges of Burns et al., Algorithm C. The five-user check follows a newly free cell taken over during the sweep and distinguishes reservation from grant.

<a id="section-10-35"></a>

## §10.9.3 · Theorem 10.44 · One-cell lockout freedom lower bound

For k ≥ 2 and n ≥ k(k − 1)/2 + 1, any lockout-free mutual exclusion solution using one atomic read-modify-write cell reaches at least k distinct values of the cell. [Guided proof](chapter-10.en.md#rmw-lockout-value-bound) · [Proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/10/DistributedAlgorithms.MutualExclusion.theorem_10_44)

| Step | What the proof establishes | Lean |
| --- | --- | --- |
| Find a recurring value | While another process holds the resource, a waiter can take nonempty blocks of controlled steps ending at the same cell value. | [exists_waiter_value_recurrence](../DistributedAlgorithms/MutualExclusion/LockoutValueRecurrence.lean#L521) |
| Find equal-cell cuts | Too few reachable values force two cuts to share a cell value. The later cut preserves the earlier group's local state. | [exists_collision](../DistributedAlgorithms/MutualExclusion/LockoutValueCuts.lean#L619) |
| Replay a round | Reach each parked waiter's saved value, let it run its next block, and resume the drivers with the same cell value. | [splice_round](../DistributedAlgorithms/MutualExclusion/LockoutValueSplice.lean#L558) |
| Join the finite rounds | Each joined event belongs to an actual round. The join preserves the states at round boundaries. | [concatBlocks_exists](../DistributedAlgorithms/IOA/ExecutionBlocks.lean#L256) |
| Assemble the fair execution | Every parked waiter takes steps, every holder returns, and a particular request remains unserved. | [exists_fair_starvation_from_cuts](../DistributedAlgorithms/MutualExclusion/LockoutValueLowerBound.lean#L236) |
| Count reachable values | Induction on the required number of values rules out that starvation execution for a lockout-free protocol. | [theorem_10_44](../DistributedAlgorithms/MutualExclusion/LockoutValueLowerBound.lean#L514) |

Lynch §10.9.3, Theorem 10.44, pp. 320–322. The count concerns values reached in legal executions, even when the ambient type is infinite.

<a id="section-10-36"></a>

## §10.10 · Bibliographic notes

Lynch, pp. 326–327. The reference numbers follow the book. Start with the linked proof to see which model or property the reference helps explain.

| Reference | Reading guide | Chapter evidence |
| --- | --- | --- |
| Dijkstra [90], Goldman–Lynch [141], Knuth [168], de Bruijn [86], Eisenberg–McGuire [108] | After Dekker’s two-process solution, Dijkstra showed how to use read/write registers for an arbitrary population. Goldman and Lynch provide the model for the invariant argument. The replies explore stronger service or better performance. | [DijkstraME exclusion](chapter-10.en.md#dijkstra-mutual-exclusion) |
| Peterson [238], Peterson–Fischer [242] | The two Peterson algorithms and their tree composition illustrate different uses of turn. Lynch’s Tournament uses multi-writer registers. The earlier tournament protocol works with single-writer registers. | [Lemma 10.15](chapter-10.en.md#peterson-n-process) · [Lemma 10.18](chapter-10.en.md#tournament-mutual-exclusion) |
| Burns [60], Lamport [174, 180], Burns–Lynch [63] | Compare ownership in BurnsME, Bakery’s safe-register proof, and the covering argument that counts registers. Each relies on a different aspect of the register model. | [Theorem 10.23](chapter-10.en.md#burns-mutual-exclusion) · [Safe-register Bakery](chapter-10.en.md#bakery-safe-registers) · [Multi-writer count bound](chapter-10.en.md#register-count-multi-writer) |
| Fischer–Lynch–Burns–Borodin [120, 121], Burns–Fischer–Jackson–Lynch–Peterson [62], Cremers–Hibbard [84, 85] | Track the live ticket interval and the shared-cell alphabet separately. The later read-modify-write results distinguish bounded bypass from lockout freedom. BufferMainME draws on the earlier queueing work. | [Lemmas 10.45–10.46](chapter-10.en.md#ticket-me) · [Theorem 10.42, distributed variant](chapter-10.en.md#buffer-main-me) · [Theorem 10.43, transition rules and correctness](chapter-10.en.md#executive-me) |
| Manna–Pnueli [219], Shavit [261], Raynal [249], Ben-Ari [45], Peterson–Silberschatz [262] | These readings give routes into temporal logic, k-exclusion and other mutual exclusion models. The exercise table records which extensions belong to later work. | See §10.11 |

Bracketed numbers identify the references in Lynch’s bibliography.

<a id="section-10-37"></a>

## §10.11 · Exercise evidence

Lynch, pp. 327–333. The scope summaries follow the original numbering. A proof link identifies evidence used for a claim in the chapter. The remaining variants, alternative arguments, quantitative refinements and research questions are deferred.

| Exercise | Scope | Evidence status | Chapter proof |
| --- | --- | --- | --- |
| 10.1 | Open-system trace specification and composition | Deferred | — |
| 10.2 | DijkstraME starvation execution | Deferred | — |
| 10.3 | Necessity of DijkstraME’s second phase | Deferred | — |
| 10.4 | DijkstraME exclusion invariant | Main-text portion only | [DijkstraME exclusion](chapter-10.en.md#dijkstra-mutual-exclusion) |
| 10.5 | Sharper DijkstraME timing and a matching execution | Deferred | — |
| 10.6 | Progress from well-formedness and lockout freedom | Deferred | — |
| 10.7 | Peterson2P with a looser polling order | Deferred | — |
| 10.8 | Two-process lockout freedom with single-writer registers | Deferred | — |
| 10.9 | PetersonNP excludes a checked contender or winner from turn in the presence of an opposing competitor | Main-text proof evidence | [Lemma 10.15](chapter-10.en.md#peterson-n-process) |
| 10.10 | If a level has a competitor, the process named by turn is a competitor at that level | Main-text proof evidence | [Lemma 10.15](chapter-10.en.md#peterson-n-process) |
| 10.11 | Tightness of PetersonNP’s exponential time bound | Deferred | — |
| 10.12 | Bounded bypass in PetersonNP | Deferred | — |
| 10.13 | PetersonNP variant for k-exclusion | Deferred | — |
| 10.14 | Tournament transitions, strengthened invariant and exclusion | Main-text portion only | [Lemma 10.18](chapter-10.en.md#tournament-mutual-exclusion) |
| 10.15 | Tournament populations other than powers of two | Deferred | — |
| 10.16 | Tournament with single-writer registers | Deferred | — |
| 10.17 | BurnsME without its second scan | Deferred | — |
| 10.18 | BurnsME assertional exclusion with scan records | Main-text portion only | [Theorem 10.23](chapter-10.en.md#burns-mutual-exclusion) |
| 10.19 | BurnsME starvation execution | Deferred | — |
| 10.20 | BurnsME trying-time bounds and a slow execution | Deferred | — |
| 10.21 | Unbounded Bakery ticket values | Deferred | — |
| 10.22 | Bakery with modular tickets | Deferred | — |
| 10.23 | Bakery transition rules with more scheduling freedom | Deferred | — |
| 10.24 | Bakery with safe registers | Main-text proof evidence | [Safe-register Bakery](chapter-10.en.md#bakery-safe-registers) |
| 10.25 | BurnsME with safe registers | Deferred | — |
| 10.26 | Simplified Bakery for atomic accesses | Deferred | — |
| 10.27 | Bakery elapsed-time analysis | Main-text proof evidence | [Bakery time bound](chapter-10.en.md#bakery-trying-time) |
| 10.28 | A maximally permissive cyclic user | Deferred | — |
| 10.29 | The covering lemma for the multi-writer register-count bound | Main-text portion only | [Multi-writer count bound](chapter-10.en.md#register-count-multi-writer) |
| 10.30 | Register counts for variants of k-exclusion | Deferred | — |
| 10.31 | Verify or refute the proposed two-register protocol | Deferred | — |
| 10.32 | Register counts with k-concurrent progress | Deferred | — |
| 10.33 | Single-writer mutual exclusion with a supervisor | Deferred | — |
| 10.34 | QueueME correctness, FIFO and bounded bypass | Main-text proof evidence | [Theorem 10.39](chapter-10.en.md#queue-me) |
| 10.35 | Why modular tickets work for TicketME but fail for Bakery | Deferred | — |
| 10.36 | BufferMainME with and without a supervisor | Main-text portion only | [Theorem 10.42, distributed variant](chapter-10.en.md#buffer-main-me) |
| 10.37 | FIFO from the first controlled trying step with a small alphabet | Deferred | — |
| 10.38 | Failure of bounded bypass for Executive | Deferred | — |
| 10.39 | Executive transition rules and possible simulation proofs | Main-text portion only | [Theorem 10.43, transition rules and correctness](chapter-10.en.md#executive-me) |
| 10.40 | Trying-time bounds for BufferMainME and Executive | Deferred | — |
| 10.41 | Whether the Executive construction can use only n values | Deferred | — |
| 10.42 | Gap between the lockout-freedom value bounds | Deferred | — |
| 10.43 | Details of the finite-ticket simulation | Main-text proof evidence | [Lemmas 10.45–10.46](chapter-10.en.md#ticket-me) |
| 10.44 | Temporal-logic proofs of progress and lockout freedom | Deferred | — |

The evidence column records the scope of the existing proofs.

<a id="mutual-exclusion-enabledness"></a>

## §10.2 · Lemma 10.1 · Why must a trying or exiting process have an enabled action?

Fix the reached state before choosing the continuation. Follow the replay, the fair release of each holder, and the finite count down to a boundary at which all users are in remainder.

#### Collection

A user chooses when to send. It must receive every algorithm output. Its region records the target of a received reply, and its private steps preserve that region.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L45)

```lean
structure Collection (M : Signature n) where
  User : Fin n → Type
  region : {i : Fin n} → User i → Region
  start : {i : Fin n} → User i → Prop
  init : ∀ i, ∃ u : User i, start u
  remainder : ∀ {i} {u : User i}, start u → region u = .remainder
  send : {i : Fin n} → Request → User i → User i → Prop
  receive : {i : Fin n} → Reply → User i → User i → Prop
  internal : {i : Fin n} → M.Private i → User i → User i → Prop
  receptive : ∀ {i} (b : Reply) (u : User i), ∃ v, receive b u v
  sends : ∀ {i b} {u v : User i}, send b u v → region u = b.source ∧ region v = b.target
  receives : ∀ {i b} {u v : User i}, receive b u v → region v = b.target
  silent : ∀ {i} {a : M.Private i} {u v}, internal a u v → region v = region u
```

#### UsersPreserve

After a legal history the user can send only from the source region of its chosen request. No return deadline enters this condition.

[Lean source](../DistributedAlgorithms/MutualExclusion/ObservedUsers.lean#L22)

```lean
/-- The raw user cannot be the first endpoint to break the cycle. There is
no condition on its behavior after an ill-formed interaction. -/
def UsersPreserve (A : Machine M) := ∀ i u r, UserHistory A i u r → ∀ (b : Request) v,
  A.userPort (d := .input) b u v → r = b.source
```

#### Solves

Safety and the restriction on activity concern reachable states. On a fair path with a waiter and no holder, some grant must occur. An exiting user requires some done event. Neither progress clause names the recipient.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L159)

```lean
structure Solves (A : Machine M) : Prop where
  mutex : ∀ U s, Reachable A U s → ∀ i j, regionAt U s i = .critical →
    regionAt U s j = .critical → i = j
  wellFormed : ∀ U s, Reachable A U s → ∀ i b t,
    (closed A U).step s ⟨i,.port .output b⟩ t → regionAt U s i = b.source
  quiescent : ∀ U s, Reachable A U s → ∀ i, ¬ Active (regionAt U s i) → ¬ Enabled A U s i
  entryProgress : ∀ U P, ProcessTasks (A := A) (U := U) P → ∀ r, r.IsFairExecution P →
    ∀ k, (∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
    ∃ l ≥ k, Emits r l .grant
  exitProgress : ∀ U P, ProcessTasks (A := A) (U := U) P → ∀ r, r.IsFairExecution P →
    ∀ k, (∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done
```

#### observe_prefix

Induction follows the supplied execution from its own initial state. User preservation justifies each input and the solution’s output safety justifies each reply. The list of labels is unchanged.

[Lean source](../DistributedAlgorithms/MutualExclusion/ObservedUsers.lean#L100)

```lean
/-- Lift the very same initialized prefix, carrying one last-event observer
per user. The original machine and private user states remain its coordinates. -/
theorem observe_prefix {A : Machine M} (sol : Solves A) (users : UsersPreserve A)
    {z s : State (ports M)} {as} (run : InitialExecution (SharedMemory.LocalReplay.closed A) z as s) :
    InitialExecution (closed A (observed A)) (annotate A z (fun _ => .remainder)) as
      (annotate A s (as.foldl record (fun _ => .remainder))) := by
  let rs : Fin n → Region := fun _ => .remainder
  obtain ⟨init,us⟩ := (initial_iff A z).mp run.1
  have start : (closed A (observed A)).initial (annotate A z rs) :=
    ⟨init,fun j => ⟨us j,rfl⟩⟩
  exact ⟨start,observe_run sol users run.2 rs ⟨annotate A z rs,[],start,.nil _⟩
    (fun j => .start (us j))⟩
```

#### enabled_iff_local

Receptivity supplies the other endpoint of an output. Access totality supplies an outcome for the current cell value. These turn local readiness into an actual step.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L108)

```lean
theorem enabled_iff_local (A : Machine M) (U : Collection M) (s : Config U) (i) :
    Enabled A U s i ↔ ∃ op, locallyReady A (s.1.proc i) op := by
  classical
  constructor
  · rintro ⟨⟨j, op⟩, t, ⟨rfl, owned⟩, sys, _⟩
    refine ⟨op, ?_⟩
    cases op with
    | port d b => cases d with
      | input => cases owned
      | output => exact ⟨_, sys.1.1⟩
    | internal a => exact ⟨_, sys.1.1⟩
    | access x a => exact sys.1.1
    | user a => cases owned
  · rintro ⟨op, ready⟩
    cases op with
    | port d b => cases d with
      | input => exact ready.elim
      | output =>
        obtain ⟨q, hq⟩ := ready
        obtain ⟨v, hv⟩ := U.receptive b (s.2 i)
        refine ⟨⟨i,.port .output b⟩, (⟨Function.update s.1.proc i q,s.1.heap⟩,
          Function.update s.2 i v), ⟨rfl,rfl⟩, ⟨⟨?_,rfl⟩,fun _ ne => Function.update_of_ne ne ..⟩,
          ?_, fun _ ne => Function.update_of_ne ne ..⟩
        · simpa using hq
        · simpa [interaction] using hv
    | internal a =>
      obtain ⟨q,hq⟩ := ready
      exact ⟨⟨i,.internal a⟩, (⟨Function.update s.1.proc i q,s.1.heap⟩,s.2),
        ⟨rfl,rfl⟩, ⟨⟨by simpa using hq,rfl⟩,fun _ ne => Function.update_of_ne ne ..⟩,
        rfl, fun _ _ => rfl⟩
    | access x a =>
      obtain ⟨q,w,hw⟩ := A.accessTotal a _ ready (s.1.heap x)
      exact ⟨⟨i,.access x a⟩, (⟨Function.update s.1.proc i q, Function.update s.1.heap x w⟩,s.2),
        ⟨rfl,rfl⟩, ⟨⟨ready,by simpa using hw,fun _ ne => Function.update_of_ne ne ..⟩,
          fun _ ne => Function.update_of_ne ne ..⟩,rfl,fun _ _ => rfl⟩
    | user a => exact ready.elim
```

#### returning

The Boolean records permission to make another request. A user can drop that permission at initialization or at its own port or private step. It can still release while critical.

[Lean source](../DistributedAlgorithms/MutualExclusion/ReturningUsers.lean#L12)

```lean
@[reducible] def returning (M : Signature n) : Collection M where
  User _ := Region × Bool
  region := Prod.fst
  start u := u.1 = .remainder
  init _ := ⟨(.remainder, false), rfl⟩
  remainder h := h
  send b u v := u.1 = b.source ∧ v.1 = b.target ∧
    (b = .tryEntry → u.2 = true) ∧ (u.2 = false → v.2 = false)
  receive b u v := v.1 = b.target ∧ (u.2 = false → v.2 = false)
  internal _ u v := u.2 = true ∧ v.1 = u.1
  receptive b _ := ⟨(b.target,false),rfl,fun _ => rfl⟩
  sends h := ⟨h.1,h.2.1⟩
  receives h := h.1
  silent h := h.2
```

#### replay_prefix

Work backward from the desired final flags. A port or private action can start with its owner permitted to request. An internal computation or memory access carries the flags through.

[Lean source](../DistributedAlgorithms/MutualExclusion/ReturningUsers.lean#L57)

```lean
/-- Backward induction chooses flags only. The same labels and the same Chapter 9
machine states, including the heap, realize each step of the given prefix. -/
theorem replay_prefix {A : Machine M} {U : Collection M} {z s as}
    (run : Execution (closed A U) z as s) (flags : Fin n → Bool) :
    ∃ prior, Execution (closed A (returning M)) (copyState U z prior) as (copyState U s flags) := by
  induction run with
  | nil => exact ⟨flags,.nil _⟩
  | cons st _ ih =>
    obtain ⟨middle,tail⟩ := ih
    obtain ⟨prior,head⟩ := replay_one st middle
    exact ⟨prior,.cons head tail⟩
```

#### returning_extension

Apply the Chapter 8 extension theorem to the initialized replay. Its join preserves the prefix labels and ends the replay with every request flag down.

[Lean source](../DistributedAlgorithms/MutualExclusion/ReturningUsers.lean#L101)

```lean
/-- The joined fair execution includes the replay of these exact labels.
Each user's flag is already down at the join boundary. -/
theorem returning_extension {A : Machine M} {U : Collection M} {z s as}
    (run : InitialExecution (closed A U) z as s) :
    ∃ (r : Path (Config (returning M)) (Label M)) (k : Nat),
      r.IsFairExecution (tasks A (returning M)) ∧ r.stateAt k = copyState U s (fun _ => false) ∧
      ∃ xs : List (Label M × Config (returning M)), xs.length = k ∧ xs.map Prod.fst = as ∧
        ∀ j < k, r.events.get? j = xs[j]? := by
  obtain ⟨flags, seg⟩ := replay_prefix run.2 (fun _ => false)
  obtain ⟨xs,labels,legal,last⟩ := seg.exists_path
  let p := Path.ofList (copyState U z flags) xs
  have good : p.IsExecution (closed A (returning M)) :=
    ⟨⟨run.1.1,fun i => U.remainder (run.1.2 i)⟩,legal⟩
  obtain ⟨suffix,r,join,_⟩ := fair_execution_extension (tasks A (returning M)) good
    (xs := xs) rfl
  refine ⟨r,xs.length,join.execution,join.boundary.trans (join.suffix_start.trans last),
    xs,rfl,labels,?_⟩
  intro j hj
  rw [join.path_eq]
  exact Path.join_event_lt p suffix rfl hj
```

#### no_fresh_try

A try step would require its sender’s request flag to be up.

[Lean source](../DistributedAlgorithms/MutualExclusion/ReturningUsers.lean#L150)

```lean
theorem no_fresh_try {A : Machine M} {r : Path (Config (returning M)) (Label M)}
    (legal : r.Legal (closed A (returning M))) {k} (quiet : Retired (r.stateAt k))
    {l} (le : k ≤ l) (i) (t) :
    r.events.get? l ≠ some (⟨i,.port .input .tryEntry⟩,t) := by
  intro he
  have openFlag := (legal l _ t he).2.1.2.2.1 rfl
  exact Bool.noConfusion ((retired_suffix legal quiet le i).symm.trans openFlag)
```

#### holder_returns

Without a release the user would stay critical. Its task would remain enabled, and the only possible event of that task would be the release itself. Both branches of weak fairness rule this out.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L186)

```lean
theorem holder_returns (sol : Solves A) {r : Path (Config (returning M)) (Label M)}
    (fair : r.IsFairExecution (tasks A (returning M))) {k i}
    (quiet : Retired (r.stateAt k)) (holder : At r k i = .critical) :
    ∃ l ≥ k, ∃ t, r.events.get? l = some (⟨i,.port .input .release⟩,t) :=
  holder_returns_of_wellFormed (sol.wellFormed _) fair quiet holder
```

#### remaining_step

Check the acting user and use the frame for the other indices. Sending a new try is impossible in this suffix.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L181)

```lean
theorem remaining_step (sol : Solves A) {s t : Config (returning M)} {a : Label M}
    (reach : Reachable A _ s) (quiet : Retired s) (st : (closed A _).step s a t) :
    remaining t ≤ remaining s ∧ (isPort a.2 = true → remaining t < remaining s) :=
  remaining_step_of_wellFormed (sol.wellFormed _) reach quiet st
```

#### finite_drain

Take a boundary of minimum remaining weight in the suffix. Any holder would release. With no holder, a waiter forces some grant. An exiting user forces some done. Each would reduce the minimum.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L192)

```lean
theorem finite_drain (sol : Solves A) {r : Path (Config (returning M)) (Label M)}
    (fair : r.IsFairExecution (tasks A (returning M))) {k} (quiet : Retired (r.stateAt k)) :
    ∃ l ≥ k, ∀ i, At r l i = .remainder :=
  finite_drain_of_progress (sol.wellFormed _)
    (sol.entryProgress _ _ (tasks_process ..) r fair)
    (sol.exitProgress _ _ (tasks_process ..) r fair) fair quiet
```

#### disabled_stays

The local process state and user region persist by induction. Local readiness transfers even when another process changes shared memory.

[Lean source](../DistributedAlgorithms/MutualExclusion/Enabledness.lean#L31)

```lean
theorem disabled_stays {r : Path (Config U) (Label M)} (legal : r.Legal (closed A U))
    {k i} (active : Active (At r k i)) (off : ¬ Enabled A U (r.stateAt k) i)
    {l} (le : k ≤ l) :
    (r.stateAt l).1.proc i = (r.stateAt k).1.proc i ∧ At r l i = At r k i := by
  induction le with
  | refl => exact ⟨rfl,rfl⟩
  | @step m _ ih =>
    have stillOff : ¬ Enabled A U (r.stateAt m) i := by
      intro enabled
      have ready := (enabled_iff_local ..).1 enabled
      rw [ih.1] at ready
      exact off ((enabled_iff_local ..).2 ready)
    cases he : r.events.get? m with
    | none => simpa only [At,Path.stateAt,he] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      have activeNow : Active (At r m i) := ih.2 ▸ active
      have h := disabled_step (legal m a t he) activeNow stillOff
      simpa only [At,Path.stateAt,he] using And.intro (h.1.trans ih.1) (h.2.trans ih.2)
```

#### enabled_of_active

Suppose this process is disabled. At the copied boundary it is still disabled. Its region must persist to the drained boundary, where every user is in remainder.

[Lean source](../DistributedAlgorithms/MutualExclusion/Enabledness.lean#L72)

```lean
theorem enabled_of_active (sol : Solves A) {s : Config U} (reach : Reachable A U s)
    {i} (active : Active (regionAt U s i)) : Enabled A U s i :=
  enabled_of_active_of_drain (fun _ fair _ quiet => finite_drain sol fair quiet) reach active
```

#### enabled_at_raw_prefix

Compute the region by folding over the prefix. Apply enabledness in the observed system, then project its successor to the actual Chapter 9 product.

[Lean source](../DistributedAlgorithms/MutualExclusion/ObservedUsers.lean#L113)

```lean
/-- Lemma 10.1 on the unmodified Chapter 9 product. The active region is
computed solely from the given prefix. The resulting step uses the original
user's private state and the original shared heap. -/
theorem enabled_at_raw_prefix {A : Machine M} (sol : Solves A) (users : UsersPreserve A)
    {z s : State (ports M)} {as} (run : InitialExecution (SharedMemory.LocalReplay.closed A) z as s)
    {i} (active : Active (as.foldl record (fun _ => .remainder) i)) :
    ∃ a t, Owned i a ∧ (SharedMemory.LocalReplay.closed A).step s a t := by
  have endState : Reachable A _ (annotate A s (as.foldl record (fun _ => .remainder))) :=
    ⟨_,as,observe_prefix sol users run⟩
  obtain ⟨⟨j,op⟩,t,own,sys,usr,away⟩ := enabled_of_active sol endState (i := i) active
  refine ⟨⟨j,op⟩,(t.1,fun k => (t.2 k).1),own,(closed_step_iff A).2
    ⟨sys,?_,fun k ne => congrArg Prod.fst (away k ne)⟩⟩
  cases op with
  | port d b => cases d <;> exact usr.1
  | user _ => exact usr.1
  | _ => exact congrArg Prod.fst usr
```

<a id="dijkstra-mutual-exclusion"></a>

## §10.3 · Theorem 10.6 · How can a waiting process enter while turn keeps changing?

Assume nobody enters. Follow the finite set of contenders, the last pending turn write and the final owner’s scan to the grant that contradicts this assumption.

#### machine

Every initial turn pointing to a participant is allowed. All flags start at zero and each process alone can write its flag.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraMachine.lean#L93)

```lean
def machine (c : Convention) (n : Nat) [NeZero n] : Machine (signature n) :=
  registerMachine n (Access.result c)
```

#### Move

A turn read saves its result. A later read uses that saved index even if another process has written turn in between.

[Lean source](../DistributedAlgorithms/MutualExclusion/Dijkstra.lean#L56)

```lean
/-- One atomic action with its actor, old register values and resulting turn.
A write to turn goes directly to set2. A failed scan drops the entire set. -/
inductive Move (c : Convention) (i owner : Fin n) (flag : Fin n → Flag) :
    PC n → Event n → PC n → Fin n → Prop
  | user (p) : Move c i owner flag p .userPrivate p owner
  | request : Move c i owner flag .remainder (.input .tryEntry) (.set1 false) owner
  | raise (b) : Move c i owner flag (.set1 b) (.writeFlag .one) .testTurn owner
  | mine (h : owner = i) : Move c i owner flag .testTurn .readTurn .set2 owner
  | other (h : owner ≠ i) : Move c i owner flag .testTurn .readTurn (.testFlag owner) owner
  | free (j) (h : flag j = .zero) :
      Move c i owner flag (.testFlag j) (.readFlag j) .setTurn owner
  | busy (j) (h : flag j ≠ .zero) :
      Move c i owner flag (.testFlag j) (.readFlag j) .testTurn owner
  | claim : Move c i owner flag .setTurn .writeTurn .set2 i
  | announce : Move c i owner flag .set2 (.writeFlag .two) (beginScan c i) owner
  | collision (S j) (fresh : j ∉ S) (hit : flag j = .two) :
      Move c i owner flag (.check S) (.readFlag j) (.set1 true) owner
  | more (S j) (fresh : j ∉ S) (clear : flag j ≠ .two) (left : insert j S ≠ Finset.univ) :
      Move c i owner flag (.check S) (.readFlag j) (.check (insert j S)) owner
  | last (S j) (fresh : j ∉ S) (clear : flag j ≠ .two) (full : insert j S = Finset.univ) :
      Move c i owner flag (.check S) (.readFlag j) .leaveTry owner
  | grant : Move c i owner flag .leaveTry (.output .grant) .critical owner
  | release : Move c i owner flag .critical (.input .release) .reset owner
  | reset : Move c i owner flag .reset (.writeFlag .zero) .leaveExit owner
  | done : Move c i owner flag .leaveExit (.output .done) .remainder owner
```

#### exclusive_step

When i successfully checks j, the flag of j is below 2. A nonempty scan at j would require flag 2, so the pair cannot have checked one another.

[Lean source](../DistributedAlgorithms/MutualExclusion/Dijkstra.lean#L131)

```lean
theorem exclusive_step {c} {s t : State n} {a} (h : Step c s a t) (old : ExclusiveScans s) :
    ExclusiveScans t := by
  obtain ⟨actor,e⟩ := a
  obtain ⟨move,frame⟩ := h
  have forward (j : Fin _) (ne : j ≠ actor) (mem : j ∈ (t.pc actor).seen) :
      actor ∉ (t.pc j).seen := by
    rw [frame j ne]
    intro back
    rcases scan_growth move ne mem with prev | clear
    · exact old _ _ ne.symm prev back
    · exact clear (flag_of_seen back)
  intro i j ne mem back
  by_cases hi : i = actor
  · subst i; exact forward j ne.symm mem back
  by_cases hj : j = actor
  · subst j; exact forward i ne back mem
  rw [frame i hi] at mem
  rw [frame j hj] at back
  exact old i j ne mem back
```

#### reachable_mutex

A holder has checked every peer. Two distinct holders would each belong to the other’s scan set.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L116)

```lean
/-- Exclusion on every reachable closed prefix, for either scan convention. -/
theorem reachable_mutex {s : Config U} (reach : Reachable (machine c n) U s) {i j}
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  obtain ⟨inv,ex⟩ := prefix_alignment reach
  have full (a) (h : regionAt U s a = .critical) : ((observe s).pc a).seen = Finset.univ := by
    rw [(inv a).2] at h
    change (s.1.proc a).seen = _
    cases hp : s.1.proc a <;> simp_all [PC.region,PC.seen]
  by_contra ne
  exact ex i j ne (by simp [full i hi]) (by simp [full j hj])
```

#### reachable_cyclic

On a reachable prefix, each external action makes the corresponding region change. Register and private steps preserve the region.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L127)

```lean
/-- Both ends of each port action, and region preservation for register and
private steps. The Chapter 9 frame fixes every nonacting user's state. -/
theorem reachable_cyclic {s t : Config U} (reach : Reachable (machine c n) U s) {i op}
    (st : (closed (machine c n) U).step s ⟨i,op⟩ t) :
    Cyclic (regionAt U s i) (eventOf op) (regionAt U t i) := by
  have inv := (prefix_alignment reach).1
  obtain ⟨step,post⟩ := simulate_step inv st
  rw [(inv i).2,(post i).2]
  exact cyclic_step step
```

#### fair_rank

A continuously enabled process must take its own controlled steps. A nonincreasing natural-number rank cannot keep decreasing at those steps forever.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraFair.lean#L147)

```lean
/-- A constant suffix rank cannot fall on the next scheduled process step.
This turns strict decreases on process actions into a suffix of rank zero. -/
theorem fair_rank (fair : Fair c r) (i : Fin n) (w : PC n → Nat)
    (desc : Tail (fun k => w (Now r (k+1) i) ≤ w (Now r k i)))
    (enabled : Tail (fun k => w (Now r k i) ≠ 0 → Enabled c (r.stateAt k) i))
    (drop : Tail (fun k => ∀ e, performed r k = some (i,e) → e.localTask →
      w (Now r k i) ≠ 0 → w (Now r (k+1) i) < w (Now r k i))) :
    Tail (fun k => w (Now r k i) = 0) := by
  obtain ⟨v,stable⟩ := rank_constant (fun k => w (Now r k i)) desc
  by_cases zero : v = 0
  · simpa [zero] using stable
  obtain ⟨b,hb⟩ := (stable.and enabled).and drop
  obtain ⟨k,bk,e,own,act⟩ := fair i b (fun k bk => (hb k bk).1.2 (by rwa [(hb k bk).1.1]))
  have lt := (hb k bk).2 e (occurs_iff.mp act) own (by rwa [(hb k bk).1.1])
  rw [(hb k bk).1.1,(hb (k+1) (by omega)).1.1] at lt
  omega
```

#### cohort

If a waiting process never sees any grant and there was no holder, eventually the same nonempty set contends and every outsider stays in remainder.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraProgress.lean#L137)

```lean
private theorem cohort (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n) {k i}
    (ng : ∀ l ≥ k, ¬ Emits r l .grant) (nc : ∀ j, (Now r k j).region ≠ .critical)
    (trying : (Now r k i).region = .trying) :
    ∃ T : Fin n → Bool, T i = true ∧ Tail (fun l => Fixed T (r.stateAt l)) := by
  choose v hv hs least using stages legal fair ok ng nc
  let T j := decide (v j = 0)
  have small : stage (Now r k i) ≤ 1 := by
    cases h : Now r k i <;> simp_all [stage, PC.region]
    split <;> decide
  refine ⟨T,by simp [T]; specialize hv i; specialize least i; omega,?_⟩
  apply (tail_all hs).map
  intro l hl j
  constructor
  · simp [T,hl j]
  · intro off
    apply stage_two
    rw [hl j]
    rcases hv j with zero | two
    · simp [T,zero] at off
    · exact two
```

#### contender_turn

With a fixed cohort and no grant, a contender eventually owns turn. Writes after that point keep turn within the cohort.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraProgress.lean#L199)

```lean
private theorem contender_turn (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n)
    {T : Fin n → Bool} {i} (member : T i = true) (fixed : Tail (fun k => Fixed T (r.stateAt k)))
    (ng : Tail (fun k => ¬ Emits r k .grant)) : Tail (fun k => T (r.stateAt k).turn = true) := by
  obtain ⟨b,hb⟩ := fixed.and ng
  have writer k (bk : b ≤ k) j (hp : Now r k j = .setTurn) : T j = true := by
    cases h : T j with
    | true => rfl
    | false => exact absurd (((hb k bk).1 j).2 h) (by change Now r k j ≠ _; simp [hp])
  have keep k (bk : b ≤ k) (inside : T (r.stateAt k).turn = true) :
      T (r.stateAt (k+1)).turn = true := by
    rcases turn_view legal k with same | ⟨j,_,hp,eq⟩
    · rwa [same]
    · rw [eq]; exact writer k bk j hp
  by_cases visit : ∃ k ≥ b, T (r.stateAt k).turn = true
  · obtain ⟨k,bk,hk⟩ := visit
    refine ⟨k,fun l le => ?_⟩
    induction le with
    | refl => exact hk
    | step le ih => exact keep _ (bk.trans le) ih
  have out k (le : k ≥ b) : T (r.stateAt k).turn = false := by
    cases h : T (r.stateAt k).turn <;> simp_all
  have tail : Tail (fun k => b ≤ k) := ⟨b,fun _ h => h⟩
  obtain ⟨l,hl⟩ := member_rank legal fair ok member fixed (seek T) tail (by
    intro k bk fx p e q v a m
    apply seek_move m member (out k bk) (fixed_flag fx) (a.1 ▸ (fx i).1 member)
    · exact fun eq => (hb k bk).2 ⟨i,occurs_iff.mpr (eq ▸ a.2)⟩
    · intro eq
      have actual := actual_move legal (eq ▸ a.2 : performed r k = some (i,.writeTurn))
      have who {o : Fin n} {f p q v} (m : Move c i o f p .writeTurn q v) : v = i := by cases m; rfl
      have ho := out (k+1) (by omega)
      rw [who actual,member] at ho
      contradiction)
  exact (seek_pos T _ (hl l le_rfl)).elim
```

#### final_owner

Cached observations can still authorize old writes after turn first reaches a contender. The proof drains those pending writes and obtains one stable owner.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraProgress.lean#L247)

```lean
private theorem final_owner (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n)
    {T : Fin n → Bool} (fixed : Tail (fun k => Fixed T (r.stateAt k)))
    (inside : Tail (fun k => T (r.stateAt k).turn = true)) :
    ∃ o, T o = true ∧ Tail (fun k => (r.stateAt k).turn = o ∧ ∀ i, pending T (Now r k i) = 0) := by
  have cleared (i : Fin n) : Tail (fun k => pending T (Now r k i) = 0) := by
    apply ranked legal fair ok i
    · refine ⟨0, fun k _ h => ?_⟩
      cases hp : Now r k i <;> simp_all [pending,PC.region,Active]
    · exact (fixed.and inside).map fun _ ⟨fx,ins⟩ _ _ _ _ _ m => pending_move m ins (fixed_flag fx)
  obtain ⟨b,hb⟩ := inside.and (tail_all cleared)
  refine ⟨_,(hb b le_rfl).1,b,fun l le => ⟨?_,(hb l le).2⟩⟩
  induction le with
  | refl => rfl
  | @step l le ih =>
    rcases turn_view legal l with eq | ⟨i,_,hp,_⟩
    · exact eq.trans ih
    · have h := (hb l le).2 i
      simp [hp,pending] at h
```

#### others_clear

Once turn is fixed, contenders other than its owner cannot keep flag 2 forever on a suffix without grants.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraProgress.lean#L280)

```lean
private theorem others_clear (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n)
    {T : Fin n → Bool} (fixed : Tail (fun k => Fixed T (r.stateAt k)))
    (ng : Tail (fun k => ¬ Emits r k .grant)) {o : Fin n}
    (stable : Tail (fun k => (r.stateAt k).turn = o ∧ ∀ i, pending T (Now r k i) = 0)) :
    Tail (fun k => ∀ i, i ≠ o → (Now r k i).flag ≠ .two) := by
  apply tail_all
  intro i
  by_cases other : i = o
  · exact ⟨0,fun _ _ ne => (ne other).elim⟩
  cases mem : T i with
  | false =>
    exact fixed.map fun k fx _ => by
      change ((r.stateAt k).pc i).flag ≠ _
      simp [(fx i).2 mem,PC.flag]
  | true =>
    have drained := member_rank legal fair ok mem fixed drain (ng.and stable) (by
      intro k h fx p e q v a m
      apply drain_move (T := T) m (h.2.1 ▸ other) (a.1 ▸ h.2.2 i) (a.1 ▸ (fx i).1 mem)
      exact fun eq => h.1 ⟨i,occurs_iff.mpr (eq ▸ a.2)⟩)
    apply (drained.and fixed).map
    intro k ⟨zero,fx⟩ _
    have prime := (fx i).1 mem
    change stage (Now r k i) = 0 at prime
    cases h : Now r k i <;> simp_all [drain,stage,PC.flag]
```

#### entry_progress

The stable owner can finish because every successful fresh check reduces the remaining peer count. A grant contradicts the proposed execution with no entries.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraProgress.lean#L334)

```lean
/-- Global entry progress. The output may belong to any contender. -/
theorem entry_progress (legal : Legal c r) (fair : Fair c r) (ok : ScanOK c n) {k}
    (trying : ∃ i, (Now r k i).region = .trying)
    (noHolder : ∀ j, (Now r k j).region ≠ .critical) : ∃ l ≥ k, Emits r l .grant := by
  by_contra! never
  obtain ⟨i,hi⟩ := trying
  obtain ⟨T,mem,fx⟩ := cohort legal fair ok never noHolder hi
  have ng : Tail (fun l => ¬ Emits r l .grant) := ⟨k,never⟩
  have inside := contender_turn legal fair ok mem fx ng
  obtain ⟨o,owner,stable⟩ := final_owner legal fair ok fx inside
  have clear := others_clear legal fair ok fx ng stable
  obtain ⟨l,hl⟩ := member_rank legal fair ok owner fx finish ((ng.and stable).and clear) (by
    intro l h fixed p e q v a m
    have own := h.1.2.1
    rw [own] at m
    apply finish_move m (h.2) (a.1 ▸ check_self legal l o) (a.1 ▸ (fixed o).1 owner)
    exact fun eq => h.1.1 ⟨o,occurs_iff.mpr (eq ▸ a.2)⟩)
  have zero := hl l le_rfl
  cases h : Now r l o <;> simp_all [finish]
```

#### global_progress

The witnesses are grant and remainder outputs on the original execution. Entry can be granted to any contender and a holder may keep the resource.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L137)

```lean
/-- The two global obligations on the original Chapter 9 clock. Each witness
is an actual output in that execution. No fairness of the users is required. -/
theorem global_progress (ok : ScanOK c n) {r : ClosedRun U}
    (run : r.IsExecution (closed (machine c n) U)) (fair : ProcessFair c r) (k) :
    ((∃ i, At r k i = .trying) → (∀ j, At r k j ≠ .critical) →
      ∃ l ≥ k, MutualExclusion.Emits r l .grant) ∧
    ((∃ i, At r k i = .exit) → ∃ l ≥ k, MutualExclusion.Emits r l .done) := by
  have legal := protocol_legal run
  have scheduled := protocol_fair fair
  constructor
  · rintro ⟨i,hi⟩ clear
    obtain ⟨l,le,out⟩ := entry_progress legal scheduled ok
      ⟨i,(region_protocol run k i).symm.trans hi⟩
      (fun j h => clear j ((region_protocol run k j).trans h))
    exact ⟨l,le,output_reflect out⟩
  · rintro ⟨i,hi⟩
    obtain ⟨l,le,out⟩ := exit_progress legal scheduled ((region_protocol run k i).symm.trans hi)
    exact ⟨l,le,output_reflect ⟨i,out⟩⟩
```

#### literal_theorem_10_6

Theorem 10.6 holds for the printed guarded transitions for every finite population of at least two processes.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L171)

```lean
/-- Theorem 10.6 for the literal guarded transitions, with a peer. -/
theorem literal_theorem_10_6 (peers : 2 ≤ n) : Solves (machine .literal n) :=
  solves_of_scanOK (.inl peers)
```

<a id="dijkstra-entry-time"></a>

## §10.3.4 · Theorem 10.7 · How long can every contender be kept waiting?

Follow one deadline from the original execution, then count how often each unfinished scan can consume it.

#### ProcessDeadlines

Each process has a task containing exactly its locally controlled actions. Its positive deadline ℓ covers a single step opportunity.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTiming.lean#L15)

```lean
/-- Every process owns a whole Chapter 8 task with upper bound ℓ.
The deadline assignment to other tasks is arbitrary. -/
def ProcessDeadlines (P : TaskPartition (closed (machine .literal n) U))
    (bound : P.Task → Option Duration) (ℓ : Duration) : Prop :=
  ∀ i : Fin n, ∃ t, bound t = some ℓ ∧ ∀ a, P.member t a ↔ Owned i a
```

#### deadline_round

From one boundary, take the latest of the process task opportunities. It still falls within ℓ, even when several events share a timestamp.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTiming.lean#L52)

```lean
/-- Take a latest closing boundary among the finite process classes.
All their individual deadlines are measured from the same boundary. -/
theorem deadline_round (peers : 2 ≤ n) (legal : r.IsExecution (closed (machine .literal n) U))
    {ℓ : Duration} (bounds : ProcessDeadlines P bound ℓ) (clock : r.Admissible P bound time) (k) :
    ∃ z ≥ k, time z ≤ time k + ℓ.val ∧ Round (protocolPath r) k z := by
  classical
  let chance (i : Fin n) (z : Nat) :=
    (∃ l, k ≤ l ∧ l ≤ z ∧ ¬ Active (Now (protocolPath r) l i).region) ∨
    ∃ l, k ≤ l ∧ l < z ∧ ∃ e, performed (protocolPath r) l = some (i,e) ∧ e.localTask
  have each (i : Fin n) : ∃ z ≥ k, time z ≤ time k + ℓ.val ∧ chance i z := by
    obtain ⟨t,dt,member⟩ := bounds i
    by_cases on : P.Enabled t (r.stateAt k)
    · obtain ⟨j,kj,⟨⟨a,op⟩,s,he,close⟩,due⟩ := clock.wait t k ℓ dt on
      refine ⟨j+1,by omega,due,?_⟩
      rcases close with hit | off
      · obtain ⟨rfl,own⟩ := (member _).1 hit
        exact .inr ⟨j,kj,by omega,eventOf op,by simp [performed,protocolPath,he],owned_event op own⟩
      · exact .inl ⟨j+1,by omega,le_rfl,fun active =>
          off (Path.poststate he ▸ active_class peers legal member active)⟩
    · exact ⟨k,le_rfl,by simp,.inl ⟨k,le_rfl,le_rfl,fun h => on (active_class peers legal member h)⟩⟩
  choose z lower due got using each
  obtain ⟨last,_,latest⟩ := Finset.univ.exists_max_image z Finset.univ_nonempty
  refine ⟨z last,lower last,due last,fun i => ?_⟩
  have le := latest i (Finset.mem_univ i)
  rcases got i with ⟨j,kj,jz,off⟩ | ⟨j,kj,jz,hit⟩
  · exact .inl ⟨j,kj,jz.trans le,off⟩
  · exact .inr ⟨j,kj,lt_of_lt_of_le jz le,hit⟩
```

#### clear

A positive rank keeps the process active and drops on its own step. If no step can increase it, its initial value bounds the number of intervals needed to reach zero.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraRounds.lean#L38)

```lean
/-- The same cut works for all processes, independently of the population. -/
theorem Rounds.clear {i h d b w} (R : Rounds r) (rank : WindowRank r i (R.cut h) b w)
    (budget : w (R.cut h) ≤ d) {y} (done : R.cut (h+d) ≤ y) (hi : y ≤ b) : w y = 0 := by
  have count (j : Nat) (hj : j ≤ d) : w (R.cut (h+j)) ≤ d-j := by
    induction j with
    | zero => simpa using budget
    | succ j ih =>
      have le := ih (by omega)
      let x := R.cut (h+j)
      let z := R.cut (h+j+1)
      have ax : R.cut h ≤ x := R.mono (by omega)
      have zb : z ≤ b := ((R.mono (show h+j+1 ≤ h+d by omega)).trans done).trans hi
      change w z ≤ d-(j+1)
      by_cases zero : w z = 0
      · simp [zero]
      have nz (k) (xk : x ≤ k) (kz : k ≤ z) : w k ≠ 0 := by
        have := rank.between (ax.trans xk) kz zb
        omega
      rcases R.covers (h+j) i with ⟨k,xk,kz,off⟩ | ⟨k,xk,kz,e,act,own⟩
      · exact (off (rank.active k (ax.trans xk) (kz.trans zb) (nz k xk kz))).elim
      · have before := rank.between ax xk (kz.le.trans zb)
        have step := rank.drop k (ax.trans xk) (lt_of_lt_of_le kz zb) e act own (nz k xk kz.le)
        have after := rank.between (by omega : R.cut h ≤ k+1) (show k+1 ≤ z from kz) zb
        change w x ≤ d-j at le
        omega
  have last := count d le_rfl
  have := rank.between (R.mono (show h ≤ h+d by omega)) done hi
  omega
```

#### testTurn_or_grant

The original contender can already be scanning. Bound the remaining fresh peer reads until it reaches the turn test or somebody enters.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraWindow.lean#L103)

```lean
/-- A single residual scan suffices for the original contender to reach
testTurn, unless a grant occurs first. User steps can occur throughout. -/
theorem testTurn_or_grant (R : Rounds r) (legal : Legal .literal r) (h : Nat) {i : Fin n}
    (trying : (Now r (R.cut h) i).region = .trying) :
    (∃ k, R.cut h ≤ k ∧ k ≤ R.cut (h+(n+4)) ∧ Now r k i = .testTurn) ∨
    ∃ k, R.cut h ≤ k ∧ k < R.cut (h+(n+4)) ∧ Emits r k .grant := by
  classical
  by_contra! neither
  obtain ⟨away,ng⟩ := neither
  let z := R.cut (h+(n+4))
  have active k (lo : R.cut h ≤ k) (hi : k ≤ z) : (Now r k i).region = .trying :=
    trying_stage.mp ((stage_le legal ng i le_rfl lo hi).trans (trying_stage.mpr trying))
  have rank := local_window_rank (i := i) (a := R.cut h) (b := z) legal toTest (by
    intro k lo hi _
    exact .inl (active k lo hi)) (by
    intro k lo hi e act
    exact toTest_law (actual_move legal act) (active k lo hi.le) (away k lo hi.le)
      (NoGrant.event ng lo hi act))
  have zero := R.clear (d := n+4) rank (by cases Now r (R.cut h) i <;> simp [toTest]; omega)
    (y := z) le_rfl le_rfl
  have ne := away z (R.mono (Nat.le_add_right _ _)) le_rfl
  change toTest (Now r z i) = 0 at zero
  generalize Now r z i = p at zero ne
  cases p <;> simp_all [toTest]
```

#### grant_in_rounds

While no one enters, old exit steps and pending writes finish. Once turn stops changing, other scans drain in parallel and its owner can finish.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraWindow.lean#L281)

```lean
/-- Finite progress-or-grant bound. In a grant-free window exit debt,
stale writes, and nonowner scans each drain in parallel. -/
theorem grant_in_rounds (R : Rounds r) (legal : Legal .literal r) {i : Fin n}
    (trying : (Now r (R.cut 0) i).region = .trying)
    (nc : ∀ j, (Now r (R.cut 0) j).region ≠ .critical) :
    ∃ k, R.cut 0 ≤ k ∧ k < R.cut (grantRounds n) ∧ Emits r k .grant := by
  by_contra! never
  let b := R.cut (grantRounds n)
  have ng : NoGrant r (R.cut 0) b := never
  let x := R.cut (flushEnd n)
  let o := Turn r x
  have start : R.cut 0 ≤ x := R.mono (Nat.zero_le _)
  have sx : R.cut (seekEnd n) ≤ x := R.mono (Nat.le_add_right _ _)
  have dx : x ≤ R.cut (drainEnd n) := R.mono (Nat.le_add_right _ _)
  have clean k (xk : x ≤ k) (kb : k ≤ b) :=
    exit_clear R legal ng nc (((R.mono (Nat.le_add_right 2 (n+7))).trans sx).trans xk) kb
  have cleared k (xk : x ≤ k) (kb : k ≤ b) := cache_clear R legal ng nc trying xk kb
  have stable k (xk : x ≤ k) (kb : k ≤ b) : Turn r k = o := by
    induction xk with
    | refl => rfl
    | @step j xj ih =>
      rcases turn_view legal j with same | ⟨t,_,pc,_⟩
      · exact same.trans (ih (by omega))
      · have debt := cleared j xj (by omega) t
        simp [pc,cacheDebt] at debt
  have prime k (xk : x ≤ k) (kb : k ≤ b) : stage (Now r k o) = 0 := by
    apply (prime_iff (clean k xk kb o)).2
    exact stable k xk kb ▸ turn_positive R legal ng nc trying (sx.trans xk) kb
  have others k (lk : R.cut (drainEnd n) ≤ k) (kb : k ≤ b) {j : Fin n} (ne : j ≠ o) : (Now r k j).flag ≠ .two :=
    scan_clear R legal ng (fun j xj jb => ⟨stable j xj jb,cleared j xj jb⟩) clean lk kb ne
  have rank := local_window_rank (i := o) (a := R.cut (drainEnd n)) (b := b) legal finish (by
    intro k lk kb _
    exact prime_active (prime k (dx.trans lk) kb)) (by
    intro k lk kb e act
    have m := actual_move legal act
    rw [show (r.stateAt k).turn = o from stable k (dx.trans lk) kb.le] at m
    exact finish_move m (fun j hj => others k lk kb.le hj) (check_self legal k o)
      (prime k (dx.trans lk) kb.le) (ng.event (start.trans (dx.trans lk)) kb act))
  have done := R.clear (d := n+5) rank (by
    cases Now r (R.cut (drainEnd n)) o <;> simp [finish]; omega) (y := b) le_rfl le_rfl
  change finish (Now r b o) = 0 at done
  generalize Now r b o = p at done
  cases p <;> simp [finish] at done
```

#### grantRounds_eq

The exit, turn test, contender, pending writes, peer scans and final scan together cost at most 3n + 19 deadline intervals.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraWindow.lean#L197)

```lean
theorem grantRounds_eq (n : Nat) : grantRounds n = 3*n + 19 := by
  unfold grantRounds drainEnd flushEnd seekEnd
  omega
```

#### literal_theorem_10_7

With at least two processes, a request outstanding and no holder, an actual grant occurs within 13nℓ. Its recipient may differ from the process waiting at the start.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTiming.lean#L80)

```lean
/-- At any boundary with a trying user and no critical user, some actual
grant has a subsequent boundary timestamp at most 13 n ℓ later. Boundary
indices advance even when timestamps tie. No critical residence bound enters. -/
theorem literal_theorem_10_7 (peers : 2 ≤ n) (fair : r.IsFairExecution P)
    {ℓ : Duration} (bounds : ProcessDeadlines P bound ℓ) (clock : r.Admissible P bound time)
    (k : Nat) (trying : ∃ i, At r k i = .trying) (nc : ∀ i, At r k i ≠ .critical) :
    ∃ j ≥ k, MutualExclusion.Emits r j .grant ∧ time (j+1) - time k ≤ 13 * n * ℓ.val := by
  classical
  choose next advances due covers using deadline_round peers fair.1 bounds clock
  let cut : Nat → Nat := Nat.rec k (fun _ z => next z)
  have step (h) : cut (h+1) = next (cut h) := rfl
  let R : Rounds (protocolPath r) := ⟨cut,monotone_nat_of_le_succ (fun h => advances (cut h)),
    fun h => covers (cut h)⟩
  have elapsed (h) : time (cut h) ≤ time k + (h : ℝ≥0) * ℓ.val := by
    induction h with
    | zero => simp [cut]
    | succ h ih =>
      rw [step, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (due (cut h)).trans (add_le_add_left ih _)
  obtain ⟨i,hi⟩ := trying
  obtain ⟨j,lo,lt,out⟩ := grant_in_rounds R (protocol_legal fair.1)
    ((region_protocol fair.1 k i).symm.trans hi) (fun t h => nc t ((region_protocol fair.1 k t).trans h))
  have count : grantRounds n ≤ 13*n := by rw [grantRounds_eq]; omega
  have realCount : (grantRounds n : ℝ≥0) ≤ 13*n := by exact_mod_cast count
  refine ⟨j,lo,output_reflect out,tsub_le_iff_right.mpr ?_⟩
  calc
    time (j+1) ≤ time (cut (grantRounds n)) := clock.mono lt
    _ ≤ time k + (grantRounds n : ℝ≥0) * ℓ.val := elapsed (grantRounds n)
    _ ≤ 13*n*ℓ.val + time k := by
      rw [add_comm (time k)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right realCount (zero_le : 0 ≤ ℓ.val)) _
```

<a id="bounded-bypass-lockout"></a>

## §10.4 · Theorem 10.8 · Why must this particular waiter get a turn?

Find the first controlled step of a waiting process. Then follow the proof to a grant beyond the last position counted for its peers.

#### TryingStep

At boundary s the user is trying. The event at s is an output, local computation or shared access controlled by its process.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L15)

```lean
/-- The process takes one of its controlled steps from a trying state. -/
def TryingStep (r : Path (Config U) (Label M)) (s : Nat) (i : Fin n) :=
  At r s i = .trying ∧ ∃ a t, r.events.get? s = some (a,t) ∧ Owned i a
```

#### bypasses

Each element is a position of a grant to j after the selected step. Checking every intervening boundary keeps grants from a later attempt out of this count.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L19)

```lean
/-- Positions of j's grants strictly after s, within i's same trying episode. -/
def bypasses (r : Path (Config U) (Label M)) (s : Nat) (i j : Fin n) : Set Nat :=
  {l | s < l ∧ (∀ m, s < m → m ≤ l → At r m i = .trying) ∧ ReplyAt r l j .grant}
```

#### BoundedBypass

Fix the machine and its users. In every execution and for each eligible start, the set of grant positions of each other user has cardinality at most k. An infinite set has extended cardinality ∞.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L23)

```lean
/-- Each peer has its own budget. Extended cardinality also counts an infinite
set of grant positions, so a finite bound rules that case out. -/
def BoundedBypass (A : Machine M) (U : Collection M) (k : Nat) : Prop :=
  ∀ r, r.IsExecution (closed A U) → ∀ s i, TryingStep r s i →
    ∀ j, j ≠ i → (bypasses r s i j).encard ≤ k
```

#### HoldersReturn

At each boundary in C, the holder must eventually send its own release. This is a condition on the execution of the chosen users.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L29)

```lean
def HoldersReturn (r : Path (Config U) (Label M)) : Prop :=
  ∀ s i, At r s i = .critical →
    ∃ l ≥ s, ∃ t, r.events.get? l = some (⟨i,.port .input .release⟩,t)
```

#### eventually_trying_step

If i stays in T, Lemma 10.1 enables its task at every boundary. Weak fairness gives an occurrence. The least such index marks the start of counting.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L73)

```lean
/-- Lemma 10.1 continuously enables i's process task. Weak fairness supplies
a real step. Choose the earliest one at or after the waiting boundary. -/
theorem eventually_trying_step (sol : Solves A) (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) {s i} (stays : ∀ l ≥ s, At r l i = .trying) :
    ∃ l ≥ s, TryingStep r l i ∧ ∀ m, s ≤ m → m < l → ¬ TryingStep r m i := by
  classical
  have occurs : ∃ l, s ≤ l ∧ TryingStep r l i := by
    obtain ⟨c,mem⟩ := classes.process i
    rcases fair.2 c with acts | off
    · obtain ⟨l,le,a,t,he,member⟩ := acts s
      exact ⟨l,le,stays l le,a,t,he,(mem a).1 member⟩
    · obtain ⟨l,le,disabled⟩ := off s
      obtain ⟨a,t,own,st⟩ := enabled_of_active sol (reachable_at fair.1 l) (Or.inl (stays l le))
      exact (disabled ⟨a,t,(mem a).2 own,st⟩).elim
  obtain ⟨le,step⟩ := Nat.find_spec occurs
  exact ⟨_,le,step,fun _ hm lt earlier => Nat.find_min occurs lt ⟨hm,earlier⟩⟩
```

#### grants_during_persistent_try

Choose an arbitrary cut. A current holder eventually releases. Mutual exclusion and the single-actor step leave C empty immediately afterwards. Global progress can now serve some waiter.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L106)

```lean
/-- On a persistent wait, global entry progress can be applied beyond every
boundary. If occupied, use the boundary immediately after a holder's release. -/
theorem grants_during_persistent_try (sol : Solves A) (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) (returns : HoldersReturn r) {s i}
    (stays : ∀ l ≥ s, At r l i = .trying) (m : Nat) (hm : s ≤ m) :
    ∃ l ≥ m, Emits r l .grant := by
  by_cases held : ∃ j, At r m j = .critical
  · obtain ⟨j,hj⟩ := held
    obtain ⟨v,hv,t,he⟩ := returns m j hj
    have after : s ≤ v+1 := by omega
    obtain ⟨l,hl,grant⟩ := sol.entryProgress U P classes r fair (v+1)
      ⟨i,stays _ after⟩ (clear_after_release sol fair.1 he)
    exact ⟨l,by omega,grant⟩
  · exact sol.entryProgress U P classes r fair m ⟨i,stays m hm⟩ (fun j h => held ⟨j,h⟩)
```

#### trying_service_of_bounded_bypass

Assume i never gets its grant. From its first controlled step, each peer contributes at most k grant positions, and i contributes none. Their union is finite. Global progress yields a grant beyond its upper bound.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L121)

```lean
/-- The peer grant sets are finite, hence their union over the finite
population has an upper bound. A later actual grant contradicts that bound. -/
theorem trying_service_of_bounded_bypass (sol : Solves A) (classes : ProcessTasks P)
    {k} (bound : BoundedBypass A U k) (fair : r.IsFairExecution P)
    (returns : HoldersReturn r) : IndividualService r .grant := by
  intro s i waiting
  by_contra denied
  have never (l) (hl : s ≤ l) (grant : ReplyAt r l i .grant) := denied ⟨l,hl,grant⟩
  have stays := fun m hm => trying_persists sol fair.1 waiting never (l := m) hm
  obtain ⟨v,hv,step,_⟩ := eventually_trying_step sol classes fair stays
  have finite (j : Fin n) : (bypasses r v i j).Finite := by
    by_cases eq : j = i
    · subst j
      apply Set.finite_empty.subset
      intro l hl
      exact (never l (hv.trans hl.1.le) hl.2.2).elim
    · exact Set.finite_of_encard_le_coe (bound r fair.1 v i step j eq)
  obtain ⟨last,upper⟩ := (Set.finite_iUnion finite).bddAbove
  obtain ⟨l,hl,j,t,he⟩ := grants_during_persistent_try sol classes fair returns stays
    (max last v + 1) (by omega)
  have hit : l ∈ bypasses r v i j := ⟨by omega, fun m hm _ => stays m (by omega), t, he⟩
  have := upper (Set.mem_iUnion.mpr ⟨j,hit⟩)
  omega
```

#### LockoutFree

On each fair execution every exiting user finishes. On that same execution, if holders return, every trying user enters.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L39)

```lean
def LockoutFree (P : TaskPartition (closed A U)) : Prop :=
  ∀ r, r.IsFairExecution P →
    (HoldersReturn r → IndividualService r .grant) ∧ IndividualService r .done
```

#### theorem_10_8

Combine the proved trying service under returning holders with the assumed individual exit service. Both conclusions concern the same machine, users and fair execution.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L145)

```lean
/-- Theorem 10.8 for a fixed composition. Exit service has no condition on
holders. The bound applies to all executions, including unfair prefixes. -/
theorem theorem_10_8 (sol : Solves A) (classes : ProcessTasks P) {k : Nat}
    (bound : BoundedBypass A U k)
    (exitService : ∀ r, r.IsFairExecution P → IndividualService r .done) : LockoutFree P := by
  intro r fair
  exact ⟨trying_service_of_bounded_bypass sol classes bound fair, exitService r fair⟩
```

<a id="individual-time-bounds"></a>

## §10.4 · Theorem 10.9 · How can a time bound serve a user on an untimed execution?

Fix the order of events and choose their times. Trace a single grant from the input that requested it, then follow the exit argument on a run where a holder keeps the resource.

#### FirstFrom

Search from boundary s, including event s. The witness at j rules out matches at all earlier indices from s through j−1, even if timestamps tie.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L20)

```lean
/-- The first actual event satisfying an observation at or after boundary s. -/
def FirstFrom (p : Nat → Prop) (s j : Nat) : Prop :=
  s ≤ j ∧ p j ∧ ∀ k, s ≤ k → k < j → ¬ p k
```

#### ProcessTiming

Each boundary in T or E starts a wait of at most ℓ for an output, local computation or access by that process. Monotonicity gives the same bound for its first such step.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L24)

```lean
/-- At every boundary in T or E the next controlled step of that process is
due within ℓ, including the gap up to the step. The Chapter 8 clock supplies
the origin, order and divergence. User tasks have no deadline. -/
def ProcessTiming (P : TaskPartition (closed A U)) (r : Path (Config U) (Label M))
    (time : Nat → ℝ≥0) (ℓ : Duration) : Prop :=
  r.Admissible P (fun _ => none) time ∧ ∀ s i, Active (At r s i) →
    ∃ j ≥ s, r.EventAt (Owned i) j ∧ time (j+1) ≤ time s + ℓ.val
```

#### TimedReturns

A grant at g starts the clock at boundary g+1. The same user’s first release at j must occur by time(g+1) + c.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L32)

```lean
/-- From a grant's timestamp to the timestamp of this user's first subsequent release. -/
def TimedReturns (r : Path (Config U) (Label M)) (time : Nat → ℝ≥0) (c : Duration) : Prop :=
  ∀ g i, ReplyAt r g i .grant → ∃ j, FirstFrom (fun k => RequestAt r k i .release) (g+1) j ∧
    time (j+1) ≤ time (g+1) + c.val
```

#### TimedService

Each tryEntry or release selects its own user and the first subsequent grant or done for that user. Both timestamps are taken after the corresponding event.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L37)

```lean
/-- Measure a single episode from its entering input to its matching output.
Event k has timestamp time (k+1), including when timestamps tie. -/
def TimedService (r : Path (Config U) (Label M)) (time : Nat → ℝ≥0) (b : Reply) (B : ℝ≥0) : Prop :=
  ∀ k i, RequestAt r k i b.request → ∃ j, FirstFrom (fun l => ReplyAt r l i b) (k+1) j ∧
    time (j+1) ≤ time (k+1) + B
```

#### TryingTimeBound

For fixed positive ℓ and c, one finite bound covers each individual request on every fair execution and every clock satisfying both assumptions.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L43)

```lean
def TryingTimeBound (P : TaskPartition (closed A U)) (ℓ c : Duration) (B : ℝ≥0) : Prop :=
  ∀ r, r.IsFairExecution P → ∀ time, ProcessTiming P r time ℓ → TimedReturns r time c →
    TimedService r time .grant B
```

#### ExitTimeBound

Once a user releases, its done is due within the exit bound on every clock with timely process steps. Another user may keep the resource forever.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L47)

```lean
def ExitTimeBound (P : TaskPartition (closed A U)) (ℓ : Duration) (B : ℝ≥0) : Prop :=
  ∀ r, r.IsFairExecution P → ∀ time, ProcessTiming P r time ℓ → TimedService r time .done B
```

#### eventually_active_step

Until the process acts, peers and private user events preserve its active region. Lemma 10.1 enables its task at every such boundary, so weak fairness gives an occurrence at a finite index.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L93)

```lean
theorem eventually_active_step (sol : Solves A) (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) {s i} (active : Active (At r s i)) :
    ∃ j ≥ s, r.EventAt (Owned i) j :=
  eventually_active_step_of_enabled (fun k _ => enabled_of_active sol (reachable_at fair.1 k))
    classes fair active
```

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

#### fair_process_clock

For each start, take the latest post-event boundary needed by the finite population. Count epochs in ticks small enough that two fit in both ℓ and c. The process clock also exists for a user who never releases.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L135)

```lean
theorem fair_process_clock (sol : Solves A) (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) (ℓ c tick : Duration)
    (stepFits : tick.val + tick.val ≤ ℓ.val) (returnFits : tick.val + tick.val ≤ c.val) :
    ∃ time, ProcessTiming P r time ℓ ∧ (HoldersReturn r → TimedReturns r time c) :=
  fair_process_clock_of_service (fun _ _ => eventually_active_step sol classes fair)
    fair.1 ℓ c tick stepFits returnFits
```

#### pending_request

Users start in R. Going backwards from a boundary in T or E gives the tryEntry or release that began this episode and excludes every matching reply up to that boundary.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L167)

```lean
/-- Trace a pending boundary back to its entering input. No matching reply
intervened, including on a finite word padded with its terminal state. -/
theorem pending_request (run : r.IsExecution (closed A U)) {s i b}
    (pending : At r s i = Reply.source b) :
    ∃ k < s, RequestAt r k i b.request ∧ ∀ j, k < j → j < s → ¬ ReplyAt r j i b := by
  induction s with
  | zero =>
    have bad := (U.remainder (run.1.2 i)).symm.trans pending
    cases b <;> cases bad
  | succ s ih =>
    rcases request_or_same run pending with entered | prior
    · exact ⟨s,by omega,entered,fun _ lo hi => by omega⟩
    · obtain ⟨k,ks,entered,openWait⟩ := ih prior
      refine ⟨k,by omega,entered,?_⟩
      intro j lo hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with earlier | rfl
      · exact openWait j lo earlier
      · rintro ⟨t,he⟩
        have dst := U.receives (run.2 j _ t he).2.1
        simp only [At,Path.poststate he] at pending
        have bad := dst.symm.trans pending
        cases b <;> cases bad
```

#### individual_service_of_timed

Recover the entering input for the pending boundary. The timed guarantee supplies its reply, and the absence of earlier service puts that reply at or beyond the boundary.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L190)

```lean
theorem individual_service_of_timed (run : r.IsExecution (closed A U)) {time b B}
    (served : TimedService r time b B) : IndividualService r b := by
  intro s i pending
  obtain ⟨k,_,entry,waiting⟩ := pending_request run pending
  obtain ⟨j,⟨lo,reply,_⟩,_⟩ := served k i entry
  exact ⟨j,le_of_not_gt (fun early => waiting j lo early reply),reply⟩
```

#### theorem_10_9

Fix the fair execution first. For trying, returning holders make the grant-to-release assumption true on its constructed clock. For exit, apply the bound as soon as the process clock is available. Both conclusions identify an event of this execution.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L216)

```lean
/-- Theorem 10.9. The two service bounds may use different positive process
delays. Exit service applies even on an execution with a permanent holder. -/
theorem theorem_10_9 (sol : Solves A) (classes : ProcessTasks P) {ℓ₁ ℓ₂ c : Duration} {T E : ℝ≥0}
    (trying : TryingTimeBound P ℓ₁ c T) (exiting : ExitTimeBound P ℓ₂ E) : LockoutFree P :=
  lockoutFree_of_time_bounds (fun _ fair _ _ => eventually_active_step sol classes fair)
    trying exiting
```

<a id="peterson-two-process"></a>

## §10.5.1 · Theorem 10.13 · Peterson2P · Why can the other process pass at most twice?

Follow the turn writes across three putative peer grants. Between the second and third grants, the peer must raise its flag and set turn again.

#### machine

The flag write, turn write, peer-flag read and turn read are distinct transitions. Only the process owning a flag can write it.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonMachine.lean#L78)

```lean
def machine : Machine signature where
  procStart _ p := p = .rem
  varStart x := match x with | .turn => fun _ => True | .flag _ => fun f => f = false
  userStart _ u := u = .remainder
  procInit _ := ⟨_,rfl⟩
  varInit x := by cases x with
    | turn => exact ⟨(0 : Id),trivial⟩
    | flag _ => exact ⟨_,rfl⟩
  userInit _ := ⟨_,rfl⟩
  port := portRule
  localStep a := nomatch a
  ready a p := p = Access.source a
  outcome a _ v q w := (q,w) = Access.result a v
  accessTotal _ _ _ _ := ⟨_,_,rfl⟩
  userPort := fun {i d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_,rfl⟩
  userInput _ _ := ⟨_,rfl⟩
```

#### reachable_mutex

The turn invariant applied in both directions would require the shared register to differ from both of its possible values.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonFair.lean#L71)

```lean
theorem reachable_mutex {s : Config U} (reach : Reachable machine U s) {i j}
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  by_contra ne
  have pc (a) (h : regionAt U s a = .critical) : s.1.proc a = PC.critical := by
    rw [((prefix_invariant reach).1 a).2] at h
    cases hp : s.1.proc a <;> simp_all [PC.region]
    rfl
  have diff (a b : Id) (hab : b ≠ a) (ha : s.1.proc a = PC.critical)
      (hb : s.1.proc b = PC.critical) : s.1.heap Register.turn ≠ a :=
    assertion_10_5_2 reach a (by rw [ha]; rfl) (by rw [← eq_peer hab,hb]; rfl)
  exact diff j i ne (pc j hj) (pc i hi) ((eq_peer (diff i j (Ne.symm ne) (pc i hi) (pc j hj))).trans
    (eq_peer (Ne.symm ne)).symm)
```

#### entry_progress

If progress stops, the rank eventually stays constant. A process that can reduce it stays eligible until weak fairness supplies an instruction, which contradicts the constant rank.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonProgress.lean#L103)

```lean
theorem entry_progress (classes : ProcessTasks P) (fair : r.IsFairExecution P) {k}
    (someTry : ∃ i, At r k i = .trying) (empty : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  obtain ⟨i,trying⟩ := someTry
  by_contra! never
  have pending (l) (hl : k ≤ l) : (now r l i).own.region = .trying ∧
      (now r l i).other ≠ .critical := by
    induction hl with
    | refl =>
      refine ⟨(region_now fair.1 k i).symm.trans trying,fun hp => empty (peer i) ?_⟩
      rw [region_now fair.1]; change (now r k i).other.region = _; rw [hp]; rfl
    | @step m hm ih =>
      rcases clock_step fair.1 m i with same | act | other
      · rwa [same]
      · rw [act.post]
        refine ⟨?_,ih.2⟩
        have advance (v : View) : v.own.region = .trying → v.own ≠ .leaveTry →
            v.advance.own.region = .trying := by
          obtain ⟨p,q,b⟩ := v
          cases p <;> cases b <;> cases h : q.flag <;> simp [View.advance,PC.region,h]
        exact advance _ ih.1 (no_grant_pc (never m hm) act)
      · rw [other.peer_post]
        refine ⟨ih.1,?_⟩
        have clear (v : View) : v.own ≠ .leaveTry → v.advance.own ≠ .critical := by
          obtain ⟨p,q,b⟩ := v
          cases p <;> cases b <;> cases h : q.flag <;> simp [View.advance,h]
        exact clear _ (no_grant_pc (never m hm) other)
  obtain ⟨value,b,stable⟩ := Dijkstra.rank_constant (fun l => rank (now r l i))
    ⟨k,fun l hl => nonincreasing fair.1 (never l hl) i⟩
  let start := max k b
  have ks : k ≤ start := le_max_left ..
  have bs : b ≤ start := le_max_right ..
  have chooseActor : ∃ j, eligible (now r start j) ∧ ∀ l ≥ start, rank (now r l j) = value := by
    rcases contender _ (pending start ks).1 (pending start ks).2 with own | peerOn
    · exact ⟨i,own,fun l hl => stable l (bs.trans hl)⟩
    · exact ⟨peer i,by simpa only [now,view_peer] using peerOn,fun l hl => by
        rw [now,view_peer,rank_swap]; exact stable l (bs.trans hl)⟩
  obtain ⟨j,on,fixed⟩ := chooseActor
  have always (l) (hl : start ≤ l) : eligible (now r l j) := by
    induction hl with
    | refl => exact on
    | @step m hm ih =>
      have eq := (fixed (m+1) (Nat.le_succ_of_le hm)).trans (fixed m hm).symm
      rcases clock_step fair.1 m j with same | act | other
      · rwa [same]
      · rw [act.post] at eq
        have off := ((rank_instruction _ (no_grant_pc (never m (ks.trans hm)) act)).2 eq).1
        simp [off] at ih
      · have facts := (rank_instruction _ (no_grant_pc (never m (ks.trans hm)) other)).2
        simp only [now,view_peer] at facts
        rw [other.peer_post,rank_swap,← rank_swap (now r m j)] at eq
        rw [other.peer_post,(facts eq).2,View.swap_swap]
        exact ih
  obtain ⟨l,hl,act⟩ := scheduled classes fair (fun l hl => eligible_active _ (always l hl))
  have eq := (fixed (l+1) (Nat.le_succ_of_le hl)).trans (fixed l hl).symm
  rw [act.post] at eq
  have off := ((rank_instruction _ (no_grant_pc (never l (ks.trans hl)) act)).2 eq).1
  exact Bool.noConfusion ((always l hl).symm.trans off)
```

#### lemma_10_12

After the waiter's first controlled trying step, a potential starts at most two, cannot increase while it waits, and drops at each peer grant.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonTheorem.lean#L86)

```lean
/-- The remaining counts at grant positions inject into {1,2}, even on an
infinite unfair execution. The count is never replenished at peer reset. -/
theorem lemma_10_12 (U : Collection signature) : BoundedBypass machine U 2 := by
  intro r run s i first j ne
  -- Orient the interval toward i, so every bypass is by its unique peer.
  rw [eq_peer ne]
  let grants := bypasses r s i (peer i)
  let count := fun l => remaining (now r l i)
  have maps : Set.MapsTo count grants ({1,2} : Set Nat) := by
    intro l hit
    obtain ⟨t,he⟩ := hit.2.2
    have pc : (now r l i).other = .leaveTry := (run.2 _ _ _ he).1.1.1.1
    have pos := peer_grant_spends _ pc
    have bound := remaining_le_two (now r l i)
    change remaining (now r l i) = 1 ∨ remaining (now r l i) = 2
    omega
  have inj : Set.InjOn count grants := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt | same | gt
    · exact ((bypass_decreases run first lt ha hb).ne eq.symm).elim
    · exact same
    · exact ((bypass_decreases run first gt hb ha).ne eq).elim
  simpa [Set.encard_pair (by decide : (1 : Nat) ≠ 2)] using
    Set.encard_le_encard_of_injOn maps inj
```

#### individual_exit

An exiting process can always reset its flag and send the remainder reply in at most two of its own controlled steps.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonProgress.lean#L28)

```lean
theorem individual_exit (classes : ProcessTasks P) (fair : r.IsFairExecution P) :
    IndividualService r .done := by
  intro k i waiting
  rw [region_now fair.1] at waiting
  have finish (l) (le : k ≤ l) (hp : (now r l i).own = .leaveExit) :
      ∃ m ≥ k, ReplyAt r m i .done := by
    obtain ⟨m,hm,p,act⟩ := eventually_at_location classes fair l i _ hp (Or.inr rfl)
    exact ⟨m,le.trans hm,act.done p⟩
  have exits (p : PC) : p.region = .exit → p = .reset ∨ p = .leaveExit := by cases p <;> decide
  rcases exits _ waiting with reset | leaveExit
  · obtain ⟨l,hl,p,act⟩ := eventually_at_location classes fair k i _ reset (Or.inr rfl)
    exact finish (l+1) (by omega) (by rw [act.post]; simp [View.advance,p])
  · exact finish k le_rfl leaveExit
```

#### theorem_10_13

Theorem 10.13 combines the cycle and safety proof, global progress, and individual service. The timed bound in Theorem 10.14 has separate assumptions.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonTheorem.lean#L111)

```lean
/-- Mutual exclusion for arbitrary well-formed users, and lockout freedom
for the cyclic users with the canonical per-process task partition. -/
theorem theorem_10_13 : Solves machine ∧ LockoutFree (tasks machine cyclicUsers) :=
  ⟨solves, theorem_10_8 solves (tasks_process machine cyclicUsers) (lemma_10_12 cyclicUsers)
    (fun _ fair => individual_exit (tasks_process machine cyclicUsers) fair)⟩
```

<a id="peterson-two-process-timing"></a>

## §10.5.1 · Theorem 10.14 · Peterson2P trying time · Why does the bound include only one critical residence?

Start at a user’s trying request and follow the same user until its first grant. After the process writes turn, a later peer write leaves turn favorable throughout the rest of that trying episode.

#### ProcessTiming

Each boundary in T or E starts a wait of at most ℓ for an output, local computation or access by that process. Monotonicity gives the same bound for its first such step.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L24)

```lean
/-- At every boundary in T or E the next controlled step of that process is
due within ℓ, including the gap up to the step. The Chapter 8 clock supplies
the origin, order and divergence. User tasks have no deadline. -/
def ProcessTiming (P : TaskPartition (closed A U)) (r : Path (Config U) (Label M))
    (time : Nat → ℝ≥0) (ℓ : Duration) : Prop :=
  r.Admissible P (fun _ => none) time ∧ ∀ s i, Active (At r s i) →
    ∃ j ≥ s, r.EventAt (Owned i) j ∧ time (j+1) ≤ time s + ℓ.val
```

#### waitRank

Unfavorable turn can require waiting for the peer to finish an entry already under way. Favorable turn persists until the waiter passes, so only the waiter's remaining reads and grant are counted.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L15)

```lean
/-- While polling with unfavorable turn, count down the peer's outstanding
entry, residence and reset. With flag clear, the waiter needs at most two
reads. If the peer raises its flag between them, its turn write is due.
With favorable turn, only the waiter's own reads and grant remain. -/
private def waitRank (v : View) : Nat :=
  match v.own with
  | .setFlag => 13
  | .setTurn => 12
  | .checkFlag | .checkTurn =>
    if !v.mine then (if v.own = .checkFlag then 3 else 2)
    else match v.other with
      | .checkFlag => 11
      | .checkTurn => 10
      | .leaveTry => 9
      | .critical => 8
      | .reset => 7
      | .rem | .leaveExit | .setFlag => if v.own = .checkTurn then 6 else 5
      | .setTurn => 4
  | .leaveTry => 1
  | _ => 0
```

#### release_due

Find the grant that began this residence in the prefix. Use the same holder’s first subsequent release and monotonicity of time to bound the remainder.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L95)

```lean
private theorem release_due (run : r.IsExecution (closed machine U))
    (steps : ProcessTiming P r time ℓ) (returns : TimedReturns r time c) {s i}
    (held : (now r s i).own = .critical) :
    ∃ j ≥ s, InstructionAt r j i ∧ time (j+1) ≤ time s + c.val := by
  obtain ⟨g,gs,grant,stay⟩ := current_grant run held
  obtain ⟨j,⟨after,rel,_⟩,due⟩ := returns g i grant
  exact ⟨j,le_of_not_gt (fun early => stay j after early rel),input_instruction run rel,
    due.trans (add_le_add_left (steps.1.mono gs) _)⟩
```

#### budget_drop

Crossing rank 8 spends the one residence allowance. Each other selected phase can spend one process-step deadline.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L174)

```lean
private theorem budget_drop {m n : Nat} (lt : m < n) (ℓ c : Duration) :
    allowance n ℓ c + budget m ℓ c ≤ budget n ℓ c := by
  have mul : (m : ℝ≥0) * ℓ.val + ℓ.val ≤ n * ℓ.val := by
    have le : ((m+1 : Nat) : ℝ≥0) ≤ n := by exact_mod_cast lt
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using
      mul_le_mul_of_nonneg_right le (zero_le : 0 ≤ ℓ.val)
  by_cases critical : n = 8
  · subst n
    have low : ¬ 8 ≤ m := by omega
    simp only [allowance,budget,low,zero_add,le_refl,↓reduceIte]
    exact add_le_add_right ((le_add_of_nonneg_right (zero_le : 0 ≤ ℓ.val)).trans mul) _
  · have residence : (if 8 ≤ m then c.val else 0) ≤ (if 8 ≤ n then c.val else 0) := by
      split_ifs <;> first | exact le_rfl | exact zero_le | omega
    simp only [allowance,critical,ite_false,budget]
    rw [add_left_comm,add_comm ℓ.val]
    exact add_le_add residence mul
```

#### theorem_10_14

Under the process-step and first-release deadlines, the same requesting user receives its first grant by c + 13ℓ. Events are timed at their post-step boundaries.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L232)

```lean
/-- Theorem 10.14 for Peterson's two-process algorithm with cyclic users. -/
theorem theorem_10_14 (ℓ c : Duration) :
    TryingTimeBound (tasks machine cyclicUsers) ℓ c (c.val + 13 * ℓ.val) :=
  peterson_trying_time ℓ c
```

<a id="peterson-n-process"></a>

## §10.5.2 · Lemma 10.15 · PetersonNP mutual exclusion · Why can only one process win the last level?

Each level has its own turn register. Processes read peers’ flags one at a time and can retain earlier observations while other processes move.

#### machine

A process writes its own flag, then writes the level’s turn. A blocking flag read discards the scan and moves to a separate turn read.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPMachine.lean#L174)

```lean
def machine (m : Nat) : Machine (signature m) where
  procStart _ p := p = (PC.rem : PC m).encode
  varStart x := match x with | .turn _ => fun _ => True | .flag _ => fun f => f = (0 : Fin (m+2))
  userStart _ u := u = .remainder
  procInit _ := ⟨_, rfl⟩
  varInit x := by cases x with
    | turn => exact ⟨(0 : Id m), trivial⟩
    | flag => exact ⟨_, rfl⟩
  userInit _ := ⟨_, rfl⟩
  port := portRule
  localStep a := nomatch a
  ready a p := Access.ready a p.pc
  outcome a p v q w := (q,w) = Access.perform a p v
  accessTotal _ _ _ _ := ⟨_,_,rfl⟩
  userPort := fun {i d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_, rfl⟩
  userInput _ _ := ⟨_, rfl⟩
```

#### assertion_10_5_3

If a process checking flags has already recorded another current competitor, it no longer owns the turn. A winner sharing the level with another competitor also cannot own the turn.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L74)

```lean
/-- The two turn inequalities for a scanner and a winner, respectively. -/
theorem assertion_10_5_3 (reach : Reachable (machine m) U s) (k : Level m) :
    (∀ i j S, localPC s i = .checkFlag k S → j ∈ S → j ≠ i → Competitor s k j →
      turns s k ≠ i) ∧
    (∀ i j, Winner s k i → j ≠ i → Competitor s k j → turns s k ≠ i) :=
  ⟨fun _ _ _ => saved_competitor_turn reach, fun _ _ => winner_competitor_turn reach⟩
```

#### assertion_10_5_4

At a level with any competitors, the turn names a competitor.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L89)

```lean
theorem assertion_10_5_4 (reach : Reachable (machine m) U s) (k : Level m) :
    (∃ i, Competitor s k i) → Competitor s k (turns s k) :=
  fun ⟨_,h⟩ => competitor_turn reach h
```

#### assertion_10_5_5

Competitors at the next level come from the previous level’s winners. If a new level has competitors, its turn owner cannot be a winner when another competitor is present. The number of winners is at most n − k at level k.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L131)

```lean
/-- Assertion 10.5.5. At printed level k+1 at most n−(k+1) processes win. -/
theorem assertion_10_5_5 (reach : Reachable (machine m) U s) (k : Level m) :
    (winners s k).card ≤ (m+2) - (k.val+1) := by
  obtain ⟨r,hr⟩ := k
  induction r with
  | zero =>
    -- At the first level all n identities are candidates. If all won,
    -- even the identity stored in turn would be a winner with a peer.
    have h := one_fewer reach (0 : Level m) Finset.univ (fun i _ => Finset.mem_univ i)
      (capacity := m+2) (by omega) (by simp)
    change (winners s 0).card ≤ (m+2)-1
    omega
  | succ r ih =>
    let prev : Level m := ⟨r,by omega⟩
    let next : Level m := ⟨r+1,hr⟩
    have below : prev < next := Nat.lt_succ_self r
    have limit : (winners s prev).card ≤ (m+2)-(r+1) := ih prev.isLt
    have h := one_fewer reach next (winners s prev)
      (fun _ comp => mem_winners.mpr (competitor_won_below below comp)) (by omega) limit
    change (winners s next).card ≤ (m+2)-(r+1+1)
    omega
```

#### lemma_10_15

A user in the critical region corresponds to a winner at the last level. Its winner bound is one.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L153)

```lean
/-- Lemma 10.15. At each reachable boundary of any cyclic user
composition, two users in their critical regions have the same identity. -/
theorem lemma_10_15 (reach : Reachable (machine m) U s) (i j : Id m)
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  let last := Fin.last m
  have critical {a} (h : regionAt U s a = .critical) : a ∈ winners s last := by
    have reg := ((reachable_invariant reach).aligned a).2.1.symm.trans h
    have pc : localPC s a = .critical := by
      cases hp : localPC s a <;> simp_all [PC.region]
    exact mem_winners.mpr (by simp [Winner,view,pc,status])
  have bound := assertion_10_5_5 reach last
  have small : (winners s last).card ≤ 1 := by simpa [last] using bound
  exact Finset.card_le_one_iff.mp small (critical hi) (critical hj)
```

<a id="peterson-n-process-timing"></a>

## §10.5.2 · Theorem 10.16 · PetersonNP trying time · How long can one request wait?

Follow the same process from its request to its first grant in the split-register machine. The proof budgets the remaining levels and also covers a peer whose critical residence began before the request.

#### current_residence_deadline

Find the grant that began the current critical residence. Its first-release deadline still applies when that grant precedes the request.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L70)

```lean
/-- The prefix grant opening a current residence and its own first-return deadline. -/
theorem current_residence_deadline (run : r.IsExecution (closed (machine m) U))
    (returns : TimedReturns r time c) {s i}
    (held : localPC (r.stateAt s) i = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧ ∃ j ≥ s,
      FirstFrom (fun k => RequestAt r k i .release) (g+1) j ∧
      time (j+1) ≤ time (g+1) + c.val := by
  have reg := ((reachable_invariant (reachable_at run s)).aligned i).2.1
  obtain ⟨g,gs,hit,stay⟩ := current_grant run (reg.trans (congrArg PC.region held))
  obtain ⟨j,first,due⟩ := returns g i hit
  exact ⟨g,gs,hit,j,le_of_not_gt (fun lt => stay j first.1 lt first.2.1),first,due⟩
```

#### win_level

If turn changes away from the requester, a polling round suffices. While turn still names the requester, peers already competing can move on and clear their flags. A new blocking flag observed after those peers drain forces a turn write within one more deadline.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L455)

```lean
/-- Synchronize at the largest of the peers' concrete drain indices. A new
high flag after this index either lies in the set-turn gap or has already
overwritten turn. Both cases give the requester a favorable round. -/
private theorem win_level (H : Schedule P r time ℓ c) {s i q T}
    (wait : Poll q (pc r s i)) (higher : ServiceAbove r time (q.val+1) T) :
    Within time s (((RoundCost m ℓ + T + c.val + ℓ.val) + RoundCost m ℓ + ℓ.val) +
      RoundCost m ℓ) (WonAt r i q) := by
  classical
  let R := RoundCost m ℓ
  let D := R + T + c.val + ℓ.val
  let E := D + R + ℓ.val
  change Within time s (E+R) _
  by_contra no
  have poll {u} (su : s ≤ u) (due : time u ≤ time s + E) : Poll q (pc r u i) :=
    (polling_interval H wait su (fun b sb bu hit => no ⟨b,sb,hit,
      (H.steps.1.mono bu).trans (due.trans (by simp [← add_assoc]))⟩)).1
  have mine (u) (su : s ≤ u) (due : time u ≤ time s + E) : owner r u q = i := by
    by_contra other
    obtain ⟨v,uv,won,finish⟩ := favorable H (poll su due) other
    exact no ⟨v,su.trans uv,won,finish.trans (by rw [← add_assoc]; gcongr)⟩
  have dE : D ≤ E := by simp [E,add_assoc]
  have rD : R ≤ D := by simp [D,add_assoc]
  have peer (j : Id m) : Within time s D (fun u => j ≠ i → LowOrGap q (pc r u j)) := by
    by_cases eq : j = i
    · exact ⟨s,le_rfl,fun ne => (ne eq).elim,by simp⟩
    · obtain ⟨u,su,lo,due⟩ := drain_peer H eq higher (fun v sv early =>
        mine v sv (early.trans (add_le_add_right (rD.trans dE) _)))
      exact ⟨u,su,fun _ => lo,due⟩
  choose cut after cleared deadline using peer
  obtain ⟨a,_,last⟩ := Finset.exists_max_image Finset.univ cut ⟨i,Finset.mem_univ i⟩
  let b := cut a
  have sb : s ≤ b := after a
  have db : time b ≤ time s + D := deadline a
  obtain ⟨u,bu,won | ⟨v,bv,post,_,j,ne,high⟩,du⟩ :=
    clean_round H (poll sb (db.trans (add_le_add_right dE _)))
  · exact no ⟨u,sb.trans bu,won,du.trans (by
      change time b + R ≤ time s + (E+R); rw [← add_assoc]; gcongr; exact db.trans (by gcongr))⟩
  · have vu : v ≤ u := by omega
    have dv : time v ≤ time s + D + R :=
      (H.steps.1.mono vu).trans (du.trans (add_le_add_left db _))
    have gap := low_interval H ne (cleared j ne) ((last j (Finset.mem_univ j)).trans bv)
      (fun k lo hi => mine k ((after j).trans (by omega))
        ((H.steps.1.mono hi).trans (dv.trans (by simp [E,← add_assoc]))))
    have reg := ((reachable_invariant (reachable_at H.run v)).aligned j).1
    have pending := gap.resolve_left (fun small => (Nat.not_lt_of_ge small) (reg ▸ high))
    obtain ⟨w,vw,⟨_,other⟩,dw⟩ := claim_due H pending
    exact ne (other.symm.trans (mine w (sb.trans (bv.trans vw))
      (dw.trans (by change _ ≤ time s + (D+R+ℓ.val); simp only [← add_assoc]; gcongr))))
```

#### service

The grant after the final level costs at most ℓ. Each recurrence step budgets at most two next-level intervals, one critical residence and (3n + 10) process-step deadlines.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L537)

```lean
/-- Descend from the last grant instruction. The induction hypothesis is
uniform over all trying instructions at higher levels, so it applies to a
peer partway through a scan at the original request. -/
private theorem service (H : Schedule P r time ℓ c) (d k : Nat) (levels : d+k=m+1) :
    ServiceAbove r time k (budget m ℓ c d) := by
  induction d generalizing k with
  | zero =>
    intro s i h
    rcases h with leave | ⟨_,hi⟩
    · exact leave_due H leave
    · have := (pc r s i).level.isLt; omega
  | succ d ih =>
    intro s i atLeast
    have higher := ih (k+1) (by omega)
    by_cases up : Above (k+1) (pc r s i)
    · obtain ⟨u,su,hit,due⟩ := higher s i up
      exact ⟨u,su,hit,due.trans (add_le_add_right (budget_step ..) _)⟩
    · let q : Level m := ⟨k,by omega⟩
      obtain ⟨b,sb,wait,prep⟩ := prepare H (at_level (q := q) atLeast up)
      obtain ⟨w,bw,won,win⟩ := win_level H wait higher
      obtain ⟨u,wu,held,finish⟩ := higher w i (won ▸ advanced q)
      refine ⟨u,sb.trans (bw.trans wu),held,?_⟩
      let T := budget m ℓ c d
      change time u ≤ time s + (2*T+c.val+(3*N m+10)*ℓ.val)
      change time u ≤ time w + T at finish
      change time w ≤ time b + (((RoundCost m ℓ+T+c.val+ℓ.val)+RoundCost m ℓ+ℓ.val)+RoundCost m ℓ) at win
      have account := finish.trans (add_le_add_left (win.trans (add_le_add_left prep _)) T)
      apply account.trans
      unfold RoundCost
      exact le_of_eq (by ring)
```

#### theorem_10_16

Solve the recurrence, then select the earliest grant of the original requester by event index.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L590)

```lean
/-- Lynch §10.5.2, Theorem 10.16. With n = m+2 processes, every first grant
is due within 2^(n−1) c + 2^(n−1) (3n+11) ℓ of its own request. -/
theorem theorem_10_16 (ℓ c : Duration) :
    TryingTimeBound P ℓ c (2^(m+1) * (c.val + (3*(m+2 : ℝ≥0)+11)*ℓ.val)) := by
  classical
  intro r fair time steps returns k i entry
  obtain ⟨t,e⟩ := entry
  have trying : At r (k+1) i = .trying := by
    rw [At,Path.poststate e]
    exact (U.sends (fair.1.2 _ _ _ e).2.1).2
  have align (s) : At r s i = (pc r s i).region :=
    ((reachable_invariant (reachable_at fair.1 s)).aligned i).2.1
  have start : Above 0 (pc r (k+1) i) :=
    .inr ⟨(align _).symm.trans trying,Nat.zero_le _⟩
  obtain ⟨u,ku,held,due⟩ := service ⟨fair.1,steps,returns⟩ (m+1) 0 (by omega) (k+1) i start
  obtain ⟨g,kg,gu,out⟩ := grant_in_interval fair.1 ku (by rw [trying]; decide)
    ((align u).trans (congrArg PC.region held))
  have seen : ∃ j, k+1 ≤ j ∧ ReplyAt r j i .grant := ⟨g,kg,out⟩
  refine ⟨Nat.find seen,⟨(Nat.find_spec seen).1,(Nat.find_spec seen).2,
    fun j lo lt hit => Nat.find_min seen lt ⟨lo,hit⟩⟩,?_⟩
  have first := Nat.find_min' seen ⟨kg,out⟩
  apply (steps.1.mono (show Nat.find seen + 1 ≤ u by omega)).trans
  apply due.trans
  apply add_le_add_right _ _
  exact le_self_add.trans (budget_closed m (m+1) ℓ c).le
```

<a id="peterson-n-process-lockout"></a>

## §10.5.2 · Theorem 10.17 · PetersonNP lockout freedom · How do the time bounds give lockout freedom?

The same fair execution can be assigned a clock using the actual enabled process steps and release events. A releasing process writes its flag to zero and issues its own done output, each within one process-step delay. Entry uses the earlier trying bound and assumes that holders return.

#### active_iff_enabled

At each reachable boundary in trying or exit, the program counter admits an owned step. An active scan still has an unread peer.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPTheorem.lean#L10)

```lean
theorem active_iff_enabled {s : Config U} (reach : Reachable (machine m) U s) (i : Id m) :
    Active (regionAt U s i) ↔ Enabled (machine m) U s i := by
  have inv := reachable_invariant reach
  have scan := inv.scan i
  rw [enabled_iff_local, (inv.aligned i).2.1, (inv.aligned i).2.2]
  generalize localPC s i = p at *
  constructor
  · intro on
    cases p with
    | rem | critical => cases on <;> contradiction
    | setFlag k => exact ⟨.access _ .setFlag,k,rfl⟩
    | setTurn k => exact ⟨.access _ (.setTurn k),rfl⟩
    | checkTurn k => exact ⟨.access _ (.checkTurn k),rfl⟩
    | checkFlag k S =>
      have fresh : ∃ j, j ∉ S := by
        by_contra! full
        exact scan.2 (Finset.eq_univ_of_forall full)
      obtain ⟨j,unread⟩ := fresh
      exact ⟨.access _ (.checkFlag j),k,S,rfl,fun eq => unread (eq ▸ scan.1),unread⟩
    | leaveTry => exact ⟨.port .output .grant,_,rfl,rfl⟩
    | reset => exact ⟨.access _ .reset,rfl⟩
    | leaveExit => exact ⟨.port .output .done,_,rfl,rfl⟩
  · rintro ⟨op,ready⟩
    cases op with
    | internal a => exact nomatch a
    | user => exact ready.elim
    | port d b => cases d with
      | input => exact ready.elim
      | output =>
        cases b <;> obtain ⟨q,src,_⟩ := ready <;> cases p <;>
          first | exact .inl rfl | exact .inr rfl | cases src
    | access x a =>
      change a.ready p.encode.pc at ready
      rw [PC.decode_encode] at ready
      cases a with
      | setFlag => obtain ⟨k,rfl⟩ := ready; exact .inl rfl
      | checkFlag => obtain ⟨k,S,rfl,_⟩ := ready; exact .inl rfl
      | checkTurn | setTurn => subst p; exact .inl rfl
      | reset => subst p; exact .inr rfl
```

#### exit_time_bound

The first matching done occurs within two process-step delays after release, via a reset followed by the done output.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPTiming.lean#L678)

```lean
theorem exit_time_bound (ℓ : Duration) : ExitTimeBound P ℓ (2 * ℓ.val) := by
  intro r fair time steps k i rel
  obtain ⟨a,_,_,due,b,_,first,last⟩ := exit_steps fair.1 steps rel
  exact ⟨b,first,last.trans (by rw [two_mul,← add_assoc]; gcongr)⟩
```

#### lockoutFree_of_time_bounds

A clock constructed from that run and its eventual controlled steps lets the trying and exit bounds produce the corresponding individual service.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L197)

```lean
/-- The time-bound implication of Theorem 10.9 needs only fair service
of active process tasks to construct the clocks. -/
theorem lockoutFree_of_time_bounds
    (service : ∀ r : Path (Config U) (Label M), r.IsFairExecution P →
      ∀ s i, Active (At r s i) → ∃ j ≥ s, r.EventAt (Owned i) j) {ℓ₁ ℓ₂ c : Duration} {T E : ℝ≥0}
    (trying : TryingTimeBound P ℓ₁ c T) (exiting : ExitTimeBound P ℓ₂ E) : LockoutFree P := by
  intro r fair
  have assign (ℓ d : Duration) :=
    fair_process_clock_of_service (P := P) (service r fair) fair.1 ℓ d
      ⟨min ℓ.val d.val / 2,half_pos (lt_min ℓ.property d.property)⟩
      (by simpa only [add_halves] using min_le_left ℓ.val d.val)
      (by simpa only [add_halves] using min_le_right ℓ.val d.val)
  constructor
  · intro returns
    obtain ⟨time,steps,release⟩ := assign ℓ₁ c
    exact individual_service_of_timed fair.1 (trying r fair time steps (release returns))
  · obtain ⟨time,steps,_⟩ := assign ℓ₂ ℓ₂
    exact individual_service_of_timed fair.1 (exiting r fair time steps)
```

#### entry_progress

If all current holders return, any later permanent holder would already witness a later grant. In the absence of a later grant, individual trying service applies.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPTheorem.lean#L102)

```lean
/-- Entry progress needs only the holders at the specified boundary to
return. A later permanent holder would itself witness a later grant. -/
theorem entry_progress (classes : ProcessTasks P) (fair : r.IsFairExecution P) (k)
    (waiting : ∃ i, At r k i = .trying)
    (returns : ∀ i, At r k i = .critical → ∃ j ≥ k, RequestAt r j i .release) :
    ∃ j ≥ k, Emits r j .grant := by
  by_contra never
  obtain ⟨i,wait⟩ := waiting
  obtain ⟨j,kj,out⟩ := (lockout_free classes r fair).1
    (holders_return_of_no_grant fair.1 k returns never) k i wait
  exact never ⟨j,kj,i,out⟩
```

#### theorem_10_17

Combine reachable exclusion and well-formedness with global progress and separate individual entry and exit service claims.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPTheorem.lean#L125)

```lean
/-- PetersonNP solves the mutual exclusion problem and is lockout-free. -/
theorem theorem_10_17 (m : Nat) : Solves (machine m) ∧
    ∀ (U : Collection (signature m)) (P : TaskPartition (closed (machine m) U)),
      ProcessTasks P → LockoutFree P :=
  ⟨solves m,fun _ _ => lockout_free⟩
```

<a id="tournament-mutual-exclusion"></a>

## §10.5.3 · Lemma 10.18 · Tournament mutual exclusion · Why two processes cannot win at the root

Start with one node and distinguish the two sources of a second winner. Two contenders from the same child would already violate uniqueness there. Contenders from opposite children are constrained by the last turn write and by which flags have already been read.

#### machine

Flag publication, the turn write, and each read are separate steps. A node’s turn can start in either role.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentMachine.lean#L167)

```lean
def machine (h : Nat) : Machine (signature h) where
  procStart _ p := p = .rem
  varStart x := match x with | .turn _ => fun _ => True | .flag _ => fun f => f = (0 : Fin (h+1))
  userStart _ u := u = .remainder
  procInit _ := ⟨_, rfl⟩
  varInit x := by cases x with
    | turn => exact ⟨(0 : Fin 2), trivial⟩
    | flag => exact ⟨_, rfl⟩
  userInit _ := ⟨_, rfl⟩
  port := portRule
  localStep a := nomatch a
  ready := Access.ready
  outcome a p v q w := (q,w) = a.result p v
  accessTotal _ _ _ _ := ⟨_,_,rfl⟩
  userPort := fun {i d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_, rfl⟩
  userInput _ _ := ⟨_, rfl⟩
```

#### turn_access_iff

A leaf can read or write a turn register exactly when the node is one of its ancestors.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentMachine.lean#L208)

```lean
/-- The register alphabet grants both turn operations exactly to leaves
under the addressed prefix. Readiness selects the current instruction. -/
theorem turn_access_iff (i : Leaf h) (x : Node h) (write : Bool) :
    (∃ a : Access i (.turn x), a.writes = write) ↔ comp i x.level = x := by
  constructor
  · rintro ⟨a,_⟩; cases a <;> rfl
  · intro addr
    generalize hk : x.level = k at addr
    subst x
    cases write
    · exact ⟨.readTurn k,rfl⟩
    · exact ⟨.setTurn k,rfl⟩
```

#### simulate_step

A legal register or user action determines one process’s move and preserves the other local states.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentSteps.lean#L90)

```lean
theorem simulate_step {s t : Config U} {i op} (inv : Aligned s)
    (st : (closed (machine h) U).step s ⟨i,op⟩ t) :
    Move i (turns s) (flags s) (localPC s i) (localPC t i) (turns t) ∧ Aligned t := by
  obtain ⟨⟨effect,frame⟩,user,others⟩ := st
  have align (own : flags t i = (localPC t i).flag)
      (region : regionAt U t i = (localPC t i).region)
      (rest : ∀ j, j ≠ i → flags t j = flags s j) : Aligned t := by
    intro j
    by_cases eq : j = i
    · exact eq ▸ ⟨own,region⟩
    · rw [show localPC t j = localPC s j from frame j eq]
      exact ⟨(rest j eq).trans (inv j).1,(congrArg U.region (others j eq)).trans (inv j).2⟩
  cases op with
  | internal a => exact nomatch a
  | access x a =>
    obtain ⟨ready,out,away⟩ := effect
    obtain ⟨mv,own,reg,rest⟩ := access_move a (inv i).1 ready out away
    exact ⟨mv,align own ((congrArg U.region user).trans ((inv i).2.trans reg.symm)) rest⟩
  | user a =>
    obtain ⟨pc,heap⟩ := effect
    change localPC t i = localPC s i at pc
    have tr : turns t = turns s := funext fun n => congrFun heap (.turn n)
    exact ⟨by rw [pc,tr]; exact .idle _,align (by rw [pc]; exact (congrFun heap _).trans (inv i).1)
      (by rw [pc]; exact (U.silent user).trans (inv i).2) (fun j _ => congrFun heap _)⟩
  | port d b =>
    obtain ⟨pc,heap⟩ := effect
    have lift {p q} (src : localPC s i = p) (dst : localPC t i = q)
        (mv : Move i (turns s) (flags s) p q (turns s))
        (keep : q.flag = p.flag) (reg : regionAt U t i = q.region) :
        Move i (turns s) (flags s) (localPC s i) (localPC t i) (turns t) ∧ Aligned t := by
      have tr : turns t = turns s := funext fun n => congrFun heap (.turn n)
      exact ⟨src ▸ dst ▸ tr ▸ mv,align (by rw [dst,keep,← src]; exact (congrFun heap _).trans (inv i).1)
        (dst ▸ reg) (fun j _ => congrFun heap _)⟩
    cases d with
    | input =>
      obtain ⟨src,dst⟩ := U.sends user
      have region := (inv i).2.symm.trans src
      change Request at b
      cases b with
      | tryEntry =>
        have p : localPC s i = .rem := by cases hp : localPC s i <;> simp_all [Request.source,PC.region]
        exact lift p pc .request (Fin.ext (next_flag (Nat.zero_le h))) (by rw [next_region]; exact dst)
      | release =>
        have p : localPC s i = .critical := by cases hp : localPC s i <;> simp_all [Request.source,PC.region]
        exact lift p pc .release rfl dst
    | output =>
      have dst := U.receives user
      change Reply at b
      cases b with
      | grant => exact lift pc.1 pc.2 .grant rfl dst
      | done => exact lift pc.1 pc.2 .done rfl dst
```

#### project_move

Project a move onto the chosen level, retaining the observable turn update and relevant scan history.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentLevels.lean#L107)

```lean
theorem project_move {i : Leaf h} {o u f p q} (mv : Move i o f p q u) (k : Level h)
    (pcs : Leaf h → PC h) (flagOK : ∀ j, f j = (pcs j).flag) :
    Projected i k (fun j => status k (pcs j)) (fun j => o (comp j k))
      (status k p) (status k q) (fun j => u (comp j k)) := by
  cases mv with
  | idle | grant | release | done => exact unchanged _
  | reset => exact .localMove (fun a => a.elim) fun _ _ _ _ a => a.elim
  | request => rw [status_next k (Nat.zero_le h)]; simp only [Nat.not_lt_zero,ite_false]; exact unchanged _
  | publish l =>
    by_cases eq : k = l
    · subst l; simp only [status,focus_self,Phase.status]
      exact .localMove (fun a => a.elim) fun _ _ _ _ a => a.elim
    · simp only [status]; rw [focus_other eq Phase.setFlag.status Phase.setTurn.status]; exact unchanged _
  | claim l =>
    by_cases eq : k = l
    · subst l
      simp only [status,Phase.status,focus_self,Function.update_apply]
      exact .claim
    · have diff j : comp j k ≠ comp i l := fun bad => eq (congrArg Node.level bad)
      simp only [status,Function.update_of_ne (diff _)]
      rw [focus_other eq Phase.setTurn.status (Phase.scan (opponents i l) ∅).status]
      exact unchanged _
  | read l R L j _ _ =>
    by_cases eq : k = l
    · subst l
      simp only [status,Phase.status,focus_self]
      apply observe
      intro a; rw [flagOK]; exact active_flag a
    · unfold afterRead
      split
      · split
        · rw [status_advance, status, focus_other eq (Phase.scan R L).status .won]
          exact unchanged _
        · simp only [status]; rw [focus_other eq (Phase.scan R L).status Phase.testTurn.status]
          exact unchanged _
      · simp only [status]
        rw [focus_other eq (Phase.scan R L).status (.scanning (sample j l (f j) L))]
        exact unchanged _
  | retry l _ =>
    by_cases eq : k = l
    · subst l; simp only [status,Phase.status,focus_self]
      exact .localMove (fun _ => trivial) fun _ _ _ _ seen => (Finset.notMem_empty _ seen).elim
    · simp only [status]; rw [focus_other eq Phase.testTurn.status (Phase.scan (opponents i l) ∅).status]
      exact unchanged _
  | pass l other =>
    rw [status_advance]
    by_cases eq : k = l
    · subst l; simp only [status,Phase.status,focus_self]
      exact .localMove (fun _ => trivial) fun eq => (other eq).elim
    · simp only [status]; rw [focus_other eq Phase.testTurn.status .won]; exact unchanged _
```

#### reachable_invariant

Each step preserves alignment, the scan invariant and the turn condition at every level.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentInvariant.lean#L175)

```lean
theorem reachable_invariant {s : Config U} (reach : Reachable (machine h) U s) : Invariant s := by
  obtain ⟨z,as,init,run⟩ := reach
  have lift {x y : Config U} {as} (seg : Execution (closed (machine h) U) x as y) :
      Invariant x → Invariant y := by
    induction seg with
    | nil => exact id
    | cons st _ ih => exact fun inv => ih (invariant_step inv st)
  exact lift run (invariant_initial init)
```

#### saved_competitor_turn

A previously observed low flag may now belong to a competitor. The saved observation forces the turn away from the scanner’s own role.

[Lean source](../DistributedAlgorithms/MutualExclusion/Tournament.lean#L11)

```lean
/-- The scan-history strengthening of Assertion 10.5.7. The saved read
can be stale; a newly published flag alone does not make j a competitor. -/
theorem saved_competitor_turn (reach : Reachable (machine h) U s) {i j k R L}
    (scan : localPC s i = .round k (.scan R L)) (opp : j ∈ opponents i k)
    (saved : j ∈ L) (peer : Competitor s k j) : turns s (comp i k) ≠ role i k := by
  apply (reachable_invariant reach).history k i j opp _ peer
  simpa [view,scan,status,Phase.status,Protected] using saved
```

#### assertion_10_5_7

When a winner faces an active competitor from the other child, its role differs from the node’s current turn.

[Lean source](../DistributedAlgorithms/MutualExclusion/Tournament.lean#L19)

```lean
/-- Assertion 10.5.7. An opposing competitor forces a winner's turn away. -/
theorem assertion_10_5_7 (reach : Reachable (machine h) U s) {i j k}
    (win : Winner s k i) (opp : j ∈ opponents i k) (peer : Competitor s k j) :
    turns s (comp i k) ≠ role i k :=
  (reachable_invariant reach).history k i j opp
    (win ▸ (show Protected (.won : Status h) j from trivial)) peer
```

#### assertion_10_5_6

At each competition there is at most one winner whose victory is still in force.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentInvariant.lean#L184)

```lean
/-- Assertion 10.5.6, for every subtree rooted at printed level k+1. -/
theorem assertion_10_5_6 {s : Config U} (reach : Reachable (machine h) U s) {k a b}
    (same : comp a k = comp b k) (wa : Winner s k a) (wb : Winner s k b) : a = b := by
  have guard := (reachable_invariant reach).history
  exact unique_of_side s k (guard k) (side_unique_of_history s guard k) same wa wb
```

#### lemma_10_18

Every critical process still holds its root victory. At height zero, there is only one leaf.

[Lean source](../DistributedAlgorithms/MutualExclusion/Tournament.lean#L37)

```lean
/-- Lemma 10.18. At height zero the sole identity suffices. At positive
height each critical user still holds its victory at the root. -/
theorem lemma_10_18 (reach : Reachable (machine h) U s) (i j : Leaf h)
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  cases h with
  | zero =>
    have fi : i.val < 1 := i.isLt
    have fj : j.val < 1 := j.isLt
    exact Fin.ext (by omega)
  | succ m =>
    have winner {a} (reg : regionAt U s a = .critical) : Winner s (Fin.last m) a := by
      have hr := ((reachable_invariant reach).aligned a).2.symm.trans reg
      have pc : localPC s a = .critical := by
        cases hp : localPC s a <;> simp_all [PC.region]
      simp [Winner,view,pc,status]
    exact assertion_10_5_6 reach (root_eq i j) (winner hi) (winner hj)
```

<a id="tournament-trying-time"></a>

## §10.5.3 · Theorem 10.19 · Tournament trying time · How long can a Tournament request wait?

Lynch, Distributed Algorithms (1996), §10.5.3, Theorem 10.19, pp. 292–293. Trace the step deadline through polling, clearance of the opposite subtree, and service above the current level.

#### next_change

Use the actual split-register transition of the active process and its deadline at the current boundary.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTimingSteps.lean#L173)

```lean
/-- Take the first change of an active instruction. Other actors may modify shared
registers before this step, so the resulting `Move` is evaluated at boundary `j`. -/
theorem next_change (run : r.IsExecution (closed (machine h) U))
    (steps : ProcessTiming P r time ℓ) {s : Nat} {i : Leaf h} {p : PC h}
    (start : pc r s i = p) (on : Active p.region) :
    ∃ j ≥ s, (∀ l, s ≤ l → l ≤ j → pc r l i = p) ∧ pc r (j + 1) i ≠ p ∧
      Move i (owner r j) (flag r j) p (pc r (j + 1) i) (owner r (j + 1)) ∧
      time (j + 1) ≤ time s + ℓ.val := by
  classical
  have reg := region_eq run s i
  have active : Active (At r s i) := by
    rw [reg, start]
    exact on
  obtain ⟨b, sb, hit, due⟩ := steps.2 s i active
  have change := owned_changes run hit
  have ex : ∃ k, s ≤ k ∧ pc r k i ≠ p := by
    by_cases hp : pc r b i = p
    · exact ⟨b + 1, by omega, fun eq => change (eq.trans hp.symm)⟩
    · exact ⟨b, sb, hp⟩
  have spec := Nat.find_spec ex
  have first (j) (hj : j < Nat.find ex) := Nat.find_min ex hj
  have strict : s < Nat.find ex := lt_of_le_of_ne spec.1 (fun eq => spec.2 (eq ▸ start))
  have bound : Nat.find ex ≤ b + 1 := by
    by_contra! bad
    have h1 : pc r (b + 1) i = p := by_contra fun h => first _ bad ⟨by omega, h⟩
    have h2 : pc r b i = p := by_contra fun h => first _ (by omega) ⟨sb, h⟩
    exact change (h1.trans h2.symm)
  generalize idx : Nat.find ex = v at *
  cases v with
  | zero => omega
  | succ j =>
    have pre : pc r j i = p := by_contra fun h => first _ (by omega) ⟨by omega, h⟩
    obtain ⟨a, mv, frame⟩ := projected run j
    have eq : i = a := by_contra fun ne => spec.2 ((frame i ne).trans pre)
    subst a
    exact ⟨j, by omega, fun l lo hi => by_contra fun ne => first l (by omega) ⟨lo, ne⟩,
      spec.2, pre ▸ mv, (steps.1.mono bound).trans due⟩
```

#### poll_of_all_lowOrPending

A poll may start with old flag samples. If all opponents are low or still owe their turn write, within three passes the requester wins this level.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTimingSteps.lean#L788)

```lean
/-- From any polling state (including a stale partial scan), once all opponents are low or
pending, `i` finishes at most one stale pass and then advances within two fresh passes. -/
theorem poll_of_all_lowOrPending (H : Schedule P r time ℓ c) {s : Nat} {i : Leaf h}
    {k : Level h} (start : Poll k (pc r s i))
    (allLow : ∀ j ∈ opponents i k, LowOrPending k (pc r s j)) :
    Within time s ((3 * PassSteps k) * ℓ.val) (WonAt r i k) := by
  have h3 : (3 * PassSteps k) * ℓ.val = PassSteps k * ℓ.val + (2 * PassSteps k) * ℓ.val := by ring
  obtain ⟨u, su, win | ⟨_, fresh⟩, dueU⟩ := poll_pass H start
  · refine ⟨u, su, win, dueU.trans (add_le_add le_rfl ?_)⟩
    rw [h3]
    exact le_add_of_nonneg_right zero_le
  · by_cases hflip : ∃ t, s ≤ t ∧ t ≤ u ∧ owner r t (comp i k) ≠ role i k
    · obtain ⟨t, st, tu, favT⟩ := hflip
      have dueT : time t ≤ time s + PassSteps k * ℓ.val := (H.steps.1.mono tu).trans dueU
      refine (win_from_poll_and_flip H start st dueT favT).mono ?_ (fun _ _ h => h)
      have heq : (3 * PassSteps k) * ℓ.val =
          (PassSteps k * ℓ.val + PassSteps k * ℓ.val) + PassSteps k * ℓ.val := by ring
      rw [heq]
      exact le_add_of_nonneg_right zero_le
    · have noFlip : ∀ m, s ≤ m → m < u → owner r (m + 1) (comp i k) = role i k := by
        intro m sm mu
        by_contra fav
        exact hflip ⟨m + 1, by omega, by omega, fav⟩
      have allLowU : ∀ j ∈ opponents i k, LowOrPending k (pc r u j) :=
        fun j jOpp => lowOrPending_interval H.run jOpp su (allLow j jOpp) noFlip
      obtain ⟨v, uv, winV, dueV⟩ := fresh_scan_of_all_lowOrPending H fresh allLowU
      refine ⟨v, le_trans su uv, winV, ?_⟩
      rw [h3, ← add_assoc]
      exact dueV.trans (add_le_add dueU le_rfl)
```

#### high_opponent_unique

The opposing child contributes at most one process whose flag is already high at this level. This uses the reachable-state invariant.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTimingSides.lean#L46)

```lean
theorem high_opponent_unique {s : Config U} (reach : Reachable (machine h) U s)
    {i a b : Leaf h} {k : Level h}
    (ha : a ∈ opponents i k) (hb : b ∈ opponents i k)
    (hiA : k.val < (flags s a).val) (hiB : k.val < (flags s b).val) : a = b := by
  have inv := reachable_invariant reach
  rw [(inv.aligned a).1] at hiA
  rw [(inv.aligned b).1] at hiB
  exact side_unique_of_history s inv.history k a b
    ((mem_opponents.mp ha).1.trans (mem_opponents.mp hb).1.symm)
    (opposing_roles_equal ha hb) (present_iff_high_flag.mpr hiA) (present_iff_high_flag.mpr hiB)
```

#### timing_current_residence

An opponent already in the critical region must release within c of its own original grant. The release is the first one after that grant.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTimingPorts.lean#L82)

```lean
/-- An already-held resource drains from its own original grant, even when
the grant occurred before the interval used in the timing proof. -/
theorem timing_current_residence (run : r.IsExecution (closed (machine h) U))
    {time : Nat → ℝ≥0} {c : Duration} (returns : TimedReturns r time c) {s i}
    (held : localPC (r.stateAt s) i = .critical) :
    ∃ g < s, ReplyAt r g i .grant ∧ ∃ j ≥ s,
      FirstFrom (fun k => RequestAt r k i .release) (g+1) j ∧
      time (j+1) ≤ time (g+1) + c.val := by
  have reg := (reachable_invariant (reachable_at run s)).aligned i |>.2
  obtain ⟨g,gs,hit,stay⟩ := timing_current_grant run (reg.trans (congrArg PC.region held))
  obtain ⟨j,first,due⟩ := returns g i hit
  exact ⟨g,gs,hit,j,le_of_not_gt (fun lt => stay j first.1 lt first.2.1),first,due⟩
```

#### round_step

Allow one upper-level service bound for a draining opponent and a second for the requester. The remaining cost covers flag and turn accesses, at most one critical residence, and the reset.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTiming.lean#L294)

```lean
private theorem round_step (H : Schedule P r time ℓ c) (k : Level h) {T : ℝ≥0}
    (ih : ServiceAbove r time (k.val + 1) T) :
    ServiceAbove r time k.val (2 * T + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val) := by
  intro s i hp
  rcases above_split hp with habove | ⟨phase, hround⟩
  · exact (ih s i habove).mono
      (calc
        T ≤ T + (T + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val) := le_self_add
        _ = 2 * T + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val := by ring)
      (fun _ _ h => h)
  · have hprep := prepare_poll H hround
    have hwin := hprep.trans (fun u _ hpoll => win_from_poll H ih hpoll)
    have hcrit := hwin.trans (fun v _ hwon =>
      ih v i (by rw [hwon]; exact above_next (k.val + 1)))
    have hov : 4 * PassSteps k + 3 ≤ 11 * (2 ^ h : ℝ≥0) := round_overhead_le k
    exact hcrit.mono
      (calc
        2 * ℓ.val + (T + c.val + (4 * PassSteps k + 1) * ℓ.val) + T
            = 2 * T + c.val + (4 * PassSteps k + 3) * ℓ.val := by ring
        _ ≤ 2 * T + c.val + (11 * (2 ^ h : ℝ≥0)) * ℓ.val := by gcongr
        _ = 2 * T + c.val + 11 * (2 ^ h : ℝ≥0) * ℓ.val := by ring)
      (fun _ _ h => h)
```

#### service_above

From the root win, the next controlled action is grant. Induct down the tree with that base case. A singleton starts at this grant instruction.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTiming.lean#L317)

```lean
private theorem service_above (H : Schedule P r time ℓ c) :
    ∀ d k, d + k = h → ServiceAbove r time k (W h ℓ c d) := by
  intro d
  induction d with
  | zero =>
    intro k hk s i hp
    have hkh : k = h := by omega
    rw [hkh] at hp
    exact step_grant H (above_h_eq_grant hp)
  | succ d ih =>
    intro k hk
    have hklt : k < h := by omega
    exact round_step H ⟨k, hklt⟩ (ih (k + 1) (by omega))
```

#### theorem_10_19

Choose the first grant for the same requester by event index, and solve the recurrence over nonnegative real times.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTiming.lean#L333)

```lean
/-- Lynch §10.5.3, Theorem 10.19. With `n = 2 ^ h` processes, every first grant
is due within `(n - 1) * c + 12 * n ^ 2 * ℓ` of its own trying entry. -/
theorem theorem_10_19 {h : Nat} {U : Collection (signature h)}
    {P : TaskPartition (closed (machine h) U)} (ℓ c : Duration) :
    TryingTimeBound P ℓ c
      (((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val + 12 * (2 ^ h : ℝ≥0) ^ 2 * ℓ.val) := by
  classical
  intro r fair time steps returns k i entry
  have post : pc r (k + 1) i = next h 0 := timing_entry_post fair.1 entry
  have start : Above 0 (pc r (k + 1) i) := by
    rw [post]
    exact above_next 0
  obtain ⟨u, ku, held, due⟩ :=
    service_above ⟨fair.1, steps, returns⟩ h 0 (Nat.add_zero h) (k + 1) i start
  have outside : At r (k + 1) i ≠ .critical := by
    rw [region_eq fair.1 (k + 1) i, post, next_region]
    decide
  have inCrit : At r u i = .critical := by
    rw [region_eq fair.1 u i, held]
    rfl
  obtain ⟨g, kg, gu, out⟩ := timing_grant_in_interval fair.1 ku outside inCrit
  have seen : ∃ j, k + 1 ≤ j ∧ ReplyAt r j i .grant := ⟨g, kg, out⟩
  refine ⟨Nat.find seen, ⟨(Nat.find_spec seen).1, (Nat.find_spec seen).2,
    fun j lo lt hit => Nat.find_min seen lt ⟨lo, hit⟩⟩, ?_⟩
  have first : Nat.find seen ≤ g := Nat.find_min' seen ⟨kg, out⟩
  calc
    time (Nat.find seen + 1) ≤ time u := steps.1.mono (by omega)
    _ ≤ time (k + 1) + W h ℓ c h := due
    _ ≤ time (k + 1) + (((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val + 12 * (2 ^ h : ℝ≥0) ^ 2 * ℓ.val) := by
      gcongr
      exact budget_le h ℓ c
```

<a id="tournament-lockout"></a>

## §10.5.3 · Theorem 10.20 · Tournament lockout freedom · Why does the Tournament guarantee individual progress?

Lynch, Distributed Algorithms (1996), §10.5.3, Theorem 10.20, p. 293. Follow the reachable enabledness proof, the exit bound, and the transfer from time bounds to lockout freedom.

#### active_iff_enabled

Every reachable trying or exit state enables an action of its own process. During a flag scan the state invariant supplies an unread opponent.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTheorem.lean#L12)

```lean
theorem active_iff_enabled {s : Config U} (reach : Reachable (machine h) U s) (i : Leaf h) :
    Active (regionAt U s i) ↔ Enabled (machine h) U s i := by
  have inv := reachable_invariant reach
  have scan : ScanOK i (s.1.proc i) := inv.scan i
  rw [enabled_iff_local, (inv.aligned i).2]
  change Active (s.1.proc i).region ↔ ∃ op, locallyReady (machine h) (s.1.proc i) op
  generalize s.1.proc i = p at scan ⊢
  constructor
  · intro on
    cases p with
    | rem | critical => rcases on with hr | hr <;> cases hr
    | round k phase =>
      cases phase with
      | setFlag => exact ⟨.access (.flag i) (.setFlag k), rfl⟩
      | setTurn => exact ⟨.access (.turn (comp i k)) (.setTurn k), rfl⟩
      | scan R L =>
        obtain ⟨⟨j, hjR⟩, hsub, _⟩ := scan
        have hjOpp : j ∈ opponents i k := hsub hjR
        have peer : j ≠ i := fun eq =>
          (mem_opponents.mp hjOpp).2 (congrArg (fun x => role x k) eq)
        exact ⟨.access (.flag j) (.readFlag k j peer), R, L, rfl, hjR, hjOpp⟩
      | testTurn => exact ⟨.access (.turn (comp i k)) (.readTurn k), rfl⟩
    | grant => exact ⟨.port .output .grant, .critical, rfl, rfl⟩
    | reset => exact ⟨.access (.flag i) .reset, rfl⟩
    | done => exact ⟨.port .output .done, .rem, rfl, rfl⟩
  · rintro ⟨op, ready⟩
    cases op with
    | internal a => exact nomatch a
    | user => exact ready.elim
    | port d b =>
      cases d with
      | input => exact ready.elim
      | output =>
        dsimp [locallyReady, machine, portRule] at ready
        cases b with
        | grant =>
          obtain ⟨_, hp, _⟩ := ready
          rw [hp]
          exact .inl rfl
        | done =>
          obtain ⟨_, hp, _⟩ := ready
          rw [hp]
          exact .inr rfl
    | access x a =>
      dsimp [locallyReady, machine] at ready
      cases a with
      | setFlag k | setTurn k | readTurn k =>
        dsimp [Access.ready] at ready
        rw [ready]
        exact .inl rfl
      | readFlag k j peer =>
        dsimp [Access.ready] at ready
        obtain ⟨R, L, hp, _, _⟩ := ready
        rw [hp]
        exact .inl rfl
      | reset =>
        dsimp [Access.ready] at ready
        rw [ready]
        exact .inr rfl
```

#### exit_time_bound

The release leaves that process at reset. Its next two controlled actions clear its flag and perform its first done, within twice the step deadline.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTheorem.lean#L153)

```lean
theorem exit_time_bound (ℓ : Duration) : ExitTimeBound P ℓ (2 * ℓ.val) := by
  intro r fair time steps k i rel
  obtain ⟨a, _, _, due, b, _, first, last⟩ := exit_steps fair.1 steps rel
  exact ⟨b, first, last.trans (by rw [two_mul, ← add_assoc]; exact add_le_add due le_rfl)⟩
```

#### lockout_free

Retiming preserves the execution. Theorem 10.19 and the exit bound supply individual service through Theorem 10.9. Entry requires holders to return. Exit also works when a holder keeps the resource.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTheorem.lean#L158)

```lean
/-- The clock construction uses local enabledness and the process task's
weak fairness, including at a padded terminal boundary of a finite run. -/
theorem lockout_free (classes : ProcessTasks P) : LockoutFree P := by
  let delay : Duration := ⟨1, zero_lt_one⟩
  apply lockoutFree_of_time_bounds _ (theorem_10_19 delay delay) (exit_time_bound delay)
  intro r fair s i
  exact eventually_active_step_of_enabled
    (fun k j => (active_iff_enabled (reachable_at fair.1 k) j).mp) classes fair
```

#### theorem_10_20

The invariant supplies mutual exclusion and cyclic behavior. Individual service proves global entry and exit progress and also guarantees eventual service for each user under the corresponding fairness assumptions.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentTheorem.lean#L258)

```lean
/-- Lynch §10.5.3, Theorem 10.20. The split-register tournament meets the basic
mutual exclusion specification and gives each process lockout freedom under process-task fairness. -/
theorem theorem_10_20 (h : Nat) : Solves (machine h) ∧
    ∀ (U : Collection (signature h)) (P : TaskPartition (closed (machine h) U)),
      ProcessTasks P → LockoutFree P :=
  ⟨solves h, fun _ _ => lockout_free⟩
```

<a id="tournament-bypass"></a>

## §10.5.3 · Tournament unbounded bypass · How can a peer pass the same waiter arbitrarily many times?

Lynch, Distributed Algorithms (1996), §10.5.3, pp. 293–294. Follow the waiter's first flag write, one peer's complete cycle, and the count of distinct grant positions.

#### zeroLeaf_not_mem_opponents_levelZero

The waiting leaf is outside the peer’s bottom match. Its flag can be high there without blocking the peer. Higher-level scans treat that same flag as low.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentBypass.lean#L70)

```lean
/-- For height `h ≥ 2` (at least four leaves), leaf `0` and leaf `2^h - 1` do
not share a bottom-level competition node, so leaf `0` is not a level-0 opponent
of leaf `2^h - 1`. -/
theorem zeroLeaf_not_mem_opponents_levelZero {h : Nat} (hh : 2 ≤ h) :
    zeroLeaf h ∉ opponents (lastLeaf h) (levelZero hh) := by
  intro hmem
  have hcomp : comp (zeroLeaf h) (levelZero hh) = comp (lastLeaf h) (levelZero hh) :=
    (mem_opponents.mp hmem).1
  have hbits := congrArg (fun x : Node h => x.bits.val) hcomp
  change childPrefix (zeroLeaf h) (levelZero hh) / 2 =
    childPrefix (lastLeaf h) (levelZero hh) / 2 at hbits
  simp only [childPrefix, zeroLeaf, lastLeaf, levelZero, Nat.pow_zero, Nat.div_one] at hbits
  have h4 := four_le_two_pow hh
  omega
```

#### solo_cycle

The peer writes its flag and turn separately and completes each flag scan. It obtains the resource, releases it, clears its flag and returns to the remainder region.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentBypass.lean#L522)

```lean
/-- One complete solo critical-section cycle by `lastLeaf h` starting from any
state satisfying `CycleInvariant`: try, climb all `h` levels, grant, release,
reset flag to `0`, and done. Restores `CycleInvariant` (modulo turns) while
keeping `zeroLeaf h` in `.trying` throughout and recording a `.grant` position. -/
theorem solo_cycle {h : Nat} (hh : 2 ≤ h) {s : Config (cyclicUsers h)}
    (hs : CycleInvariant hh s) :
    ∃ (xs : List (Label (signature h) × Config (cyclicUsers h))) (t : Config (cyclicUsers h))
      (g : Nat),
      LegalFrag (closed (machine h) (cyclicUsers h)) s xs t ∧
      CycleInvariant hh t ∧
      (∀ e ∈ xs, e.2.2 (zeroLeaf h) = .trying) ∧
      g < xs.length ∧
      ∃ u, xs[g]? = some (⟨lastLeaf h, .port .output .grant⟩, u) := by
  -- 1. Try entry by lastLeaf.
  let s_try : Config (cyclicUsers h) :=
    (⟨Function.update s.1.proc (lastLeaf h) (next h 0), s.1.heap⟩,
      Function.update s.2 (lastLeaf h) Region.trying)
  have step_try := step_tryEntry (s := s) (i := lastLeaf h) hs.user_last
  have hs_try_zero : s_try.2 (zeroLeaf h) = .trying :=
    (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs.user_zero
  have hs_try : AtLevel hh 0 s_try :=
    ⟨(Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs.pc_zero,
      Function.update_self .., hs.flag_zero, fun j hj0 _ => hs.flag_other j hj0,
      hs_try_zero, Function.update_self ..⟩
  -- 2. Climb all h tournament levels to .grant.
  obtain ⟨xs_climb, s_grant, hfrag_climb, htry_climb, hs_grant⟩ :=
    climb_levels hh h 0 (Nat.zero_add h) s_try hs_try
  have hpc_grant : localPC s_grant (lastLeaf h) = .grant :=
    hs_grant.pc_last.trans (next_top_eq h)
  -- 3. Grant, release, reset, done.
  let s_crit : Config (cyclicUsers h) :=
    (⟨Function.update s_grant.1.proc (lastLeaf h) PC.critical, s_grant.1.heap⟩,
      Function.update s_grant.2 (lastLeaf h) Region.critical)
  have step_g := step_grant hpc_grant
  have hcrit_last : s_crit.2 (lastLeaf h) = .critical := Function.update_self ..
  let s_exit : Config (cyclicUsers h) :=
    (⟨Function.update s_crit.1.proc (lastLeaf h) PC.reset, s_crit.1.heap⟩,
      Function.update s_crit.2 (lastLeaf h) Region.exit)
  have step_rel := step_release hcrit_last
  have hpc_reset : localPC s_exit (lastLeaf h) = .reset := Function.update_self ..
  let s_done : Config (cyclicUsers h) :=
    (⟨Function.update s_exit.1.proc (lastLeaf h) PC.done,
      Function.update s_exit.1.heap (Register.flag (lastLeaf h)) (0 : Fin (h + 1))⟩, s_exit.2)
  have step_rst := step_reset hpc_reset
  have hpc_done : localPC s_done (lastLeaf h) = .done := Function.update_self ..
  let s_end : Config (cyclicUsers h) :=
    (⟨Function.update s_done.1.proc (lastLeaf h) PC.rem, s_done.1.heap⟩,
      Function.update s_done.2 (lastLeaf h) Region.remainder)
  have step_d := step_done hpc_done
  -- Assemble pre-grant and post-grant fragments.
  let e_try : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .port .input .tryEntry⟩, s_try)
  let e_grant : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .port .output .grant⟩, s_crit)
  let e_rel : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .port .input .release⟩, s_exit)
  let e_rst : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .access (Register.flag (lastLeaf h)) .reset⟩, s_done)
  let e_done : Label (signature h) × Config (cyclicUsers h) :=
    (⟨lastLeaf h, .port .output .done⟩, s_end)
  let xs_pre := [e_try] ++ xs_climb
  let xs_post := ([e_grant] ++ [e_rel]) ++ ([e_rst] ++ [e_done])
  have hfrag_pre : LegalFrag (closed (machine h) (cyclicUsers h)) s xs_pre s_grant :=
    (LegalFrag.single step_try).append hfrag_climb
  have hfrag_post : LegalFrag (closed (machine h) (cyclicUsers h)) s_grant xs_post s_end :=
    ((LegalFrag.single step_g).append (LegalFrag.single step_rel)).append
      ((LegalFrag.single step_rst).append (LegalFrag.single step_d))
  -- Check zeroLeaf remains in .trying at every poststate of xs_post.
  have hzero_crit : s_crit.2 (zeroLeaf h) = .trying :=
    (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs_grant.user_zero
  have hzero_exit : s_exit.2 (zeroLeaf h) = .trying :=
    (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hzero_crit
  have hzero_end : s_end.2 (zeroLeaf h) = .trying :=
    (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hzero_exit
  -- Restore CycleInvariant at s_end.
  have hs_end : CycleInvariant hh s_end := by
    refine ⟨?_, Function.update_self .., ?_, ?_, hzero_end, Function.update_self ..⟩
    · exact (Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans
        ((Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans
          ((Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans
            ((Function.update_of_ne (zeroLeaf_ne_lastLeaf hh) ..).trans hs_grant.pc_zero)))
    · exact (Function.update_of_ne (flag_zeroLeaf_ne_lastLeaf hh) ..).trans hs_grant.flag_zero
    · intro j hj0
      by_cases hjLast : j = lastLeaf h
      · subst hjLast
        exact Function.update_self ..
      · have hreg : (Register.flag j : Register h) ≠ Register.flag (lastLeaf h) :=
          fun heq => hjLast (by cases heq; rfl)
        exact (Function.update_of_ne hreg ..).trans (hs_grant.flag_other j hj0 hjLast)
  refine ⟨xs_pre ++ xs_post, s_end, xs_pre.length, hfrag_pre.append hfrag_post, hs_end,
    ?_, ?_, s_crit, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hpre | hpost
    · rcases List.mem_append.mp hpre with h1 | h2
      · simp at h1; subst h1; exact hs_try_zero
      · exact htry_climb e h2
    · simp only [xs_post, List.mem_append, List.mem_singleton] at hpost
      rcases hpost with (rfl | rfl) | (rfl | rfl)
      · exact hzero_crit
      · exact hzero_exit
      · exact hzero_exit
      · exact hzero_end
  · calc
      xs_pre.length < xs_pre.length + xs_post.length :=
        Nat.lt_add_of_pos_right (show 0 < 4 from by decide)
      _ = (xs_pre ++ xs_post).length := (List.length_append ..).symm
  · change (xs_pre ++ xs_post)[xs_pre.length + 0]? = some e_grant
    rw [getElem?_append_add]
    rfl
```

#### bypass_witness_finite

Repeat the cycle to obtain one more grant than the proposed bound. These positions come after the waiter’s controlled flag write, with that user still trying at each position.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentBypass.lean#L705)

```lean
/-- Finite-list witness for unbounded bypass at any height `h ≥ 2` and bound `k`:
exhibits an explicit finite event list `xs` whose `Path.ofList (initState h) xs`
is a legal initialized execution of `closed (machine h) (cyclicUsers h)`, has a
`TryingStep` by `zeroLeaf h` at index `1`, and has `k + 1` injectively indexed
positions in `bypasses _ 1 (zeroLeaf h) (lastLeaf h)`, witnessing
`(k : ENat) < (bypasses _ 1 (zeroLeaf h) (lastLeaf h)).encard`. -/
theorem bypass_witness_finite {h : Nat} (hh : 2 ≤ h) (k : Nat) :
    ∃ (xs : List (Label (signature h) × Config (cyclicUsers h)))
      (pos : Fin (k + 1) → Nat),
      let r := Path.ofList (initState h) xs
      r.IsExecution (closed (machine h) (cyclicUsers h)) ∧
      TryingStep r 1 (zeroLeaf h) ∧
      Function.Injective pos ∧
      (∀ a : Fin (k + 1), pos a ∈ bypasses r 1 (zeroLeaf h) (lastLeaf h)) ∧
      ((k : Nat) : ENat) < (bypasses r 1 (zeroLeaf h) (lastLeaf h)).encard := by
  obtain ⟨e0, e1, hpre_frag, he0_try, he1_try, he1_own, hs2⟩ := prefix_zero_suspended hh
  obtain ⟨xs_cyc, _, pos0, hcyc_frag, _, hcyc_try, hinj0, hpos0⟩ :=
    iterated_cycles hh (k + 1) hs2
  let xs := [e0, e1] ++ xs_cyc
  let r := Path.ofList (initState h) xs
  let pos : Fin (k + 1) → Nat := fun a => 2 + pos0 a
  have hlegal : r.Legal (closed (machine h) (cyclicUsers h)) :=
    (hpre_frag.append hcyc_frag).1
  have hall_try : ∀ e ∈ e0 :: (e1 :: xs_cyc), e.2.2 (zeroLeaf h) = .trying := by
    intro e he
    have he' : e ∈ [e0, e1] ++ xs_cyc := he
    rcases List.mem_append.mp he' with hpre | hcyc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpre
      rcases hpre with rfl | rfl
      · exact he0_try
      · exact he1_try
    · exact hcyc_try e hcyc
  have hat_pos : ∀ m, 1 ≤ m → At r m (zeroLeaf h) = .trying := by
    intro m hm
    cases m with
    | zero => omega
    | succ n => exact at_zeroLeaf_trying_succ hall_try n
  have htry : TryingStep r 1 (zeroLeaf h) :=
    ⟨hat_pos 1 (Nat.le_refl 1), e1.1, e1.2, rfl, he1_own⟩
  have hinj : Function.Injective pos := fun a b hab =>
    hinj0 (by dsimp only [pos] at hab; omega)
  have hmem : ∀ a : Fin (k + 1), pos a ∈ bypasses r 1 (zeroLeaf h) (lastLeaf h) := by
    intro a
    obtain ⟨_, u, hu⟩ := hpos0 a
    refine ⟨by dsimp only [pos]; omega, fun m hm _ => hat_pos m (by omega), u, ?_⟩
    change ([e0, e1] ++ xs_cyc)[[e0, e1].length + pos0 a]? = _
    rw [getElem?_append_add [e0, e1] xs_cyc (pos0 a)]
    exact hu
  let W : Finset Nat := Finset.univ.image pos
  have hWcard : W.card = k + 1 := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hWsub : (W : Set Nat) ⊆ bypasses r 1 (zeroLeaf h) (lastLeaf h) := by
    intro l hl
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hl) with ⟨a, _, rfl⟩
    exact hmem a
  have hmono : (W : Set Nat).encard ≤ (bypasses r 1 (zeroLeaf h) (lastLeaf h)).encard :=
    Set.encard_mono hWsub
  rw [Set.encard_coe_eq_coe_finsetCard, hWcard] at hmono
  have hlt : ((k : Nat) : ENat) < ((k + 1 : Nat) : ENat) := by
    exact_mod_cast Nat.lt_succ_self k
  have hgt : ((k : Nat) : ENat) < (bypasses r 1 (zeroLeaf h) (lastLeaf h)).encard :=
    lt_of_lt_of_le hlt hmono
  exact ⟨xs, pos, ⟨initState_initial h, hlegal⟩, htry, hinj, hmem, hgt⟩
```

#### not_boundedBypass

The witness refutes the per-peer bounded-bypass property at each height of at least two.

[Lean source](../DistributedAlgorithms/MutualExclusion/TournamentBypass.lean#L783)

```lean
/-- Lynch §10.5.3, pp. 293–294: for every tournament height `h ≥ 2` (at least
four leaves) and every finite bound `k`, the split-register tournament
algorithm with cyclic region users fails `BoundedBypass k`. Compatible with
lockout freedom because every counterexample is a finite prefix. -/
theorem not_boundedBypass {h : Nat} (hh : 2 ≤ h) (k : Nat) :
    ¬ BoundedBypass (machine h) (cyclicUsers h) k := by
  intro hbound
  obtain ⟨r, _, hrun, _, htry, hgt⟩ := bypass_witness hh k
  have hle := hbound r hrun 1 (zeroLeaf h) htry (lastLeaf h) (lastLeaf_ne_zeroLeaf hh)
  exact lt_irrefl ((k : Nat) : ENat) (lt_of_lt_of_le hgt hle)
```

<a id="burns-mutual-exclusion"></a>

## §10.6 · BurnsME with single-writer registers · How do single-writer flags suffice for mutual exclusion?

Lynch, Distributed Algorithms (1996), §10.6, pp. 294–296. Each contender checks lower-index flags both before and after raising its own, then checks the higher-index flags.

#### machine

The process can write only its own flag. The two lower scans are separated by the write that raises it. Each read leaves every flag unchanged.

[Lean source](../DistributedAlgorithms/MutualExclusion/Burns.lean#L292)

```lean
def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = .rem
  varStart _ v := v = false
  userStart _ u := u = .remainder
  procInit _ := ⟨.rem, rfl⟩
  varInit _ := ⟨false, rfl⟩
  userInit _ := ⟨.remainder, rfl⟩
  port := portRule
  localStep a := nomatch a
  ready := Access.ready
  outcome a p v q w := (q, w) = a.result p v
  accessTotal _ _ _ _ := ⟨_, _, rfl⟩
  userPort := fun {_ d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_, rfl⟩
  userInput _ _ := ⟨_, rfl⟩
```

#### lemma_10_21

Each holder has sampled the other flag as low since publishing its own. Two current holders would require each to have read the other before the other's publication.

[Lean source](../DistributedAlgorithms/MutualExclusion/Burns.lean#L894)

```lean
/-- Lynch §10.6, Lemma 10.21: at most one process is in `critical`. -/
theorem lemma_10_21 {s : Config U} (reach : Reachable (machine n) U s)
    {i j : Fin n} (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) :
    i = j := by
  have inv := reachable_inv reach
  have hpi : localPC s i = .critical :=
    critical_of_region_critical ((inv.regionSync i).symm.trans hi)
  have hpj : localPC s j = .critical :=
    critical_of_region_critical ((inv.regionSync j).symm.trans hj)
  by_contra ne
  apply inv.pair i j ne
  rw [hpi, hpj]
  exact ⟨fun eq => ne eq.symm, ne⟩
```

#### lemma_10_22

In a suffix with no grants, choose the largest contender that reaches the final scan. Its raised flag eventually keeps every larger flag low. Exit requires clearing the flag and emitting done.

[Lean source](../DistributedAlgorithms/MutualExclusion/Burns.lean#L1498)

```lean
/-- Lynch §10.6, Lemma 10.22: every weakly fair execution has global entry
and exit progress under the corresponding region conditions. -/
theorem lemma_10_22 {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat) :
    ((∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
      ∃ l ≥ k, Emits r l .grant) ∧
    ((∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done) := by
  refine ⟨lemma_10_23_entry_progress classes fair k, ?_⟩
  rintro ⟨i, hi⟩
  exact lemma_10_23_exit_progress classes fair k ⟨i, hi⟩
```

#### theorem_10_23

Cyclic interactions and exclusion hold at every reachable boundary. The global entry and exit obligations use the actual output events of the weakly fair run.

[Lean source](../DistributedAlgorithms/MutualExclusion/Burns.lean#L1511)

```lean
/-- Lynch, *Distributed Algorithms* (1996), §10.6, Theorem 10.23:
BurnsME solves the mutual exclusion problem for every `n : Nat`. -/
theorem theorem_10_23 {n : Nat} : Solves (machine n) where
  mutex _ _ reach _ _ := lemma_10_21 reach
  wellFormed _ _ reach _ _ _ st := lemma_10_23_wellFormed reach st
  quiescent _ _ reach _ := lemma_10_23_quiescent reach
  entryProgress _ _ classes _ fair k := (lemma_10_22 classes fair k).1
  exitProgress _ _ classes _ fair k := (lemma_10_22 classes fair k).2
```

<a id="bakery-mutual-exclusion"></a>

## §10.7 · Bakery with atomic single-writer registers · How does a ticket keep a waiter from starving?

Follow the door from publishing a ticket to checking peers. The choosing flag protects the waiter's comparisons even when tickets are read at different times.

#### machine

Raise the choosing flag, read peer tickets one at a time, publish one more than the maximum, then clear the choosing flag.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L560)

```lean
def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = .rem
  varStart x v := v = initReg x
  userStart _ u := u = .remainder
  procInit _ := ⟨.rem, rfl⟩
  varInit x := ⟨initReg x, rfl⟩
  userInit _ := ⟨.remainder, rfl⟩
  port := portRule
  localStep a := nomatch a
  ready := Access.ready
  outcome a p v q w := (q, w) = a.result p v
  accessTotal _ _ _ _ := ⟨_, _, rfl⟩
  userPort := fun {_ d} => match d with
    | .input => fun b u v => u = b.source ∧ v = b.target
    | .output => fun b _ v => v = b.target
  privateStep _ u v := v = u
  procInput _ _ := ⟨_, rfl⟩
  userInput _ _ := ⟨_, rfl⟩
```

#### lemma_10_24

A holder precedes every distinct process that has finished choosing and is still waiting or holding.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L1144)

```lean
/-- Lemma 10.24 (Lynch §10.7, p. 298), atomic single-writer register model:
on any reachable state, if process `i` is critical and a distinct process `j`
is post-doorway trying or critical, then `(number_i, i) <lex (number_j, j)` for
their actual published `number` registers. -/
theorem lemma_10_24 {s : Config U} (reach : Reachable (machine n) U s)
    {i j : Fin n} (hne : i ≠ j)
    (hi : regionAt U s i = .critical) (hj : (localPC s j).postDoorway) :
    lexLt (numberAt s i) i (numberAt s j) j :=
  lemma_10_24_of_inv (reachable_inv reach) hne hi hj
```

#### lemma_10_25

Two holders would each have to precede the other in strict lexicographic order.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L1154)

```lean
/-- Lemma 10.25 (Lynch §10.7, p. 298), atomic single-writer register model:
mutual exclusion on all reachable closed states. -/
theorem lemma_10_25 {s : Config U} (reach : Reachable (machine n) U s)
    {i j : Fin n} (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) :
    i = j := by
  by_contra hne
  have inv := reachable_inv reach
  obtain ⟨ti, hpi⟩ := critical_of_region_critical ((inv.regionSync i).symm.trans hi)
  obtain ⟨tj, hpj⟩ := critical_of_region_critical ((inv.regionSync j).symm.trans hj)
  have h1 := lemma_10_24_of_inv inv hne hi (by rw [hpj]; trivial)
  have h2 := lemma_10_24_of_inv inv (Ne.symm hne) hj (by rw [hpi]; trivial)
  exact lexLt_asymm h1 h2
```

#### lemma_10_26

If nobody holds the resource, the permanent contenders in a no-grant suffix finish choosing. The least ticket pair can then pass all peers. A releasing process needs only its own reset and done steps.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L1971)

```lean
/-- Lemma 10.26 (Lynch §10.7, pp. 298–299), atomic single-writer register model:
combined global trying progress (when no holder is present at the entry boundary)
and exit progress under `ProcessTasks`. -/
theorem lemma_10_26 {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) :
    (∀ k, (∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
      ∃ l ≥ k, Emits r l .grant) ∧
    (∀ k, (∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done) :=
  ⟨lemma_10_26_entry_progress classes fair, lemma_10_26_exit_progress classes fair⟩
```

#### lemma_10_27

After a persistent waiter finishes choosing, a peer that starts again must read its fixed ticket and choose a larger one. Returning holders and global progress rule out endless waiting.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2194)

```lean
/-- Lemma 10.27 (Lynch §10.7, p. 299), atomic single-writer register model:
lockout freedom under `ProcessTasks` (individual trying service under
`HoldersReturn`, and unconditional individual exit service even if another
process remains in the critical region forever). -/
theorem lemma_10_27 {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) : LockoutFree P := by
  intro r fair
  have pfair := processFair_of_partition classes fair.2
  refine ⟨?_, ?_⟩
  · intro returns s i waiting
    by_contra denied
    have never : ∀ l ≥ s, ¬ ReplyAt r l i .grant := fun l hl h => denied ⟨l, hl, h⟩
    have stays : ∀ l ≥ s, At r l i = .trying := trying_persists fair.1 waiting never
    have staysPC : ∀ l ≥ s, (Now r l i).region = .trying := fun l hl =>
      ((path_inv fair.1 l).regionSync i).symm.trans (stays l hl)
    obtain ⟨d₀, hd₀⟩ := doorway_finishes fair.1 pfair staysPC
    let d := max s d₀
    have hpostTry : ∀ l ≥ d, (Now r l i).postDoorwayTrying := fun l hl =>
      hd₀ l ((le_max_right s d₀).trans hl)
    have hpost : ∀ l ≥ d, (Now r l i).postDoorway := fun l hl =>
      postDoorwayTrying_imp_postDoorway (hpostTry l hl)
    let t_i := (Now r d i).ticket
    have hnum : ∀ l ≥ d, numberAt (r.stateAt l) i = t_i := fun l hl =>
      ((path_inv fair.1 l).numberSync i).trans
        (ticket_const_of_postDoorwayTrying fair.1 hpostTry l hl)
    have peerBound : ∀ j : Fin n, ∃ b : Nat, ∀ l > b, ¬ ReplyAt r l j .grant := by
      intro j
      by_cases eq : j = i
      · subst eq
        exact ⟨d, fun l hl => never l (by omega)⟩
      · by_cases ex : ∃ g ≥ d, ReplyAt r g j .grant
        · obtain ⟨g, hgd, hg⟩ := ex
          exact ⟨g, at_most_one_grant_after_horizon fair.1 (Ne.symm eq) hgd hpost hnum hg⟩
        · exact ⟨d, fun l hl hgrant => ex ⟨l, by omega, hgrant⟩⟩
    classical
    choose bound hbound using peerBound
    let M := max d (Finset.univ.sup bound) + 1
    obtain ⟨l, hl, j, t, he⟩ := grants_during_persistent_try (solves n) classes fair returns
      stays M (by omega)
    have hbj : bound j ≤ Finset.univ.sup bound := Finset.le_sup (f := bound) (Finset.mem_univ j)
    exact hbound j l (by omega) ⟨t, he⟩
  · intro s i exiting
    have hpc : (Now r s i).region = .exit := ((path_inv fair.1 s).regionSync i).symm.trans exiting
    exact individual_exit_progress fair.1 pfair hpc
```

#### theorem_10_28

Atomic single-writer Bakery solves mutual exclusion and is lockout-free with cyclic users and one weakly fair task per process.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2239)

```lean
/-- Theorem 10.28 (Lynch §10.7, p. 299), atomic single-writer register model:
for every `n`, the Bakery algorithm solves mutual exclusion and is lockout-free
for every compatible user collection `U` and process-task partition `P`.
This theorem concerns the atomic register semantics. The separate real-time
bound below uses explicit process deadlines and holder-return bounds. -/
theorem theorem_10_28 (n : Nat) :
    Solves (machine n) ∧
    ∀ (U : Collection (signature n)) (P : TaskPartition (closed (machine n) U)),
      ProcessTasks P → LockoutFree P :=
  ⟨solves n, fun _ _ classes => lemma_10_27 classes⟩
```

<a id="bakery-doorway-order"></a>

## §10.7 · Bakery doorway ordering · When does Bakery preserve arrival order?

Follow the doorway through publication, compare the next request with the earlier ticket, and see how an overlapping doorway lets the later requester enter first.

#### doorway_wait_free

The doorway rank falls on each controlled step of this process until it clears its choosing flag.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2360)

```lean
/-- Wait-free doorway completion: starting from `.setChoosing` at boundary `b`,
after `n + 3` actual locally controlled steps by `e`, a `postDoorwayTrying`
boundary occurred no later than `e`. -/
theorem doorway_wait_free {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    {b e : Nat} {i : Fin n} (hbe : b ≤ e) (hstart : Now r b i = .setChoosing)
    (hsteps : n + 3 ≤ Word.rank (controlledEvent r i) e - Word.rank (controlledEvent r i) b) :
    ∃ k, b ≤ k ∧ k ≤ e ∧ (Now r k i).postDoorwayTrying :=
  Classical.byContradiction fun hno => by
    have hlt := doorway_steps_lt_of_no_post run hbe hstart
      (fun k hbk hke hp => hno ⟨k, hbk, hke, hp⟩)
    omega
```

#### early_arrival_inversion

A later requester can publish ticket 1 before the earlier requester scans it and takes ticket 2. The later requester receives the first grant.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2777)

```lean
/-- The earlier requester performs its first controlled action before the later
request, yet the later requester receives the first grant (Lynch §10.7, p. 300). -/
theorem early_arrival_inversion :
    ∃ r : ClosedRun inversionUsers,
      r.IsExecution (closed (machine 2) inversionUsers) ∧
      (∃ t, r.events.get? 0 = some (⟨0, .port .input .tryEntry⟩, t)) ∧
      (∃ t, r.events.get? 1 =
        some (⟨0, .access (.choosing 0) .writeChoosingTrue⟩, t)) ∧
      (∃ t, r.events.get? 2 = some (⟨1, .port .input .tryEntry⟩, t)) ∧
      (∀ k < 12, ∀ i, ¬ ReplyAt r k i .grant) ∧ ReplyAt r 12 1 .grant ∧
      numberAt (r.stateAt 12) 0 = 2 ∧ numberAt (r.stateAt 12) 1 = 1 := by
  let s0 := inversionInitial
  let s1 := inversionRequest s0 0
  let s2 := inversionAccess s1 (.writeChoosingTrue (i := 0))
  let s3 := inversionRequest s2 1
  let s4 := inversionAccess s3 (.writeChoosingTrue (i := 1))
  let s5 := inversionAccess s4 (.readScanNum (i := 1) 0 (by decide))
  let s6 := inversionAccess s5 (.writeNumber (i := 1))
  let s7 := inversionAccess s6 (.writeChoosingFalse (i := 1))
  let s8 := inversionAccess s7 (.readScanNum (i := 0) 1 (by decide))
  let s9 := inversionAccess s8 (.writeNumber (i := 0))
  let s10 := inversionAccess s9 (.writeChoosingFalse (i := 0))
  let s11 := inversionAccess s10 (.readWaitChoosing (i := 1) 0 (by decide))
  let s12 := inversionAccess s11 (.readWaitNum (i := 1) 0 (by decide))
  let s13 := inversionGrant s12 1 1
  let events : List (MutualExclusion.Label (signature 2) × InversionConfig) :=
    [(⟨0, .port .input .tryEntry⟩, s1),
     (⟨0, .access (.choosing 0) .writeChoosingTrue⟩, s2),
     (⟨1, .port .input .tryEntry⟩, s3),
     (⟨1, .access (.choosing 1) .writeChoosingTrue⟩, s4),
     (⟨1, .access (.number 0) (.readScanNum 0 (by decide))⟩, s5),
     (⟨1, .access (.number 1) .writeNumber⟩, s6),
     (⟨1, .access (.choosing 1) .writeChoosingFalse⟩, s7),
     (⟨0, .access (.number 1) (.readScanNum 1 (by decide))⟩, s8),
     (⟨0, .access (.number 0) .writeNumber⟩, s9),
     (⟨0, .access (.choosing 0) .writeChoosingFalse⟩, s10),
     (⟨1, .access (.choosing 0) (.readWaitChoosing 0 (by decide))⟩, s11),
     (⟨1, .access (.number 0) (.readWaitNum 0 (by decide))⟩, s12),
     (⟨1, .port .output .grant⟩, s13)]
  let r := Path.ofList s0 events
  refine ⟨r, ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, ?_⟩,
    ⟨s1, rfl⟩, ⟨s2, rfl⟩, ⟨s3, rfl⟩, ?_, ⟨s13, rfl⟩, rfl, rfl⟩
  · intro k label target h
    by_cases hk : k < 13
    · have index : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
      rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (have he : some _ = some (label, target) := h
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he))
      · exact inversionRequest_step s0 0 rfl
      · exact inversionAccess_step s1 (.writeChoosingTrue (i := 0)) rfl
      · exact inversionRequest_step s2 1 rfl
      · exact inversionAccess_step s3 (.writeChoosingTrue (i := 1)) rfl
      · exact inversionAccess_step s4 (.readScanNum (i := 1) 0 (by decide)) (by
          change ∃ t, localPC s4 1 = .scanNum 0 t
          exact ⟨0, rfl⟩)
      · exact inversionAccess_step s5 (.writeNumber (i := 1)) ⟨0, rfl⟩
      · exact inversionAccess_step s6 (.writeChoosingFalse (i := 1)) ⟨1, rfl⟩
      · exact inversionAccess_step s7 (.readScanNum (i := 0) 1 (by decide)) (by
          change ∃ t, localPC s7 0 = .scanNum 1 t
          exact ⟨0, rfl⟩)
      · exact inversionAccess_step s8 (.writeNumber (i := 0)) ⟨1, rfl⟩
      · exact inversionAccess_step s9 (.writeChoosingFalse (i := 0)) ⟨2, rfl⟩
      · exact inversionAccess_step s10 (.readWaitChoosing (i := 1) 0 (by decide)) (by
          change ∃ t, localPC s10 1 = .waitChoosing 0 t
          exact ⟨1, rfl⟩)
      · exact inversionAccess_step s11 (.readWaitNum (i := 1) 0 (by decide)) (by
          change ∃ t, localPC s11 1 = .waitNum 0 t
          exact ⟨1, rfl⟩)
      · exact inversionGrant_step s12 1 1 rfl
    · have he' : events[k]? = some (label, target) := h
      rw [List.getElem?_eq_none (by change 13 ≤ k; omega)] at he'
      contradiction
  · intro k hk i ⟨t, he⟩
    have index : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (let grant : MutualExclusion.Label (signature 2) := ⟨i, .port .output .grant⟩
       have h : some _ = some (grant, t) := he
       have hop := congrArg Prod.fst (Option.some.inj h)
       change _ = (⟨i, .port .output .grant⟩ : MutualExclusion.Label (signature 2)) at hop
       cases hop)
```

#### bounded_bypass

A peer can pass the choosing poll using an earlier observation. A fresh episode cannot pass again while the flag stays true. After the flag clears, the published ticket bounds the remaining bypasses.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2665)

```lean
/-- During the requester's own choosing interval and after its doorway, each
distinct peer can grant at most once in each phase of the same trying episode. -/
theorem bounded_bypass (U : Collection (signature n)) :
    BoundedBypass (machine n) U 2 := by
  intro r run s i step j hne
  let during : Set Nat := {g | g ∈ bypasses r s i j ∧ choosingAt (r.stateAt g) i = true}
  let after : Set Nat := {g | g ∈ bypasses r s i j ∧ (Now r g i).postDoorwayTrying}
  have split : bypasses r s i j ⊆ during ∪ after := by
    intro g hg
    rcases doorway_or_post_after_owned run step hg.1 hg.2.1 with hc | hp
    · exact .inl ⟨hg, ((path_inv run g).choosingSync i).trans hc⟩
    · exact .inr ⟨hg, hp⟩
  have post_not_choosing (k : Nat) (hp : (Now r k i).postDoorwayTrying) :
      choosingAt (r.stateAt k) i = false := by
    rw [(path_inv run k).choosingSync i]
    change (Now r k i).choosing = false
    generalize hh : Now r k i = p at hp ⊢
    cases p <;> simp_all [PC.postDoorwayTrying, PC.choosing]
  have perDuring : ∀ g l : Nat, g ∈ during → l ∈ during → g < l → False := by
    intro g l hg hl hgl
    obtain ⟨hbg, _⟩ := hg
    obtain ⟨hbl, hc⟩ := hl
    obtain ⟨hsg, _, hgrantG⟩ := hbg
    obtain ⟨_, hstay, hgrantL⟩ := hbl
    apply (no_second_grant_while_choosing run hne hgl ?_ hgrantG) hgrantL
    intro k hgk hkl
    have atK := doorway_or_post_after_owned run step (show s < k by omega)
      (fun m hsm hmk => hstay m hsm (hmk.trans hkl.le))
    rcases atK with htrue | hp
    · exact ((path_inv run k).choosingSync i).trans htrue
    · have late := postDoorwayTrying_stable run hkl.le hp
        (fun m hkm hml => ((path_inv run m).regionSync i).symm.trans
          (hstay m (by omega) hml))
      exact False.elim (Bool.noConfusion ((post_not_choosing l late.1).symm.trans hc))
  have perAfter : ∀ g l : Nat, g ∈ after → l ∈ after → g < l → False := by
    intro g l hg hl hgl
    obtain ⟨⟨hsg, _, hgrantG⟩, hpost⟩ := hg
    obtain ⟨⟨_, hstay, hgrantL⟩, _⟩ := hl
    exact no_second_grant_after_doorway run hne hgl hpost
      (fun m hgm hml => ((path_inv run m).regionSync i).symm.trans
        (hstay m (by omega) hml)) hgrantG hgrantL
  have one (S : Set Nat)
      (unique : ∀ g l : Nat, g ∈ S → l ∈ S → g < l → False) :
      S.encard ≤ 1 := by
    apply Set.encard_le_one_iff.mpr
    intro g l hg hl
    rcases lt_trichotomy g l with h | h | h
    · exact (unique g l hg hl h).elim
    · exact h
    · exact (unique l g hl hg h).elim
  exact (Set.encard_mono split).trans
    ((Set.encard_union_le during after).trans (by
      change during.encard + after.encard ≤ (2 : ENat)
      rw [show (2 : ENat) = 1 + 1 by decide]
      exact add_le_add (one during perDuring) (one after perAfter)))
```

#### fifo_after_doorway

A peer still in the remainder region at the doorway boundary must read the waiting process's published ticket in its own next doorway. It cannot receive a grant first.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2442)

```lean
/-- FIFO after the doorway: if `i` is `postDoorwayTrying` and `j` is `.rem` at
boundary `d`, and `i` stays in the trying region through `l`, then `j` cannot
emit `grant` at `l`. -/
theorem fifo_after_doorway {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    {d l : Nat} {i j : Fin n} (hdl : d ≤ l)
    (hpost_d : (Now r d i).postDoorwayTrying) (hrem_d : Now r d j = .rem)
    (htry : ∀ k, d ≤ k → k ≤ l → (Now r k i).region = .trying) :
    ¬ ReplyAt r l j .grant := by
  have hne : i ≠ j := by intro h; subst h; rw [hrem_d] at hpost_d; exact hpost_d
  have hnum_all : ∀ k, d ≤ k → k ≤ l → numberAt (r.stateAt k) i = (Now r d i).ticket := by
    intro k hdk hkl
    exact ((path_inv run k).numberSync i).trans
      (postDoorwayTrying_persist_interval run hdk hpost_d
        (fun m hdm hmk => htry m hdm (Nat.le_trans hmk hkl))).2
  have hpost_l := postDoorwayTrying_imp_postDoorway
    (postDoorwayTrying_persist_interval run hdl hpost_d htry).1
  have ha_d : HigherAfter (Now r d i).ticket i (Now r d j) := by rw [hrem_d]; trivial
  have ha_l := higherAfter_persist_interval run hdl hne
    (fun k hdk hkl => hnum_all k hdk (Nat.le_of_lt hkl)) ha_d
  exact no_grant_of_higherAfter run hne hpost_l (hnum_all l hdl (Nat.le_refl l)) ha_l
```

<a id="bakery-trying-time"></a>

## §10.7 · Bakery trying time · How long can a Bakery request wait?

Time the doorway separately. Afterward, charge a process-step deadline for each change that advances the algorithm, and at most one critical residence per peer.

#### timedDoorway

The door rank decreases whenever the requester takes a controlled step. Its initial value is n+3.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L2923)

```lean
private theorem timedDoorway (run : r.IsExecution (closed (machine n) U))
    (timing : ProcessTiming P r time ℓ) {s : Nat} {i : Fin n}
    (door : 0 < doorWeight (Now r s i)) :
    ∃ d ≥ s, (Now r d i).postDoorwayTrying ∧
      time d ≤ time s + (doorWeight (Now r s i) : ℝ≥0) * ℓ.val ∧
      ∀ k, s ≤ k → k < d → 0 < doorWeight (Now r k i) := by
  generalize rankEq : doorWeight (Now r s i) = rank at door ⊢
  induction rank using Nat.strong_induction_on generalizing s with
  | ind rank ih =>
    have pos : 0 < doorWeight (Now r s i) := rankEq ▸ door
    obtain ⟨k, sk, deadline, stutter, hit⟩ := firstTimedStep run timing
      (.inl (doorWeight_pos_region pos))
    obtain ⟨op, own, move⟩ := ownedLocalMove run hit
    rw [stutter k sk le_rfl] at move
    have desc := (doorWeight_desc_move move (doorWeight_pos_region pos)).2 own (by omega)
    rcases doorWeight_pos_next move pos with stillDoor | post
    · obtain ⟨d, kd, p, due, before⟩ := ih _ (desc.trans_le rankEq.le) (s := k+1) rfl stillDoor
      refine ⟨d, by omega, p, ?_, ?_⟩
      · have ranks : doorWeight (Now r (k+1) i) + 1 ≤ rank := by omega
        calc
          time d ≤ time (k+1) + (doorWeight (Now r (k+1) i) : ℝ≥0) * ℓ.val := due
          _ ≤ time s + ℓ.val + (doorWeight (Now r (k+1) i) : ℝ≥0) * ℓ.val :=
            add_le_add_left deadline _
          _ = time s + ((doorWeight (Now r (k+1) i) : ℝ≥0) + 1) * ℓ.val := by ring
          _ ≤ _ := by
            have castRanks : (doorWeight (Now r (k+1) i) : ℝ≥0) + 1 ≤ (rank : ℝ≥0) := by
              exact_mod_cast ranks
            gcongr
      · intro l sl ld
        by_cases kl : k+1 ≤ l
        · exact before l kl ld
        · rw [stutter l sl (by omega)]
          exact pos
    · refine ⟨k+1, by omega, post, ?_, ?_⟩
      · have ranks : (1 : ℝ≥0) ≤ (rank : ℝ≥0) := by exact_mod_cast (show 1 ≤ rank by omega)
        refine deadline.trans ?_
        calc
          time s + ℓ.val = time s + 1 * ℓ.val := by simp
          _ ≤ _ := by gcongr
      · intro l sl lk
        rw [stutter l sl (by omega)]
        exact pos
```

#### timedPCChange

When nobody holds the resource, a doorway or exit can advance. If only waiting processes remain active, the least published ticket can advance unless an earlier change has already occurred.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L3100)

```lean
private theorem timedPCChange (run : r.IsExecution (closed (machine n) U))
    (timing : ProcessTiming P r time ℓ) {b : Nat}
    (trying : ∃ i, (Now r b i).region = .trying)
    (noHolder : ∀ j, (Now r b j).region ≠ .critical) :
    ∃ k ≥ b, time (k+1) ≤ time b + ℓ.val ∧ ∃ i, Now r (k+1) i ≠ Now r k i := by
  obtain ⟨i, active, productive⟩ := productiveProcess run trying noHolder
  obtain ⟨k, bk, due, _, hit⟩ := firstTimedStep run timing active
  classical
  by_contra never
  have constant : ∀ l, b ≤ l → l ≤ k+1 → ∀ j, Now r l j = Now r b j := by
    intro l bl
    induction bl with
    | refl => exact fun _ _ => rfl
    | @step l bl ih =>
      intro lk j
      have same : Now r (l+1) j = Now r l j := by
        by_contra changed
        exact never ⟨l, bl, (timing.1.mono lk).trans due, j, changed⟩
      exact same.trans (ih (by omega) j)
  obtain ⟨op, own, move⟩ := ownedLocalMove run hit
  exact productive k (constant k bk (by omega)) op own move
    ((constant (k+1) (by omega) le_rfl i).trans (constant k bk (by omega) i).symm)
```

#### timedPostDoorway

A fresh peer request cannot enter first. Count the remaining state changes and charge at most one first return per peer, including an ongoing residence.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L3532)

```lean
private theorem timedPostDoorway (run : r.IsExecution (closed (machine n) U))
    (timing : ProcessTiming P r time ℓ) (returns : TimedReturns r time c)
    {d g : Nat} {i : Fin n} (dg : d ≤ g) (post : (Now r d i).postDoorwayTrying)
    (pending : ∀ k, d ≤ k → k ≤ g → (Now r k i).region = .trying) :
    time (g+1) ≤ time d + (n*(6*n+15) : Nat) * ℓ.val + (n-1 : Nat) * c.val := by
  classical
  let last := g+1
  let steps k := if k = last then 0 else stepCredit r d k
  let residences k := if k = last then 0 else residenceCredit r d k i
  have stepDown (k : Nat) (dk : d ≤ k) (kg : k ≤ g) :=
    stepCredit_step run dk (fun j entry ⟨a,da,ak,old⟩ => by
      by_cases eq : i = j
      · subst j
        have trying := pending k dk kg
        rw [(tryEntryPC run entry).1] at trying
        cases trying
      · exact noSecondRequest run post pending da ak kg old entry)
  have rawMono {k l : Nat} (dk : d ≤ k) (kl : k ≤ l) (lg : l ≤ last) :
      stepCredit r d l ≤ stepCredit r d k := by
    induction kl with
    | refl => exact le_rfl
    | @step l kl ih =>
      exact (stepDown l (dk.trans kl) (by omega)).1.trans (ih (by omega))
  have stepMono {k l : Nat} (dk : d ≤ k) (kl : k ≤ l) (lg : l ≤ last) :
      steps l ≤ steps k := by
    by_cases endL : l = last
    · simp [steps,endL]
    · have endK : k ≠ last := by omega
      simpa [steps,endL,endK] using rawMono dk kl lg
  have resMono {k l : Nat} (kl : k ≤ l) (lg : l ≤ last) :
      residences l ≤ residences k := by
    by_cases endL : l = last
    · simp [residences,endL]
    · have endK : k ≠ last := by omega
      simpa [residences,endL,endK] using
        (residenceCredit_mono (r := r) (d := d) (i := i) kl)
  have stepsPositive {k : Nat} (dk : d ≤ k) (kg : k < last) : 0 < steps k := by
    have pos := episodeCredits_pos (pending k dk (by omega))
    have h := Finset.single_le_sum (f := fun j =>
      episodeCredits (Now r k j) + requestCredit r d k j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [steps,Nat.ne_of_lt kg, ite_false, stepCredit]
    omega
  have jump (k : Nat) (dk : d ≤ k) (kg : k < last) :
      ∃ l, k < l ∧ l ≤ last ∧ steps l ≤ steps k ∧ residences l ≤ residences k ∧
        ((steps l < steps k ∧ time l ≤ time k + ℓ.val) ∨
          (residences l < residences k ∧ time l ≤ time k + c.val)) := by
    by_cases holder : ∃ j, (Now r k j).region = .critical
    · obtain ⟨j, critical⟩ := holder
      have ne : j ≠ i := by
        intro eq
        subst j
        have tr := pending k dk (by omega)
        rw [critical] at tr
        cases tr
      have fresh : ¬ OccurredBy (fun l => RequestAt r l j .release) d k := by
        rintro ⟨a,da,ak,release⟩
        exact notCriticalAfterRelease run ne.symm post pending da ak (by omega) release critical
      obtain ⟨q,kq,release,due⟩ := timedCurrentRelease run timing.1.mono returns critical
      let l := min (q+1) last
      have kl : k < l := by dsimp [l]; omega
      have lg : l ≤ last := min_le_right ..
      refine ⟨l,kl,lg,stepMono dk kl.le lg,resMono kl.le lg,.inr ⟨?_,?_⟩⟩
      · have h := residenceCredit_drop (r := r) (d := d) (i := i) (j := j)
          (show k ≤ q+1 by omega) ne fresh ⟨q,dk.trans kq,by omega,release⟩
        by_cases stop : last ≤ q+1
        · have endL : l = last := min_eq_right stop
          simp [residences,endL, Nat.ne_of_lt kg]
          omega
        · have lq : l = q+1 := min_eq_left (by omega)
          simpa [residences,lq,Nat.ne_of_lt kg,show q+1 ≠ last by omega] using h
      · exact (timing.1.mono (min_le_left ..)).trans due
    · obtain ⟨q,kq,due,changed⟩ := timedPCChange run timing
        ⟨i,pending k dk (by omega)⟩ (fun j h => holder ⟨j,h⟩)
      let l := min (q+1) last
      have kl : k < l := by dsimp [l]; omega
      have lg : l ≤ last := min_le_right ..
      refine ⟨l,kl,lg,stepMono dk kl.le lg,resMono kl.le lg,.inl ⟨?_,?_⟩⟩
      · by_cases stop : last ≤ q+1
        · have endL : l = last := min_eq_right stop
          simpa [steps,endL,Nat.ne_of_lt kg] using stepsPositive dk kg
        · have lq : l = q+1 := min_eq_left (by omega)
          have down := (stepDown q (dk.trans kq) (by omega)).2 changed
          have before := rawMono dk kq (by omega)
          simpa [steps,lq,Nat.ne_of_lt kg,show q+1 ≠ last by omega] using down.trans_le before
      · exact (timing.1.mono (min_le_left ..)).trans due
  have bound := chargeClock (d := d) (g := last) (show d ≤ last by omega) jump
  have stepBound : (steps d : ℝ≥0) ≤ (n*(6*n+15) : Nat) := by
    simp only [steps,show d ≠ last by omega,ite_false]
    exact_mod_cast (stepCredit_bound (r := r) (d := d) (k := d))
  have resBound : (residences d : ℝ≥0) ≤ (n-1 : Nat) := by
    simp only [residences,show d ≠ last by omega,ite_false]
    exact_mod_cast (residenceCredit_bound (r := r) (d := d) (k := d) (i := i))
  refine bound.trans ?_
  gcongr
```

#### trying_time_bound

Combine the doorway and the later waiting period on the same execution, up to the requester's first grant.

[Lean source](../DistributedAlgorithms/MutualExclusion/Bakery.lean#L3628)

```lean
/-- Lynch §10.7, p. 299 (complexity analysis and Exercise 10.27). The first
grant to the original requester occurs within `(n-1)c + 25n²ℓ` of its request
for the atomic single-writer Bakery machine. -/
theorem trying_time_bound (n : Nat) (U : Collection (signature n))
    (ℓ c : Duration) :
    TryingTimeBound (tasks (machine n) U) ℓ c
      ((25 : ℝ≥0) * (n : ℝ≥0)^2 * ℓ.val + (n-1 : Nat) * c.val) := by
  intro r fair time timing returns k i request
  let s := k+1
  have starts : Now r s i = .setChoosing := (tryEntryPC fair.1 request).2
  have active : At r s i = .trying := by
    change regionAt U (r.stateAt s) i = .trying
    rw [(path_inv fair.1 s).regionSync i]
    change (Now r s i).region = .trying
    rw [starts]
    rfl
  have comingBack : HoldersReturn r := by
    intro b j holding
    change regionAt U (r.stateAt b) j = .critical at holding
    rw [(path_inv fair.1 b).regionSync j] at holding
    obtain ⟨q,bq,ret,_⟩ := timedCurrentRelease fair.1 timing.1.mono returns holding
    exact ⟨q,bq,ret⟩
  obtain ⟨j,sj,serves⟩ :=
    ((lemma_10_27 (tasks_process (machine n) U) r fair).1 comingBack) s i active
  classical
  let ex : ∃ q, s ≤ q ∧ ReplyAt r q i .grant := ⟨j,sj,serves⟩
  let g := Nat.find ex
  have first : FirstFrom (fun q => ReplyAt r q i .grant) s g :=
    ⟨(Nat.find_spec ex).1,(Nat.find_spec ex).2,fun q sq qg hit => Nat.find_min ex qg ⟨sq,hit⟩⟩
  have startDoor : 0 < doorWeight (Now r s i) := by rw [starts]; simp [doorWeight]
  obtain ⟨d,sd,post,doorDue,before⟩ := timedDoorway fair.1 timing startDoor
  have dg : d ≤ g := by
    by_contra late
    obtain ⟨t, pc,_⟩ := grantPC fair.1 first.2.1
    have hd := before g first.1 (by omega)
    rw [pc] at hd
    simp [doorWeight] at hd
  have halt := timedPostDoorway fair.1 timing returns dg post
    (fun l dl lg => tryingUntil fair.1 (sd.trans dl) (by rw [starts]; rfl)
      (fun h sh hl => first.2.2 h sh (hl.trans_le lg)))
  refine ⟨g,first,?_⟩
  have npos : 1 ≤ n := by have := i.isLt; omega
  have nleSq : n ≤ n*n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n npos
  have coefficient : (n+3) + n*(6*n+15) ≤ 25*n^2 := by nlinarith
  have realCoefficient :
      ((n+3 : Nat) : ℝ≥0) + (n*(6*n+15) : Nat) ≤ 25 * (n : ℝ≥0)^2 := by
    exact_mod_cast coefficient
  rw [starts] at doorDue
  simp only [doorWeight] at doorDue
  calc
    time (g+1) ≤ time d + (n*(6*n+15) : Nat) * ℓ.val + (n-1 : Nat) * c.val := halt
    _ ≤ time s + (n+3 : Nat) * ℓ.val + (n*(6*n+15) : Nat) * ℓ.val + (n-1 : Nat) * c.val :=
      add_le_add_left (add_le_add_left doorDue _) _
    _ = time s + (((n+3 : Nat) : ℝ≥0) + (n*(6*n+15) : Nat)) * ℓ.val + (n-1 : Nat) * c.val := by
      push_cast
      ring
    _ ≤ _ := by
      rw [← add_assoc]
      gcongr
```

<a id="bakery-safe-registers"></a>

## §10.7 · Bakery with safe registers · Why does Bakery work when a read overlaps a write?

Each access has a begin and an end. Track which writes can overlap each poll, then follow the ticket order and the progress of the least remaining contender.

#### Step

A writer marks pending reads of its own register as overlapped. A read starting during a write records that overlap as well.

[Lean source](../DistributedAlgorithms/MutualExclusion/BakerySafe.lean#L185)

```lean
/-- Single-step transition relation with safe-register begin/end semantics:
- A write begins in `beginWrite` (marking all concurrent readers of `x` as overlapped)
  and updates `reg x` and `pc i` upon `endWrite`.
- A read begins in `beginRead` (recording whether a write to `x` is already pending)
  and completes in `endRead`: if clean (`ov = false`), it must return `s.reg x`;
  if overlapped (`ov = true`), it may return any value `v : Reg.Value x`. -/
inductive Step : State n → Action n → State n → Prop where
  | tryReq (s : State n) (i : Fin n) :
      s.pending i = .idle →
      s.pc i = .rem →
      Step s (.tryReq i)
        { s with
          pc := updateFn s.pc i .setChoosing
          region := updateFn s.region i .trying }
  | beginWrite (s : State n) (i : Fin n) (x : Reg n) (a : Access i x) (hw : a.writes = true) :
      s.pending i = .idle →
      a.ready (s.pc i) →
      Step s (.beginWrite i x a hw)
        { s with
          pending := markOverlapExcept s.pending i (.write a hw) x }
  | endWrite (s : State n) (i : Fin n) (x : Reg n) (a : Access i x) (hw : a.writes = true) :
      s.pending i = .write a hw →
      Step s (.endWrite i x a hw)
        { s with
          pc := updateFn s.pc i (a.result (s.pc i) (s.reg x)).1
          reg := updateReg s.reg x (a.result (s.pc i) (s.reg x)).2
          pending := updatePending s.pending i .idle }
  | beginRead (s : State n) (i : Fin n) (x : Reg n) (a : Access i x) (hr : a.writes = false) :
      s.pending i = .idle →
      a.ready (s.pc i) →
      Step s (.beginRead i x a hr)
        { s with
          pending := updatePending s.pending i (.read a hr (writePending s x)) }
  | endRead (s : State n) (i : Fin n) (x : Reg n) (a : Access i x) (hr : a.writes = false)
      (ov : Bool) (v : Reg.Value x) :
      s.pending i = .read a hr ov →
      (ov = false → v = s.reg x) →
      Step s (.endRead i x a hr v)
        { s with
          pc := updateFn s.pc i (a.result (s.pc i) v).1
          pending := updatePending s.pending i .idle }
  | grant (s : State n) (i : Fin n) (t : Nat) :
      s.pending i = .idle →
      s.pc i = .grant t →
      Step s (.grant i)
        { s with
          pc := updateFn s.pc i (.critical t)
          region := updateFn s.region i .critical }
  | exitReq (s : State n) (i : Fin n) (t : Nat) :
      s.pending i = .idle →
      s.pc i = .critical t →
      Step s (.exitReq i)
        { s with
          pc := updateFn s.pc i (.reset t)
          region := updateFn s.region i .exit }
  | done (s : State n) (i : Fin n) :
      s.pending i = .idle →
      s.pc i = .done →
      Step s (.done i)
        { s with
          pc := updateFn s.pc i .rem
          region := updateFn s.region i .remainder }
```

#### overlap_read_arbitrary_witness

A peer scans a number while its owner writes 1. The scan can return 42 even though the old value is 0 and the new value is 1.

[Lean source](../DistributedAlgorithms/MutualExclusion/BakerySafe.lean#L400)

```lean
/-- Positive legal overlap witness: `p1`'s scan read of `number p0` overlaps
`p0`'s write of `1` (changing `number p0` from stable value `0` to stable value `1`),
and legally returns `42` (unequal to both `0` and `1`). -/
theorem overlap_read_arbitrary_witness :
    ∃ s_pre s_post : State 2,
      Reachable s_pre ∧
      s_pre.reg (.number p0) = 1 ∧
      Step s_pre (.endRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl 42) s_post ∧
      s_post.pc p1 = .writeNum 42 ∧
      (42 : Nat) ≠ 0 ∧ (42 : Nat) ≠ 1 := by
  obtain ⟨s8, r8, hpc0, hpend0, hpc1, hpend1, _⟩ := reach_overlap_setup
  have st9 : Step s8 (.beginWrite p0 (.number p0) .writeNumber rfl) _ :=
    Step.beginWrite s8 p0 (.number p0) .writeNumber rfl hpend0 ⟨0, hpc0⟩
  let s9 := { s8 with pending := markOverlapExcept s8.pending p0 (.write .writeNumber rfl) (.number p0) }
  have r9 : Reachable s9 := Reachable.step r8 st9
  have hs9_pend1 : s9.pending p1 = .idle := by
    simp [s9, p1_ne_p0, hpend1, Pending.markOverlap]
  have hs9_wp : writePending s9 (.number p0) = true := by
    simp [writePending, Reg.owner, s9, Pending.isWriting]
  have st10 : Step s9 (.beginRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl) _ :=
    Step.beginRead s9 p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl hs9_pend1 ⟨0, hpc1⟩
  let s10 := { s9 with
    pending := updatePending s9.pending p1
      (.read (.readScanNum p0 p0_ne_p1) rfl (writePending s9 (.number p0))) }
  have r10 : Reachable s10 := Reachable.step r9 st10
  have hs10_pend0 : s10.pending p0 = .write .writeNumber rfl := by
    simp [s10, s9, p0_ne_p1]
  have st11 : Step s10 (.endWrite p0 (.number p0) .writeNumber rfl) _ :=
    Step.endWrite s10 p0 (.number p0) .writeNumber rfl hs10_pend0
  let s11 := { s10 with
    pc := updateFn s10.pc p0 (Access.writeNumber.result (s10.pc p0) (s10.reg (.number p0))).1
    reg := updateReg s10.reg (.number p0) (Access.writeNumber.result (s10.pc p0) (s10.reg (.number p0))).2
    pending := updatePending s10.pending p0 .idle }
  have r11 : Reachable s11 := Reachable.step r10 st11
  have hs11_reg0 : s11.reg (.number p0) = 1 := by
    simp [s11, s10, s9, hpc0, Access.result]
  have hs11_pend1 : s11.pending p1 = .read (.readScanNum p0 p0_ne_p1) rfl true := by
    simp [s11, s10, p1_ne_p0, hs9_wp]
  have st12 : Step s11 (.endRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl 42) _ :=
    Step.endRead s11 p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl true 42 hs11_pend1
      (fun h => by cases h)
  refine ⟨s11, _, r11, hs11_reg0, st12, ?_, by decide, by decide⟩
  have hpc : s11.pc p1 = .scanNum p0 0 := by
    simpa [s11, s10, s9, p1_ne_p0] using hpc1
  change ((Access.readScanNum p0 p0_ne_p1).result (s11.pc p1) 42).1 = _
  rw [hpc]
  rfl
```

#### clean_read_excludes_arbitrary

If that scan starts after the write completes, it can only return 1.

[Lean source](../DistributedAlgorithms/MutualExclusion/BakerySafe.lean#L448)

```lean
/-- Clean counterpart to `overlap_read_arbitrary_witness`: when `p0` completes its
write of `1` before `p1` starts reading `number p0`, `p1`'s read is clean and
cannot return `42` (it must return `1`). -/
theorem clean_read_excludes_arbitrary :
    ∃ s_clean : State 2,
      Reachable s_clean ∧
      s_clean.reg (.number p0) = 1 ∧
      (∀ v s', Step s_clean (.endRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl v) s' → v = 1) ∧
      ¬ ∃ s', Step s_clean (.endRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl 42) s' := by
  obtain ⟨s8, r8, hpc0, hpend0, hpc1, hpend1, _⟩ := reach_overlap_setup
  have st9 : Step s8 (.beginWrite p0 (.number p0) .writeNumber rfl) _ :=
    Step.beginWrite s8 p0 (.number p0) .writeNumber rfl hpend0 ⟨0, hpc0⟩
  let s9 := { s8 with pending := markOverlapExcept s8.pending p0 (.write .writeNumber rfl) (.number p0) }
  have r9 : Reachable s9 := Reachable.step r8 st9
  have st10 : Step s9 (.endWrite p0 (.number p0) .writeNumber rfl) _ :=
    Step.endWrite s9 p0 (.number p0) .writeNumber rfl (by simp [s9])
  let s10 := { s9 with
    pc := updateFn s9.pc p0 (Access.writeNumber.result (s9.pc p0) (s9.reg (.number p0))).1
    reg := updateReg s9.reg (.number p0) (Access.writeNumber.result (s9.pc p0) (s9.reg (.number p0))).2
    pending := updatePending s9.pending p0 .idle }
  have r10 : Reachable s10 := Reachable.step r9 st10
  have hs10_pend1 : s10.pending p1 = .idle := by
    simp [s10, s9, p1_ne_p0, hpend1, Pending.markOverlap]
  have hs10_pc1 : s10.pc p1 = .scanNum p0 0 := by
    simp [s10, s9, p1_ne_p0, hpc1]
  have hs10_wp : writePending s10 (.number p0) = false := by
    simp [writePending, Reg.owner, s10, Pending.isWriting]
  have hs10_reg0 : s10.reg (.number p0) = 1 := by
    simp [s10, s9, hpc0, Access.result]
  have st11 : Step s10 (.beginRead p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl) _ :=
    Step.beginRead s10 p1 (.number p0) (.readScanNum p0 p0_ne_p1) rfl hs10_pend1 ⟨0, hs10_pc1⟩
  let s11 := { s10 with
    pending := updatePending s10.pending p1
      (.read (.readScanNum p0 p0_ne_p1) rfl (writePending s10 (.number p0))) }
  have r11 : Reachable s11 := Reachable.step r10 st11
  have hs11_clean : s11.pending p1 = .read (.readScanNum p0 p0_ne_p1) rfl false := by
    simp [s11, hs10_wp]
  refine ⟨s11, r11, hs10_reg0, ?_, ?_⟩
  · intro v s' hst
    have hv := clean_read_returns_stable hs11_clean hst
    simpa [s11, hs10_reg0] using hv
  · rintro ⟨s', hst⟩
    have hv := clean_read_returns_stable hs11_clean hst
    rw [hs10_reg0] at hv
    exact (by decide : (42 : Nat) ≠ 1) hv
```

#### mutual_exclusion

Each critical process has certified its peers. For two critical processes, the resulting strict ticket comparisons would point in both directions.

[Lean source](../DistributedAlgorithms/MutualExclusion/BakerySafe.lean#L1968)

```lean
/-- Lynch Theorem 10.28 / Exercise 10.24 (Mutual Exclusion): at most one process
is in the critical region in any reachable state of the safe-register Bakery system. -/
theorem mutual_exclusion {s : State n} (hreach : Reachable s) {i j : Fin n}
    (hi : s.region i = .critical) (hj : s.region j = .critical) : i = j := by
  by_contra hne
  have inv := reachable_inv hreach
  obtain ⟨t₁, hpci⟩ := pc_eq_critical_of_region inv hi
  obtain ⟨t₂, hpcj⟩ := pc_eq_critical_of_region inv hj
  have h1 : lexLt t₁ i t₂ j := by
    have hcert : CertifiedOrOverlapWait s i j := .inl (by rw [hpci]; exact Ne.symm hne)
    have hpn : (s.pc j).postNumber := by rw [hpcj]; trivial
    have hlex := inv.certifiedInv i j hcert hpn
    rwa [hpci, hpcj] at hlex
  have h2 : lexLt t₂ j t₁ i := by
    have hcert : CertifiedOrOverlapWait s j i := .inl (by rw [hpcj]; exact hne)
    have hpn : (s.pc i).postNumber := by rw [hpci]; trivial
    have hlex := inv.certifiedInv j i hcert hpn
    rwa [hpcj, hpci] at hlex
  exact lexLt_asymm h1 h2
```

#### individual_trying_progress

If a request stayed pending, later contenders would read its stable ticket. The least permanent contender would eventually finish polling.

[Lean source](../DistributedAlgorithms/MutualExclusion/BakerySafeProgress.lean#L1449)

```lean
/-- Individual trying progress: under weak process-step fairness and critical
user release, any trying process eventually enters `critical`. -/
theorem individual_trying_progress {p : Path n} (fair : ProcessFair p)
    (cfair : CritFair p) {i : Fin n} {k₀ : Nat}
    (htry : (p.state k₀).region i = .trying) :
    ∃ l ≥ k₀, p.act l = some (.grant i) ∧ (p.state (l + 1)).region i = .critical :=
  individual_trying_progress_from fair (fun j k _ h => cfair j k (Nat.zero_le _) h) htry
```

#### theorem_10_28_safe

Cyclic users follow the request, grant, release, and completion protocol. A request cannot starve while holders continue returning the resource.

[Lean source](../DistributedAlgorithms/MutualExclusion/BakerySafeProgress.lean#L1457)

```lean
/-- Theorem 10.28 in the safe-register setting of Lynch §10.7 and
Exercise 10.24. The cyclic interface and mutual exclusion hold for every
reachable prefix. Weak process fairness suffices for exit. Entry is
individual when users return the resource, and some grant occurs from a
trying state with no critical user. -/
theorem theorem_10_28_safe (n : Nat) :
    (∀ (s : State n), Reachable s → ∀ i j, s.region i = .critical →
      s.region j = .critical → i = j) ∧
    (∀ (s t : State n) (a : Action n), Reachable s → Step s a t →
      ∀ i, Cyclic i (s.region i) a (t.region i)) ∧
    (∀ (p : Path n), ProcessFair p →
      (∀ k i, (p.state k).region i = .exit →
        ∃ l ≥ k, p.act l = some (.done i)) ∧
      (CritFair p → ∀ k i, (p.state k).region i = .trying →
        ∃ l ≥ k, p.act l = some (.grant i)) ∧
      (∀ k, (∃ i, (p.state k).region i = .trying) →
        (∀ i, (p.state k).region i ≠ .critical) →
        ∃ l ≥ k, ∃ i, p.act l = some (.grant i))) := by
  refine ⟨fun _ h _ _ hi hj => mutual_exclusion h hi hj,
    fun _ _ _ reach step => reachable_cyclic reach step, ?_⟩
  intro p fair
  refine ⟨?_, ?_, ?_⟩
  · intro k i h
    obtain ⟨l, hkl, done, _⟩ := individual_exit_progress fair h
    exact ⟨l, hkl, done⟩
  · intro returns k i h
    obtain ⟨l, hkl, grant, _⟩ := individual_trying_progress fair returns h
    exact ⟨l, hkl, grant⟩
  · intro k trying noCritical
    by_contra noGrant
    have noLaterCritical : ∀ l ≥ k, ∀ i, (p.state l).region i ≠ .critical := by
      intro l hkl
      induction hkl with
      | refl => exact noCritical
      | @step m hkm ih =>
        intro i hc
        have step := p.valid m
        cases hact : p.act m with
        | none =>
          rw [hact] at step
          exact ih i (step ▸ hc)
        | some a =>
          rw [hact] at step
          have cyclic := reachable_cyclic (p.reachable m) step i
          have noOld := ih i
          have isGrant : a = .grant i := by
            cases a <;> dsimp [Cyclic] at cyclic
            all_goals
              first
              | exact (noOld (cyclic.symm.trans hc)).elim
              | split at cyclic
                · first
                  | exact congrArg Action.grant ‹_ = _›
                  | exact (Region.noConfusion (cyclic.2.symm.trans hc))
                · exact (noOld (cyclic.symm.trans hc)).elim
          exact noGrant ⟨m, hkm, i, isGrant ▸ hact⟩
    obtain ⟨i, hi⟩ := trying
    have returns : CritFairFrom p k := fun j l hkl hc => (noLaterCritical l hkl j hc).elim
    obtain ⟨l, hkl, grant, _⟩ := individual_trying_progress_from fair returns hi
    exact noGrant ⟨l, hkl, i, grant⟩
```

<a id="register-count-single-writer"></a>

## §10.8 · Single-writer register-count lower bound · Why must every process have a register it can write?

Run one process alone from an idle state. A fairly scheduled requester can enter. If it could enter without writing, the other processes would see exactly what they saw before it entered. From that same view a peer can reach its own critical region without disturbing the first process. Fixed register owners then turn the necessary writes into n distinct registers.

#### lemma_10_29

Start with everyone in the remainder region. Let only the chosen process request. Ordinary progress in a fair continuation forces a grant.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L419)

```lean
/-- Lynch Lemma 10.29 (p. 301): from any reachable idle state of the canonical
permissive cyclic user collection, any process `i` has a finite solo execution
emitting `grant` and reaching its critical region. -/
theorem lemma_10_29 {A : Machine M} (sol : Solves A) {s : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) s) (hidle : Idle (cyclic M) s) (i : Fin n) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧
      (∀ a ∈ as, a.1 = i) ∧
      ⟨i, .port .output .grant⟩ ∈ as ∧
      regionAt (cyclic M) t i = .critical := by
  obtain ⟨z, pref, hinit, execPref⟩ := hreach
  obtain ⟨s₁, stTry, hTryI, hRest, _⟩ := try_step_cyclic A (hidle i)
  have run₁ : InitialExecution (closed A (cyclic M)) z
      (pref ++ [⟨i, .port .input .tryEntry⟩]) s₁ :=
    ⟨hinit, execPref.snoc stTry⟩
  obtain ⟨r, k, hfair, hatk, _⟩ := returning_extension run₁
  have hret : Retired (r.stateAt k) := by
    intro j
    rw [hatk]
    rfl
  have hAtI : At r k i = .trying := by
    change regionAt (returning M) (r.stateAt k) i = .trying
    rw [hatk]
    exact hTryI
  have hAtOther : ∀ j, j ≠ i → At r k j = .remainder := by
    intro j ne
    change regionAt (returning M) (r.stateAt k) j = .remainder
    rw [hatk]
    exact (hRest j ne).trans (hidle j)
  have hNoCrit : ∀ j, At r k j ≠ .critical := by
    intro j
    by_cases eq : j = i
    · subst j
      rw [hAtI]
      intro h; cases h
    · rw [hAtOther j eq]
      intro h; cases h
  obtain ⟨l, hkl, j, t, he⟩ :=
    sol.entryProgress (returning M) (tasks A (returning M))
      (tasks_process A (returning M)) r hfair k ⟨i, hAtI⟩ hNoCrit
  have hSoloEvent : ∀ {m : Nat}, k ≤ m → ∀ a u, r.events.get? m = some (a, u) → a.1 = i := by
    intro m hm a u hmu
    by_contra hne
    exact (retired_remainder_frozen sol hfair.1 hret (hAtOther a.1 hne) hm).2 a u hmu rfl
  have hji : j = i := hSoloEvent hkl ⟨j, .port .output .grant⟩ t he
  subst j
  obtain ⟨bs₀, execRet₀, hmem₀⟩ := path_segment hfair.1.2 hkl
  have hstGrant := hfair.1.2 l ⟨i, .port .output .grant⟩ t he
  have execRet : Execution (closed A (returning M)) (r.stateAt k)
      (bs₀ ++ [⟨i, .port .output .grant⟩]) t :=
    execRet₀.snoc hstGrant
  have hSoloBs : ∀ a ∈ bs₀ ++ [⟨i, .port .output .grant⟩], a.1 = i := by
    intro a ha
    cases List.mem_append.mp ha with
    | inl h =>
      obtain ⟨m, u, hkm, _, hmu⟩ := hmem₀ a h
      exact hSoloEvent hkm a u hmu
    | inr h =>
      exact congrArg Sigma.fst (List.mem_singleton.mp h)
  have hCritRet : regionAt (returning M) t i = .critical :=
    (returning M).receives hstGrant.2.1
  have execCyclic : Execution (closed A (cyclic M)) s₁
      (bs₀ ++ [⟨i, .port .output .grant⟩]) (toCyclic (returning M) t) := by
    have h := toCyclic_exec execRet
    rw [hatk, toCyclic_copyState] at h
    exact h
  refine ⟨⟨i, .port .input .tryEntry⟩ :: (bs₀ ++ [⟨i, .port .output .grant⟩]),
    toCyclic (returning M) t, .cons stTry execCyclic, ?_,
    List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr List.mem_cons_self)), hCritRet⟩
  intro a ha
  cases List.mem_cons.mp ha with
  | inl eq => exact congrArg Sigma.fst eq
  | inr mem => exact hSoloBs a mem
```

#### lemma_10_30

If the process state, user state and heap match those at a reachable idle state, replay that state’s solo entry and reach the critical region.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L493)

```lean
/-- Lynch Lemma 10.30: an idle view suffices for a solo entry.
The replay uses the same finite action list as the genuinely idle execution. -/
theorem lemma_10_30 {A : Machine M} (sol : Solves A)
    {s idle : Config (cyclic M)} {i : Fin n}
    (idleReach : Reachable A (cyclic M) idle) (idleState : Idle (cyclic M) idle)
    (same : SameView (cyclic M) i idle s) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧
      (∀ a ∈ as, a.1 = i) ∧ ⟨i, .port .output .grant⟩ ∈ as ∧
      regionAt (cyclic M) t i = .critical := by
  obtain ⟨as, u, path, solo, grant, critical⟩ := lemma_10_29 sol idleReach idleState i
  obtain ⟨t, replay, finalView, _⟩ := replay_solo same path solo
  exact ⟨as, t, replay, solo, grant, finalView.2.1.symm.trans critical⟩
```

#### lemma_10_31

A write-free solo entry leaves the heap and all peer states unchanged. Replay a peer continuation while the first process stays critical.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L676)

```lean
/-- Lynch Lemma 10.31 (p. 301): for `n ≥ 2`, from any reachable state where
process `i` is in its remainder region, any finite solo execution of `i` that
reaches its critical region contains a write access. -/
theorem lemma_10_31 {A : Machine M} {U : Collection M} (hn : 2 ≤ n) (sol : Solves A)
    (rw : ReadWrite A) {s t : Config U} {as : List (Label M)} {i : Fin n}
    (hreach : Reachable A U s)
    (hrem : regionAt U s i = .remainder)
    (execI : Execution (closed A U) s as t)
    (hsolo : ∀ a ∈ as, a.1 = i)
    (hcrit : regionAt U t i = .critical) :
    ∃ a ∈ as, IsWrite rw a := by
  by_contra hno
  have hnoW : ∀ a ∈ as, ¬ IsWrite rw a := fun a ha hw => hno ⟨a, ha, hw⟩
  let sC : Config (cyclic M) := toCyclic U s
  let tC : Config (cyclic M) := toCyclic U t
  have hreachC : Reachable A (cyclic M) sC := toCyclic_reachable hreach
  have execIC : Execution (closed A (cyclic M)) sC as tC := toCyclic_exec execI
  have hheap : tC.1.heap = sC.1.heap := exec_heap_eq_of_no_write rw execIC hnoW
  have hagree : AgreeOn (cyclic M) (· ≠ i) sC tC := by
    refine ⟨?_, hheap.symm⟩
    intro j hji
    have hnoJ : ∀ a ∈ as, a.1 ≠ j := fun a ha eq => hji ((hsolo a ha).symm.trans eq).symm
    have ⟨hp, hu⟩ := exec_frame_other execIC hnoJ
    exact ⟨hp.symm, hu.symm⟩
  obtain ⟨j, bs, u, hji, execPeer, hnoI, hcritJ⟩ :=
    exists_peer_to_critical hn sol hreachC hrem
  obtain ⟨v, execReplay, hagreeUV, hframeI⟩ :=
    replay_exec_on hagree execPeer hnoI
  obtain ⟨z, pref, hinit, execPref⟩ := hreachC
  have hreachV : Reachable A (cyclic M) v :=
    ⟨z, pref ++ (as ++ bs), hinit, execAppend execPref (execAppend execIC execReplay)⟩
  have hcritVi : regionAt (cyclic M) v i = .critical := by
    have hi : v.2 i = tC.2 i := (hframeI i (fun h => h rfl)).2
    exact (congrArg (cyclic M).region hi).trans hcrit
  have hcritVj : regionAt (cyclic M) v j = .critical := by
    have hj : u.2 j = v.2 j := (hagreeUV.1 j hji).2
    exact (congrArg (cyclic M).region hj.symm).trans hcritJ
  exact hji (sol.mutex (cyclic M) v hreachV i j hcritVi hcritVj).symm
```

#### theorem_10_32

Choose a register written on each process’s solo path. Fixed owners make the resulting map from processes to registers injective.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L717)

```lean
/-- Lynch Theorem 10.32 (p. 302): any mutual exclusion algorithm for
`n ≥ 2` processes using atomic single-writer read/write registers requires at
least `n` shared registers. -/
theorem theorem_10_32 [Fintype M.Var] (hn : 2 ≤ n) (A : Machine M) (sol : Solves A)
    (rw : ReadWrite A) (sw : SingleWriter rw) :
    n ≤ Fintype.card M.Var := by
  obtain ⟨s₀, hs₀⟩ := (closed A (cyclic M)).initialized
  have hreach₀ : Reachable A (cyclic M) s₀ := ⟨s₀, [], hs₀, .nil s₀⟩
  have hidle₀ : Idle (cyclic M) s₀ := fun j => hs₀.2 j
  have hex : ∀ i : Fin n, ∃ x : M.Var, sw.owner x = i := by
    intro i
    obtain ⟨as, t, execI, hsolo, _, hcrit⟩ := lemma_10_29 sol hreach₀ hidle₀ i
    obtain ⟨a, haMem, x, hwx⟩ :=
      lemma_10_31 hn sol rw hreach₀ (hidle₀ i) execI hsolo hcrit
    exact ⟨x, (writesVar_owner sw hwx).trans (hsolo a haMem)⟩
  obtain ⟨reg, hreg⟩ := Classical.skolem.mp hex
  have hinj : Function.Injective reg := by
    intro i j hij
    rw [← hreg i, ← hreg j, hij]
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Fintype.card M.Var := Fintype.card_le_of_injective reg hinj
```

<a id="register-count-multi-writer"></a>

## §10.8.3 · Multi-writer register-count lower bound · Why do multiple writers still need n registers?

A process covers a register when it is poised to write it. A block of pending writes can erase an intervening process’s writes to the covered registers. That process must therefore be poised to write a fresh register before it can enter. To keep its pending write while extending the cover, repeat the construction until two candidate fresh registers agree.

#### block_erases_covered_diff

Replay the pending writes from two configurations. Using the same outcomes restores agreement on every covered cell, while noncovered cells keep their old values.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L980)

```lean
/-- Replaying a covering block from `q` and from `u` (which agrees with `q` on the
covering actors and on all uncovered cells) erases all heap differences on covered
cells and yields `AgreeOn` for every actor set `P` on which `q` and `u` agreed. -/
theorem block_erases_covered_diff {A : Machine M} (rw : ReadWrite A)
    {k : Nat} (hk : k ≤ n) {q u : Config (cyclic M)} (c : PrefixCover A rw k q)
    {P : Fin n → Prop}
    (hlocal : ∀ (i : Fin n), i.val < k → u.1.proc i = q.1.proc i ∧ u.2 i = q.2 i)
    (hother : ∀ (j : Fin n), k ≤ j.val → P j → q.1.proc j = u.1.proc j ∧ q.2 j = u.2 j)
    (hheap : ∀ y, ¬ c.covered y → u.1.heap y = q.1.heap y) :
    ∃ (bsQ bsU : List (Label M)) (qBlk uBlk : Config (cyclic M)),
      Execution (closed A (cyclic M)) q bsQ qBlk ∧
      (∀ b ∈ bsQ, b.1.val < k) ∧
      Execution (closed A (cyclic M)) u bsU uBlk ∧
      (∀ b ∈ bsU, b.1.val < k) ∧
      AgreeOn (cyclic M) P qBlk uBlk ∧
      (∀ (j : Fin n), k ≤ j.val → qBlk.1.proc j = q.1.proc j ∧ qBlk.2 j = q.2 j) ∧
      (∀ (j : Fin n), k ≤ j.val → uBlk.1.proc j = u.1.proc j ∧ uBlk.2 j = u.2 j) := by
  obtain ⟨bsQ, qBlk, execQ, actQ, qProcCov, qProcOut, qHeapCov, qHeapOut⟩ :=
    replay_prefix_block rw hk c k (Nat.le_refl k) (u := q) (fun _ _ => ⟨rfl, rfl⟩)
  obtain ⟨bsU, uBlk, execU, actU, uProcCov, uProcOut, uHeapCov, uHeapOut⟩ :=
    replay_prefix_block rw hk c k (Nat.le_refl k) (u := u) hlocal
  refine ⟨bsQ, bsU, qBlk, uBlk, execQ, actQ, execU, actU, ?_, qProcOut, uProcOut⟩
  refine ⟨?_, ?_⟩
  · intro j hpj
    by_cases hjk : j.val < k
    · have h1 := qProcCov j hjk
      have h2 := uProcCov j hjk
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · have hge : k ≤ j.val := Nat.le_of_not_lt hjk
      have h1 := qProcOut j hge
      have h2 := uProcOut j hge
      have h3 := hother j hge hpj
      exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩
  · funext y
    by_cases hcov : c.covered y
    · obtain ⟨i, hi, rfl⟩ := hcov
      exact (qHeapCov i hi).trans (uHeapCov i hi).symm
    · have h1 := qHeapOut y (fun i hi eq => hcov ⟨i, hi, eq⟩)
      have h2 := uHeapOut y (fun i hi eq => hcov ⟨i, hi, eq⟩)
      have h3 := hheap y hcov
      exact h1.trans (h3.symm.trans h2.symm)
```

#### exists_poised_outside_cover

A process outside the covering set can enter alone from an idle view. If it only writes covered cells, the block erases its writes and lets a peer enter while it still holds the resource. Stop before the first write outside the cover.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L1043)

```lean
/-- In a cover state with an idle view for an outside process, that process
can reach its first poised write to an uncovered register. -/
theorem exists_poised_outside_cover {A : Machine M} (hn : 2 ≤ n)
    (sol : Solves A) (rw : ReadWrite A)
    {k : Nat} (hk : k ≤ n) {q shadow : Config (cyclic M)}
    (hreachQ : Reachable A (cyclic M) q)
    (hreachH : Reachable A (cyclic M) shadow)
    (hidleH : Idle (cyclic M) shadow)
    (hagree : AgreeOn (cyclic M) (fun m => k ≤ m.val) shadow q)
    (c : PrefixCover A rw k q)
    (p : Fin n) (hp : k ≤ p.val) :
    ∃ (pref : List (Label M)) (q' : Config (cyclic M)) (x : M.Var)
      (_pw : PoisedWrite A rw q' p x),
      Execution (closed A (cyclic M)) q pref q' ∧
      (∀ a ∈ pref, a.1 = p) ∧
      (∀ y, ¬ c.covered y → q'.1.heap y = q.1.heap y) ∧
      ¬ c.covered x := by
  have hsame : SameView (cyclic M) p shadow q :=
    ⟨(hagree.1 p hp).1, (hagree.1 p hp).2, hagree.2⟩
  obtain ⟨as, tP, execP, hsoloP, _, hcritP⟩ := lemma_10_30 sol hreachH hidleH hsame
  have hhas : ∃ a ∈ as, ∃ x, WritesVar rw a x ∧ ¬ c.covered x := by
    by_contra hno
    have hallCov : ∀ a ∈ as, ∀ x, WritesVar rw a x → c.covered x := by
      intro a ha x hwx
      by_contra hnc
      exact hno ⟨a, ha, x, hwx, hnc⟩
    have hheapP : ∀ y, ¬ c.covered y → tP.1.heap y = q.1.heap y :=
      exec_heap_eq_outside rw execP hallCov
    have hframeP : ∀ j, j ≠ p → tP.1.proc j = q.1.proc j ∧ tP.2 j = q.2 j := by
      intro j hjp
      exact exec_frame_other execP (fun a ha eq => hjp ((hsoloP a ha).symm.trans eq).symm)
    have hlocalP : ∀ (i : Fin n), i.val < k →
        tP.1.proc i = q.1.proc i ∧ tP.2 i = q.2 i := by
      intro i hi
      exact hframeP i (fun eq =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hp) (congrArg Fin.val eq))
    obtain ⟨bsQ, bsT, qBlk, tBlk, execQBlk, _, execTBlk, _, hagreeBlk, qProcOut, tProcOut⟩ :=
      block_erases_covered_diff rw hk c (P := (· ≠ p)) hlocalP
        (fun j _ hjp => ⟨(hframeP j hjp).1.symm, (hframeP j hjp).2.symm⟩) hheapP
    obtain ⟨z, prefQ, hinitQ, execPrefQ⟩ := hreachQ
    have hreachQBlk : Reachable A (cyclic M) qBlk :=
      ⟨z, prefQ ++ bsQ, hinitQ, execAppend execPrefQ execQBlk⟩
    have hremQBlk : regionAt (cyclic M) qBlk p = .remainder :=
      (congrArg (cyclic M).region ((qProcOut p hp).2.trans (hagree.1 p hp).2.symm)).trans
        (hidleH p)
    obtain ⟨j, bsPeer, uPeer, hjp, execPeer, hnoP, hcritJ⟩ :=
      exists_peer_to_critical hn sol hreachQBlk hremQBlk
    obtain ⟨v, execReplay, hagreeUV, hframeV⟩ :=
      replay_exec_on hagreeBlk execPeer hnoP
    have hreachV : Reachable A (cyclic M) v :=
      ⟨z, prefQ ++ (as ++ (bsT ++ bsPeer)), hinitQ,
        execAppend execPrefQ (execAppend execP (execAppend execTBlk execReplay))⟩
    have hcritVp : regionAt (cyclic M) v p = .critical := by
      have hp1 : v.2 p = tBlk.2 p := (hframeV p (fun h => h rfl)).2
      have hp2 : tBlk.2 p = tP.2 p := (tProcOut p hp).2
      exact (congrArg (cyclic M).region (hp1.trans hp2)).trans hcritP
    have hcritVj : regionAt (cyclic M) v j = .critical := by
      have hj : uPeer.2 j = v.2 j := (hagreeUV.1 j hjp).2
      exact (congrArg (cyclic M).region hj.symm).trans hcritJ
    exact hjp (sol.mutex (cyclic M) v hreachV p j hcritVp hcritVj).symm
  obtain ⟨pref, q', next, i, x, op, execPref, hsub, hcovPref, hmemOp, hkind, hnx, hstep⟩ :=
    split_first_uncovered_write rw execP hhas
  have hip : i = p := hsoloP ⟨i, .access x op⟩ hmemOp
  subst i
  exact ⟨pref, q', x, ⟨op, hkind, next, hstep⟩, execPref,
    fun a ha => hsoloP a (hsub a ha),
    exec_heap_eq_outside rw execPref hcovPref, hnx⟩
```

#### drain_to_idle

Let active users finish without allowing new requests. Users already in the remainder region take no steps.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L743)

```lean
/-- From a reachable state, the active users can finish without starting new
requests. A user already in remainder takes no steps on this continuation. -/
theorem drain_to_idle {A : Machine M} (sol : Solves A) {s : Config (cyclic M)}
    (reachable : Reachable A (cyclic M) s) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧ Idle (cyclic M) t ∧
        ∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder := by
  obtain ⟨z, pref, run⟩ := reachable
  obtain ⟨r, k, fair, boundary, _⟩ := returning_extension run
  have retired : Retired (r.stateAt k) := by
    intro i
    rw [boundary]
    rfl
  obtain ⟨l, le, idle⟩ := finite_drain sol fair retired
  obtain ⟨as, segment, origin⟩ := path_segment fair.1.2 le
  have cyclicSegment := toCyclic_exec segment
  rw [boundary, toCyclic_copyState] at cyclicSegment
  refine ⟨as, toCyclic (returning M) (r.stateAt l), cyclicSegment, idle, ?_⟩
  intro a ha hRem
  obtain ⟨m, t, hm, _, event⟩ := origin a ha
  have hAt : At r k a.1 = .remainder := by
    change regionAt (returning M) (r.stateAt k) a.1 = .remainder
    rw [boundary]
    exact hRem
  exact (retired_remainder_frozen sol fair.1 retired hAt hm).2 a t event rfl
```

#### covering_induction

Repeat the cover and drain, and find two stages where the outside process would next write the same register. Insert its prefix at the earlier stage, erase its previous writes, and leave it poised through the later stage.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L1189)

```lean
/-- From any reachable idle state, the first `k` processes can cover distinct
registers while leaving outsiders with the view of a reachable idle state. -/
theorem covering_induction [Fintype M.Var] (hn : 2 ≤ n) {A : Machine M}
    (sol : Solves A) (rw : ReadWrite A) :
    ∀ (k : Nat), k ≤ n →
    ∀ {s : Config (cyclic M)},
      Reachable A (cyclic M) s →
      Idle (cyclic M) s →
      PairedCover A rw k s := by
  intro k
  induction k with
  | zero =>
    intro _ s _ hidle
    refine ⟨[], [], s, s, .nil s, (fun _ h => by cases h),
      .nil s, (fun _ h => by cases h), hidle, ⟨fun _ _ => ⟨rfl, rfl⟩, rfl⟩, ⟨?_⟩⟩
    exact
      { cell := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
        inj := fun hi _ _ => False.elim (Nat.not_lt_zero _ hi)
        poised := fun _ hi => False.elim (Nat.not_lt_zero _ hi) }
  | succ k ih =>
    intro hkSucc s hreachS hidleS
    have hkLt : k < n := hkSucc
    have hkLe : k ≤ n := Nat.le_of_lt hkLt
    let p : Fin n := ⟨k, hkLt⟩
    have ihK : ∀ {u : Config (cyclic M)},
        Reachable A (cyclic M) u → Idle (cyclic M) u → PairedCover A rw k u :=
      fun hru hiu => ih hkLe hru hiu
    have hmkStage : ∀ (u : Config (cyclic M)),
        Reachable A (cyclic M) u → Idle (cyclic M) u →
        ∃ st : Stage A rw k p, st.start = u := by
      intro u hru hiu
      obtain ⟨asQ, asH, q, shadow, execQ, actorsQ, execH, actorsH, idleH, agreeHQ, ⟨cov⟩⟩ :=
        ihK hru hiu
      obtain ⟨z, prefU, hinitU, execPrefU⟩ := hru
      have hreachQ : Reachable A (cyclic M) q :=
        ⟨z, prefU ++ asQ, hinitU, execAppend execPrefU execQ⟩
      have hreachH : Reachable A (cyclic M) shadow :=
        ⟨z, prefU ++ asH, hinitU, execAppend execPrefU execH⟩
      obtain ⟨prefP, qPoised, cellP, pwP, execP, soloP, heapP, notCovP⟩ :=
        exists_poised_outside_cover hn sol rw hkLe hreachQ hreachH idleH agreeHQ cov p
          (Nat.le_refl k)
      obtain ⟨asBlk, qBlk, execBlk, actorsBlk, blkProcCov, blkProcOut, blkHeapCov, blkHeapOut'⟩ :=
        replay_prefix_block rw hkLe cov k (Nat.le_refl k) (u := q) (fun _ _ => ⟨rfl, rfl⟩)
      have blkHeapOut : ∀ y, ¬ cov.covered y → qBlk.1.heap y = q.1.heap y :=
        fun y hnc => blkHeapOut' y (fun i hi eq => hnc ⟨i, hi, eq⟩)
      have hreachQBlk : Reachable A (cyclic M) qBlk :=
        ⟨z, (prefU ++ asQ) ++ asBlk, hinitU,
          execAppend (execAppend execPrefU execQ) execBlk⟩
      obtain ⟨asDrain, nextStart, execDrain, nextIdle, actorsDrainRaw⟩ :=
        drain_to_idle sol hreachQBlk
      have actorsDrain : ∀ a ∈ asDrain, a.1.val < k := by
        intro a ha
        by_contra hge
        have hle : k ≤ a.1.val := Nat.le_of_not_lt hge
        have hrem : regionAt (cyclic M) qBlk a.1 = .remainder :=
          (congrArg (cyclic M).region
            ((blkProcOut a.1 hle).2.trans (agreeHQ.1 a.1 hle).2.symm)).trans
            (idleH a.1)
        exact actorsDrainRaw a ha hrem
      have nextReach : Reachable A (cyclic M) nextStart :=
        ⟨z, ((prefU ++ asQ) ++ asBlk) ++ asDrain, hinitU,
          execAppend (execAppend (execAppend execPrefU execQ) execBlk) execDrain⟩
      exact ⟨{
        start := u
        startReach := ⟨z, prefU, hinitU, execPrefU⟩
        startIdle := hiu
        asQ := asQ
        q := q
        execQ := execQ
        actorsQ := actorsQ
        asH := asH
        shadow := shadow
        execH := execH
        actorsH := actorsH
        idleH := idleH
        agreeHQ := agreeHQ
        cover := cov
        prefP := prefP
        qPoised := qPoised
        execP := execP
        soloP := soloP
        heapP := heapP
        cellP := cellP
        notCovP := notCovP
        poisedP := pwP
        asBlk := asBlk
        qBlk := qBlk
        execBlk := execBlk
        actorsBlk := actorsBlk
        blkProcCov := blkProcCov
        blkProcOut := blkProcOut
        blkHeapCov := blkHeapCov
        blkHeapOut := blkHeapOut
        asDrain := asDrain
        nextStart := nextStart
        execDrain := execDrain
        actorsDrain := actorsDrain
        nextReach := nextReach
        nextIdle := nextIdle
      }, rfl⟩
    let st0 : Stage A rw k p := Classical.choose (hmkStage s hreachS hidleS)
    have hst0 : st0.start = s := Classical.choose_spec (hmkStage s hreachS hidleS)
    let advance : Stage A rw k p → Stage A rw k p :=
      fun st => Classical.choose (hmkStage st.nextStart st.nextReach st.nextIdle)
    have hadv : ∀ st, (advance st).start = st.nextStart :=
      fun st => Classical.choose_spec (hmkStage st.nextStart st.nextReach st.nextIdle)
    let chain : Nat → Stage A rw k p := fun r => Nat.rec st0 (fun _ prev => advance prev) r
    have hchainStart : ∀ r : Nat,
        ∃ as, Execution (closed A (cyclic M)) s as (chain r).start ∧
          ∀ a ∈ as, a.1.val < k := by
      intro r
      induction r with
      | zero =>
        refine ⟨[], ?_, fun _ h => by cases h⟩
        change Execution (closed A (cyclic M)) s [] st0.start
        rw [hst0]
        exact .nil s
      | succ r ihr =>
        obtain ⟨as₀, exec₀, act₀⟩ := ihr
        have hstep : Execution (closed A (cyclic M)) (chain r).start
            (((chain r).asQ ++ (chain r).asBlk) ++ (chain r).asDrain)
            (chain (r + 1)).start := by
          have h := execAppend (execAppend (chain r).execQ (chain r).execBlk) (chain r).execDrain
          have heq : (chain (r + 1)).start = (chain r).nextStart := hadv (chain r)
          rw [heq]
          exact h
        refine ⟨as₀ ++ (((chain r).asQ ++ (chain r).asBlk) ++ (chain r).asDrain),
          execAppend exec₀ hstep, ?_⟩
        intro a ha
        cases List.mem_append.mp ha with
        | inl h => exact act₀ a h
        | inr h =>
          cases List.mem_append.mp h with
          | inl h1 =>
            cases List.mem_append.mp h1 with
            | inl h2 => exact (chain r).actorsQ a h2
            | inr h2 => exact (chain r).actorsBlk a h2
          | inr h1 => exact (chain r).actorsDrain a h1
    have hchainMid : ∀ (r d : Nat),
        ∃ as, Execution (closed A (cyclic M)) (chain r).qBlk as (chain (r + 1 + d)).start ∧
          ∀ a ∈ as, a.1.val < k := by
      intro r d
      induction d with
      | zero =>
        refine ⟨(chain r).asDrain, ?_, (chain r).actorsDrain⟩
        have heq : (chain (r + 1 + 0)).start = (chain r).nextStart := hadv (chain r)
        rw [heq]
        exact (chain r).execDrain
      | succ d ihd =>
        obtain ⟨as₀, exec₀, act₀⟩ := ihd
        let m := r + 1 + d
        have hstep : Execution (closed A (cyclic M)) (chain m).start
            (((chain m).asQ ++ (chain m).asBlk) ++ (chain m).asDrain)
            (chain (r + 1 + (d + 1))).start := by
          have h := execAppend (execAppend (chain m).execQ (chain m).execBlk) (chain m).execDrain
          have heq : (chain (r + 1 + (d + 1))).start = (chain m).nextStart := hadv (chain m)
          rw [heq]
          exact h
        refine ⟨as₀ ++ (((chain m).asQ ++ (chain m).asBlk) ++ (chain m).asDrain),
          execAppend exec₀ hstep, ?_⟩
        intro a ha
        cases List.mem_append.mp ha with
        | inl h => exact act₀ a h
        | inr h =>
          cases List.mem_append.mp h with
          | inl h1 =>
            cases List.mem_append.mp h1 with
            | inl h2 => exact (chain m).actorsQ a h2
            | inr h2 => exact (chain m).actorsBlk a h2
          | inr h1 => exact (chain m).actorsDrain a h1
    obtain ⟨aIdx, bIdx, hab, hcellEq⟩ :=
      exists_lt_eq_of_card_lt (fun r : Fin (Fintype.card M.Var + 1) => (chain r.val).cellP)
    let stA := chain aIdx.val
    let stB := chain bIdx.val
    have hcellEq' : stA.cellP = stB.cellP := hcellEq
    obtain ⟨asToAStart, execToAStart, actToAStart⟩ := hchainStart aIdx.val
    obtain ⟨asToBStart, execToBStart, actToBStart⟩ := hchainStart bIdx.val
    have hbd : aIdx.val + 1 + (bIdx.val - (aIdx.val + 1)) = bIdx.val :=
      Nat.add_sub_of_le hab
    obtain ⟨asMidStart, execMidStart', actMidStart⟩ :=
      hchainMid aIdx.val (bIdx.val - (aIdx.val + 1))
    have execMidStart : Execution (closed A (cyclic M)) stA.qBlk asMidStart stB.start := by
      rw [hbd] at execMidStart'
      exact execMidStart'
    have execMid : Execution (closed A (cyclic M)) stA.qBlk (asMidStart ++ stB.asQ) stB.q :=
      execAppend execMidStart stB.execQ
    have actMid : ∀ a ∈ asMidStart ++ stB.asQ, a.1.val < k := by
      intro a ha
      cases List.mem_append.mp ha with
      | inl h => exact actMidStart a h
      | inr h => exact stB.actorsQ a h
    have hpoisedFrame : ∀ (j : Fin n), j ≠ p →
        stA.qPoised.1.proc j = stA.q.1.proc j ∧ stA.qPoised.2 j = stA.q.2 j := by
      intro j hjp
      exact exec_frame_other stA.execP (fun a ha eq => hjp ((stA.soloP a ha).symm.trans eq).symm)
    have hpoisedLocal : ∀ (i : Fin n), i.val < k →
        stA.qPoised.1.proc i = stA.q.1.proc i ∧ stA.qPoised.2 i = stA.q.2 i := by
      intro i hi
      exact hpoisedFrame i (fun eq => Nat.ne_of_lt hi (congrArg Fin.val eq))
    obtain ⟨asBlkU, uBlk, execBlkU, actBlkU, uProcCov, uProcOut, uHeapCov, uHeapOut'⟩ :=
      replay_prefix_block rw hkLe stA.cover k (Nat.le_refl k) (u := stA.qPoised) hpoisedLocal
    have hagreeBlk : AgreeOn (cyclic M) (· ≠ p) stA.qBlk uBlk := by
      refine ⟨?_, ?_⟩
      · intro j hjp
        by_cases hjk : j.val < k
        · have h1 := stA.blkProcCov j hjk
          have h2 := uProcCov j hjk
          exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
        · have hge : k ≤ j.val := Nat.le_of_not_lt hjk
          have h1 := stA.blkProcOut j hge
          have h2 := uProcOut j hge
          have h3 := hpoisedFrame j hjp
          exact ⟨h1.1.trans (h3.1.symm.trans h2.1.symm),
            h1.2.trans (h3.2.symm.trans h2.2.symm)⟩
      · funext y
        by_cases hcov : stA.cover.covered y
        · obtain ⟨i, hi, rfl⟩ := hcov
          exact (stA.blkHeapCov i hi).trans (uHeapCov i hi).symm
        · have h1 := stA.blkHeapOut y hcov
          have h2 := uHeapOut' y (fun i hi eq => hcov ⟨i, hi, eq⟩)
          have h3 := stA.heapP y hcov
          exact h1.trans (h3.symm.trans h2.symm)
    have actMidNeP : ∀ a ∈ asMidStart ++ stB.asQ, a.1 ≠ p :=
      fun a ha eq => Nat.ne_of_lt (actMid a ha) (congrArg Fin.val eq)
    obtain ⟨qFinal, execMidU, hagreeFinal, hframePFinal⟩ :=
      replay_exec_on hagreeBlk execMid actMidNeP
    have hpFinal : qFinal.1.proc p = stA.qPoised.1.proc p ∧
        qFinal.2 p = stA.qPoised.2 p := by
      have h1 := hframePFinal p (fun h => h rfl)
      have h2 := uProcOut p (Nat.le_refl k)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    let cellFinal : (i : Fin n) → i.val < k + 1 → M.Var :=
      fun i _ => if h : i.val < k then stB.cover.cell i h else stB.cellP
    have covFinal : PrefixCover A rw (k + 1) qFinal :=
      { cell := cellFinal
        inj := by
          intro i j hi hj heq
          dsimp only [cellFinal] at heq
          by_cases hik : i.val < k <;> by_cases hjk : j.val < k
          · rw [dite_eq_left hik, dite_eq_left hjk] at heq
            exact stB.cover.inj hik hjk heq
          · rw [dite_eq_left hik, dite_eq_right hjk] at heq
            exact False.elim (stB.notCovP ⟨i, hik, heq⟩)
          · rw [dite_eq_right hik, dite_eq_left hjk] at heq
            exact False.elim (stB.notCovP ⟨j, hjk, heq.symm⟩)
          · have hiEq : i.val = k :=
              Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hik)
            have hjEq : j.val = k :=
              Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjk)
            exact Fin.ext (hiEq.trans hjEq.symm)
        poised := fun i hi => by
          dsimp only [cellFinal]
          by_cases hik : i.val < k
          · rw [dite_eq_left hik]
            have hne : i ≠ p := fun eq => Nat.ne_of_lt hik (congrArg Fin.val eq)
            have hagr := hagreeFinal.1 i hne
            exact (stB.cover.poised i hik).transport hagr.1.symm hagr.2.symm
          · rw [dite_eq_right hik]
            have hiEq : i = p :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hik))
            rw [hiEq, ← hcellEq']
            exact stA.poisedP.transport hpFinal.1 hpFinal.2 }
    let asQFinal : List (Label M) :=
      (((asToAStart ++ stA.asQ) ++ stA.prefP) ++ asBlkU) ++ (asMidStart ++ stB.asQ)
    have execQFinal : Execution (closed A (cyclic M)) s asQFinal qFinal :=
      execAppend
        (execAppend
          (execAppend
            (execAppend execToAStart stA.execQ)
            stA.execP)
          execBlkU)
        execMidU
    have actQFinal : ∀ a ∈ asQFinal, a.1.val < k + 1 := by
      intro a ha
      cases List.mem_append.mp ha with
      | inr h => exact Nat.lt_succ_of_lt (actMid a h)
      | inl h1 =>
        cases List.mem_append.mp h1 with
        | inr h => exact Nat.lt_succ_of_lt (actBlkU a h)
        | inl h2 =>
          cases List.mem_append.mp h2 with
          | inr h =>
            rw [stA.soloP a h]
            exact Nat.lt_succ_self k
          | inl h3 =>
            cases List.mem_append.mp h3 with
            | inl h => exact Nat.lt_succ_of_lt (actToAStart a h)
            | inr h => exact Nat.lt_succ_of_lt (stA.actorsQ a h)
    let asHFinal : List (Label M) := asToBStart ++ stB.asH
    have execHFinal : Execution (closed A (cyclic M)) s asHFinal stB.shadow :=
      execAppend execToBStart stB.execH
    have actHFinal : ∀ a ∈ asHFinal, a.1.val < k + 1 := by
      intro a ha
      cases List.mem_append.mp ha with
      | inl h => exact Nat.lt_succ_of_lt (actToBStart a h)
      | inr h => exact Nat.lt_succ_of_lt (stB.actorsH a h)
    have hagreeShadowFinal : AgreeOn (cyclic M) (fun m => k + 1 ≤ m.val) stB.shadow qFinal := by
      refine ⟨?_, stB.agreeHQ.2.trans hagreeFinal.2⟩
      intro m hm
      have hmk : k ≤ m.val := Nat.le_of_succ_le hm
      have hmp : m ≠ p := fun eq =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm) (congrArg Fin.val eq).symm
      have h1 := stB.agreeHQ.1 m hmk
      have h2 := hagreeFinal.1 m hmp
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    exact ⟨asQFinal, asHFinal, qFinal, stB.shadow, execQFinal, actQFinal,
      execHFinal, actHFinal, stB.idleH, hagreeShadowFinal, ⟨covFinal⟩⟩
```

#### multi_writer_register_count

Cover all n processes at once. Their distinct pending write targets give an injection into the set of registers.

[Lean source](../DistributedAlgorithms/MutualExclusion/RegisterCount.lean#L1497)

```lean
/-- Lynch §10.8 / Burns–Lynch (1993) multi-writer register lower bound:
any mutual exclusion algorithm for `n ≥ 2` processes using atomic multi-writer
read/write registers requires at least `n` shared registers. -/
theorem multi_writer_register_count [Fintype M.Var] (hn : 2 ≤ n)
    (A : Machine M) (sol : Solves A) (rw : ReadWrite A) :
    n ≤ Fintype.card M.Var := by
  obtain ⟨s₀, hs₀⟩ := (closed A (cyclic M)).initialized
  have hreach₀ : Reachable A (cyclic M) s₀ := ⟨s₀, [], hs₀, .nil s₀⟩
  have hidle₀ : Idle (cyclic M) s₀ := fun j => hs₀.2 j
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨cov⟩⟩ :=
    covering_induction hn sol rw n (Nat.le_refl n) hreach₀ hidle₀
  let reg : Fin n → M.Var := fun i => cov.cell i i.isLt
  have hinj : Function.Injective reg := fun i j hij => cov.inj i.isLt j.isLt hij
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Fintype.card M.Var := Fintype.card_le_of_injective reg hinj
```

<a id="trivial-me"></a>

## §10.9.1 · Theorem 10.38 · TrivialME · Why does one atomic bit suffice for basic mutual exclusion?

A process can set the bit and reserve the resource only when it reads false in the same atomic step. Follow the reservation through grant, release and reset. Then use weak process fairness to establish global progress, even though a particular waiter can lose repeatedly.

#### machine

A test reads the previous value and updates the bit in one step. The holder grants and resets in later transitions.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L83)

```lean
/-- The `TrivialME` shared-memory machine for `n` processes. -/
def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = .rem
  varStart _ v := v = false
  userStart _ _ := True
  procInit _ := ⟨.rem, rfl⟩
  varInit _ := ⟨false, rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port := @fun _ d a p q => portStep (d := d) a p q
  localStep := @fun _ a _ _ => nomatch a
  ready := @fun _ _ a p => accessReady a p
  outcome := @fun _ _ a p old q new => accessOutcome a p old q new
  accessTotal := @fun _ _ a p hready v => by
    change Bool at v
    cases a with
    | test => exact ⟨if v = false then .leaveTry else .test, true, hready, rfl, rfl⟩
    | reset => exact ⟨.leaveExit, false, hready, rfl, rfl⟩
  userPort := @fun _ _ _ _ _ => True
  privateStep := @fun _ a _ _ => nomatch a
  procInput := @fun _ a p => by
    change PC at p
    cases a with
    | tryEntry => exact ⟨if p = .rem then .test else p, rfl⟩
    | release => exact ⟨if p = .crit then .reset else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩
```

#### inv_of_reachable

The bit is set exactly when a process has reserved the resource, and at most one process can hold the reservation.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L335)

```lean
theorem inv_of_reachable {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) : Inv s :=
  Automaton.isInvariant_of_step (fun _ h => inv_init h) (fun _ hs st => inv_step hs st) s reach
```

#### trivialME_entryProgress

If no one grants in the suffix, a pending reset can finish and no new holder can appear. A trying process must then test the free bit and reach the grant state.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L963)

```lean
theorem trivialME_entryProgress {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (trying : ∃ i, At r k i = .trying) (noHolder : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  obtain ⟨i, hi⟩ := trying
  have htr : (pcAt (r.stateAt k) i).region = .trying :=
    ((path_inv fair.1 k).regionSync i).symm.trans hi
  have hnc : ∀ j, pcAt (r.stateAt k) j ≠ .crit := fun j hj =>
    noHolder j (by rw [At, (path_inv fair.1 k).regionSync j, hj]; rfl)
  exact entry_progress fair.1 (processFair_of_partition classes fair.2) htr hnc
```

#### trivialME_exitProgress

Weak process fairness supplies any pending reset and then the separate done action.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L809)

```lean
theorem trivialME_exitProgress {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (exiting : ∃ i, At r k i = .exit) : ∃ l ≥ k, Emits r l .done := by
  obtain ⟨i, hi⟩ := exiting
  have hpc : (pcAt (r.stateAt k) i).region = .exit :=
    ((path_inv fair.1 k).regionSync i).symm.trans hi
  have pfair := processFair_of_partition classes fair.2
  rcases pc_exit_cases hpc with hres | hle
  · obtain ⟨m, hmk, hmle⟩ := reset_reaches_leaveExit fair.1 pfair hres
    obtain ⟨l, hlm, hdone⟩ := leaveExit_emits_done fair.1 pfair hmle
    exact ⟨l, Nat.le_trans hmk hlm, hdone⟩
  · exact leaveExit_emits_done fair.1 pfair hle
```

#### repeatedPeerGrantPrefix_counts

In the legal two-process prefix, the peer repeats its grant while the waiter takes one failed test per cycle and never receives a grant in the prefix.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1219)

```lean
/-- In `repeatedPeerGrantPrefix m`, peer `p0` receives `m` grants, waiter `p1` takes `m`
controlled failed `test` steps, and waiter `p1` receives `0` grants. -/
theorem repeatedPeerGrantPrefix_counts (m : Nat) :
    countAct isPeerGrant (repeatedPeerGrantPrefix m) = m ∧
    countAct isWaiterTest (repeatedPeerGrantPrefix m) = m ∧
    countAct isWaiterGrant (repeatedPeerGrantPrefix m) = 0 := by
  have hrep :
      countAct isPeerGrant (repeatActions m) = m ∧
      countAct isWaiterTest (repeatActions m) = m ∧
      countAct isWaiterGrant (repeatActions m) = 0 := by
    induction m with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      refine ⟨?_, ?_, ?_⟩
      · rw [repeatActions, countAct_append, show countAct isPeerGrant peerCycleActions = 1 from rfl,
          ih.1]
        omega
      · rw [repeatActions, countAct_append, show countAct isWaiterTest peerCycleActions = 1 from rfl,
          ih.2.1]
        omega
      · rw [repeatActions, countAct_append, show countAct isWaiterGrant peerCycleActions = 0 from rfl,
          ih.2.2]
  exact ⟨by simpa [repeatedPeerGrantPrefix, countAct, isPeerGrant] using hrep.1,
         by simpa [repeatedPeerGrantPrefix, countAct, isWaiterTest] using hrep.2.1,
         by simpa [repeatedPeerGrantPrefix, countAct, isWaiterGrant] using hrep.2.2⟩
```

#### theorem_10_38

Exclusion and the cyclic interface hold on all reachable prefixes. Global entry and exit progress use weak process fairness.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L979)

```lean
/-- Lynch, *Distributed Algorithms* (1996), §10.9.1, Theorem 10.38:
`TrivialME` solves the mutual exclusion problem for every `n : Nat`. -/
theorem theorem_10_38 {n : Nat} : Solves (machine n) where
  mutex _ _ reach i j hi hj := trivialME_mutex reach i j hi hj
  wellFormed _ _ reach i b _ st := trivialME_wellFormed reach i b st
  quiescent _ _ reach i hnot := trivialME_quiescent reach i hnot
  entryProgress _ _ classes _ fair k htry hnc :=
    trivialME_entryProgress classes fair k htry hnc
  exitProgress _ _ classes _ fair k hex :=
    trivialME_exitProgress classes fair k hex
```

<a id="queue-me"></a>

## §10.9.2 · Theorem 10.39 · QueueME · How does a single queue enforce FIFO entry?

The first controlled trying step appends the process to the queue. Only its head can become ready to grant. Follow the queue through enqueue, head test, grant, release and reset. New arrivals join behind a process that is already waiting.

#### machine

The first controlled trying step appends the process. A head test, a grant, and removal on reset are separate steps.

[Lean source](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L113)

```lean
/-- The `QueueME` shared-memory mutual exclusion machine for `n` processes. -/
def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = .rem
  varStart _ v := v = []
  userStart _ _ := True
  procInit _ := ⟨.rem, rfl⟩
  varInit _ := ⟨[], rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port := @fun _ d a p q => portStep (d := d) a p q
  localStep := @fun _ a _ _ => nomatch a
  ready := @fun _ _ a p => accessReady a p
  outcome := @fun i _ a p old q new => accessOutcome i a p old q new
  accessTotal := @fun i _ a p hready v => by
    change List (Fin n) at v
    cases a with
    | enter =>
      exact ⟨if (v ++ [i]).head? = some i then .leaveTry else .test,
        v ++ [i], hready, rfl, rfl⟩
    | test =>
      exact ⟨if v.head? = some i then .leaveTry else .test,
        v, hready, rfl, rfl⟩
    | reset =>
      exact ⟨.leaveExit, v.tail, hready, rfl, rfl⟩
  userPort := @fun _ _ _ _ _ => True
  privateStep := @fun _ a _ _ => nomatch a
  procInput := @fun _ a p => by
    change PC at p
    cases a with
    | tryEntry => exact ⟨if p = .rem then .enter else p, rfl⟩
    | release => exact ⟨if p = .crit then .reset else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩
```

#### inv_of_reachable

Queued process IDs are distinct. A process ready to grant, holding the resource or awaiting reset must be at the head.

[Lean source](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L541)

```lean
theorem inv_of_reachable {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) : Inv s :=
  Automaton.isInvariant_of_step (fun _ h => inv_init h) (fun _ hs st => inv_step hs st) s reach
```

#### queueME_entryProgress

When no one holds the resource, weak process fairness lets a pending reset finish and a head process advance to the grant output.

[Lean source](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1047)

```lean
theorem queueME_entryProgress {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (trying : ∃ i, At r k i = .trying) (noHolder : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant :=
  queueME_entryProgress_of_processFair fair.1 (processFair_of_partition classes fair.2) k trying noHolder
```

#### queueME_individualExitService

Weak process fairness supplies any pending reset and then the done output, even if another process subsequently retains the resource.

[Lean source](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L755)

```lean
theorem queueME_individualExitService {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) :
    IndividualService r .done :=
  queueME_individualExitService_of_processFair fair.1 (processFair_of_partition classes fair.2)
```

#### queueME_fifo

A later enqueue joins behind an earlier waiter and cannot receive a grant while that earlier trying episode continues.

[Lean source](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1149)

```lean
/-- Explicit FIFO service order (safety property, no fairness required):
if `i` enqueues at `s₁` and `j` enqueues strictly later at `s₂`, then `j` cannot
be granted at any step `l ≥ s₂` while `i` remains in the same pending trying interval. -/
theorem queueME_fifo {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    {s₁ s₂ l : Nat} {i j : Fin n}
    (he₁ : EnqueueAt r s₁ i) (he₂ : EnqueueAt r s₂ j)
    (h₁₂ : s₁ < s₂) (h₂l : s₂ ≤ l)
    (htry : ∀ m, s₁ < m → m ≤ l → At r m i = .trying) :
    ¬ ReplyAt r l j .grant := by
  rintro ⟨tl, htl⟩
  obtain ⟨t₁, ht₁⟩ := he₁
  obtain ⟨t₂, ht₂⟩ := he₂
  have hs₂_lt : s₂ < l := by
    by_cases heq : s₂ = l
    · subst heq
      rw [ht₂] at htl
      cases htl
    · omega
  have hi_s₁ : i ∈ queueAt (r.stateAt (s₁ + 1)) := by
    have hpost : r.stateAt (s₁ + 1) = t₁ := by simp [Path.stateAt, ht₁]
    rw [hpost]
    cases step_effect ((path_inv run s₁).regionSync i) (run.2 s₁ ⟨i, .access .queue .enter⟩ t₁ ht₁) with
    | enter _ hq _ _ => rw [hq]; simp
  have hi_s₂ : i ∈ queueAt (r.stateAt s₂) :=
    mem_queue_preserved run (by omega) (fun m h1 h2 => htry m (by omega) (by omega)) hi_s₁
  have hbef_s₂ : Before (queueAt (r.stateAt (s₂ + 1))) i j := by
    have hpost : r.stateAt (s₂ + 1) = t₂ := by simp [Path.stateAt, ht₂]
    rw [hpost]
    cases step_effect ((path_inv run s₂).regionSync j) (run.2 s₂ ⟨j, .access .queue .enter⟩ t₂ ht₂) with
    | enter _ hq _ _ => rw [hq]; exact before_of_mem_append hi_s₂
  have hbef_l : Before (queueAt (r.stateAt l)) i j :=
    before_preserved run (by omega) (fun m h1 h2 => htry m (by omega) (by omega)) hbef_s₂
  have hhead : (queueAt (r.stateAt l)).head? = some j := by
    cases step_effect ((path_inv run l).regionSync j) (run.2 l ⟨j, .port .output .grant⟩ tl htl) with
    | grant hp _ _ _ => exact (path_inv run l).holdsHead j (by simp [hp, PC.holds])
  exact head_ne_of_before (path_inv run l).nodup hbef_l hhead
```

#### queueME_boundedBypass

A peer already ahead may receive one grant. After its reset, it can only rejoin behind the waiting process.

[Lean source](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1285)

```lean
/-- Lynch, §10.9.2 / Exercise 10.34: `QueueME` satisfies 1-bounded bypass
(no fairness assumption required). -/
theorem queueME_boundedBypass {n : Nat} (U : Collection (signature n)) :
    BoundedBypass (machine n) U 1 := by
  intro r run s i htryStep j _hne
  have hsub : ∀ l₁ ∈ bypasses r s i j, ∀ l₂ ∈ bypasses r s i j, l₁ = l₂ := by
    intro l₁ hl₁ l₂ hl₂
    rcases Nat.lt_trichotomy l₁ l₂ with hlt | heq | hgt
    · exact (bypasses_not_lt run htryStep hl₁ hl₂ hlt).elim
    · exact heq
    · exact (bypasses_not_lt run htryStep hl₂ hl₁ hgt).elim
  by_cases hex : ∃ x, x ∈ bypasses r s i j
  · obtain ⟨x, hx⟩ := hex
    have hEq : bypasses r s i j = {x} :=
      Set.ext fun y => ⟨fun hy => hsub y hy x hx, fun hy => hy ▸ hx⟩
    rw [hEq]
    simp
  · have hEq : bypasses r s i j = ∅ :=
      Set.ext fun y => ⟨fun hy => (hex ⟨y, hy⟩).elim, False.elim⟩
    rw [hEq]
    simp
```

#### witness_execution

In this legal two-process execution, the first requester joins the queue second and sees the already queued peer receive a grant.

[Lean source](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1394)

```lean
/-- A legal initialized execution in which the first request enqueues second
and the already queued peer receives its grant. -/
theorem witness_execution :
    InitialExecution (closed (machine 2) (cyclicUsers 2)) witness_s0
      [⟨p0, .port .input .tryEntry⟩, ⟨p1, .port .input .tryEntry⟩,
       ⟨p1, .access .queue .enter⟩, ⟨p0, .access .queue .enter⟩,
       ⟨p1, .port .output .grant⟩] witness_s5 :=
  ⟨witness_init, .cons witness_step0 (.cons witness_step1 (.cons witness_step2
    (.cons witness_step3 (.cons witness_step4 (.nil _)))))⟩
```

#### theorem_10_39

The joint theorem proves basic mutual exclusion and the per-peer bound of one for all cyclic user collections.

[Lean source](../DistributedAlgorithms/MutualExclusion/QueueME.lean#L1307)

```lean
/-- Lynch §10.9.2, Theorem 10.39. QueueME solves basic mutual exclusion and
each peer can bypass a waiting process at most once after its first
controlled trying step. -/
theorem theorem_10_39 {n : Nat} :
    Solves (machine n) ∧ ∀ U, BoundedBypass (machine n) U 1 :=
  ⟨queueME_solves, queueME_boundedBypass⟩
```

<a id="ticket-me"></a>

## §10.9.2 · Theorem 10.40 · TicketME · How can TicketME reuse ticket numbers safely?

First follow the unbounded tickets. Every live ticket sits in the half-open interval from granted to next, and there are at most n of them. An enqueue has fewer than n pending tickets because its process has no ticket yet. These two facts let the modulo implementation make the same polling and enqueue decisions. Keeping action positions and enabledness aligned lets progress carry over as well.

#### machine

An atomic enqueue takes the current next residue and advances it. The test, grant, reset and done remain distinct actions.

[Lean source](../DistributedAlgorithms/MutualExclusion/TicketME/Inf.lean#L178)

```lean
/-- The finite `TicketME` shared-memory mutual exclusion machine for `n > 0`. -/
def machine (n : Nat) (hn : 0 < n) : Machine (signature n) where
  procStart _ p := p = ⟨.rem, none⟩
  varStart _ v := v = (zeroFin hn, zeroFin hn)
  userStart _ _ := True
  procInit _ := ⟨⟨.rem, none⟩, rfl⟩
  varInit _ := ⟨(zeroFin hn, zeroFin hn), rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port := @fun _ d a p q => portStep (d := d) a p q
  localStep := @fun _ a _ _ => nomatch a
  ready := @fun _ _ a p => accessReady a p
  outcome := @fun _ _ a p old q new => accessOutcome hn a p old q new
  accessTotal := @fun _ _ a p hready v => by
    change ProcState n at p
    change Fin n × Fin n at v
    cases a with
    | enter =>
      exact ⟨⟨if v.1 = v.2 then .leaveTry else .test, some v.1⟩,
        (incFin hn v.1, v.2), hready, rfl, rfl⟩
    | test =>
      exact ⟨⟨if p.ticket = some v.2 then .leaveTry else .test, p.ticket⟩,
        v, hready, rfl, rfl⟩
    | reset =>
      exact ⟨⟨.leaveExit, none⟩,
        (v.1, incFin hn v.2), hready, rfl, rfl⟩
  userPort := @fun _ _ _ _ _ => True
  privateStep := @fun _ a _ _ => nomatch a
  procInput := @fun _ a p => by
    change ProcState n at p
    cases a with
    | tryEntry => exact ⟨if p.pc = .rem then { p with pc := .enter } else p, rfl⟩
    | release => exact ⟨if p.pc = .crit then { p with pc := .reset } else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩
```

#### lemma_10_45

The unbounded machine maintains exactly one holder for each ticket from granted through next minus one. A process ready to grant, in the critical region or waiting to reset holds the granted ticket.

[Lean source](../DistributedAlgorithms/MutualExclusion/TicketME/Inf.lean#L913)

```lean
/-- Lynch (1996), §10.9.4, Lemma 10.45: every reachable state of `InfTicketME`
satisfies `InfInv`. -/
theorem lemma_10_45 {n : Nat} {U : Collection (infSignature n)} {s : Config U}
    (reach : Reachable (infMachine n) U s) : InfInv s :=
  Automaton.isInvariant_of_step (fun _ h => infInv_init h) (fun _ hs st => infInv_step hs st) s reach
```

#### lemma_10_46

The finite and infinite counters agree modulo n. The live interval is small enough that equal residues identify the same current ticket, including the next ticket when an enqueue is enabled.

[Lean source](../DistributedAlgorithms/MutualExclusion/TicketME/Sim.lean#L668)

```lean
/-- Lynch (1996), §10.9.4, Lemma 10.46 summary: `SimRel` matches initial states,
preserves transitions 1-for-1 in both directions on `InfInv` states, and preserves
process enabledness. -/
theorem lemma_10_46 {n : Nat} (hn : 0 < n) (U : Collection (signature n)) :
    (∀ s_fin, (closed (machine n hn) U).initial s_fin →
      ∃ s_inf, (closed (infMachine n) (infCollection U)).initial s_inf ∧ SimRel hn s_inf s_fin) ∧
    (∀ s_inf, (closed (infMachine n) (infCollection U)).initial s_inf →
      ∃ s_fin, (closed (machine n hn) U).initial s_fin ∧ SimRel hn s_inf s_fin) ∧
    (∀ s_inf s_fin a t_fin, InfInv s_inf → SimRel hn s_inf s_fin →
      (closed (machine n hn) U).step s_fin a t_fin →
      ∃ t_inf, (closed (infMachine n) (infCollection U)).step s_inf (infOfFinLabel a) t_inf ∧
        SimRel hn t_inf t_fin) ∧
    (∀ s_inf s_fin a t_inf, InfInv s_inf → SimRel hn s_inf s_fin →
      (closed (infMachine n) (infCollection U)).step s_inf a t_inf →
      ∃ t_fin, (closed (machine n hn) U).step s_fin (finOfInfLabel a) t_fin ∧
        SimRel hn t_inf t_fin) ∧
    (∀ s_inf s_fin i, SimRel hn s_inf s_fin →
      (Enabled (machine n hn) U s_fin i ↔ Enabled (infMachine n) (infCollection U) s_inf i)) :=
  ⟨fun s h => ⟨initInfState s, sim_init_fin_to_inf hn h⟩,
   fun s h => ⟨projFinState hn s, sim_init_inf_to_fin hn h⟩,
   fun s_inf s_fin a t_fin hi hs st => ⟨stepInfState s_inf a t_fin, sim_step_fin_to_inf hn hi hs st⟩,
   fun s_inf s_fin a t_inf hi hs st => ⟨projFinState hn t_inf, sim_step_inf_to_fin hn hi hs st⟩,
   fun _ _ i hs => sim_enabled_iff hn hs i⟩
```

#### liftPath_processFair

The state correspondence preserves process enabledness and the action correspondence preserves the position of every controlled step.

[Lean source](../DistributedAlgorithms/MutualExclusion/TicketME/Sim.lean#L905)

```lean
theorem liftPath_processFair {n : Nat} (hn : 0 < n) {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n hn) U)) (pfair : ProcessFair hn r) :
    InfProcessFair (liftPath r) := by
  intro i k on
  have on_fin : ∀ l ≥ k, Enabled (machine n hn) U (r.stateAt l) i := fun l hl =>
    (sim_enabled_iff hn (liftPath_simRel hn run l) i).mpr (on l hl)
  obtain ⟨l, hlk, op, t, hown, he⟩ := pfair i k on_fin
  exact ⟨l, hlk, infOfFinOp op, stepInfState (liftState r l) ⟨i, op⟩ t,
    by rw [processOp_infOfFinOp]; exact hown,
    by simp [liftPath, liftEvents, he, infOfFinLabel]⟩
```

#### toQueueConfig_step

The reference state lists ticket holders in increasing order. An enqueue appends to the list, a reset removes its head, and a poll makes the same head test.

[Lean source](../DistributedAlgorithms/MutualExclusion/TicketME/Sim.lean#L1100)

```lean
theorem toQueueConfig_step {n : Nat} {U : Collection (infSignature n)} {s t : Config U}
    {a : Label (infSignature n)} (hinv : InfInv s)
    (st : (closed (infMachine n) U).step s a t) :
    (closed (QueueME.machine n) (queueCollection U)).step
      (toQueueConfig s) (queueOfInfLabel a) (toQueueConfig t) := by
  have hinv' : InfInv t := infInv_step hinv st
  rcases a with ⟨i, op⟩
  rcases st with ⟨⟨hpe, hother_proc⟩, hint, hother_user⟩
  have hother_q : ∀ j, j ≠ i → (toQueueConfig t).1.proc j = (toQueueConfig s).1.proc j := by
    intro j hj
    simp [toQueueConfig, infPcAt, hother_proc j hj]
  cases op with
  | internal e => exact nomatch e
  | user e => exact nomatch e
  | port d b =>
    rcases hpe with ⟨hport, hheap⟩
    have hq_eq : (toQueueConfig t).1.heap = (toQueueConfig s).1.heap := by
      funext x
      apply ghostQueue_congr
      · simp [infNextAt, hheap]
      · simp [infGrantedAt, hheap]
      · intro j
        by_cases hj : j = i
        · subst j
          cases d with
          | input =>
            cases b <;> (rw [infTicketAt, hport]; split_ifs <;> rfl)
          | output =>
            cases b <;> (rcases hport with ⟨_, hpi⟩; rw [infTicketAt, hpi]; rfl)
        · simp [infTicketAt, hother_proc j hj]
    cases d with
    | input =>
      cases b with
      | tryEntry =>
        refine ⟨⟨⟨?_, hq_eq⟩, hother_q⟩, hint, hother_user⟩
        change toQueuePC (infPcAt t i) =
          if toQueuePC (infPcAt s i) = .rem then .enter else toQueuePC (infPcAt s i)
        change t.1.proc i = (if (s.1.proc i).pc = .rem then
          { s.1.proc i with pc := .enter } else s.1.proc i) at hport
        simp only [infPcAt, hport]
        by_cases hp : (s.1.proc i).pc = .rem
        · simp [hp, toQueuePC]
        · have hq : toQueuePC (s.1.proc i).pc ≠ .rem := by
            generalize (s.1.proc i).pc = pc at hp ⊢
            cases pc <;> simp_all [toQueuePC]
          simp [hp, hq]
      | release =>
        refine ⟨⟨⟨?_, hq_eq⟩, hother_q⟩, hint, hother_user⟩
        change toQueuePC (infPcAt t i) =
          if toQueuePC (infPcAt s i) = .crit then .reset else toQueuePC (infPcAt s i)
        change t.1.proc i = (if (s.1.proc i).pc = .crit then
          { s.1.proc i with pc := .reset } else s.1.proc i) at hport
        simp only [infPcAt, hport]
        by_cases hp : (s.1.proc i).pc = .crit
        · simp [hp, toQueuePC]
        · have hq : toQueuePC (s.1.proc i).pc ≠ .crit := by
            generalize (s.1.proc i).pc = pc at hp ⊢
            cases pc <;> simp_all [toQueuePC]
          simp [hp, hq]
    | output =>
      cases b with
      | grant =>
        rcases hport with ⟨hlt, hpi⟩
        refine ⟨⟨⟨⟨by simp [toQueueConfig, infPcAt, hlt, toQueuePC],
            by simp [toQueueConfig, infPcAt, hpi, toQueuePC]⟩, hq_eq⟩, hother_q⟩,
          hint, hother_user⟩
      | done =>
        rcases hport with ⟨hle, hpi⟩
        refine ⟨⟨⟨⟨by simp [toQueueConfig, infPcAt, hle, toQueuePC],
            by simp [toQueueConfig, infPcAt, hpi, toQueuePC]⟩, hq_eq⟩, hother_q⟩,
          hint, hother_user⟩
  | access x rmw =>
    cases x
    rcases hpe with ⟨_, hout, _⟩
    cases rmw with
    | enter =>
      rcases hout with ⟨hp, hcell, hpi⟩
      have hi_none : infTicketAt s i = none :=
        (infInv_ticket_none_iff hinv i).mpr (by simp [infPcAt, hp, PC.queued])
      have hq : ghostQueue t = ghostQueue s ++ [i] :=
        ghostQueue_enter hinv hinv' hi_none (by simp [infNextAt, hcell])
          (by simp [infGrantedAt, hcell]) (by simp [infTicketAt, hpi, infNextAt])
          (fun j hj => by simp [infTicketAt, hother_proc j hj])
      have hcond := ghostQueue_append_head_eq_some_iff hinv hi_none
      refine ⟨⟨⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC, QueueME.machine, QueueME.accessReady],
          ⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC], hq, ?_⟩,
          fun y hy => by cases y; exact (hy rfl).elim⟩, hother_q⟩, hint, hother_user⟩
      change toQueuePC (infPcAt t i) =
        if (ghostQueue s ++ [i]).head? = some i then .leaveTry else .test
      simp only [infPcAt, hpi]
      change toQueuePC (if infNextAt s = infGrantedAt s then .leaveTry else .test) = _
      by_cases hc : infNextAt s = infGrantedAt s
      · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        rfl
      · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mp h))]
        rfl
    | test =>
      rcases hout with ⟨hp, hcell, hpi⟩
      have hq : ghostQueue t = ghostQueue s :=
        ghostQueue_congr (by simp [infNextAt, hcell]) (by simp [infGrantedAt, hcell]) (fun j => by
          by_cases hj : j = i
          · subst hj; simp [infTicketAt, hpi]
          · simp [infTicketAt, hother_proc j hj])
      have hsome : (infTicketAt s i).isSome :=
        (hinv.ticketSomeIff i).mpr (by simp [infPcAt, hp, PC.queued])
      obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp hsome
      have hcond := ghostQueue_head_eq_some_iff hinv hti
      refine ⟨⟨⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC, QueueME.machine, QueueME.accessReady],
          ⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC], hq, ?_⟩,
          fun y hy => by cases y; exact (hy rfl).elim⟩, hother_q⟩, hint, hother_user⟩
      change toQueuePC (infPcAt t i) =
        if (ghostQueue s).head? = some i then .leaveTry else .test
      simp only [infPcAt, hpi]
      change toQueuePC (if infTicketAt s i = some (infGrantedAt s) then .leaveTry else .test) = _
      by_cases hc : infTicketAt s i = some (infGrantedAt s)
      · simp only [ite_eq_left hc, ite_eq_left (hcond.mpr hc)]
        rfl
      · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mp h))]
        rfl
    | reset =>
      rcases hout with ⟨hp, hcell, hpi⟩
      have hi_gr : infTicketAt s i = some (infGrantedAt s) :=
        hinv.holdsGranted i (by simp [infPcAt, hp, PC.holds])
      have hq : ghostQueue t = (ghostQueue s).tail :=
        ghostQueue_reset hinv hinv' hi_gr (by simp [infNextAt, hcell])
          (by simp [infGrantedAt, hcell]) (fun j hj => by simp [infTicketAt, hother_proc j hj])
      refine ⟨⟨⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC, QueueME.machine, QueueME.accessReady],
          ⟨by simp [toQueueConfig, infPcAt, hp, toQueuePC], hq,
            by simp [toQueueConfig, infPcAt, hpi, toQueuePC]⟩,
          fun y hy => by cases y; exact (hy rfl).elim⟩, hother_q⟩, hint, hother_user⟩
```

#### wraparound_full_window_one_process

A one-process execution wraps next to granted while the process still holds a ticket. Counter equality at that boundary cannot be used as an empty-queue test.

[Lean source](../DistributedAlgorithms/MutualExclusion/TicketME.lean#L218)

```lean
/-- Distinguishing 1-process full-window wraparound witness (`n = 1`):
after `tryEntry` and `enter`, the finite shared cell wraps back to `(0, 0)`
(`nextAt = grantedAt = 0`), while the lifted infinite state has `(next, granted) = (1, 0)`
and nonempty ghost queue `[0]`. -/
theorem wraparound_full_window_one_process :
    ∃ (r : ClosedRun (cyclicUsers 1)),
      r.IsExecution (closed (machine 1 (by decide)) (cyclicUsers 1)) ∧
      nextAt (r.stateAt 2) = grantedAt (r.stateAt 2) ∧
      pcAt (r.stateAt 2) ⟨0, by decide⟩ = .leaveTry ∧
      infNextAt ((liftPath r).stateAt 2) = 1 ∧
      infGrantedAt ((liftPath r).stateAt 2) = 0 ∧
      ghostQueue ((liftPath r).stateAt 2) = [⟨0, by decide⟩] := by
  let h1 : 0 < 1 := by decide
  let i0 : Fin 1 := ⟨0, h1⟩
  let s0 : Config (cyclicUsers 1) :=
    mkCfg (fun _ => ⟨.rem, none⟩) (i0, i0) (fun _ => .remainder)
  let s1 : Config (cyclicUsers 1) :=
    mkCfg (fun _ => ⟨.enter, none⟩) (i0, i0) (fun _ => .trying)
  let s2 : Config (cyclicUsers 1) :=
    mkCfg (fun _ => ⟨.leaveTry, some i0⟩) (i0, i0) (fun _ => .trying)
  let r : ClosedRun (cyclicUsers 1) :=
    Path.ofList s0 [(⟨i0, .port .input .tryEntry⟩, s1), (⟨i0, .access .cell .enter⟩, s2)]
  have hrun : r.IsExecution (closed (machine 1 h1) (cyclicUsers 1)) := by
    refine ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, ?_⟩
    intro k a t hk
    cases k with
    | zero =>
      change [(⟨i0, .port .input .tryEntry⟩, s1), (⟨i0, .access .cell .enter⟩, s2)][0]? = some (a, t) at hk
      simp at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨⟨⟨rfl, rfl⟩, fun j hj => (hj (Subsingleton.elim j i0)).elim⟩,
        ⟨rfl, rfl⟩, fun j hj => (hj (Subsingleton.elim j i0)).elim⟩
    | succ k =>
      cases k with
      | zero =>
        change [(⟨i0, .port .input .tryEntry⟩, s1), (⟨i0, .access .cell .enter⟩, s2)][1]? = some (a, t) at hk
        simp at hk
        obtain ⟨rfl, rfl⟩ := hk
        exact ⟨⟨⟨rfl, ⟨rfl, by decide, by decide⟩, fun y hy => by cases y; exact (hy rfl).elim⟩,
            fun j hj => (hj (Subsingleton.elim j i0)).elim⟩,
          rfl, fun j hj => (hj (Subsingleton.elim j i0)).elim⟩
      | succ k =>
        change [(⟨i0, .port .input .tryEntry⟩, s1), (⟨i0, .access .cell .enter⟩, s2)][k + 2]? = some (a, t) at hk
        simp at hk
  refine ⟨r, hrun, rfl, rfl, rfl, rfl, ?_⟩
  have hinv2 : InfInv ((liftPath r).stateAt 2) := infPath_inv (liftPath_isExecution h1 hrun) 2
  have htk : infTicketAt ((liftPath r).stateAt 2) i0 = some 0 := rfl
  unfold ghostQueue
  change (List.range (1 - 0)).filterMap (fun k => ticketHolder ((liftPath r).stateAt 2) (0 + k)) = [i0]
  simp only [Nat.sub_zero, List.range_one, List.filterMap_cons, List.filterMap_nil, Nat.add_zero]
  rw [(ticketHolder_eq_some_iff hinv2 0 i0).mpr htk]
```

#### theorem_10_40

The finite algorithm solves basic mutual exclusion with an n² shared alphabet. Entry follows enqueue order and each peer can bypass a waiter at most once.

[Lean source](../DistributedAlgorithms/MutualExclusion/TicketME.lean#L180)

```lean
/-- Lynch, *Distributed Algorithms* (1996), §10.9.2, Theorem 10.40:
For every `n > 0`, `TicketME` uses a single atomic shared cell of exact size `n²`,
solves mutual exclusion for arbitrary cyclic users, guarantees 1-bounded bypass,
and enforces explicit FIFO grant order with respect to atomic `enter` order. -/
theorem theorem_10_40 (hn : 0 < n) :
    Solves (machine n hn) ∧
    (∀ U, BoundedBypass (machine n hn) U 1) ∧
    Fintype.card ((signature n).Value .cell) = n * n ∧
    (∀ U (r : ClosedRun U), r.IsExecution (closed (machine n hn) U) →
      ∀ s₁ s₂ l i j, EnqueueAt r s₁ i → EnqueueAt r s₂ j →
        s₁ < s₂ → s₂ ≤ l → (∀ m, s₁ < m → m ≤ l → At r m i = .trying) →
        ¬ ReplyAt r l j .grant) :=
  ⟨ticketME_solves hn, ticketME_boundedBypass hn, ticketME_value_card n,
   fun _ _ run _ _ _ _ _ he₁ he₂ h₁₂ h₂l htry => ticketME_fifo hn run he₁ he₂ h₁₂ h₂l htry⟩
```

<a id="rmw-value-lower-bound"></a>

## §10.9.2 · Theorem 10.41 · One-cell value lower bound · Why does one shared variable need n values?

Freeze the first process in critical and let each other process request entry and take one controlled step. A repeated cell value makes two snapshots indistinguishable to the earlier group. A finite schedule for that group can then be replayed while the later waiter stays in trying.

#### exists_valid_prefix

Freeze process 0 in its critical region. Each later process requests entry and takes one controlled step. Mutual exclusion keeps it in trying, and earlier process and user states stay fixed.

[Lean source](../DistributedAlgorithms/MutualExclusion/ValueLowerBound.lean#L293)

```lean
private theorem exists_valid_prefix {A : Machine M} (sol : Solves A)
    {s₀ : Config (cyclic M)} (hinit₀ : (closed A (cyclic M)).initial s₀)
    (m : Nat) (hm : m < n) :
    ∃ f : (r : Nat) → r ≤ m → Config (cyclic M), ValidPrefix A s₀ m hm f := by
  induction m with
  | zero =>
    let p0 : Fin n := ⟨0, hm⟩
    have hreach₀ : Reachable A (cyclic M) s₀ := ⟨s₀, [], hinit₀, .nil s₀⟩
    have hidle₀ : Idle (cyclic M) s₀ := fun q => (cyclic M).remainder (hinit₀.2 q)
    obtain ⟨as₀, c₀, exec₀, actors₀, _, hcrit₀⟩ := lemma_10_29 sol hreach₀ hidle₀ p0
    refine ⟨fun _ _ => c₀, ?_, hcrit₀, ?_, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩,
      fun r hr hpos => by omega⟩
    · intro _ _
      exact ⟨as₀, exec₀⟩
    · intro r hr q hq
      have hne : p0 ≠ q := fun heq => by
        have : 0 = q.val := congrArg Fin.val heq
        omega
      have hno : ∀ a ∈ as₀, a.1 ≠ q := fun a ha => by rw [actors₀ a ha]; exact hne
      change (cyclic M).region (c₀.2 q) = .remainder
      rw [(exec_frame_other exec₀ hno).2]
      exact hidle₀ q
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    obtain ⟨f, hf⟩ := ih hm'
    let prev : Config (cyclic M) := f m (Nat.le_refl m)
    let j : Fin n := ⟨m + 1, hm⟩
    have h0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le (m + 1)) hm
    let p0 : Fin n := ⟨0, h0⟩
    have hp0ne : p0 ≠ j := fun heq => by
      have : 0 = m + 1 := congrArg Fin.val heq
      omega
    obtain ⟨prefPrev, execPrev⟩ := hf.execAt m (Nat.le_refl m)
    have hremJ : regionAt (cyclic M) prev j = .remainder :=
      hf.remAfter m (Nat.le_refl m) j (Nat.lt_succ_self m)
    obtain ⟨mid, stTry, hMidTrying, hMidOther, _⟩ := try_step_cyclic A hremJ
    let prefMid : List (Label M) := prefPrev ++ [⟨j, .port .input .tryEntry⟩]
    have execMid : Execution (closed A (cyclic M)) s₀ prefMid mid :=
      exec_append execPrev (.cons stTry (.nil mid))
    have hreachMid : Reachable A (cyclic M) mid := ⟨s₀, prefMid, hinit₀, execMid⟩
    obtain ⟨aJ, nextCfg, hOwnJ, stCtrl⟩ := enabled_of_active sol hreachMid (Or.inl hMidTrying)
    let prefNext : List (Label M) := prefMid ++ [aJ]
    have execNext : Execution (closed A (cyclic M)) s₀ prefNext nextCfg :=
      exec_append execMid (.cons stCtrl (.nil nextCfg))
    have hFrame : ∀ q : Fin n, q ≠ j →
        nextCfg.1.proc q = prev.1.proc q ∧ nextCfg.2 q = prev.2 q := by
      intro q hne
      have h1 := step_frame_other stTry (j := q) hne.symm
      have h2 := step_frame_other stCtrl (j := q) (by rw [hOwnJ.1]; exact hne.symm)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    have hCritMid : regionAt (cyclic M) mid p0 = .critical :=
      (hMidOther p0 hp0ne).trans hf.crit0
    have hCritNext : regionAt (cyclic M) nextCfg p0 = .critical := by
      change (cyclic M).region (nextCfg.2 p0) = .critical
      rw [(hFrame p0 hp0ne).2]
      exact hf.crit0
    have hNextTrying : regionAt (cyclic M) nextCfg j = .trying :=
      controlled_step_keeps_trying sol hreachMid hMidTrying hCritMid hp0ne hOwnJ stCtrl
    let f' : (r : Nat) → r ≤ m + 1 → Config (cyclic M) := fun r hr =>
      if h : r ≤ m then f r h else nextCfg
    refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases h : r ≤ m
      · simp only [f', dite_eq_left h]
        exact hf.execAt r h
      · simp only [f', dite_eq_right h]
        exact ⟨prefNext, execNext⟩
    · simp only [f', dite_eq_right (Nat.not_succ_le_self m)]
      exact hCritNext
    · intro r hr q hq
      by_cases h : r ≤ m
      · simp only [f', dite_eq_left h]
        exact hf.remAfter r h q hq
      · simp only [f', dite_eq_right h]
        have hqne : q ≠ j := fun heq => by
          have : q.val = m + 1 := congrArg Fin.val heq
          omega
        have hmq : m < q.val := by omega
        change (cyclic M).region (nextCfg.2 q) = .remainder
        rw [(hFrame q hqne).2]
        exact hf.remAfter m (Nat.le_refl m) q hmq
    · intro r₁ hr₁ r₂ hr₂ hle q hq
      by_cases h1 : r₁ ≤ m <;> by_cases h2 : r₂ ≤ m
      · simp only [f', dite_eq_left h1, dite_eq_left h2]
        exact hf.agree r₁ h1 r₂ h2 hle q hq
      · simp only [f', dite_eq_left h1, dite_eq_right h2]
        have hqne : q ≠ j := fun heq => by
          have : q.val = m + 1 := congrArg Fin.val heq
          omega
        have hprev := hf.agree r₁ h1 m (Nat.le_refl m) h1 q hq
        have hnext := hFrame q hqne
        exact ⟨hprev.1.trans hnext.1.symm, hprev.2.trans hnext.2.symm⟩
      · omega
      · simp [f', dite_eq_right h1, dite_eq_right h2]
    · intro r hr hpos
      by_cases h : r ≤ m
      · simp only [f', dite_eq_left h]
        exact hf.cutStep r h hpos
      · have hrEq : r = m + 1 := by omega
        subst hrEq
        simp only [f', dite_eq_right (Nat.not_succ_le_self m)]
        exact ⟨mid, prefMid, aJ, execMid, hMidTrying, hOwnJ, stCtrl, hNextTrying⟩
```

#### solo_cycles

After draining to an idle configuration, run process 0 alone through as many entry-and-exit cycles as needed. Each cycle contributes a different grant position.

[Lean source](../DistributedAlgorithms/MutualExclusion/ValueLowerBound.lean#L421)

```lean
private theorem solo_cycles {A : Machine M} (sol : Solves A) {u : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) u) (hidle : Idle (cyclic M) u) (p : Fin n) (m : Nat) :
    ∃ (bs : List (Label M)) (v : Config (cyclic M)) (pos : Fin m → Nat),
      Execution (closed A (cyclic M)) u bs v ∧
      Idle (cyclic M) v ∧
      (∀ a ∈ bs, a.1 = p) ∧
      Function.Injective pos ∧
      ∀ r : Fin m, (Word.ofList bs).get? (pos r) = some ⟨p, .port .output .grant⟩ := by
  induction m with
  | zero =>
    refine ⟨[], u, Fin.elim0, .nil u, hidle, ?_, ?_, ?_⟩
    · simp
    · exact fun r => r.elim0
    · exact fun r => r.elim0
  | succ m ih =>
    obtain ⟨bs₁, v₁, pos₁, exec₁, hidle₁, actors₁, hinj₁, hget₁⟩ := ih
    have hreach₁ : Reachable A (cyclic M) v₁ := reachable_of_exec hreach exec₁
    obtain ⟨cyc, v₂, exec₂, hidle₂, actors₂, hmem⟩ := solo_cycle sol hreach₁ hidle₁ p
    obtain ⟨idx, hidx⟩ := exists_ofList_get?_of_mem hmem
    let pos : Fin (m + 1) → Nat := fun r =>
      if h : r.val < m then pos₁ ⟨r.val, h⟩ else bs₁.length + idx
    refine ⟨bs₁ ++ cyc, v₂, pos, exec_append exec₁ exec₂, hidle₂, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact actors₁ a h1
      · exact actors₂ a h2
    · intro r₁ r₂ heq
      by_cases h1 : r₁.val < m <;> by_cases h2 : r₂.val < m
      · simp only [pos, dite_eq_left h1, dite_eq_left h2] at heq
        have same : (⟨r₁.val, h1⟩ : Fin m) = ⟨r₂.val, h2⟩ := hinj₁ heq
        exact Fin.ext (congrArg (fun t : Fin m => t.val) same)
      · simp only [pos, dite_eq_left h1, dite_eq_right h2] at heq
        have hlt := lt_length_of_ofList_get?_eq_some (hget₁ ⟨r₁.val, h1⟩)
        omega
      · simp only [pos, dite_eq_right h1, dite_eq_left h2] at heq
        have hlt := lt_length_of_ofList_get?_eq_some (hget₁ ⟨r₂.val, h2⟩)
        omega
      · have := r₁.isLt
        have := r₂.isLt
        exact Fin.ext (by omega)
    · intro r
      by_cases hr : r.val < m
      · simp only [pos, dite_eq_left hr]
        have hlt := lt_length_of_ofList_get?_eq_some (hget₁ ⟨r.val, hr⟩)
        rw [word_ofList_get?_append_left bs₁ cyc hlt]
        exact hget₁ ⟨r.val, hr⟩
      · simp only [pos, dite_eq_right hr]
        rw [word_ofList_get?_append_right bs₁ cyc idx]
        exact hidx
```

#### contradict_bounded_bypass

An equal cell value and equal states for the earlier group allow their exact steps to replay. The new waiter stays in trying while process 0 receives more grants than the bypass bound permits.

[Lean source](../DistributedAlgorithms/MutualExclusion/ValueLowerBound.lean#L473)

```lean
private theorem contradict_bounded_bypass {A : Machine M} {k : Nat}
    (sol : Solves A) (bound : BoundedBypass A (cyclic M) k)
    {s₀ ci cj : Config (cyclic M)} (hinit₀ : (closed A (cyclic M)).initial s₀)
    {i j : Fin n} (hij : i.val < j.val)
    (hreach_i : Reachable A (cyclic M) ci)
    (hrem_i : ∀ q : Fin n, i.val < q.val → regionAt (cyclic M) ci q = .remainder)
    (hcut_j : CutStep A s₀ j cj)
    (hagree_procs : ∀ q : Fin n, q.val ≤ i.val →
      ci.1.proc q = cj.1.proc q ∧ ci.2 q = cj.2 q)
    (hheap : ci.1.heap = cj.1.heap) : False := by
  let P : Fin n → Prop := fun q => q.val ≤ i.val
  have hnotPj : ¬ P j := by dsimp only [P]; omega
  have hpos : 0 < n := by have := j.isLt; omega
  let p0 : Fin n := ⟨0, hpos⟩
  have hPp0 : P p0 := Nat.zero_le _
  have hp0ne : p0 ≠ j := fun h => by
    have : 0 = j.val := congrArg Fin.val h
    omega
  -- Drain cut `i` using only actors `≤ i`, then run `k + 1` solo cycles of process 0.
  obtain ⟨ds, idle₀, execDrain, hIdle₀, hActorsDrain⟩ := drain_to_idle sol hreach_i
  have hreach_idle : Reachable A (cyclic M) idle₀ := reachable_of_exec hreach_i execDrain
  obtain ⟨bs, vEnd, pos, execCycles, _, hActorsCycles, hPosInj, hPosGet⟩ :=
    solo_cycles sol hreach_idle hIdle₀ p0 (k + 1)
  let suffix : List (Label M) := ds ++ bs
  have execSuffix : Execution (closed A (cyclic M)) ci suffix vEnd :=
    exec_append execDrain execCycles
  have hActorsSuffix : ∀ a ∈ suffix, P a.1 := by
    intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · by_contra hnot
      have hgt : i.val < a.1.val := by dsimp only [P] at hnot; omega
      exact hActorsDrain a h1 (hrem_i a.1 hgt)
    · rw [hActorsCycles a h2]
      exact hPp0
  -- Replay the exact action list from cut `j`.
  have hAgree : AgreeOn (cyclic M) P ci cj := ⟨hagree_procs, hheap⟩
  obtain ⟨vReplay, execReplay, _, _⟩ := replay_exec_on hAgree execSuffix hActorsSuffix
  -- Assemble an initialized finite `Path.ofList` passing through `mid → cj → vReplay`.
  obtain ⟨mid, _, aJ, execMid, hMidTrying, hOwnJ, stCtrl, hCutTrying⟩ := hcut_j
  obtain ⟨xs₁, _, hlegal₁, hlast₁⟩ := execMid.exists_path
  obtain ⟨xs₂, hmap₂, hlegal₂, _⟩ := execReplay.exists_path
  let xsMid : List (Label M × Config (cyclic M)) := xs₁ ++ [(aJ, cj)]
  have hlegalMid : (Path.ofList s₀ xsMid).Legal (closed A (cyclic M)) :=
    path_ofList_append_legal hlegal₁ hlast₁ (path_ofList_single_legal stCtrl)
  have hlastMid : (Path.ofList s₀ xsMid).stateAt xsMid.length = cj := by
    have hlen : xsMid.length = xs₁.length + 1 := by simp [xsMid]
    rw [hlen]
    exact (path_ofList_stateAt_append_right s₀ mid xs₁ [(aJ, cj)] hlast₁ 1).trans
      (path_ofList_single_last mid cj aJ)
  let r : Path (Config (cyclic M)) (Label M) := Path.ofList s₀ (xsMid ++ xs₂)
  have hrExec : r.IsExecution (closed A (cyclic M)) :=
    ⟨hinit₀, path_ofList_append_legal hlegalMid hlastMid hlegal₂⟩
  let sIdx : Nat := xs₁.length
  have hsIdx_lt : sIdx < xsMid.length := by simp [sIdx, xsMid]
  have hTryingStep : TryingStep r sIdx j := by
    constructor
    · change regionAt (cyclic M) (r.stateAt sIdx) j = .trying
      have hst1 : r.stateAt sIdx = (Path.ofList s₀ xsMid).stateAt sIdx :=
        path_ofList_stateAt_append_left s₀ xsMid xs₂ (Nat.le_of_lt hsIdx_lt)
      have hst2 : (Path.ofList s₀ xsMid).stateAt sIdx = mid :=
        (path_ofList_stateAt_append_left s₀ xs₁ [(aJ, cj)] (Nat.le_refl _)).trans hlast₁
      rw [hst1, hst2]
      exact hMidTrying
    · refine ⟨aJ, cj, ?_, hOwnJ⟩
      have hev1 : r.events.get? sIdx = (Path.ofList s₀ xsMid).events.get? sIdx :=
        path_ofList_events_append_left s₀ xsMid xs₂ hsIdx_lt
      have hev2 : (Path.ofList s₀ xsMid).events.get? sIdx = some (aJ, cj) :=
        (path_ofList_events_append_right s₀ mid xs₁ [(aJ, cj)] 0).trans
          (by simp [Path.ofList, Word.ofList])
      exact hev1.trans hev2
  -- Every replayed step avoids `j`, so `j` stays in trying strictly after `sIdx`.
  have havoid : ∀ e ∈ xs₂, e.1.1 ≠ j := by
    intro e he heq
    have hmem : e.1 ∈ suffix := hmap₂ ▸ List.mem_map.mpr ⟨e, he, rfl⟩
    exact hnotPj (heq ▸ hActorsSuffix e.1 hmem)
  have hStayTrying : ∀ m, sIdx < m → At r m j = .trying := by
    intro m hm
    have hlen : xsMid.length = sIdx + 1 := by simp [sIdx, xsMid]
    let d := m - xsMid.length
    have hd : m = xsMid.length + d := by omega
    rw [hd]
    change regionAt (cyclic M) (r.stateAt (xsMid.length + d)) j = .trying
    rw [path_ofList_stateAt_append_right s₀ cj xsMid xs₂ hlastMid d]
    exact path_stays_trying_of_avoiding hlegal₂ hCutTrying havoid d
  -- Inject `Fin (k + 1)` into `bypasses r sIdx j p0`.
  let fPos : Fin (k + 1) → Nat := fun q => xsMid.length + (ds.length + pos q)
  have hfPosInj : Function.Injective fPos := by
    intro q₁ q₂ heq
    dsimp only [fPos] at heq
    exact hPosInj (by omega)
  have hfPosMem : ∀ q : Fin (k + 1), fPos q ∈ bypasses r sIdx j p0 := by
    intro q
    refine ⟨?_, fun m hm _ => hStayTrying m hm, ?_⟩
    · have hlen : xsMid.length = sIdx + 1 := by simp [sIdx, xsMid]
      dsimp only [fPos]
      omega
    · have hgetSuf : (Word.ofList suffix).get? (ds.length + pos q) =
          some ⟨p0, .port .output .grant⟩ := by
        rw [word_ofList_get?_append_right ds bs (pos q)]
        exact hPosGet q
      obtain ⟨t, ht⟩ := ofList_get?_of_map_fst hmap₂ hgetSuf
      refine ⟨t, ?_⟩
      exact (path_ofList_events_append_right s₀ cj xsMid xs₂ (ds.length + pos q)).trans ht
  -- Contradict `BoundedBypass` via finite `Set.encard`.
  have hbound : (bypasses r sIdx j p0).encard ≤ k :=
    bound r hrExec sIdx j hTryingStep p0 hp0ne
  let T : Finset Nat := Finset.univ.image fPos
  have hsub : (T : Set Nat) ⊆ bypasses r sIdx j p0 := by
    intro l hl
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hl)
    exact hfPosMem q
  have hTcard : T.card = k + 1 := by
    rw [Finset.card_image_of_injective _ hfPosInj, Finset.card_univ, Fintype.card_fin]
  have henc : ∀ s : Finset Nat, (s : Set Nat).encard = s.card := by
    intro s
    simp
  have hle : ((k + 1 : Nat) : ENat) ≤ (k : ENat) := by
    calc
      ((k + 1 : Nat) : ENat) = (T.card : ENat) := by rw [hTcard]
      _ = (T : Set Nat).encard := (henc T).symm
      _ ≤ (bypasses r sIdx j p0).encard := Set.encard_le_encard hsub
      _ ≤ k := hbound
  have hnat : k + 1 ≤ k := Nat.cast_le.mp hle
  omega
```

#### theorem_10_41

A collision would violate bounded bypass. The n snapshots therefore give n distinct values of the sole variable.

[Lean source](../DistributedAlgorithms/MutualExclusion/ValueLowerBound.lean#L650)

```lean
/-- Lynch, *Distributed Algorithms* (1996), §10.9.2, Theorem 10.41 (pp. 314–315):
any mutual exclusion algorithm with bounded bypass using a single shared
read-modify-write variable requires at least `n` distinct values. -/
theorem theorem_10_41 {A : Machine M} {k : Nat} (x : M.Var)
    (hsingle : ∀ y : M.Var, y = x) [Fintype (M.Value x)]
    (sol : Solves A) (bound : BoundedBypass A (cyclic M) k) :
    n ≤ Fintype.card (M.Value x) := by
  obtain ⟨cut, _, hinj⟩ := exists_injective_reachable_snapshots x hsingle sol bound
  let value (i : Fin n) : M.Value x := (cut i).1.heap x
  simpa using Fintype.card_le_of_injective value hinj
```

<a id="buffer-main-me"></a>

## §10.9.2 · Theorem 10.42 · BufferMainME · How can a single cell coordinate two groups of waiters?

An arrival can temporarily replace a message with an arrival count. The arriving process restores the saved message after the count has been absorbed. The outgoing holder transfers its local counts to the next owner with acknowledged messages on the same cell.

#### cellVal_card

A single cell represents idle, one of n + 1 arrival counts, or one of eight tags.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/Machine.lean#L79)

```lean
/-- Exact shared-cell alphabet size: `n + 10` for all `n : Nat`. -/
theorem cellVal_card (n : Nat) : Fintype.card (CellVal n) = n + 10 := by
  rw [Fintype.card_congr (cellValEquiv n), Fintype.card_fin]
```

#### rmw_effect

Registration can temporarily save a message locally. The eventual receiver acknowledges the transfer of each count.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/Effects.lean#L481)

```lean
/-- Exhaustive typed classification of every active (`PC.rmwReady = true`) atomic RMW
step of `BufferMainME`. -/
theorem rmw_effect {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (hready : (pcAt s i).rmwReady = true)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    RMWEffect s t i := by
  cases hpc : pcAt s i with
  | rem => simp [hpc, PC.rmwReady] at hready
  | emitCrit => simp [hpc, PC.rmwReady] at hready
  | inCrit => simp [hpc, PC.rmwReady] at hready
  | emitRem => simp [hpc, PC.rmwReady] at hready
  | enter => exact enter_effect hpc effect
  | restore m => exact restore_effect hpc effect
  | buf => exact buf_effect hpc effect
  | main => exact main_effect hpc effect
  | recvState => exact recvState_effect hpc effect
  | supCheck => exact supCheck_effect hpc effect
  | supDrain => exact supDrain_effect hpc effect
  | supWaitAckMain => exact supWaitAckMain_effect hpc effect
  | supWaitAckCrit => exact supWaitAckCrit_effect hpc effect
  | supSend => exact supSend_effect hpc effect
  | supWaitAckXfer => exact supWaitAckXfer_effect hpc effect
```

#### inv_of_reachable

Counts stay with the permitted owner and receiver. Reachable states conserve the buffer and main cohorts, and count increments do not overflow.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/Invariant.lean#L871)

```lean
theorem inv_of_reachable {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) : Inv s :=
  Automaton.isInvariant_of_step (fun _ h => inv_init h) (fun _ hs st => inv_step hs st) s reach
```

#### bufferMainME_solves

Every reachable prefix respects mutual exclusion. Weak process-task fairness suffices for global entry and for completion of exit under the theorem's respective premises.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/Progress.lean#L78)

```lean
theorem bufferMainME_solves : Solves (machine n) where
  mutex _ _ reach _ _ hi hj := mutual_exclusion reach hi hj
  wellFormed _ _ reach i b _ step := by
    have sync := (inv_of_reachable reach).regionSync i
    cases b with
    | grant =>
      cases step_effect sync step with
      | grant hp _ _ _ => rw [sync, hp]; rfl
    | done =>
      cases step_effect sync step with
      | done hp _ _ _ => rw [sync, hp]; rfl
  quiescent _ _ reach i inactive enabled := by
    apply inactive
    rw [(inv_of_reachable reach).regionSync i]
    exact enabled_iff_active.mp enabled
  entryProgress _ _ classes _ fair k trying clear :=
    bufferMainME_entryProgress_of_processFair fair.1 (processFair_of_partition classes fair.2)
      k trying clear
  exitProgress _ _ classes _ fair k exiting := by
    obtain ⟨i, hi⟩ := exiting
    obtain ⟨l, hl, done⟩ := bufferMainME_individualExitService classes fair k i hi
    exact ⟨l, hl, emits_of_replyAt done⟩
```

#### bufferMainME_boundedBypass

A peer can pass a registered waiter at most once in the buffer and once in the main cohort. It cannot pass a waiter that is receiving or has received ownership.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/Bypass.lean#L332)

```lean
/-- Each distinct peer can be granted at most twice during one registered
trying interval. The statement counts grants on every legal prefix. -/
theorem bufferMainME_boundedBypass {n : Nat} (U : Collection (signature n)) :
    BoundedBypass (machine n) U 2 := by
  intro r run s i htry j hji
  apply encard_le_two_of_no_triple
  intro a b c ha hb hc hab hbc
  obtain ⟨hsa, _, ga⟩ := ha
  obtain ⟨_, _, gb⟩ := hb
  obtain ⟨_, wait, gc⟩ := hc
  let stage (m : Nat) := (pcAt (r.stateAt m) i).tryStage
  have pos : 0 < stage (s + 1) := positive_stage_after_tryingStep run htry
    (wait _ (by omega) (by omega))
  have mono (x y : Nat) (hx : s < x) (hxy : x ≤ y) (hy : y ≤ c) :
      stage x ≤ stage y :=
    stage_mono_on_interval run hxy (fun m hm hm' => wait m (by omega) (by omega))
  have lo : 0 < stage a := by
    have := mono (s + 1) a (by omega) (by omega) (by omega)
    omega
  have hi : stage c < 3 := peer_grant_stage_lt_three run (Ne.symm hji) gc
  have ab := mono a b hsa (by omega) (by omega)
  have bc := mono b c (by omega) (by omega) (by omega)
  by_cases h : stage a = stage b
  · refine no_repeat_grant_same_stage run hab ga gb (i := i) (q := stage a) (by omega) ?_
    intro m hl hr
    have l := mono a m hsa (by omega) (by omega)
    have r := mono m b (by omega) hr (by omega)
    change stage m = stage a
    omega
  · refine no_repeat_grant_same_stage run hbc gb gc (i := i) (q := stage b) (by omega) ?_
    intro m hl hr
    have l := mono b m (by omega) (by omega) hr
    have r := mono m c (by omega) hr (Nat.le_refl _)
    change stage m = stage b
    omega
```

#### theorem_10_42

The theorem combines basic mutual exclusion, a two-grant per-peer bound, and the exact size of the cell alphabet.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME.lean#L8)

```lean
/-- BufferMainME solves mutual exclusion with cyclic users and weak
process-task fairness. After a waiting process takes a controlled trying
step, each distinct peer can pass it at most twice. The machine's only shared
variable is one atomic read-modify-write cell with exactly n + 10 values. -/
theorem theorem_10_42 (n : Nat) :
    Solves (machine n) ∧
    (∀ U, BoundedBypass (machine n) U 2) ∧
    @Fintype.card ((signature n).Value .cell) (instFintypeCellVal n) = n + 10 :=
  ⟨bufferMainME_solves, bufferMainME_boundedBypass, cellVal_card n⟩
```

<a id="executive-me"></a>

## §10.9.3 · Theorem 10.43 · Executive · How can one cell with a half-population counter prevent lockout?

The executive owns the hidden arrival obligation created when the count wraps. The machine uses anonymous STOP and GO messages on the same cell as the arrival count and supervisor handoff. Weak process-task fairness advances the handshakes. Each waiting user eventually receives its own grant if holders return, and each exiting user receives its own done output.

#### cellVal_card

The single cell holds an idle value, an arrival count from zero to ⌊n/2⌋, or one of eleven control tags.

[Lean source](../DistributedAlgorithms/MutualExclusion/ExecutiveME/Machine.lean#L110)

```lean
/-- Exact shared-cell alphabet size: `half n + 13` for all `n : Nat`. -/
theorem cellVal_card (n : Nat) : Fintype.card (CellVal n) = half n + 13 := by
  rw [Fintype.card_congr (cellValEquiv n), Fintype.card_fin]
```

#### no_wrap_while_active

An active executive protects enough requests that a second wrap would require more than n processes.

[Lean source](../DistributedAlgorithms/MutualExclusion/ExecutiveME/ExecutiveInvariant.lean#L1492)

```lean
theorem ExecInv.no_wrap_while_active {n : Nat} {s : LocalConfig n}
    {c : Fin (half n + 1)} {i e : Fin n}
    (hs : GlobalShape s.proc)
    (hbal : globalBal s.proc s.cell = 0)
    (hp : Phase s)
    (heInv : ExecInv s)
    (hcell : s.cell = .count c)
    (hi : (s.proc i).pc = .enter)
    (he : isActiveExec (s.proc e)) :
    c.val < half n :=
  count_lt_half_of_activeExec hs hbal hp hcell hi (heInv.mass e he)
```

#### finishedSweep

Weak process-task fairness completes the sweep. If the cell becomes free first, the executive reserves it and resolves the remaining hidden requests before a grant.

[Lean source](../DistributedAlgorithms/MutualExclusion/ExecutiveME/SweepExit.lean#L55)

```lean
theorem finishedSweep (hn : 2 ≤ n) (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {e : Fin n}
    (start : (pcAt (r.stateAt k) e).isSweeping) :
    ∃ l ≥ k, PastSweep (procAt (r.stateAt l) e) ∧
      (pcAt (r.stateAt l) e = .enter ∨
        (pcAt (r.stateAt l) e = .emitCrit ∧ ∀ i, pcAt (r.stateAt l) i ≠ .buf)) := by
  have steps : ClosedRunSteps r := by
    constructor
    · intro l a t event
      exact ⟨run.2 l a t event, by simp [Path.stateAt, event]⟩
    · intro l quiet
      simp [Path.stateAt, quiet]
  obtain ⟨m, km, _, _, exit, _, sleepers, buf, _, _, _⟩ :=
    sweep_terminates_of_localSteps hn (fun _ => phase_localSteps) steps
      (snapshot_path run) fair start
  have past : PastSweep (procAt (r.stateAt (m+1)) e) := by
    rcases exit with pc | ⟨pc,_⟩
    · simp [PastSweep, pc, PC.region, sleepers]
    · simp [PastSweep, pc, PC.region, sleepers]
  refine ⟨m+1, km.trans (Nat.le_succ m), past, ?_⟩
  rcases exit with enter | ⟨ready,cell⟩
  · exact .inl enter
  · refine .inr ⟨ready, ?_⟩
    intro i buffered
    have reached := snapshot_path run (m+1)
    have phase := phase_localSteps reached
    have ⟨owner, quiet, recv⟩ := phase.of_emitCrit (o := e) ready
    have noSweep : ∀ j, ¬ ((snapshot (r.stateAt (m+1))).proc j).pc.isSweeping := by
      intro j
      have absent := no_sweep_while_pastSweep hn (run.reachable_at (m+1)) past j
      exact fun sweeping => sweeping.elim absent.1 (fun h => h.elim absent.2.1 absent.2.2)
    have tally := bufCount_eq_owner_buf (globalShape_localSteps reached)
      (globalBal_localSteps hn reached) owner recv quiet cell noSweep
    change ((snapshot (r.stateAt (m+1))).proc i).pc = .buf at buffered
    have positive : 0 < bufProcCount (snapshot (r.stateAt (m+1))).proc :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [PC.inBuffer, buffered]⟩⟩
    change ((snapshot (r.stateAt (m+1))).proc e).buf = 0 at buf
    omega
```

#### bufferService

After STOP, the executive re-registers before a grant. The buffer-draining invariant rules out any waiter staying buffered indefinitely.

[Lean source](../DistributedAlgorithms/MutualExclusion/ExecutiveME/Entry.lean#L100)

```lean
theorem bufferService (hn : 2 ≤ n) {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    (advance : BufferAdvance r) (noIdle : BufferedNoIdle r) (drain : DrainPersistence r)
    {k : Nat} {i : Fin n} (buffered : pcAt (r.stateAt k) i = .buf) :
    ∃ l ≥ k, ReplyAt r l i .grant := by
  obtain ⟨m,km,main | asleep⟩ :
      ∃ m ≥ k, pcAt (r.stateAt m) i = .main ∨ pcAt (r.stateAt m) i = .asleep := by
    by_cases sweepOccurs : ∃ l ≥ k, ∃ j, (pcAt (r.stateAt l) j).isSweeping
    · obtain ⟨a,ka,e,sweeping⟩ := sweepOccurs
      by_contra denied
      have waits : ∀ l ≥ k, pcAt (r.stateAt l) i = .buf := by
        intro l le
        by_contra left
        exact denied (bufferEventually_of_transition fair.1 le buffered left)
      obtain ⟨b,ab,past, reentry | ⟨_,notBuf⟩⟩ :=
        finishedSweep hn fair.1 (processFair_of_partition classes fair.2) sweeping
      · exact no_buffer_suffix_after_sweep hn classes fair returns advance noIdle drain
          (fun l bl => waits l (ka.trans (ab.trans bl))) past reentry
      · exact notBuf i (waits b (ka.trans ab))
    · apply advance k i buffered
      intro l kl j sweep
      exact sweepOccurs ⟨l,kl,j,sweep⟩
  · obtain ⟨l,ml,output⟩ := mainService hn classes fair returns main
    exact ⟨l,km.trans ml,output⟩
  · obtain ⟨l,ml,output⟩ := asleepService hn classes fair returns advance asleep
    exact ⟨l,km.trans ml,output⟩
```

#### mainService

GO wakes a sleeper directly into the main area. A finite potential bounds the remaining grants while a particular main-area waiter stays there.

[Lean source](../DistributedAlgorithms/MutualExclusion/ExecutiveME/MainService.lean#L1536)

```lean
/-- With holders returning, a process in the main cohort gets its own grant. -/
theorem mainService {n : Nat} (hn : 2 ≤ n) {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)} (classes : ProcessTasks P)
    {r : ClosedRun U} (fair : r.IsFairExecution P) (returns : HoldersReturn r)
    {k : Nat} {i : Fin n} (inMain : pcAt (r.stateAt k) i = .main) :
    ∃ l ≥ k, ReplyAt r l i .grant := by
  by_contra denied
  have trying : At r k i = .trying :=
    (regionAligned_reachable (fair.1.reachable_at k) i).trans (congrArg PC.region inMain)
  have stays := waiting_persists fair.1 trying (fun l le h => denied ⟨l,le,h⟩)
  let S (l : Nat) := snapshot (r.stateAt l)
  have trace : ∀ l ≥ k, S (l+1) = S l ∨ LocalStep (S l) (S (l+1)) :=
    fun l _ => snapshot_next fair.1 l
  have grants : ∀ m ≥ k, ∃ l ≥ m, IsGrantStep (S l) (S (l+1)) := by
    intro m le
    obtain ⟨l,ml,grant⟩ :=
      grants_during_persistent_try (executive_solves n) classes fair returns stays m le
    exact ⟨l,ml,snapshot_grant fair.1 grant⟩
  have reach : ∀ l ≥ k, LocalSteps (initLocalConfig n) (S l) :=
    fun l _ => snapshot_path fair.1 l
  obtain ⟨l, le, recv⟩ :=
    main_eventually_enters_recvState_of_infinitely_many_grants hn S reach trace inMain grants
  obtain ⟨q, lq, output⟩ := receiverService hn fair.1 (processFair_of_partition classes fair.2) recv
  exact denied ⟨q, le.trans lq, output⟩
```

#### theorem_10_43

Executive solves mutual exclusion and gives individual trying and exit service under their respective premises, using one cell with ⌊n/2⌋ + 13 values.

[Lean source](../DistributedAlgorithms/MutualExclusion/ExecutiveME.lean#L56)

```lean
/-- ExecutiveME solves mutual exclusion with cyclic users and weak process-task
fairness. Every exit is served, and every entry is served when critical-section
holders eventually return. The single shared RMW cell has exactly
`n / 2 + 13` values, where division on natural numbers rounds down. -/
theorem theorem_10_43 (n : Nat) :
    Solves (machine n) ∧
    (∀ U (P : TaskPartition (closed (machine n) U)), ProcessTasks P → LockoutFree P) ∧
    @Fintype.card ((signature n).Value .cell) (instFintypeCellVal n) = n / 2 + 13 := by
  refine ⟨executive_solves n, ?_, cellVal_card_eq_div n⟩
  intro U P classes r fair
  have processFair := processFair_of_partition classes fair.2
  refine ⟨?_, executive_exit_service fair.1 processFair⟩
  intro returns
  by_cases hn : 2 ≤ n
  · exact executiveEntryService_large hn classes fair returns (bufferAdvance hn classes fair returns)
      (bufferedNoIdle hn fair.1) (drainPersistence hn fair.1)
  · exact entryService_small (by omega) fair.1 processFair
```

<a id="rmw-lockout-value-bound"></a>

## §10.9.3 · Theorem 10.44 · One-cell lockout freedom lower bound · How many values does one shared cell need to prevent lockout?

Freeze one holder and collect a recurring cell value for each waiting process. A repeated value lets the earlier group resume in a later configuration. Interleave finite blocks for the other waiters whenever the cell reaches their saved values. The blocks preserve the shared value at their endpoints, and the waiters still take steps. If the cell has too few values, this constructs a fair execution in which holders return but a waiter never receives a grant.

#### exists_waiter_value_recurrence

While another process holds the resource, a waiter can take nonempty blocks of controlled steps ending at the same cell value.

[Lean source](../DistributedAlgorithms/MutualExclusion/LockoutValueRecurrence.lean#L521)

```lean
/-- Propositional existence form of `waiter_value_recurrence`. -/
theorem exists_waiter_value_recurrence {A : Machine M} {s : Config (cyclic M)}
    {h p : Fin n} {α : Type*} (cell : Config (cyclic M) → α) (V : Set α)
    (hsol : Solves A) (hreach : Reachable A (cyclic M) s) (hne : h ≠ p)
    (hcrit : regionAt (cyclic M) s h = .critical)
    (hrem : regionAt (cyclic M) s p = .remainder)
    (hV : V.Finite)
    (hcell : ∀ {as : List (Label M)} {u : Config (cyclic M)},
      Execution (closed A (cyclic M)) s as u → SoloActions p as → cell u ∈ V) :
    Nonempty (WaiterValueRecurrence A s h p cell V) :=
  ⟨waiter_value_recurrence cell V hsol hreach hne hcrit hrem hV hcell⟩
```

#### exists_collision

Too few reachable values force two cuts to share a cell value. The later cut preserves the earlier group's local state.

[Lean source](../DistributedAlgorithms/MutualExclusion/LockoutValueCuts.lean#L619)

```lean
/-- Collision among the `k + 1` cuts with indices `N(k) + c` (`c : Fin (k + 1)`)
when `reachableCellValues A x m s` has at most `k` values and `N(k) + k ≤ m`. -/
theorem OrderedValueCuts.exists_collision {A : Machine M} {x : M.Var} {m k : Nat}
    {s : Config (cyclic M)} (C : OrderedValueCuts A x m s)
    [Fintype (reachableCellValues A x m s)]
    (hcard : Fintype.card (reachableCellValues A x m s) ≤ k)
    (hm : lockoutN k + k ≤ m) :
    ∃ i j : Nat, lockoutN k ≤ i ∧ i < j ∧ j ≤ m ∧
      (C.cut i).1.heap x = (C.cut j).1.heap x :=
  C.exists_collision_via hcard hm Subtype.val
    (fun j hj => ⟨⟨(C.cut j).1.heap x, C.cut_heap_mem hj⟩, rfl⟩)
```

#### splice_round

Reach each parked waiter's saved value, let it run its next block, and resume the drivers with the same cell value.

[Lean source](../DistributedAlgorithms/MutualExclusion/LockoutValueSplice.lean#L558)

```lean
/-- One complete finite splicing round for Lynch §10.9.3, Theorem 10.44:
1. Each driver `< i` takes a real `tryEntry` input and drains back to idle.
2. Each middle waiter `i ≤ p.val < j` is visited once via `visit`, takes its next
   nonempty controlled grant-free recurrence block, and the driver shadow drains back to idle.
3. The actual execution advances from round boundary `q` to round boundary `q + 1` with
   full trace witnesses in `RoundTrace i j as`. -/
theorem splice_round {A : Machine M} (sol : Solves A) {x : M.Var}
    (hsingle : ∀ y : M.Var, y = x) {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat} (visit : ValueVisit A x m i s) (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    {q : Nat} {shadow actual : Config (cyclic M)}
    (hinv : RoundBoundary A x m s C i j hi1 hij hjm q shadow actual) :
    ∃ (as : List (Label M)) (shadow' actual' : Config (cyclic M)),
      Execution (closed A (cyclic M)) actual as actual' ∧
      RoundBoundary A x m s C i j hi1 hij hjm (q + 1) shadow' actual' ∧
      RoundTrace i j as := by
  obtain ⟨as₁, shadow₁, actual₁, hExec₁, hInv₁, hPref₁, hTry₁⟩ :=
    driver_sweep sol hs_reach C hi1 hij hjm hinv
  obtain ⟨as₂, shadow₂, actual₂, hExec₂, hInv₂, hPref₂, hOwned₂, hNdOwned₂, hNdOut₂, _⟩ :=
    waiter_sweep sol hsingle hs_reach C visit hi1 hij hjm hInv₁
  have hNdOut := (NonDriverNoOutput.of_prefix hPref₁).append hNdOut₂
  refine ⟨as₁ ++ as₂, shadow₂, actual₂, appendFiniteExecutions hExec₁ hExec₂, hInv₂, ?_⟩
  refine
    { prefixJ := (hPref₁.mono (Nat.le_of_lt hij)).append hPref₂
      driver_try := fun d hd => List.mem_append.mpr (Or.inl (hTry₁ d hd))
      waiter_owned := fun p hpi hpj => by
        obtain ⟨a, ha, hown⟩ := hOwned₂ p hpi hpj
        exact ⟨a, List.mem_append.mpr (Or.inr ha), hown⟩
      nondriver_owned := (NonDriverOwned.of_prefix hPref₁).append hNdOwned₂
      nondriver_noOutput := hNdOut
      nondriver_noGrant := NonDriverNoGrant.of_noOutput hNdOut }
```

#### concatBlocks_exists

Each joined event belongs to an actual round. The join preserves the states at round boundaries.

[Lean source](../DistributedAlgorithms/IOA/ExecutionBlocks.lean#L256)

```lean
/-- Bundled construction of a legal execution path from nonempty finite blocks
linked at boundary states `b`. -/
theorem concatBlocks_exists {A : Automaton S Act} (b : Nat → S) (e : Nat → List (Act × S))
    (nonempty : ∀ i, e i ≠ [])
    (legal : ∀ i, (ofList (b i) (e i)).Legal A)
    (ends : ∀ i, (ofList (b i) (e i)).stateAt (e i).length = b (i + 1)) :
    ∃ (r : Path S Act) (offset : Nat → Nat),
      r.start = b 0 ∧
      r.Legal A ∧
      offset 0 = 0 ∧
      (∀ i, offset (i + 1) = offset i + (e i).length) ∧
      (∀ i, i ≤ offset i) ∧
      (∀ i j, j < (e i).length → r.events.get? (offset i + j) = (e i)[j]?) ∧
      (∀ i, r.stateAt (offset i) = b i) ∧
      (∀ i j, j ≤ (e i).length → r.stateAt (offset i + j) = (ofList (b i) (e i)).stateAt j) ∧
      (∀ k, ∃ i j, j < (e i).length ∧ k = offset i + j) :=
  ⟨concatBlocks (b 0) e nonempty, Word.blockOffset e,
    rfl,
    concatBlocks_legal nonempty legal ends,
    rfl,
    fun _ => rfl,
    Word.le_blockOffset nonempty,
    fun i _ hj => concatBlocks_event (b 0) nonempty i hj,
    concatBlocks_stateAt_offset nonempty ends,
    fun i _ hj => concatBlocks_stateAt_block nonempty ends i hj,
    Word.blockOffset_exists_index nonempty⟩
```

#### exists_fair_starvation_from_cuts

Every parked waiter takes steps, every holder returns, and a particular request remains unserved.

[Lean source](../DistributedAlgorithms/MutualExclusion/LockoutValueLowerBound.lean#L236)

```lean
/-- From a colliding pair of ordered value cuts `i < j` with driver value-visiting ability,
construct a genuinely initialized fair execution in `returning M` under `tasks A (returning M)`
in which every critical holder returns (`HoldersReturn`) yet middle waiter `i` starts trying at
`pos` and never receives a `grant` thereafter. -/
theorem exists_fair_starvation_from_cuts {A : Machine M} (sol : Solves A) {x : M.Var}
    (one : ∀ y : M.Var, y = x) {m : Nat} {s : Config (cyclic M)}
    (hs_reach : Reachable A (cyclic M) s) (hs_idle : Idle (cyclic M) s)
    (C : OrderedValueCuts A x m s) {i j : Nat}
    (visit : ValueVisit A x m i s)
    (hi1 : 1 ≤ i) (hij : i < j) (hjm : j ≤ m)
    (hheap : (C.cut i).1.heap x = (C.cut j).1.heap x) :
    ∃ (r : Path (Config (returning M)) (Label M)) (pos : Nat),
      r.IsFairExecution (tasks A (returning M)) ∧
      HoldersReturn r ∧
      At r pos ⟨i, Nat.lt_of_lt_of_le hij (Nat.le_trans hjm C.hmn)⟩ = .trying ∧
      ∀ l ≥ pos, ¬ ReplyAt r l ⟨i, Nat.lt_of_lt_of_le hij (Nat.le_trans hjm C.hmn)⟩ .grant := by
  have reachableStart := hs_reach
  obtain ⟨z, initTrace, hz_init, h_z_to_s⟩ := reachableStart
  obtain ⟨drainTrace, shadow0, actual0, h_drain_exec, h_bound0, _⟩ :=
    initial_drain sol one hs_reach hs_idle C hi1 hij hjm hheap
  have h_cyclic_prefix :
      Execution (closed A (cyclic M)) z ((initTrace ++ C.prefixTrace j) ++ drainTrace) actual0 :=
    appendFiniteExecutions (appendFiniteExecutions h_z_to_s (C.prefixTrace_exec hjm)) h_drain_exec
  obtain ⟨priorFlags, h_ret_prefix_exec⟩ := replay_prefix h_cyclic_prefix (driverFlags i)
  have h_ret_init : (closed A (returning M)).initial (copyState (cyclic M) z priorFlags) :=
    ⟨hz_init.1, fun p => (cyclic M).remainder (hz_init.2 p)⟩
  obtain ⟨prefixEvents, _, h_pref_legal, h_pref_end⟩ := Execution.exists_path h_ret_prefix_exec
  let prefixPath : Path (Config (returning M)) (Label M) :=
    Path.ofList (copyState (cyclic M) z priorFlags) prefixEvents
  let seq : (q : Nat) →
      { p : Config (cyclic M) × Config (cyclic M) //
        RoundBoundary A x m s C i j hi1 hij hjm q p.1 p.2 } :=
    Nat.rec ⟨(shadow0, actual0), h_bound0⟩ fun _ prev =>
      (roundStep sol one hs_reach C visit hi1 hij hjm prev).1
  let b : Nat → Config (returning M) :=
    fun q => copyState (cyclic M) (seq q).1.2 (driverFlags i)
  have h_round_ret : ∀ q,
      Execution (closed A (returning M)) (b q)
        (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.1
        (b (q + 1)) := fun q =>
    lift_fixed_flags_exec
      (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.2.1
      (fun a ha hnot =>
        decide_eq_true
          ((roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.2.2.nondriver_owned.user_lt_driver
            a ha hnot))
  let blockEx := fun q => Execution.exists_path (h_round_ret q)
  let e : Nat → List (Label M × Config (returning M)) := fun q => Classical.choose (blockEx q)
  have he_labels : ∀ q, (e q).map Prod.fst =
      (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.1 :=
    fun q => (Classical.choose_spec (blockEx q)).1
  have he_legal : ∀ q, (Path.ofList (b q) (e q)).Legal (closed A (returning M)) :=
    fun q => (Classical.choose_spec (blockEx q)).2.1
  have he_end : ∀ q, (Path.ofList (b q) (e q)).stateAt (e q).length = b (q + 1) :=
    fun q => (Classical.choose_spec (blockEx q)).2.2
  have he_nonempty : ∀ q, e q ≠ [] := by
    intro q hnil
    have h0 : 0 < n := Nat.lt_of_lt_of_le C.hm1 C.hmn
    have htry : ⟨⟨0, h0⟩, .port .input .tryEntry⟩ ∈
        (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.1 :=
      (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.2.2.driver_try ⟨0, h0⟩ hi1
    rw [← he_labels q, hnil] at htry
    cases htry
  obtain ⟨suffix, offset, hsuf_start, hsuf_legal, _, _, hoff_le,
      hsuf_event, hsuf_state_off, _, hsuf_cover⟩ :=
    Path.concatBlocks_exists b e he_nonempty he_legal he_end
  have h_join_boundary : suffix.start = prefixPath.stateAt prefixEvents.length :=
    hsuf_start.trans h_pref_end.symm
  let r : Path (Config (returning M)) (Label M) := prefixPath.join prefixEvents suffix
  have h_r_exec : r.IsExecution (closed A (returning M)) :=
    ⟨h_ret_init, Path.join_legal h_pref_legal rfl h_join_boundary hsuf_legal⟩
  have hb_reach : ∀ q, Reachable A (returning M) (b q) := by
    intro q
    have h1 := reachable_at h_r_exec (prefixEvents.length + offset q)
    rw [Path.join_state_add prefixPath suffix rfl h_join_boundary (offset q), hsuf_state_off q] at h1
    exact h1
  have hsuf_fair : suffix.Fair (tasks A (returning M)) := by
    rintro ⟨p, isProc⟩
    by_cases hpi : p.val < i
    · cases isProc with
      | false =>
        left
        intro N
        have htry : ⟨p, .port .input .tryEntry⟩ ∈
            (roundStep sol one hs_reach C visit hi1 hij hjm (seq N)).2.1 :=
          (roundStep sol one hs_reach C visit hi1 hij hjm (seq N)).2.2.2.driver_try p hpi
        rw [← he_labels N] at htry
        obtain ⟨idx, t, hidx, hget⟩ := exists_index_of_mem_map_fst htry
        refine ⟨offset N + idx, Nat.le_trans (hoff_le N) (Nat.le_add_right _ _),
          ⟨p, .port .input .tryEntry⟩, t, ?_, rfl⟩
        rw [hsuf_event N idx hidx]
        exact hget
      | true =>
        right
        intro N
        refine ⟨offset N, hoff_le N, ?_⟩
        simp only [hsuf_state_off N]
        have hrem : regionAt (returning M) (b N) p = .remainder :=
          (seq N).2.driver_rem hpi
        have hdis : ¬ Enabled A (returning M) (b N) p :=
          sol.quiescent (returning M) (b N) (hb_reach N) p (by rw [hrem]; simp [Active])
        exact not_task_enabled_process hdis
    · have hpi' : i ≤ p.val := Nat.not_lt.mp hpi
      by_cases hpj : p.val < j
      · cases isProc with
        | false =>
          right
          intro N
          refine ⟨offset N, hoff_le N, ?_⟩
          simp only [hsuf_state_off N]
          have htry_reg : regionAt (returning M) (b N) p = .trying :=
            (seq N).2.waiter_trying hpi' hpj
          exact not_task_enabled_retired_user
            (decide_eq_false hpi) (by rw [htry_reg]; intro h; cases h)
        | true =>
          left
          intro N
          obtain ⟨a, ha, hown⟩ :=
            (roundStep sol one hs_reach C visit hi1 hij hjm (seq N)).2.2.2.waiter_owned p hpi' hpj
          rw [← he_labels N] at ha
          obtain ⟨idx, t, hidx, hget⟩ := exists_index_of_mem_map_fst ha
          refine ⟨offset N + idx, Nat.le_trans (hoff_le N) (Nat.le_add_right _ _),
            a, t, ?_, Prod.ext hown.1 hown.2⟩
          rw [hsuf_event N idx hidx]
          exact hget
      · have hpj' : j ≤ p.val := Nat.not_lt.mp hpj
        cases isProc with
        | false =>
          right
          intro N
          refine ⟨offset N, hoff_le N, ?_⟩
          simp only [hsuf_state_off N]
          have hrem : regionAt (returning M) (b N) p = .remainder :=
            (seq N).2.outsider_rem p hpj'
          exact not_task_enabled_retired_user
            (decide_eq_false hpi) (by rw [hrem]; intro h; cases h)
        | true =>
          right
          intro N
          refine ⟨offset N, hoff_le N, ?_⟩
          simp only [hsuf_state_off N]
          have hrem : regionAt (returning M) (b N) p = .remainder :=
            (seq N).2.outsider_rem p hpj'
          have hdis : ¬ Enabled A (returning M) (b N) p :=
            sol.quiescent (returning M) (b N) (hb_reach N) p (by rw [hrem]; simp [Active])
          exact not_task_enabled_process hdis
  have h_r_fair : r.IsFairExecution (tasks A (returning M)) :=
    ⟨h_r_exec, Path.join_fair (tasks A (returning M)) rfl h_join_boundary hsuf_fair⟩
  have h_holders : HoldersReturn r := by
    refine holdersReturn_of_cofinal_noncritical sol h_r_exec ?_
    intro p N
    refine ⟨prefixEvents.length + offset N,
      Nat.le_trans (hoff_le N) (Nat.le_add_left _ _), ?_⟩
    have hstate : r.stateAt (prefixEvents.length + offset N) = b N :=
      (Path.join_state_add prefixPath suffix rfl h_join_boundary (offset N)).trans (hsuf_state_off N)
    change regionAt (returning M) (r.stateAt (prefixEvents.length + offset N)) p ≠ .critical
    rw [hstate]
    change regionAt (cyclic M) (seq N).1.2 p ≠ .critical
    by_cases hpi : p.val < i
    · rw [(seq N).2.driver_rem hpi]
      intro h; cases h
    · by_cases hpj : p.val < j
      · rw [(seq N).2.waiter_trying (Nat.not_lt.mp hpi) hpj]
        intro h; cases h
      · rw [(seq N).2.outsider_rem p (Nat.not_lt.mp hpj)]
        intro h; cases h
  let w : Fin n := ⟨i, Nat.lt_of_lt_of_le hij (Nat.le_trans hjm C.hmn)⟩
  have h_at_trying : At r prefixEvents.length w = .trying := by
    have hstate : r.stateAt prefixEvents.length = b 0 :=
      (Path.join_state_add prefixPath suffix rfl h_join_boundary 0).trans hsuf_start
    unfold At
    rw [hstate]
    exact h_bound0.waiter_trying (Nat.le_refl i) hij
  have h_no_grant : ∀ l ≥ prefixEvents.length, ¬ ReplyAt r l w .grant := by
    rintro l hl ⟨t, hget⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    change (Word.prepend prefixEvents suffix.events).get? (prefixEvents.length + k) = _ at hget
    rw [Word.prepend_get?_add] at hget
    obtain ⟨q, idx, hidx, rfl⟩ := hsuf_cover k
    rw [hsuf_event q idx hidx] at hget
    have hmem : ⟨w, .port .output .grant⟩ ∈
        (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.1 := by
      rw [← he_labels q]
      exact mem_map_fst_of_getElem?_eq_some hget
    exact (roundStep sol one hs_reach C visit hi1 hij hjm (seq q)).2.2.2.nondriver_noGrant
      _ hmem w (Nat.le_refl i) rfl
  exact ⟨r, prefixEvents.length, h_r_fair, h_holders, h_at_trying, h_no_grant⟩
```

#### theorem_10_44

Induction on the required number of values rules out that starvation execution for a lockout-free protocol.

[Lean source](../DistributedAlgorithms/MutualExclusion/LockoutValueLowerBound.lean#L514)

```lean
/-- Lynch §10.9.3, Theorem 10.44: Any lockout-free mutual exclusion algorithm for
`n ≥ k * (k - 1) / 2 + 1` processes (`k ≥ 2`) using a single read-modify-write shared
variable `x` must be able to reach at least `k` distinct values of `x`. -/
theorem theorem_10_44 {A : Machine M} (sol : Solves A) {x : M.Var}
    (one : ∀ y : M.Var, y = x)
    (lockout : ∀ U (P : TaskPartition (closed A U)), ProcessTasks P → LockoutFree P)
    {k : Nat} (hk : 2 ≤ k) (hn : k * (k - 1) / 2 + 1 ≤ n) :
    (k : ENat) ≤ (globalReachableCellValues A x).encard := by
  obtain ⟨s, hs_init⟩ := (closed A (cyclic M)).initialized
  have hs_reach : Reachable A (cyclic M) s := ⟨s, [], hs_init, .nil s⟩
  have hs_idle : Idle (cyclic M) s := fun p => (cyclic M).remainder (hs_init.2 p)
  have hsub : reachableCellValues A x n s ⊆ globalReachableCellValues A x := by
    rintro v ⟨as, u, hexec, -, rfl⟩
    exact ⟨u, ⟨s, as, hs_init, hexec⟩, rfl⟩
  exact (reachableCellValues_encard_ge sol one lockout k (Nat.le_trans (Nat.le_succ 1) hk)
    hn (Nat.le_refl n) hs_reach hs_idle).trans (Set.encard_le_encard hsub)
```

## Supporting definitions and lemmas

#### advance_of_quiet

With settled registration, no critical owner, and an active user, the token and cohort invariants identify a process whose controlled step changes its local state or the shared cell.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/ProgressMoves.lean#L101)

```lean
/-- In a quiet reachable state with no critical holder and at least one active
user, a real controlled step is possible that does more than poll. -/
theorem advance_of_quiet {U : Collection (signature n)} {s : Config U}
    (inv : Inv s) (zero : cellCount s = 0)
    (noRestore : ∀ i, (pcAt s i).isRestore = false)
    (clear : ∀ i, regionAt U s i ≠ .critical)
    (active : ∃ i, Active (regionAt U s i)) : ∃ i, CanAdvance s i := by
  have clearPC i : pcAt s i ≠ .inCrit := fun hp => clear i (by rw [inv.regionSync i, hp]; rfl)
  have tokenCell m := quiet_token_cell (s := s) (m := m) noRestore
  have countZero := quiet_empty_cell (s := s) zero
  have buffered (hm : hasToken s .enterMain) : ∃ i, CanAdvance s i := by
    obtain ⟨i, hi⟩ := buffer_present inv noRestore hm
    exact ⟨i, advance_buf hi (tokenCell _ hm)⟩
  have main (hm : hasToken s .enterCrit) : ∃ i, CanAdvance s i := by
    obtain ⟨i, hi⟩ := main_present inv hm
    exact ⟨i, advance_main hi (tokenCell _ hm)⟩
  cases inv.phase with
  | idle hc ns nr _ =>
    obtain ⟨i, ai⟩ := active
    have nb := no_buf_of_idle inv hc i
    have nm := no_main_of_idle inv hc i
    have nt := noRestore i
    have nh := nr i
    have noSup := ns i
    rw [inv.regionSync i] at ai
    refine ⟨i, ?_⟩
    cases hp : pcAt s i
    case enter => exact advance_enter hp hc
    case emitRem => exact Or.inr (Or.inl hp)
    all_goals simp [hp, PC.region, PC.isRestore, PC.isSup, Active] at ai nb nm nt nh noSup
  | soloSup p hs _ _ live discipline =>
    unfold SoloSupToken at discipline
    have noCrit := clearPC p
    cases hp : pcAt s p <;> simp only [hp] at discipline
    case emitCrit => exact ⟨p, Or.inl hp⟩
    case supCheck =>
      refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
      have hc := countZero live discipline
      have localPC : (procAt s p).pc = .supCheck := hp
      by_cases hm : 0 < mainAt s p <;> by_cases hb : 0 < bufAt s p <;>
        simp [rmwStep, hc, localPC, finZero, hm, hb]
    case supDrain =>
      refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
      have hc := countZero live discipline.2
      have localPC : (procAt s p).pc = .supDrain := hp
      by_cases hb : 0 < bufAt s p <;> simp [rmwStep, hc, localPC, finZero, hb]
    case supWaitAckMain =>
      obtain ⟨m, hkind, htok⟩ := discipline
      have on := (htok m).mpr rfl
      rcases hkind with rfl | rfl
      · exact buffered on
      · refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
        have localPC : (procAt s p).pc = .supWaitAckMain := hp
        simp [rmwStep, tokenCell _ on, localPC]
    case supWaitAckCrit =>
      exact main ((discipline _).mpr rfl)
    all_goals exact (noCrit hp).elim
  | handoffPair p q _ _ _ hq _ live discipline =>
    unfold HandoffToken at discipline
    cases hp : pcAt s p <;> simp only [hp] at discipline
    case supWaitAckCrit =>
      refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
      have localPC : (procAt s p).pc = .supWaitAckCrit := hp
      simp [rmwStep, tokenCell _ ((discipline _).mpr rfl), localPC]
    case supSend =>
      refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
      have hc := countZero live discipline
      have localPC : (procAt s p).pc = .supSend := hp
      by_cases hm : 0 < mainAt s p <;> by_cases hb : 0 < bufAt s p <;>
        simp [rmwStep, hc, localPC, finZero, hm, hb]
    case supWaitAckXfer =>
      obtain ⟨m, hkind, htok⟩ := discipline
      have on := (htok m).mpr rfl
      rcases hkind with rfl | rfl | rfl
      · refine ⟨q, Or.inr (Or.inr ⟨by simp [hq, PC.rmwReady], ?_⟩)⟩
        have localPC : (procAt s q).pc = .recvState := hq
        simp [rmwStep, tokenCell _ on, localPC]
      · refine ⟨q, Or.inr (Or.inr ⟨by simp [hq, PC.rmwReady], ?_⟩)⟩
        have localPC : (procAt s q).pc = .recvState := hq
        simp [rmwStep, tokenCell _ on, localPC]
      · refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
        have localPC : (procAt s p).pc = .supWaitAckXfer := hp
        simp [rmwStep, tokenCell _ on, localPC]
  | soloRecv p _ hp _ _ discipline =>
    refine ⟨p, Or.inr (Or.inr ⟨by simp [hp, PC.rmwReady], ?_⟩)⟩
    have localPC : (procAt s p).pc = .recvState := hp
    simp [rmwStep, tokenCell _ ((discipline _).mpr rfl), localPC]
```

#### count_bounds

The conservation equations bound each local count by the population size.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/ProgressFrames.lean#L83)

```lean
theorem count_bounds {U : Collection (signature n)} {s : Config U}
    (inv : Inv s) (i : Fin n) : bufAt s i ≤ n ∧ mainAt s i ≤ n := by
  classical
  let B := (Finset.univ : Finset (Fin n)).filter fun j => pcAt s j = .buf
  let R := (Finset.univ : Finset (Fin n)).filter fun j => (pcAt s j).isRestore = true
  have hdisj : Disjoint B R := by
    apply Finset.disjoint_left.mpr
    intro j hb hr
    have hb' := (Finset.mem_filter.mp hb).2
    have hr' := (Finset.mem_filter.mp hr).2
    simp [hb', PC.isRestore] at hr'
  have hbR : cntBuf s + cntRestore s ≤ n := by
    change B.card + R.card ≤ n
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_card (Finset.subset_univ (B ∪ R))
  have hm : cntMain s ≤ n := by
    unfold cntMain
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hbuf : bufAt s i ≤ sumBuf s := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (bufAt s j)) (Finset.mem_univ i)
  have hmain : mainAt s i ≤ sumMain s := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (mainAt s j)) (Finset.mem_univ i)
  have hc := inv.bufCons
  have hd := inv.mainCons
  constructor <;> omega
```

#### enter_delta

An arriving process either claims an idle cell, increments the arrival count, or takes temporary custody of the current tag.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/RegistrationDelta.lean#L146)

```lean
/-- Classify any `enter` RMW step by the pre-step shared cell value. -/
theorem enter_delta {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n}
    (pc : pcAt s i = .enter)
    (effect : (procAt t i, cellAt t) = rmwStep (procAt s i) (cellAt s)) :
    EnterDelta s t i := by
  cases hcell : cellAt s with
  | idle =>
    rcases enter_idle_delta pc hcell effect with ⟨hpc, hbuf, hmain, hcell'⟩
    exact .idle hcell hpc hbuf hmain hcell'
  | count c =>
    rcases enter_count_delta pc hcell effect with ⟨hpc, hbuf, hmain, hcell'⟩
    exact .count c hcell hpc hbuf hmain hcell'
  | msg m =>
    rcases enter_msg_delta pc hcell effect with ⟨hpc, hbuf, hmain, hcell'⟩
    exact .msg m hcell hpc hbuf hmain hcell'
```

#### eventually_quietSuffix_of_no_inCrit

In a fair grant-free suffix starting without a critical holder, registration eventually stops, the cell count becomes zero, and any saved tag is restored.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/Quiet.lean#L970)

```lean
/-- On a grant-free suffix under `ProcessFair`, if no process is in `inCrit` at `k`,
then `Inv` automatically supplies an absorbing owner whenever `cellCount > 0`,
yielding a quiet suffix without any extra assumption. -/
theorem eventually_quietSuffix_of_no_inCrit {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (pfair : ProcessFair r)
    {k : Nat} (hng : ∀ l ≥ k, ¬ Emits r l .grant)
    (hnic : ∀ p : Fin n, pcAt (r.stateAt k) p ≠ .inCrit) :
    ∃ k₂ ≥ k, QuietSuffix r k₂ := by
  have hnic_all : ∀ l ≥ k, ∀ p : Fin n, pcAt (r.stateAt l) p ≠ .inCrit :=
    no_inCrit_persists run (Nat.le_refl k) hng hnic
  exact eventually_quietSuffix run pfair hng fun l hl hpos => by
    rcases absorber_or_inCrit_of_cellCount_pos run pfair hng hl hpos with habs | ⟨sup, hin⟩
    · exact habs
    · exact (hnic_all l hl sup hin).elim
```

#### no_active_quiet_grant_free_suffix

At the minimum rank, fairness selects an enabled process whose step would change the state, contradicting that the process states and cell have stabilized.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/ProgressRank.lean#L395)

```lean
/-- A process-fair execution cannot stay on a quiet, grant-free suffix with no
critical holder while keeping at least one user active at every index. -/
theorem no_active_quiet_grant_free_suffix {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    (pfair : ProcessFair r)
    {k : Nat}
    (quiet : QuietSuffix r k)
    (noGrant : ∀ l ≥ k, ¬ Emits r l .grant)
    (clear : ∀ l ≥ k, ∀ i, At r l i ≠ .critical)
    (active : ∀ l ≥ k, ∃ i, Active (At r l i)) :
    False := by
  obtain ⟨k', hkk', hconst⟩ := quiet_eventual_constant_view run quiet noGrant
  obtain ⟨i, hadv⟩ := advance_of_quiet (path_inv run k') (quiet.zeroCount k' hkk')
    (quiet.noRestorer k' hkk') (clear k' hkk') (active k' hkk')
  have hen : ∀ l ≥ k', Enabled (machine n) U (r.stateAt l) i := fun l hl =>
    ((hconst l hl).canAdvance hadv).enabled
  obtain ⟨l, hlk', op, t, hown, he⟩ := pfair i k' hen
  have hchg := CanAdvance.changes (path_inv run l) ((hconst l hlk').canAdvance hadv)
    (run.2 l ⟨i, op⟩ t he) hown
  have hstep : SameView (r.stateAt l) (r.stateAt (l + 1)) :=
    (hconst l hlk').symm.trans (hconst (l + 1) (Nat.le.step hlk'))
  have hsame : SameView (r.stateAt l) t := by
    rwa [stateAt_succ_of_some he] at hstep
  rcases hchg with hproc | hcell
  · exact hproc (hsame.1 i).symm
  · exact hcell hsame.2.symm
```

#### positive_stage_after_tryingStep

If the user is still trying after its controlled step, it has already registered or is receiving ownership.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/BypassSteps.lean#L63)

```lean
theorem positive_stage_after_tryingStep {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {s : Nat} {i : Fin n}
    (htry : TryingStep r s i) (hnext : At r (s + 1) i = .trying) :
    0 < (pcAt (r.stateAt (s + 1)) i).tryStage := by
  obtain ⟨hat, ⟨j, op⟩, t, he, hji, hown⟩ := htry
  change j = i at hji
  subst j
  have hp : r.stateAt (s + 1) = t := by simp [Path.stateAt, he]
  have hreg : (pcAt (r.stateAt s) i).region = .trying :=
    ((path_inv run s).regionSync i).symm.trans hat
  rw [hp]
  cases step_effect ((path_inv run s).regionSync i) (run.2 s ⟨i, op⟩ t he) with
  | tryEntry _ _ _ _ _ | release _ _ _ _ _ => simp [processOp] at hown
  | grant _ _ h _ => rw [At, hp, h] at hnext; cases hnext
  | done h _ _ _ => simp [h, PC.region] at hreg
  | rmw ready raw _ =>
    cases rmw_effect ready raw with
    | spin h =>
      rw [h.pcEq]
      have hne : pcAt (r.stateAt s) i ≠ .enter := by
        intro henter
        have hpair : (procAt t i, cellAt t) = (procAt (r.stateAt s) i, cellAt (r.stateAt s)) :=
          Prod.ext h.procEq h.cellEq
        rw [hpair] at raw
        have hpc := congrArg (fun p : ProcState × CellVal n => p.1.pc) raw
        change pcAt (r.stateAt s) i = (rmwStep (procAt (r.stateAt s) i)
          (cellAt (r.stateAt s))).1.pc at hpc
        cases hc : cellAt (r.stateAt s) <;> simp [rmwStep, ← show (procAt (r.stateAt s) i).pc =
          pcAt (r.stateAt s) i from rfl, henter, hc] at hpc
      cases heq : pcAt (r.stateAt s) i <;>
        simp_all [PC.region, PC.tryStage, PC.rmwReady]
    | absorb pc _ ha _ d =>
      rw [d.pcPreEq] at hreg
      rw [d.pcPostEq]
      cases pc <;> simp_all [PC.region, PC.tryStage, PC.canAbsorb]
    | _ =>
      rename_i d
      rw [d.pcPreEq] at hreg
      rw [d.pcPostEq]
      first | decide | contradiction | simp_all [PC.region, PC.tryStage]
```

#### quiet_step_rank_or_sameView

On the quiet suffix without grants, a legal step either decreases a natural-number rank or preserves every process state and the shared cell.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/ProgressRank.lean#L146)

```lean
/-- Single-step rank transition: every quiet, grant-free step either preserves the
process/cell view (spin) or strictly decreases `stateRank`. -/
theorem quiet_step_rank_or_sameView {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op : Op (ports (signature n)) i}
    (inv : Inv s)
    (zero : cellCount s = 0)
    (noRestore : ∀ p : Fin n, (pcAt s p).isRestore = false)
    (noEnter : op = .access .cell .step → pcAt s i ≠ .enter)
    (noGrant : op ≠ .port .output .grant)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    SameView s t ∨ stateRank t < stateRank s := by
  have hse := step_effect (inv.regionSync i) st
  cases hse with
  | tryEntry hp hpost _ _ _ =>
    right
    apply stateRank_lt_of_procRank_lt st
    rw [hpost, procRank_at hp]
    simp only [procRank, rankStride]
    omega
  | release hp hpost _ _ _ =>
    right
    apply stateRank_lt_of_procRank_lt st
    rw [hpost, procRank_at hp]
    simp only [procRank, rankStride]
    omega
  | grant _ _ _ _ =>
    exact (noGrant rfl).elim
  | done hp hpost _ _ =>
    right
    apply stateRank_lt_of_procRank_lt st
    rw [hpost, procRank_at hp]
    simp only [procRank, rankStride]
    omega
  | rmw hready heff _ =>
    have hne : pcAt s i ≠ .enter := noEnter rfl
    cases rmw_effect hready heff with
    | enterIdle d =>
      exact (hne d.pcPreEq).elim
    | enterCount _ d =>
      exact (hne d.pcPreEq).elim
    | enterMsg _ d =>
      exact (hne d.pcPreEq).elim
    | restore _ _ _ d =>
      have hr := noRestore i
      rw [d.pcPreEq] at hr
      simp [PC.isRestore] at hr
    | bufEnterMain d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | mainEnterCrit d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | absorb _ c _ hpos d =>
      have hz : c.val = 0 := by
        unfold cellCount at zero
        rw [d.cellPreEq] at zero
        exact zero
      omega
    | recvIncMain d =>
      right
      apply stateRank_lt_of_bonus_lt st
      · rw [d.procPostEq, procRank_at d.pcPreEq]
        rfl
      · rw [d.cellPostEq, d.cellPreEq]
        simp [cellBonus]
    | recvIncBuf d =>
      right
      apply stateRank_lt_of_bonus_lt st
      · rw [d.procPostEq, procRank_at d.pcPreEq]
        rfl
      · rw [d.cellPostEq, d.cellPreEq]
        simp [cellBonus]
    | recvHandoffDone d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supCheckEnterCrit _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supCheckEnterMain _ _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      obtain ⟨hb, _⟩ := count_bounds inv i
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supCheckIdle _ _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supDrainEnterMain _ _ hbuf d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supDrainEnterCrit _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supWaitAckMainAck d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supWaitAckCritAck d =>
      right
      apply stateRank_lt_of_procRank_lt st
      obtain ⟨hb, hm⟩ := count_bounds inv i
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supSendIncMain _ _ hmain d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supSendIncBuf _ _ hmain hbuf d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supSendHandoffDone _ _ _ _ d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | supWaitAckXferAck d =>
      right
      apply stateRank_lt_of_procRank_lt st
      rw [d.procPostEq, procRank_at d.pcPreEq]
      simp only [procRank, rankStride]
      omega
    | spin hspin =>
      left
      exact sameView_of_spin st hspin
```

#### step_phase_bundle

A legal step preserves the permitted supervisor and receiver roles and the rule for who carries a tag.

[Lean source](../DistributedAlgorithms/MutualExclusion/BufferMainME/Phase.lean#L1450)

```lean
/-- Combined closed-step preservation of `RegionAligned`, `PhaseInv`, and `TokenCarrierInv`. -/
theorem step_phase_bundle {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {i : Fin n} {op}
    (hb : PhaseBundle s)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    PhaseBundle t :=
  let ⟨hph', tc'⟩ := step_phase_carrier hb.region hb.phase hb.carrier st
  ⟨step_region_aligned hb.region st, hph', tc'⟩
```

#### result

An operation reads or writes one typed register. A collision clears the scan and returns to the flag-1 instruction. Flag 2 persists until that instruction actually writes.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraMachine.lean#L45)

```lean
def Access.result (c : Convention) {i : Fin n} {x} (a : Access i x) (p : PC n) :
    Register.Value x → PC n × Register.Value x :=
  match a with
  | .readTurn => fun (o : Fin n) => (if o = i then .set2 else .testFlag o,o)
  | .writeTurn => fun _ => (.set2,i)
  | .set1 => fun _ => (.testTurn,.one)
  | .set2 => fun _ => (beginScan c i,.two)
  | .reset => fun _ => (.leaveExit,.zero)
  | .cached _ => fun (f : Flag) => (if f = .zero then .setTurn else .testTurn,f)
  | .scan j => fun (f : Flag) =>
    (if f = .two then .set1 true
     else if insert j p.seen = Finset.univ then .leaveTry else .check (insert j p.seen),f)
```

#### beginScan

Both versions publish flag 2. The printed machine enters check with its own index already visited. The empty-loop convention completes an empty scan at this write.

[Lean source](../DistributedAlgorithms/MutualExclusion/Dijkstra.lean#L53)

```lean
def beginScan (c : Convention) (i : Fin n) : PC n :=
  if c = .vacuous ∧ n = 1 then .leaveTry else .check {i}
```

#### exit_progress

Under process fairness, reset and the subsequent remainder output finish the exit protocol.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraProgress.lean#L34)

```lean
/-- An exiting actor emits rem even if every other environment withholds input. -/
theorem exit_progress (legal : Legal c r) (fair : Fair c r) {k i}
    (exiting : (Now r k i).region = .exit) : ∃ l ≥ k, Occurs r l i (.output .done) := by
  by_contra! never
  have pos : ∀ l ≥ k, exitWeight (Now r l i) ≠ 0 := by
    intro l le
    induction le with
    | refl => cases hp : Now r k i <;> simp_all [PC.region,exitWeight]
    | @step l le ih =>
      rcases local_view legal l i with eq | ⟨e,act,m⟩
      · rwa [eq]
      have nd : e ≠ .output .done := fun h => never l le (occurs_iff.mpr (h ▸ act))
      generalize Now r l i = p at ih m
      generalize Now r (l+1) i = q at m ⊢
      generalize (r.stateAt (l+1)).turn = v at m
      cases m <;> simp_all [exitWeight]
  have down : Tail (fun l => exitWeight (Now r (l+1) i) ≤ exitWeight (Now r l i)) := by
    refine ⟨k, fun l le => ?_⟩
    rcases local_view legal l i with eq | ⟨e,act,m⟩
    · rw [eq]
    have h := pos l le
    generalize Now r l i = p at h m ⊢
    generalize Now r (l+1) i = q at m ⊢
    generalize (r.stateAt (l+1)).turn = v at m
    cases m <;> simp_all [exitWeight]
  obtain ⟨b,hb⟩ := fair_rank fair i exitWeight down (by
    refine ⟨k,fun l _ h => local_enabled ?_ ?_⟩
    · cases hp : Now r l i <;> simp_all [Now,PC.region,Active,exitWeight]
    · intro S hp
      change Now r l i = _ at hp
      simp [hp,exitWeight] at h
    ) (by
    refine ⟨k,fun l _ e act own h => ?_⟩
    have m := actual_move legal act
    generalize Now r l i = p at h m ⊢
    generalize Now r (l+1) i = q at m ⊢
    generalize (r.stateAt (l+1)).turn = v at m
    cases m <;> simp_all [exitWeight, Event.localTask])
  exact pos (max b k) (le_max_right ..) (hb _ (le_max_left ..))
```

#### literal_closed_singleton_fair

At the four-event endpoint the cyclic user has no move, and the printed process cannot check a peer. All tasks are disabled.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraLiteralSingleton.lean#L56)

```lean
/-- The retaining user has no private or input step at the trying endpoint.
Every process task at this endpoint would give a literal scan step. -/
theorem literal_closed_singleton_fair :
    literalClosedSingleton.IsFairExecution (tasks A₁ U₁) := by
  refine ⟨soloRun,(Path.fair_iff_of_finite _ _ (xs := literalClosedEvents) rfl).2 ?_⟩
  rintro ⟨i,b⟩ ⟨⟨j,op⟩,t,mem,st⟩
  obtain ⟨rfl,kind⟩ := Prod.mk.inj mem
  cases b with
  | true =>
    have proj := (simulate_step (prefix_alignment (reachable_at soloRun 4)).1 st).1
    exact literal_singleton_terminal j ⟨_,_,owned_event op kind,proj⟩
  | false =>
    have user := st.2.1
    cases op with
    | port d a => cases d with
      | input => exact Region.noConfusion user.2.1
      | output => cases kind
    | user _ => exact user
    | _ => cases kind
```

#### literal_singleton_counterexample

Four events reach a trying state whose scan set already contains the only process. A finite execution ending there satisfies process fairness.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraSingleton.lean#L56)

```lean
/-- Four actual events leave an outstanding request and a disabled process.
Every subsequent event position is absent. -/
theorem literal_singleton_counterexample :
    Legal .literal literalSingleton ∧ Fair .literal literalSingleton ∧
    Now literalSingleton 4 0 = .check {0} ∧ (Now literalSingleton 4 0).region = .trying ∧
    (∀ i, (Now literalSingleton 4 i).region ≠ .critical) ∧
    ∀ l ≥ 4, ¬ Emits literalSingleton l .grant := by
  refine ⟨literal_singleton_legal,(finite_fair_iff (xs := literalSingletonEvents) rfl).2
    literal_singleton_terminal,rfl,rfl,fun _ => Region.noConfusion,?_⟩
  rintro l le ⟨i,t,he⟩
  have emptyAt : literalSingleton.events.get? l = none :=
    literalSingleton.events.none_of_le (i := 4) rfl le
  rw [emptyAt] at he
  contradiction
```

#### literal_singleton_not_solves

The finite fair closed execution has an outstanding request and no later grant, contradicting entry progress.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraLiteralSingleton.lean#L76)

```lean
theorem literal_singleton_not_solves : ¬ Solves (machine .literal 1) := by
  intro sol
  obtain ⟨k,le,j,t,act⟩ := sol.entryProgress U₁ _ (tasks_process ..) literalClosedSingleton
    literal_closed_singleton_fair 4 ⟨0,rfl⟩ (fun _ => Region.noConfusion)
  have noneAt := literalClosedSingleton.events.none_of_le (i := 4) rfl le
  rw [noneAt] at act
  contradiction
```

#### machine_eq_with_peers

For two or more participants, the two conventions give equal shared-memory machines, including their register outcomes.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraMachine.lean#L96)

```lean
theorem machine_eq_with_peers (peers : 2 ≤ n) [NeZero n] :
    machine .literal n = machine .vacuous n := by
  have same : @Access.result n .literal = @Access.result n .vacuous := by
    funext i x a p v
    cases a <;> simp [Access.result,beginScan,show n ≠ 1 by omega]
  exact congrArg (registerMachine n) same
```

#### prefix_alignment

Each reachable closed-system state agrees with the protocol view on flags and regions and satisfies the scan invariant.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraMachine.lean#L276)

```lean
theorem prefix_alignment {s : Config U} (reach : Reachable (machine c n) U s) :
    Aligned s ∧ ExclusiveScans (observe s) := by
  obtain ⟨z,as,init,run⟩ := reach
  obtain ⟨⟨o,eq⟩,start⟩ := initial_alignment init
  have invariant {x y : Config U} {as} (seg : Execution (closed (machine c n) U) x as y) :
      Aligned x ∧ ExclusiveScans (observe x) → Aligned y ∧ ExclusiveScans (observe y) := by
    induction seg with
    | nil => exact id
    | cons st _ ih =>
      intro ⟨inv,ex⟩
      obtain ⟨step,post⟩ := simulate_step inv st
      exact ih ⟨post,exclusive_step step ex⟩
  exact invariant run ⟨start,by simp [eq,ExclusiveScans,initial,PC.seen]⟩
```

#### solves_of_scanOK

Prefix safety, quiescence in inactive regions and both progress obligations yield the shared-memory solution contract.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L156)

```lean
theorem solves_of_scanOK (ok : ScanOK c n) : Solves (machine c n) where
  mutex _ _ reach _ _ := reachable_mutex reach
  wellFormed _ _ reach _ _ _ st := (reachable_cyclic reach st).1
  quiescent U s reach i inactive := by
    have inv := (prefix_alignment reach).1
    rintro ⟨⟨j,op⟩,t,⟨rfl,own⟩,st⟩
    have m := (simulate_step inv st).1.1
    have rule {o : Fin n} {f p e q v} (m : Move c j o f p e q v) (own : e.localTask) :
        Active p.region := by cases m <;> simp_all [Event.localTask,PC.region,Active]
    exact inactive ((inv j).2 ▸ rule m (owned_event op own))
  entryProgress _ _ classes _ fair k :=
    (global_progress ok fair.1 (processFair_of_partition classes fair.2) k).1
  exitProgress _ _ classes _ fair k :=
    (global_progress ok fair.1 (processFair_of_partition classes fair.2) k).2
```

#### vacuous_theorem_10_6

Completing the scan immediately when it has no peer to visit gives a solution for every nonempty finite population.

[Lean source](../DistributedAlgorithms/MutualExclusion/DijkstraTheorem.lean#L175)

```lean
/-- Theorem 10.6 for the vacuous-scan convention, for every nonempty population. -/
theorem vacuous_theorem_10_6 : Solves (machine .vacuous n) :=
  solves_of_scanOK (.inr rfl)
```

#### Enabled

The witness includes a label and a concrete successor in the composed system.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L98)

```lean
def Enabled (A : Machine M) (U : Collection M) (s : Config U) (i : Fin n) :=
  ∃ a t, Owned i a ∧ (closed A U).step s a t
```

#### IndividualService

The reply names the user already in the source region. A grant moves that user from T to C, and a done moves it from E to R.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L33)

```lean
/-- The witnessed output serves this particular user at its pending boundary. -/
def IndividualService (r : Path (Config U) (Label M)) (b : Reply) : Prop :=
  ∀ s i, At r s i = b.source → ∃ l ≥ s, ReplyAt r l i b
```

#### Owned

Both the actor index and the direction of control must match.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L94)

```lean
def Owned (i : Fin n) (a : Label M) := a.1 = i ∧ processOp a.2 = true
```

#### peterson_trying_time

Use the same proof with any legal user collection and the given process-step and first-release deadlines. Select the earliest grant by event index, so tied timestamps preserve the matching.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonTiming.lean#L214)

```lean
/-- For any collection of legal users and any partition, the deadlines of
the active processes and returning holders bound each individual try. -/
theorem peterson_trying_time (ℓ c : Duration) :
    TryingTimeBound P ℓ c (c.val + 13 * ℓ.val) := by
  classical
  intro r fair time steps returns k i entry
  obtain ⟨t,he⟩ := entry
  have start : (now r (k+1) i).own = .setFlag := by
    rw [now,Path.poststate he]
    exact (fair.1.2 _ _ _ he).1.1.1
  have rank : rankAt r (k+1) i = 13 := by simp [rankAt,waitRank,start]
  obtain ⟨g,kg,out,due⟩ := bounded_grant fair.1 steps returns (s := k+1) (i := i) (by omega)
  have seen : ∃ j, k+1 ≤ j ∧ ReplyAt r j i .grant := ⟨g,kg,out⟩
  refine ⟨Nat.find seen,⟨(Nat.find_spec seen).1,(Nat.find_spec seen).2,
    fun j lo lt reply => Nat.find_min seen lt ⟨lo,reply⟩⟩,?_⟩
  exact (steps.1.mono (Nat.succ_le_succ (Nat.find_min' seen ⟨kg,out⟩))).trans
    (by simpa [rank,budget] using due)
```

#### step

A new competitor enters by writing turn. Without a turn write, an owner completing a scan has ruled out each competing peer.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPInvariant.lean#L21)

```lean
theorem OwnerInvariant.step {v w : Id m → Status m} {o u i : Id m} {p q}
    (inv : OwnerInvariant v o) (mv : LevelMove i v o p q u)
    (before : v i = p) (after : w i = q) (frame : ∀ j, j ≠ i → w j = v j) :
    OwnerInvariant w u := by
  -- Without a turn write, a nonowner cannot become a new competitor.
  -- When the owner acts, check the change to its permitted peers.
  have stable {a b : Status m} (pre : v i = a) (post : w i = b)
      (noEntry : a = .outside → b = .outside)
      (owner : o = i → ∀ j, j ≠ i → v j ≠ .outside → permits a j → permits b j) :
      OwnerInvariant w o := by
    intro j ne comp
    by_cases mine : o = i
    · subst o
      rw [post]
      have prev : v j ≠ .outside := frame j ne ▸ comp
      exact owner rfl j ne prev (pre ▸ inv j ne prev)
    · rw [frame o mine]
      apply inv j ne
      by_cases eq : j = i
      · subst j
        intro out
        exact comp (post.trans (noEntry (pre.symm.trans out)))
      · exact frame j eq ▸ comp
  cases mv with
  | idle => exact stable before after id fun _ _ _ _ => id
  | claim =>
    intro j ne _
    rw [after]
    simpa [permits] using ne
  | more S a low =>
    apply stable before after (by simp)
    intro _ j _ competing unseen mem
    rcases Finset.mem_insert.mp mem with eq | old
    · exact competing (eq ▸ low)
    · exact unseen old
  | last S a low full =>
    apply stable before after (by simp)
    intro _ j _ competing unseen
    have mem : j ∈ insert a S := full ▸ Finset.mem_univ j
    rcases Finset.mem_insert.mp mem with eq | old
    · exact competing (eq ▸ low)
    · exact unseen old
  | busy => exact stable before after (by simp) fun _ _ _ _ _ => trivial
  | retry =>
    apply stable before after (by simp)
    intro _ j ne _ _
    simpa [permits] using ne
  | pass other => exact stable before after (by simp) fun eq => (other eq).elim
  | depart => exact stable before after (by simp) fun _ _ _ _ => id
```

#### invariant_step

Project the actor’s step at every level, and use the unchanged local locations of its peers.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPInvariant.lean#L113)

```lean
theorem invariant_step {s t : Config U} {a} (inv : Invariant s)
    (st : (closed (machine m) U).step s a t) : Invariant t := by
  obtain ⟨i,op⟩ := a
  obtain ⟨mv,aligned⟩ := simulate_step inv.aligned st
  have frame (j) (ne : j ≠ i) : localPC t j = localPC s j := congrArg Local.pc (st.1.2 j ne)
  refine ⟨aligned, ?_, ?_⟩
  · intro j
    by_cases eq : j = i
    · subst j; exact mv.scanOK (inv.scan i)
    · rw [frame j eq]; exact inv.scan j
  · intro k
    exact (inv.owner k).step (project_move mv k (localPC s) (fun j => (inv.aligned j).1))
      rfl rfl (fun j ne => congrArg (status k) (frame j ne))
```

#### one_fewer

If all candidate slots were filled by winners, turn would name one of them. A winner with a competing peer cannot own turn.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNP.lean#L111)

```lean
/-- B contains all candidates for this level. If its available capacity is
exhausted by winners, the turn owner must be one of those winners. All
the other winners are then excluded by Assertion 10.5.3. -/
private theorem one_fewer (reach : Reachable (machine m) U s) (k : Level m)
    (B : Finset (Id m)) (covers : ∀ i, Competitor s k i → i ∈ B)
    {capacity : Nat} (room : 2 ≤ capacity) (bound : B.card ≤ capacity) :
    (winners s k).card < capacity := by
  by_contra! full
  have subset : winners s k ⊆ B := fun i hi => covers i (mem_winners.mp hi).competitor
  have eq := Finset.eq_of_subset_of_card_le subset (bound.trans full)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (winners s k).card by omega)
  have active := competitor_turn reach (mem_winners.mp ha).competitor
  have owner : Winner s k (turns s k) := mem_winners.mp (eq ▸ covers _ active)
  have unique {j} (win : j ∈ winners s k) : j = turns s k := by
    by_contra ne
    exact winner_competitor_turn reach owner ne (mem_winners.mp win).competitor rfl
  have small : (winners s k).card ≤ 1 :=
    Finset.card_le_one_iff.mpr (fun ha hb => (unique ha).trans (unique hb).symm)
  omega
```

#### project_move

Distinguish winning the level from entering its competition. A low flag read certifies that its target is outside the competition at that step.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPLevels.lean#L56)

```lean
theorem project_move {i : Id m} {o u : Turns m} {f : Id m → Fin (m+2)} {p q : PC m}
    (mv : Move i o f p q u) (k : Level m) (pcs : Id m → PC m)
    (flagsOK : ∀ j, f j = (pcs j).flag) :
    LevelMove i (fun j => status k (pcs j)) (o k) (status k p) (status k q) (u k) := by
  have low {j} (read : (f j).val ≤ k.val) : status k (pcs j) = .outside := by
    by_contra comp
    have high := competitor_flag comp
    rw [flagsOK] at read
    omega
  cases mv with
  | idle | raise | grant | release | done => exact .idle _
  | reset => exact .depart
  | request => simp [status,focus]; exact .idle _
  | claim l =>
    by_cases eq : k = l
    · subst l; simp [status]; exact .claim
    · simp only [status,Function.update_of_ne eq]
      rw [focus_other eq .outside (.scanning {i})]
      exact .idle _
  | more l S j fresh read partialScan =>
    by_cases eq : k = l
    · subst l; simpa only [status,focus_self] using
        (LevelMove.more (i := i) (o := o k) S j (low read))
    · simp only [status]; rw [focus_other eq (.scanning S) (.scanning (insert j S))]
      exact .idle _
  | last l S j fresh read full =>
    by_cases eq : k = l
    · subst l; rw [status_advance]; simp only [status,focus_self]
      exact .last S j (low read) full
    · rw [status_advance]; simp only [status]; rw [focus_other eq (.scanning S) .won]
      exact .idle _
  | busy l S j fresh high =>
    by_cases eq : k = l
    · subst l; simp only [status,focus_self]; exact .busy S
    · simp only [status]; rw [focus_other eq (.scanning S) .waiting]; exact .idle _
  | retry l mine =>
    by_cases eq : k = l
    · subst l; simp only [status,focus_self]; exact .retry
    · simp only [status]; rw [focus_other eq .waiting (.scanning {i})]; exact .idle _
  | pass l other =>
    by_cases eq : k = l
    · subst l; rw [status_advance]; simp only [status,focus_self]; exact .pass other
    · rw [status_advance]; simp only [status]; rw [focus_other eq .waiting .won]; exact .idle _
```

#### reachable_invariant

The initial state satisfies alignment, scan well-formedness, and the turn-owner condition. Each closed step preserves all three.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPInvariant.lean#L127)

```lean
theorem reachable_invariant {s : Config U} (reach : Reachable (machine m) U s) : Invariant s := by
  obtain ⟨z,as,init,run⟩ := reach
  have lift {x y : Config U} {as} (seg : Execution (closed (machine m) U) x as y) :
      Invariant x → Invariant y := by
    induction seg with
    | nil => exact id
    | cons st _ ih => exact fun inv => ih (invariant_step inv st)
  exact lift run (invariant_initial init)
```

#### simulate_step

Read the changed state through the actor’s local instruction and the one register it accesses. Other processes retain their local state.

[Lean source](../DistributedAlgorithms/MutualExclusion/PetersonNPSteps.lean#L105)

```lean
theorem simulate_step {s t : Config U} {i op} (inv : Aligned s)
    (st : (closed (machine m) U).step s ⟨i,op⟩ t) :
    Move i (turns s) (flags s) (localPC s i) (localPC t i) (turns t) ∧ Aligned t := by
  obtain ⟨⟨effect,frame⟩,user,others⟩ := st
  have align (own : flags t i = (localPC t i).flag)
      (region : regionAt U t i = (localPC t i).region)
      (canonical : t.1.proc i = (localPC t i).encode)
      (rest : ∀ j, j ≠ i → flags t j = flags s j) : Aligned t := by
    intro j
    by_cases eq : j = i
    · exact eq ▸ ⟨own,region,canonical⟩
    · have same : localPC t j = localPC s j := congrArg Local.pc (frame j eq)
      rw [same]
      exact ⟨(rest j eq).trans (inv j).1, (congrArg U.region (others j eq)).trans (inv j).2.1,
        (frame j eq).trans (inv j).2.2⟩
  cases op with
  | internal a => exact nomatch a
  | access x a =>
    obtain ⟨ready,out,away⟩ := effect
    change (t.1.proc i,t.1.heap x) = a.perform (s.1.proc i) (s.1.heap x) at out
    have enabled : a.ready (localPC s i) := ready
    rw [(inv i).2.2] at out
    obtain ⟨post,val⟩ := Prod.mk.inj (out.trans (a.perform_encode _ enabled _))
    have pc : localPC t i = (a.result (localPC s i) (s.1.heap x)).1 := by
      unfold localPC; rw [post, PC.decode_encode]; rfl
    have canonical : t.1.proc i = (localPC t i).encode := by rwa [pc]
    obtain ⟨move,own,reg,rest⟩ := access_move a (inv i).1 enabled (Prod.ext pc val) away
    exact ⟨move, align own ((congrArg U.region user).trans ((inv i).2.1.trans reg.symm))
      canonical rest⟩
  | user a =>
    obtain ⟨raw,heap⟩ := effect
    have pc : localPC t i = localPC s i := congrArg Local.pc raw
    have tr : turns t = turns s := funext fun k => congrFun heap (.turn k)
    have reg := (U.silent user).trans (inv i).2.1
    exact ⟨by rw [tr,pc]; exact .idle _, align (by simpa [flags,heap,pc] using (inv i).1)
      (by rwa [pc]) (by rw [pc]; exact raw.trans (inv i).2.2) (fun j _ => congrFun heap (.flag j))⟩
  | port d b =>
    obtain ⟨pc,heap⟩ := effect
    have lift {p q} (hp : localPC s i = p) (post : t.1.proc i = PC.encode q)
        (mv : Move i (turns s) (flags s) p q (turns s))
        (flag : q.flag = p.flag) (dst : regionAt U t i = q.region) :
        Move i (turns s) (flags s) (localPC s i) (localPC t i) (turns t) ∧ Aligned t := by
      have hq : localPC t i = q := (congrArg Local.pc post).trans q.decode_encode
      have tr : turns t = turns s := funext fun k => congrFun heap (.turn k)
      exact ⟨hp ▸ hq ▸ tr ▸ mv, align (by simpa [flags,heap,hq,flag,← hp] using (inv i).1)
        (hq ▸ dst) (hq ▸ post) (fun j _ => congrFun heap (.flag j))⟩
    cases d with
    | input =>
      obtain ⟨src,dst⟩ := U.sends user
      have h := (inv i).2.1.symm.trans src
      change Request at b
      cases b with
      | tryEntry =>
        have hp : localPC s i = .rem := by
          cases he : localPC s i <;> simp_all [PC.region, Request.source]
        have raw := (inv i).2.2.trans (congrArg PC.encode hp)
        exact lift hp (by rw [raw] at pc; exact pc) .request rfl dst
      | release =>
        have hp : localPC s i = .critical := by
          cases he : localPC s i <;> simp_all [PC.region, Request.source]
        have raw := (inv i).2.2.trans (congrArg PC.encode hp)
        exact lift hp (by rw [raw] at pc; exact pc) .release rfl dst
    | output =>
      have dst := U.receives user
      change Reply at b
      cases b with
      | grant =>
        obtain ⟨src,post⟩ := pc
        change (s.1.proc i : Local m).instruction = .leaveTry at src
        have hp : localPC s i = .leaveTry := by unfold localPC Local.pc; rw [src]
        rw [(inv i).2.2.trans (congrArg PC.encode hp)] at post
        exact lift (q := .critical) hp post .grant rfl dst
      | done =>
        obtain ⟨src,post⟩ := pc
        change (s.1.proc i : Local m).instruction = .leaveExit at src
        have hp : localPC s i = .leaveExit := by unfold localPC Local.pc; rw [src]
        rw [(inv i).2.2.trans (congrArg PC.encode hp)] at post
        exact lift (q := .rem) hp post .done rfl dst
```

#### ProcessTasks

All locally controlled labels of a process form one task. The partition can assign a user several tasks of its own.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L154)

```lean
/-- User classes may subdivide the actions of one user. Each process gets one entire class. -/
structure ProcessTasks {A : Machine M} {U : Collection M} (P : TaskPartition (closed A U)) : Prop where
  process : ∀ i, ∃ c, ∀ a, P.member c a ↔ Owned i a
  sameOwner : ∀ {c a b}, P.member c a → P.member c b → a.1 = b.1
```

#### Region

A region records the last port event. Each user begins in remainder.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L10)

```lean
inductive Region where
  | remainder | trying | critical | exit
  deriving DecidableEq
```

#### request

A grant answers tryEntry. A done answers release.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L16)

```lean
def Reply.request : Reply → Request
  | .grant => .tryEntry
  | .done => .release
```

#### ReplyAt

The witness identifies an event position, its recipient, the output label and the resulting configuration.

[Lean source](../DistributedAlgorithms/MutualExclusion/BoundedBypass.lean#L12)

```lean
abbrev ReplyAt (r : Path (Config U) (Label M)) (l : Nat) (i : Fin n) (b : Reply) :=
  ∃ t, r.events.get? l = some (⟨i,.port .output b⟩,t)
```

#### RequestAt

An occurrence names the requesting user and the poststate of its tryEntry or release.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L13)

```lean
abbrev RequestAt (r : Path (Config U) (Label M)) (k : Nat) (i : Fin n) (b : Request) :=
  ∃ t, r.events.get? k = some (⟨i,.port .input b⟩,t)
```

#### exists_fair_starvation_execution

The waiter requests at event 0. The peer repeatedly acquires, grants, releases, resets and finishes. The waiter takes its test while the bit is set and remains in trying.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1641)

```lean
/-- Lynch §10.9.2: two-process `TrivialME` with `cyclicUsers 2` has an initialized infinite
closed run that is fair for every task partition (and `ProcessFair`), satisfies `HoldersReturn`,
has waiter `⟨1, _⟩` in `.trying` at boundary `1`, and never grants it thereafter. -/
theorem exists_fair_starvation_execution :
    ∃ r : ClosedRun (cyclicUsers 2),
      r.IsExecution (closed (machine 2) (cyclicUsers 2)) ∧
      (∀ k, ∃ a t, r.events.get? k = some (a, t)) ∧
      (∀ P : TaskPartition (closed (machine 2) (cyclicUsers 2)), r.IsFairExecution P) ∧
      ProcessFair r ∧
      HoldersReturn r ∧
      At r 1 ⟨1, by decide⟩ = .trying ∧
      ∀ l ≥ 1, ¬ ReplyAt r l ⟨1, by decide⟩ .grant :=
  ⟨starvationRun,
   starvationRun_isExecution,
   starvationRun_infinite,
   starvationRun_isFairExecution,
   starvationRun_processFair,
   starvationRun_holdersReturn,
   starvationRun_waiter_trying,
   starvationRun_waiter_never_granted⟩
```

#### starvationRun_fair

Only the peer’s request and the waiter’s test are enabled at the start of each cycle. Both occur in the cycle. Each task either contains one of these recurring actions or is disabled at every cycle boundary.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1535)

```lean
/-- Because both actions enabled at the cofinal cycle boundary `mkCfg .rem .test false` occur
in every cycle, `starvationRun` is fair for every task partition `P` of the closed system
(in particular, for every process task partition). -/
theorem starvationRun_fair (P : TaskPartition (closed (machine 2) (cyclicUsers 2))) :
    starvationRun.Fair P := by
  intro task
  by_cases hnot : UnboundedlyOften (starvationRun.TaskOccurs P task)
  · exact Or.inl hnot
  right
  intro k
  refine ⟨starvationOffset (k + 1),
    Nat.le_trans (Nat.le_succ k) (starvationOffset_le (k + 1)), ?_⟩
  change ¬ P.Enabled task (starvationRun.stateAt (starvationOffset (k + 1)))
  rw [starvationRun_stateAt_cycle k]
  rintro ⟨a, t, hmem, hstep⟩
  rcases step_from_boundary_cases hstep with rfl | rfl
  · exact hnot fun m =>
      ⟨starvationOffset (m + 1) + 0,
       Nat.le_trans (Nat.le_succ m)
         (Nat.le_trans (starvationOffset_le (m + 1)) (Nat.le_add_right _ _)),
       ⟨p0, .port .input .tryEntry⟩, mkCfg .test .test false,
       starvationRun_event_p0_try m, hmem⟩
  · exact hnot fun m =>
      ⟨starvationOffset (m + 1) + 3,
       Nat.le_trans (Nat.le_succ m)
         (Nat.le_trans (starvationOffset_le (m + 1)) (Nat.le_add_right _ _)),
       ⟨p1, .access .bit .test⟩, mkCfg .crit .test true,
       starvationRun_event_p1_test m, hmem⟩
```

#### starvationRun_holdersReturn

Only the peer enters the critical region, and it releases the resource in each cycle.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1605)

```lean
theorem starvationRun_holdersReturn : HoldersReturn starvationRun := by
  intro s i hcrit
  by_cases hi : i = p0
  · subst i
    refine ⟨starvationOffset (s + 1) + 4, ?_, mkCfg .reset .test true,
      starvationRun_event_p0_release s⟩
    have hle := starvationOffset_le (s + 1)
    omega
  · have hi1 : i = p1 := fin2_eq_p1 hi
    subst i
    exact False.elim (starvationRun_waiter_not_critical s hcrit)
```

#### trivialME_not_lockoutFree

The waiter is trying at boundary 1 and has no later grant. Its pending request violates individual trying service even though the run is fair and holders return.

[Lean source](../DistributedAlgorithms/MutualExclusion/TrivialME.lean#L1668)

```lean
/-- Two-process `TrivialME` with `cyclicUsers 2` fails `LockoutFree P` for every task
partition `P` of the closed system. -/
theorem trivialME_not_lockoutFree
    (P : TaskPartition (closed (machine 2) (cyclicUsers 2))) :
    ¬ LockoutFree P := by
  intro hlf
  have hserv : IndividualService starvationRun .grant :=
    (hlf starvationRun (starvationRun_isFairExecution P)).1 starvationRun_holdersReturn
  exact starvationRun_not_individualGrant hserv
```

#### UserHistory

Start in R, advance on synchronized ports and retain the region across private steps. The history tracks the original user state as well.

[Lean source](../DistributedAlgorithms/MutualExclusion/ObservedUsers.lean#L11)

```lean
/-- Reachability of one user along a well-formed interface history. Private
steps may occur between any two ports. -/
inductive UserHistory (A : Machine M) (i : Fin n) : M.User i → Region → Prop where
  | start {u} : A.userStart i u → UserHistory A i u .remainder
  | send {u v} (b : Request) : UserHistory A i u b.source →
      A.userPort (d := .input) b u v → UserHistory A i v b.target
  | receive {u v} (b : Reply) : UserHistory A i u b.source →
      A.userPort (d := .output) b u v → UserHistory A i v b.target
  | privateStep {u v r} (b : M.Private i) : UserHistory A i u r →
      A.privateStep b u v → UserHistory A i v r
```

#### closed

The Chapter 9 machine effect updates the actor and the permitted shared cell. The other users keep their complete local states.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L69)

```lean
/-- The expanded synchronous product. Each user sees only its own interface. -/
def closed (A : Machine M) (U : Collection M) : Automaton (Config U) (Label M) where
  role a := combinedRole (systemRole a) (usersRole a)
  initial s := (system A).initial s.1 ∧ ∀ i, U.start (s.2 i)
  initialized := by
    obtain ⟨s, hs⟩ := (system A).initialized
    obtain ⟨u, hu⟩ := Classical.skolem.mp U.init
    exact ⟨(s,u), hs, hu⟩
  step s a t := systemEffect A s.1 a t.1 ∧ interaction U a.2 (s.2 a.1) (t.2 a.1) ∧
    ∀ j, j ≠ a.1 → t.2 j = s.2 j
  step_labeled := by
    rintro _ ⟨i, op⟩ _ _
    cases op with
    | port d b => cases d <;> simp [systemRole, usersRole, combinedRole]
    | _ => simp [systemRole, usersRole, combinedRole]
  input_enabled := by
    rintro _ ⟨i, op⟩ h
    cases op with
    | port d b => cases d <;> cases h
    | _ => cases h
```

#### copyState

Copy all process states, the entire heap and the observed regions. Only the replacement users receive new flags.

[Lean source](../DistributedAlgorithms/MutualExclusion/ReturningUsers.lean#L29)

```lean
def copyState (U : Collection M) (s : Config U) (flags : Fin n → Bool) :
    Config (returning M) := (s.1, fun i => (regionAt U s i, flags i))
```

#### disabled_step

Other actors leave this process and user untouched. Its own private user step preserves its region. Neither trying nor exit allows a new algorithm input.

[Lean source](../DistributedAlgorithms/MutualExclusion/Enabledness.lean#L11)

```lean
/-- No user can issue an algorithm input in T or E. Its private actions may
still occur, but they keep the region and stutter on the whole algorithm. -/
theorem disabled_step {s t : Config U} {a i} (st : (closed A U).step s a t)
    (active : Active (regionAt U s i)) (off : ¬ Enabled A U s i) :
    t.1.proc i = s.1.proc i ∧ regionAt U t i = regionAt U s i := by
  obtain ⟨j,op⟩ := a
  by_cases eq : i = j
  · subst j
    cases op with
    | port d b => cases d with
      | output => exact (off ⟨_,_,⟨rfl,rfl⟩,st⟩).elim
      | input =>
        have src := (U.sends st.2.1).1
        change regionAt U s i = Request.source b at src
        change Request at b
        cases b <;> rcases active with h | h <;> cases h.symm.trans src
    | user b => exact ⟨st.1.1.1,U.silent st.2.1⟩
    | _ => exact (off ⟨_,_,⟨rfl,rfl⟩,st⟩).elim
  · exact ⟨st.1.2 i eq,congrArg U.region (st.2.2 i eq)⟩
```

#### enabled_of_active_of_drain

An active process with no enabled step would keep its local state and region through the draining suffix.

[Lean source](../DistributedAlgorithms/MutualExclusion/Enabledness.lean#L51)

```lean
/-- Lemma 10.1. The witness is an actual enabled output, internal action or
shared access of this process in the original closed system. -/
theorem enabled_of_active_of_drain
    (drain : ∀ r : Path (Config (returning M)) (Label M),
      r.IsFairExecution (tasks A (returning M)) → ∀ k, Retired (r.stateAt k) →
        ∃ l ≥ k, ∀ i, At r l i = .remainder)
    {s : Config U} (reach : Reachable A U s)
    {i} (active : Active (regionAt U s i)) : Enabled A U s i := by
  obtain ⟨z,as,run⟩ := reach
  obtain ⟨r,k,fair,boundary,_⟩ := returning_extension run
  have quiet : Retired (r.stateAt k) := boundary ▸ fun _ => rfl
  have same : At r k i = regionAt U s i := congrArg (fun t => regionAt (returning M) t i) boundary
  by_contra off
  have off' : ¬ Enabled A (returning M) (r.stateAt k) i := by
    rw [boundary,enabled_iff_local]
    exact fun h => off ((enabled_iff_local ..).2 h)
  obtain ⟨l,le,all⟩ := drain r fair k quiet
  have stuck := (disabled_stays fair.1.2 (same ▸ active) off' le).2
  have rem := (all i).symm.trans (stuck.trans same)
  rcases active with h | h <;> cases rem.trans h
```

#### eventually_active_step_of_enabled

If an active process takes no owned step, it stays active. Its enabled task cannot remain unserved on a weakly fair run.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L72)

```lean
/-- An active region persists until an owned step. Reachable local enabledness
therefore suffices for weak fairness to schedule that process. -/
theorem eventually_active_step_of_enabled
    (enabled : ∀ s i, Active (At r s i) → Enabled A U (r.stateAt s) i)
    (classes : ProcessTasks P)
    (fair : r.IsFairExecution P) {s i} (active : Active (At r s i)) :
    ∃ j ≥ s, r.EventAt (Owned i) j := by
  by_contra denied
  have on (m) (le : s ≤ m) : Active (At r m i) := by
    induction le with
    | refl => exact active
    | @step k lo ih =>
      rwa [active_stutters fair.1.2 ih (fun hit => denied ⟨k,lo,hit⟩)]
  obtain ⟨task,member⟩ := classes.process i
  rcases fair.2 task with acts | off
  · obtain ⟨j,lo,a,t,he,mem⟩ := acts s
    exact denied ⟨j,lo,a,t,he,(member a).mp mem⟩
  · obtain ⟨m,lo,disabled⟩ := off s
    obtain ⟨a,t,own,st⟩ := enabled m i (on m lo)
    exact disabled ⟨a,t,(member a).mpr own,st⟩
```

#### fair_process_clock_of_service

Cut the original execution at windows containing the next owned steps and returns. The clock constrains elapsed time without reordering events.

[Lean source](../DistributedAlgorithms/MutualExclusion/IndividualTimeBounds.lean#L107)

```lean
/-- On this very execution give every active process a timely step. Whenever
holders return, the same assignment times every grant and its first release.
The cuts use only process fairness and release events already on the path. -/
theorem fair_process_clock_of_service
    (service : ∀ s i, Active (At r s i) → ∃ j ≥ s, r.EventAt (Owned i) j)
    (run : r.IsExecution (closed A U)) (ℓ c tick : Duration)
    (stepFits : tick.val + tick.val ≤ ℓ.val) (returnFits : tick.val + tick.val ≤ c.val) :
    ∃ time, ProcessTiming P r time ℓ ∧ (HoldersReturn r → TimedReturns r time c) := by
  classical
  choose step firstStep using fun s (i : Fin n) => first_if_present (r.EventAt (Owned i)) s
  choose rel firstRelease using fun s (i : Fin n) => first_if_present (fun k => RequestAt r k i .release) s
  let finish (s : Nat) := Finset.univ.sup (fun i => max (step s i + 1) (rel s i + 1))
  obtain ⟨time,clock,window⟩ := Path.clock_for_windows r P finish tick
  have due s i : time (max (step s i + 1) (rel s i + 1)) ≤ time s + (tick.val + tick.val) :=
    (clock.mono (Finset.le_sup (f := fun i => max (step s i + 1) (rel s i + 1))
      (Finset.mem_univ i))).trans (window s)
  refine ⟨time,⟨clock,?_⟩,?_⟩
  · intro s i active
    obtain ⟨lo,hit,_⟩ := firstStep s i (service s i active)
    exact ⟨_,lo,hit,(clock.mono (le_max_left ..)).trans ((due s i).trans (add_le_add_right stepFits _))⟩
  · rintro returns g i ⟨t,he⟩
    have held : At r (g+1) i = .critical := by
      unfold At
      rw [Path.poststate he]
      exact U.receives (run.2 g _ t he).2.1
    exact ⟨_, firstRelease (g+1) i (returns _ i held),
      (clock.mono (le_max_right ..)).trans ((due (g+1) i).trans (add_le_add_right returnFits _))⟩
```

#### fair_terminal_holder

For any one-process solution, make the request and use global entry progress to reach a grant. Stop there. Both tasks are disabled, so the finite execution is fair.

[Lean source](../DistributedAlgorithms/MutualExclusion/RetainingUser.lean#L23)

```lean
/-- For *any* one-process solution, an admissible user can reach a fair
terminal critical state. Even the idle suffix of this execution never drains. -/
theorem fair_terminal_holder {M : Signature 1} {A : Machine M} (sol : Solves A) :
    ∃ (r : Path (Config (retaining M)) (Label M)) (xs : List (Label M × Config (retaining M))),
      r.IsFairExecution (tasks A (retaining M)) ∧ r.events = Word.ofList xs ∧
      At r xs.length 0 = .critical := by
  let U := retaining M
  obtain ⟨machine,init⟩ := (system A).initialized
  let z : Config U := (machine,fun _ => .remainder)
  obtain ⟨q,hq⟩ := A.procInput (i := 0) Request.tryEntry (machine.proc 0)
  let t : Config U := (⟨Function.update machine.proc 0 q,machine.heap⟩,fun _ => .trying)
  let a : Label M := ⟨0,.port .input .tryEntry⟩
  have st : (closed A U).step z a t :=
    ⟨⟨⟨by simpa [z,t,a] using hq,rfl⟩,fun _ ne => Function.update_of_ne ne ..⟩,
      ⟨rfl,rfl,rfl⟩,fun j ne => False.elim (ne (Subsingleton.elim j 0))⟩
  let p := Path.ofList z [(a,t)]
  have run : p.IsExecution (closed A U) := by
    refine ⟨⟨init,fun _ => rfl⟩,?_⟩
    intro k b u he
    cases k with
    | zero => cases Option.some.inj he; exact st
    | succ k => simp [p,Path.ofList,Word.ofList] at he
  obtain ⟨_,r,join,_⟩ := fair_execution_extension (tasks A U) run (xs := [(a,t)]) rfl
  have boundary : r.stateAt 1 = t := join.boundary.trans join.suffix_start
  have trying j : At r 1 j = .trying := congrArg (fun v => regionAt U v j) boundary
  obtain ⟨k,_,i,v,he⟩ := sol.entryProgress U _ (tasks_process ..) r join.execution 1
    ⟨0,trying 0⟩ (fun j h => Region.noConfusion ((trying j).symm.trans h))
  have holds : regionAt U v i = .critical := (join.execution.1.2 k _ v he).2.1
  have reach := reachable_at join.execution.1 (k+1)
  rw [Path.stateAt,he] at reach
  have all j : regionAt U v j = .critical := Subsingleton.elim j i ▸ holds
  obtain ⟨s,as,start,seg⟩ := reach
  obtain ⟨xs,_,legal,last⟩ := seg.exists_path
  let stop := Path.ofList s xs
  have terminal : ∀ c, ¬ (tasks A U).Enabled c v := by
    rintro ⟨j,flag⟩ ⟨⟨o,op⟩,u,mem,step⟩
    obtain ⟨rfl,kind⟩ := Prod.mk.inj mem
    cases flag with
    | true =>
      apply sol.quiescent U v ⟨s,as,start,seg⟩ o _ ⟨_,_,⟨rfl,kind⟩,step⟩
      rw [all]
      simp [Active]
    | false =>
      have usr := step.2.1
      cases op with
      | port d b => cases d with
        | input => exact Region.noConfusion ((all o).symm.trans usr.2.1)
        | output => cases kind
      | user _ => exact usr
      | _ => cases kind
  refine ⟨stop,xs,⟨⟨start,legal⟩,(stop.fair_iff_of_finite _ (xs := xs) rfl).2 ?_⟩,rfl,?_⟩
  · exact last ▸ terminal
  · exact (congrArg (fun v => regionAt U v 0) last).trans (all 0)
```

#### finite_drain_of_progress

At a minimum of the remaining phase count, a holder, an exiting user or a waiter would force another visible action.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L130)

```lean
/-- Choose a boundary of least remaining weight. Any outstanding region there
would force a later port, contradicting minimality after that occurrence. -/
theorem finite_drain_of_progress
    (wf : ∀ s, Reachable A (returning M) s → ∀ i b t,
      (closed A (returning M)).step s ⟨i, .port .output b⟩ t →
        regionAt (returning M) s i = b.source)
    {r : Path (Config (returning M)) (Label M)}
    (entry : ∀ k, (∃ i, At r k i = .trying) → (∀ i, At r k i ≠ .critical) →
      ∃ l ≥ k, Emits r l .grant)
    (exiting : ∀ k, (∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done)
    (fair : r.IsFairExecution (tasks A (returning M))) {k} (quiet : Retired (r.stateAt k)) :
    ∃ l ≥ k, ∀ i, At r l i = .remainder := by
  classical
  let w (l : Nat) := remaining (r.stateAt l)
  have attained : ∃ m, ∃ l ≥ k, w l = m := ⟨w k,k,le_rfl,rfl⟩
  obtain ⟨l,kl,minimal⟩ := Nat.find_spec attained
  have step {j} (kj : k ≤ j) : w (j+1) ≤ w j := by
    cases he : r.events.get? j with
    | none => simp [w,Path.stateAt,he]
    | some e =>
      obtain ⟨a,t⟩ := e
      simpa only [w,Path.stateAt,he] using (remaining_step_of_wellFormed wf (reachable_at fair.1 j)
        (retired_suffix fair.1.2 quiet kj) (fair.1.2 j a t he)).1
  have upper {j} (lj : l ≤ j) : w j ≤ w l := by
    induction lj with
    | refl => exact le_rfl
    | step le ih => exact (step (kl.trans le)).trans ih
  have noPort {j a t} (lj : l ≤ j) (he : r.events.get? j = some (a,t))
      (port : isPort a.2 = true) : False := by
    have ub := upper lj
    have drop := (remaining_step_of_wellFormed wf (reachable_at fair.1 j) (retired_suffix fair.1.2 quiet
      (kl.trans lj)) (fair.1.2 j a t he)).2 port
    have lt : w (j+1) < w j := by simpa only [w,Path.stateAt,he] using drop
    have lb := Nat.find_min' attained (show ∃ m ≥ k, w m = w (j+1) from
      ⟨j+1,by omega,rfl⟩)
    omega
  have noHolder i : At r l i ≠ .critical := by
    intro h
    obtain ⟨j,lj,t,he⟩ := holder_returns_of_wellFormed wf fair (retired_suffix fair.1.2 quiet kl) h
    exact noPort lj he rfl
  refine ⟨l,kl,fun i => ?_⟩
  cases h : At r l i with
  | remainder => rfl
  | critical => exact (noHolder i h).elim
  | trying =>
    obtain ⟨j,lj,_,_,he⟩ := entry l ⟨i,h⟩ noHolder
    exact (noPort lj he rfl).elim
  | exit =>
    obtain ⟨j,lj,_,_,he⟩ := exiting l ⟨i,h⟩
    exact (noPort lj he rfl).elim
```

#### holder_returns_of_wellFormed

A holder that stayed critical would keep its release task enabled. Weak fairness supplies that release.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L75)

```lean
/-- A holder in the replacement run actually emits its release. Weak fairness
is applied to the whole user task, whose only possible event here is release. -/
theorem holder_returns_of_wellFormed
    (wf : ∀ s, Reachable A (returning M) s → ∀ i b t,
      (closed A (returning M)).step s ⟨i, .port .output b⟩ t →
        regionAt (returning M) s i = b.source) {r : Path (Config (returning M)) (Label M)}
    (fair : r.IsFairExecution (tasks A (returning M))) {k i}
    (quiet : Retired (r.stateAt k)) (holder : At r k i = .critical) :
    ∃ l ≥ k, ∃ t, r.events.get? l = some (⟨i,.port .input .release⟩,t) := by
  by_contra! never
  have holds {l} (le : k ≤ l) : At r l i = .critical := by
    induction le with
    | refl => exact holder
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa only [At,Path.stateAt,he] using ih
      | some e =>
        obtain ⟨⟨j,op⟩,t⟩ := e
        have st := fair.1.2 l _ t he
        change regionAt _ (r.stateAt (l+1)) i = _
        rw [Path.stateAt,he]
        by_cases eq : i = j
        · subst j
          have usr := st.2.1
          cases op with
          | port d b => cases d with
            | input =>
              change Request at b
              cases b with
              | release => exact False.elim (never l le t he)
              | tryEntry => exact False.elim (Region.noConfusion (ih.symm.trans usr.1))
            | output =>
              have src := wf _ (reachable_at fair.1 l) i b t st
              change Reply at b
              cases b <;> exact False.elim (Region.noConfusion (ih.symm.trans src))
          | user b => exact usr.2.trans ih
          | _ => exact (congrArg Prod.fst usr).trans ih
        · exact (congrArg Prod.fst (st.2.2 i eq)).trans ih
  rcases fair.2 (i,false) with acts | off
  · obtain ⟨l,le,⟨j,op⟩,t,he,mem⟩ := acts k
    obtain ⟨rfl,kind⟩ := Prod.mk.inj mem
    have usr := (fair.1.2 l _ t he).2.1
    cases op with
    | port d b => cases d with
      | input =>
        change Request at b
        cases b with
        | release => exact never l le t he
        | tryEntry => exact Region.noConfusion ((holds le).symm.trans usr.1)
      | output => cases kind
    | user b => exact Bool.noConfusion ((retired_suffix fair.1.2 quiet le j).symm.trans usr.1)
    | _ => cases kind
  · obtain ⟨l,le,disabled⟩ := off k
    exact disabled (release_enabled (holds le))
```

#### interaction

A port synchronizes the endpoints. An algorithm internal step or access leaves the user still.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L63)

```lean
def interaction (U : Collection M) {i} : Op (ports M) i → U.User i → U.User i → Prop
  | .port .input b => U.send b
  | .port .output b => U.receive b
  | .user a => U.internal a
  | .internal _ | .access .. => fun u v => v = u
```

#### locallyReady

A ready access may have different outcomes on different heaps. Its guard sees only the local process state.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L101)

```lean
/-- Primitive readiness predicates omit the heap even though an access outcome reads it. -/
def locallyReady (A : Machine M) {i} (p : M.Proc i) : Op (ports M) i → Prop
  | .port .output b => ∃ q, A.port (d := .output) b p q
  | .internal a => ∃ q, A.localStep a p q
  | .access _ a => A.ready a p
  | _ => False
```

#### observed

Each step retains the underlying user transition and records its effect on the cycle. The receiver accepts every algorithm reply.

[Lean source](../DistributedAlgorithms/MutualExclusion/ObservedUsers.lean#L27)

```lean
@[reducible] def observed (A : Machine M) : Collection M where
  User i := M.User i × Region
  region := Prod.snd
  start := fun {i} u => A.userStart i u.1 ∧ u.2 = .remainder
  init i := by obtain ⟨u,h⟩ := A.userInit i; exact ⟨(u,.remainder),h,rfl⟩
  remainder h := h.2
  send b u v := A.userPort (d := .input) b u.1 v.1 ∧ u.2 = b.source ∧ v.2 = b.target
  receive b u v := A.userPort (d := .output) b u.1 v.1 ∧ v.2 = b.target
  internal b u v := A.privateStep b u.1 v.1 ∧ v.2 = u.2
  receptive b u := by
    obtain ⟨v,h⟩ := A.userInput b u.1
    exact ⟨(v,b.target),h,rfl⟩
  sends h := h.2
  receives h := h.2
  silent h := h.2
```

#### ports

Try and exit are inputs to the algorithm. Crit and rem are its outputs. The Lean labels are tryEntry, release, grant and done, respectively.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L36)

```lean
/-- Specialize the two port alphabets while retaining dependent Chapter 9 primitives. -/
def ports {n} (M : Signature n) : Signature n :=
  { M with Port := fun _ d => match d with | .input => Request | .output => Reply }
```

#### processOp

Outputs, local computation and shared accesses belong to the process.

[Lean source](../DistributedAlgorithms/MutualExclusion/Model.lean#L90)

```lean
def processOp {i} : Op (ports M) i → Bool
  | .port .output _ | .internal _ | .access .. => true
  | _ => false
```

#### record

A port changes its owner’s recorded region. For a local computation, access or private event, the vector keeps its value.

[Lean source](../DistributedAlgorithms/MutualExclusion/ObservedUsers.lean#L48)

```lean
def record (rs : Fin n → Region) (a : Label M) :=
  Function.update rs a.1 (mark (rs a.1) a.2)
```

#### remaining

Sum the weights over Fin n at this boundary.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L22)

```lean
def remaining (s : Config (returning M)) := ∑ i, weight (regionAt (returning M) s i)
```

#### remaining_step_of_wellFormed

A well-formed port event consumes one outstanding phase after the users stop making requests.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L24)

```lean
/-- Every real port occurrence consumes one of the finitely many outstanding
phase transitions. A private user action is impossible once its flag is down. -/
theorem remaining_step_of_wellFormed
    (wf : ∀ s, Reachable A (returning M) s → ∀ i b t,
      (closed A (returning M)).step s ⟨i, .port .output b⟩ t →
        regionAt (returning M) s i = b.source) {s t : Config (returning M)} {a : Label M}
    (reach : Reachable A _ s) (quiet : Retired s) (st : (closed A _).step s a t) :
    remaining t ≤ remaining s ∧ (isPort a.2 = true → remaining t < remaining s) := by
  obtain ⟨i,op⟩ := a
  let cost (u : Config (returning M)) j := weight (regionAt (returning M) u j)
  have away j (ne : j ≠ i) : cost t j = cost s j :=
    congrArg (fun u => weight u.1) (st.2.2 j ne)
  have own : cost t i ≤ cost s i ∧ (isPort op = true → cost t i < cost s i) := by
    have h := st.2.1
    cases op with
    | port d b => cases d with
      | input =>
        change Request at b
        cases b with
        | tryEntry => exact False.elim (Bool.noConfusion ((quiet i).symm.trans (h.2.2.1 rfl)))
        | release =>
          change weight (t.2 i).1 ≤ weight (s.2 i).1 ∧ (_ → weight (t.2 i).1 < weight (s.2 i).1)
          rw [h.1,h.2.1]
          exact ⟨by decide, fun _ => by decide⟩
      | output =>
        have src := wf _ reach i b t st
        have dst := (returning M).receives h
        change weight (regionAt _ t i) ≤ weight (regionAt _ s i) ∧
          (_ → weight (regionAt _ t i) < weight (regionAt _ s i))
        change regionAt _ t i = Reply.target b at dst
        rw [src,dst]
        change Reply at b
        cases b <;> exact ⟨by decide,fun _ => by decide⟩
    | user a => exact False.elim (Bool.noConfusion ((quiet i).symm.trans h.1))
    | _ => exact ⟨(congrArg (fun u => weight u.1) h).le,fun he => by cases he⟩
  have all j (_ : j ∈ Finset.univ) : cost t j ≤ cost s j := by
    by_cases eq : j = i
    · exact eq ▸ own.1
    · exact (away j eq).le
  exact ⟨Finset.sum_le_sum all,fun port => Finset.sum_lt_sum all ⟨i,Finset.mem_univ i,own.2 port⟩⟩
```

#### retaining

This user sends a try from remainder. It has no private actions and never sends release.

[Lean source](../DistributedAlgorithms/MutualExclusion/RetainingUser.lean#L8)

```lean
/-- This user requests once and keeps any resource it receives. -/
@[reducible] def retaining {n} (M : Signature n) : Collection M where
  User _ := Region
  region u := u
  start u := u = .remainder
  init _ := ⟨_,rfl⟩
  remainder h := h
  send b u v := b = .tryEntry ∧ u = .remainder ∧ v = .trying
  receive b _ v := v = b.target
  internal _ _ _ := False
  receptive _ _ := ⟨_,rfl⟩
  sends := by rintro _ _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  receives h := h
  silent := False.elim
```

#### retired_suffix

Induction follows each actual event and also handles the absent event after a finite path ends.

[Lean source](../DistributedAlgorithms/MutualExclusion/ReturningUsers.lean#L137)

```lean
theorem retired_suffix {A : Machine M} {r : Path (Config (returning M)) (Label M)}
    (legal : r.Legal (closed A (returning M))) {k} (quiet : Retired (r.stateAt k))
    {l} (le : k ≤ l) : Retired (r.stateAt l) := by
  induction le with
  | refl => exact quiet
  | step le ih =>
    rename_i m
    cases h : r.events.get? m with
    | none => simpa only [Path.stateAt,h] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      simpa only [Path.stateAt,h] using retired_step ih (legal m a t h)
```

#### tasks

An index and a Boolean distinguish each process task from its user task. Both are covered by weak fairness.

[Lean source](../DistributedAlgorithms/MutualExclusion/ReturningUsers.lean#L69)

```lean
def tasks (A : Machine M) (U : Collection M) : TaskPartition (closed A U) where
  Task := Fin n × Bool
  member c a := (a.1,processOp a.2) = c
  nonempty := by
    rintro ⟨i,b⟩
    cases b with
    | false => exact ⟨⟨i,.port .input .release⟩,rfl⟩
    | true => exact ⟨⟨i,.port .output .grant⟩,rfl⟩
  covers := by
    rintro ⟨i,op⟩
    refine ⟨fun _ => ⟨_,rfl⟩, fun _ => ?_⟩
    cases op with
    | port d b => cases d <;> exact Or.inl rfl
    | _ => exact Or.inr rfl
  disjoint h k := h.symm.trans k
```

#### terminal_remainder

After the final event the boundary clock keeps reading the same state. Draining at a later index therefore establishes remainder at the terminal state itself.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L199)

```lean
/-- In a finite fair path the minimum-weight argument reaches the actual
terminal state, even if its witness uses a later padded boundary. -/
theorem terminal_remainder (sol : Solves A) {r : Path (Config (returning M)) (Label M)}
    (fair : r.IsFairExecution (tasks A (returning M))) {xs}
    (finite : r.events = Word.ofList xs) (quiet : Retired (r.stateAt xs.length)) :
    ∀ i, At r xs.length i = .remainder := by
  obtain ⟨l,le,all⟩ := finite_drain sol fair quiet
  have ends : r.events.get? xs.length = none := by simp [finite,Word.ofList]
  have same {j} (hj : xs.length ≤ j) : r.stateAt j = r.stateAt xs.length := by
    induction hj with
    | refl => rfl
    | step le ih => simpa only [Path.stateAt,r.events.none_of_le ends le] using ih
  simpa only [At,same le] using all
```

#### weight

In T the user can still pass through C and E on the way to R. These three port transitions give T its weight of three.

[Lean source](../DistributedAlgorithms/MutualExclusion/Drain.lean#L16)

```lean
def weight : Region → Nat
  | .trying => 3
  | .critical => 2
  | .exit => 1
  | .remainder => 0
```
