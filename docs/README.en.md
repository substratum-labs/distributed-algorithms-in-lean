# Distributed Algorithms in Lean

[Copyright and sources](RIGHTS.md)

An independent companion to Nancy A. Lynch’s textbook. Each chapter links to the shared atlas of documented proofs.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

[Read by question](chapter-03.en.md) · [Proof graph](#graph) · [Offline reader](#interactive)

## Book outline

### Introduction

- 1. [What distributed algorithms specify](chapter-01.en.md) — Models determine what an execution can do and which observations count as a solution.

### I · Synchronous networks

- 2. [A network running in rounds](chapter-02.en.md) — Separate sending, delivery and state updates, then define the cost of a round.
- 3. [Electing a leader on a ring](chapter-03.en.md) — Local symmetry limits what can be elected. Identifiers change both the outcome and its communication cost.
- 4. [Beyond the ring](chapter-04.en.md) — Flooding and local updates build global graph structures.
- 5. [When messages can be lost](chapter-05.en.md) — A sender cannot tell whether its last message arrived.
- 6. [Agreement despite faulty processes](chapter-06.en.md) — The fault model, topology, population and number of rounds constrain agreement.
- 7. [Variants of agreement](chapter-07.en.md) — Weaker decision requirements change solvability. Atomic commitment adds constraints on votes.

### II · Asynchronous systems

- 8. [An asynchronous execution model](chapter-08.en.md) — I/O automata connect internal steps, observable traces and specifications.

### IIA · Shared memory

- 9. [Processes sharing memory](chapter-09.en.md) — Atomic access and the state visible to each process determine which executions it can distinguish.
- 10. [Taking turns in shared memory](chapter-10.en.md) — Lemma 10.1 derives an enabled action of each trying or exiting process from mutual exclusion’s global progress conditions. Dijkstra’s register algorithm gives global progress under process fairness. The printed peer scan has a singleton boundary.
- 11. [Competition for resources](chapter-11.en.md) — Contention, symmetry and random choices influence who can acquire resources.
- 12. [Agreement in shared memory](chapter-12.en.md) — Bivalence and the power of shared objects limit which agreements can be implemented.
- 13. [Implementing atomic objects](chapter-13.en.md) — A sequence of smaller steps must appear to clients as an atomic operation.

### IIB · Message passing

- 14. [Processes linked by channels](chapter-14.en.md) — Specify reliability, ordering and delivery fairness separately.
- 15. [Algorithms without a common clock](chapter-15.en.md) — Asynchronous ring leader election (LCR, Hirschberg–Sinclair, Peterson, and Burns's Ω(n log n) lower bound), general-network election, spanning trees and broadcast-ack, shortest paths (Bellman–Ford, layered BFS, and multi-epoch hybrid BFS with edge-independent parallel critical-path timing), and the Gallager–Humblet–Spira minimum spanning tree algorithm with O(N log N + |E|) packets and operational elapsed-time bounds.
- 16. [Simulating rounds](chapter-16.en.md) — Local synchronizer (O(|E|) messages/round, FIFO queue bound ≤ 2, O(R(ℓ + d)) time), Safe Synchronizer architecture (2 × synchronous messages, modular Safe Controller), Awerbuch’s Alpha, Beta, and Gamma synchronizers (with Cluster Decomposition Theorem), applications (FloodMax, BFS, polynomial-message asynchronous Bellman–Ford, tree registration and D-round tree broadcast), and the Arjomandi–Fischer–Lynch Ω((s − 1) D d) asynchronous s-session time lower bound.
- 17. [Relating memory and message passing](chapter-17.en.md) — Network-to-shared-memory SWSR channel-log bisimulation, reliable home-node atomic register (unconditional linearizability, wait-free liveness, ≤ 2 messages/op, 3ℓ + 2d round-trip time), sharp n ≤ 2f majority partition impossibility (SWSR and MWMR), Attiya–Bar-Noy–Dolev SWMR and MWMR fault-tolerant atomic registers (end-to-end linearizability, O(n) messages, wait-free f < n/2 liveness, and n-independent O(ℓ + d) parallel timing), and asynchronous network FLP impossibility by simulation transfer.
- 18. [Ordering events](chapter-18.en.md) — Happened-before partial order and causal reordering (Lynch Theorem 18.1), Lamport logical clock IOA transformer and total-order tie-breaking, Lamport replicated state machine (total-order prefix agreement, deterministic state consistency, weak-fairness eventual application), Lamport distributed mutual exclusion (safety, ≤ 3(n − 1) messages per entry, weak-fairness lockout-freedom), vector clocks with the exact Mattern–Fidge causality equivalence and Charron-Bost dimension n lower bound, and Welch / Neiger–Toueg clock-aligned real-time simulation and internal specification transfer.
- 19. [Observing a global state](chapter-19.en.md) — Consistent cuts and non-deterministic cut-prefix causal reordering, the Chandy–Lamport global snapshot IOA transformer (base projection, pre-snap cut consistency, Lynch Theorem 19.1 recorded snapshot equality, and weak-fairness completion on strongly connected graphs), stable-property detection safety and completeness from any pre-snapshot initiation state instantiated for global quiescence and wait-for cycle deadlocks, Dijkstra–Scholten diffusing-computation termination detection (credit conservation, acyclic parent tree, safety, ackSends ≤ basicSends, weak-fairness liveness), and Safra (EWD998) ring-token termination detection (integer count conservation, P0 ∨ P1 ∨ P2 invariant, safety, and two-pass liveness).
- 20. [Allocating resources over a network](chapter-20.en.md) — Le Lann (1977) ring-token mutual exclusion (token conservation, safety, weak-fairness lockout-freedom), Ricart–Agrawala (1981) 2(n − 1) distributed mutual exclusion (Lamport timestamps with process-ID tie-breaking, safety, exact ≤ 2(n − 1) messages per entry, weak-fairness lockout-freedom), Chandy–Misra (1984) Hygienic Dining Philosophers over arbitrary finite undirected conflict graphs (per-edge fork and request conservation, mutual exclusion safety, dynamic acyclic precedence tournament, weak-fairness starvation-freedom), and Chandy–Misra (1984) Drinking Philosophers with dynamic per-session bottle subsets (bottle conservation, per-bottle exclusion safety, explicit path4Graph adjacent-node concurrency witness, and weak-fairness starvation-freedom).
- 21. [Agreement with network process failures](chapter-21.en.md) — Termination assumptions, randomization and failure information change what consensus can guarantee.
- 22. [Building a data link](chapter-22.en.md) — Retransmission and acknowledgments support ordered delivery. Reusing a bounded tag raises a separate question.

### III · Partial synchrony

- 23. [Adding timing information](chapter-23.en.md) — Task deadlines, clock translation and timed simulation connect executions to observable timing guarantees.
- 24. [Exclusion using timing bounds](chapter-24.en.md) — Fischer’s single-register algorithm needs timing bounds for safety. FischerS preserves safety under arbitrary interleaving and uses timing bounds for trying progress. Two lower bounds quantify the cost of weaker timing or storage.
- 25. [Agreement using timing bounds](chapter-25.en.md) — Compare timed crash consensus, one-stop impossibility with only one timing bound, and consensus under eventual timing bounds.

<a id="graph"></a>

## Proof dependencies

Each arrow points to a directly used theorem. Explore further or include definitions in the interactive reader.

```mermaid
flowchart LR
  messages_le_triangular --> budget_balance
  messages_le_triangular --> sends_le_remaining
  sends_le_remaining --> maximum_exists
  sends_le_remaining --> mem_possibleSenders
  sends_le_remaining --> silent_after_maximum
  sends_le_remaining --> advance_zero
  sends_le_remaining --> reaches_before_lap
  silent_after_maximum --> packet_path
  silent_after_maximum --> advance_add
  silent_after_maximum --> advance_onto
```

<a id="interactive"></a>

## Open the interactive reader

Open the [interactive proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars) to browse chapters and Lean modules. For offline reading, download the source ZIP and open `docs/index.en.html` in a browser.

[Build instructions](reader/README.en.md)
