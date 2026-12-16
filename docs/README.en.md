# Distributed Algorithms in Lean

[Copyright and sources](RIGHTS.md)

An independent companion to Nancy A. Lynch’s textbook. Each chapter links to the shared atlas of documented proofs.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

[Theorem Map](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/theorems.en.html) · [Coverage map](coverage.en.md) · [Read by question](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#questions) · [Follow a proof](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#graph) · [Offline reader](#interactive)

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
- 16. [Simulating rounds](chapter-16.en.md) — Local synchronizer (O(|E|) messages/round, FIFO queue bound ≤ 2, O(R(ℓ + d)) time), Safe Synchronizer architecture (2 × synchronous messages, modular Safe Controller), Awerbuch’s Alpha, Beta, and Gamma synchronizers (with Cluster Decomposition Theorem), applications (FloodMax, BFS, polynomial-message asynchronous Bellman–Ford, tree registration, D-round tree broadcast and randomized maximal independent set), and the Arjomandi–Fischer–Lynch asynchronous s-session lower bound via causal replay.
- 17. [Relating memory and message passing](chapter-17.en.md) — Reliable home-node registers and majority-quorum SWMR and MWMR registers with linearizability, progress and message bounds. Timing uses explicit outbox and wire caps. A half-population partition rules out atomic register emulation. The reverse simulation uses SWSR channel logs for point-to-point FIFO networks and transfers the consensus impossibility.
- 18. [Ordering events](chapter-18.en.md) — Happened-before, causal reordering, Lamport clocks, a bank audit at an agreed logical cutoff and replicated state machines. The real-time simulation applies to finite executions. Vector clocks and their dimension lower bound are companion results.
- 19. [Observing a global state](chapter-19.en.md) — Dijkstra–Scholten termination detection for diffusing computations, followed by consistent cuts, Chandy–Lamport marker snapshots and applications to quiescence and wait-for deadlock. Safra’s ring-token algorithm is a companion construction.
- 20. [Allocating resources over a network](chapter-20.en.md) — Ring-token, Lamport and Ricart–Agrawala mutual exclusion, with attempt-based prefix counts for the two logical-time protocols and exact counts at their stated boundaries. General allocation includes a FIFO manager protocol over a given coloring, Hygienic Dining Philosophers and dynamic bottle requests.
- 21. [Agreement with network process failures](chapter-21.en.md) — Termination assumptions, randomization and failure information change what consensus can guarantee.
- 22. [Building a data link](chapter-22.en.md) — Retransmission and acknowledgments support ordered delivery. Reusing a bounded tag raises a separate question.

### III · Partial synchrony

- 23. [Adding timing information](chapter-23.en.md) — Task deadlines, clock translation and timed simulation connect executions to observable timing guarantees.
- 24. [Exclusion using timing bounds](chapter-24.en.md) — Fischer’s single-register algorithm needs timing bounds for safety. FischerS preserves safety under arbitrary interleaving and uses timing bounds for trying progress. Two lower bounds quantify the cost of weaker timing or storage.
- 25. [Agreement using timing bounds](chapter-25.en.md) — Compare timed crash consensus, one-stop impossibility with only one timing bound, and consensus under eventual timing bounds.

<a id="graph"></a>

## Example proof dependencies from Chapter 3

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
