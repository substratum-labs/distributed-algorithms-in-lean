# Coverage and verification

The companion formalizes selected results from all 25 chapters in Nancy A. Lynch’s *Distributed Algorithms*. See the [coverage map](coverage.en.md) for source evidence, assumptions, variants and deferred material. Version 0.1.0 records the earlier Chapter 12 milestone.

| Chapters | Scope on the main branch |
| :--- | :--- |
| 1 | Introduction accepted with verified Lean examples. |
| 2 | Synchronous network model accepted with verified Lean results. |
| 3 | Synchronous ring election accepted with verified Lean results. |
| 4 | General synchronous networks accepted with verified Lean results. |
| 5 | Coordination under message omissions accepted with verified Lean results. |
| 6–25 | Accepted core results under the assumptions stated in each chapter. |

## Accepted chapters

- [Chapter 1 · What distributed algorithms specify](chapter-01.en.md)
- [Chapter 2 · A network running in rounds](chapter-02.en.md)
- [Chapter 3 · Electing a leader on a ring](chapter-03.en.md)
- [Chapter 4 · Beyond the ring](chapter-04.en.md)
- [Chapter 5 · When messages can be lost](chapter-05.en.md)
- [Chapter 6 · Consensus with process failures](chapter-06.en.md)
- [Chapter 7 · More consensus problems](chapter-07.en.md)
- [Chapter 8 · Asynchronous system model](chapter-08.en.md)
- [Chapter 9 · Asynchronous shared-memory model](chapter-09.en.md)
- [Chapter 10 · Mutual exclusion](chapter-10.en.md)
- [Chapter 11 · Resource allocation](chapter-11.en.md)
- [Chapter 12 · Consensus in shared memory](chapter-12.en.md)
- [Chapter 13 · Implementing atomic objects](chapter-13.en.md)
- [Chapter 14 · Asynchronous network model](chapter-14.en.md)
- [Chapter 15 · Basic asynchronous network algorithms](chapter-15.en.md)
- [Chapter 16 · Simulating rounds](chapter-16.en.md)
- [Chapter 17 · Relating memory and message passing](chapter-17.en.md)
- [Chapter 18 · Ordering events](chapter-18.en.md)
- [Chapter 19 · Observing a global state](chapter-19.en.md)
- [Chapter 20 · Allocating resources over a network](chapter-20.en.md)
- [Chapter 21 · Agreement with network process failures](chapter-21.en.md)
- [Chapter 22 · Building a data link](chapter-22.en.md)
- [Chapter 23 · Adding timing information](chapter-23.en.md)
- [Chapter 24 · Exclusion using timing bounds](chapter-24.en.md)
- [Chapter 25 · Agreement using timing bounds](chapter-25.en.md)

The chapter guides record the assumptions of each theorem, its Lean source, and the status of selected exercises and alternative proofs. Chapter 12 includes the verified one-failure decision submapping, with bibliography and exercise coverage in §§12.6–12.7.

## Reproduce the verification

Use the [pinned Lean toolchain](../lean-toolchain), [dependency manifest](../lake-manifest.json), and [checks](../checks/). The [Lean verification workflow](../.github/workflows/docs.yml) records executable checks, and the [reader build guide](reader/README.en.md) explains how to regenerate and check the book.

[English chapter outline](README.en.md) · [Interactive proof atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars) · [Copyright and sources](RIGHTS.md)
