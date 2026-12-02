# Coverage and verification

Version 0.1.0 is a Chapter 12 preview of the Lean formalization of Nancy A. Lynch’s *Distributed Algorithms*. Seven of the book’s 25 chapters have passed the core-result acceptance checks.

| Chapters | Scope in this release |
| :--- | :--- |
| 1–5 | Partial coverage. The guides identify the formalized results. |
| 6–12 | Accepted core results under the assumptions stated in each chapter. |
| 13–25 | Planned. |

## Accepted chapters

- [Chapter 6 · Consensus with process failures](chapter-06.en.md)
- [Chapter 7 · More consensus problems](chapter-07.en.md)
- [Chapter 8 · Asynchronous system model](chapter-08.en.md)
- [Chapter 9 · Asynchronous shared-memory model](chapter-09.en.md)
- [Chapter 10 · Mutual exclusion](chapter-10.en.md)
- [Chapter 11 · Resource allocation](chapter-11.en.md)
- [Chapter 12 · Consensus in shared memory](chapter-12.en.md)

The chapter guides record the assumptions of each theorem, its Lean source, and the status of selected exercises and alternative proofs. Chapter 12 includes the verified one-failure decision submapping, with bibliography and exercise coverage in §§12.6–12.7.

## Reproduce the verification

Use the [pinned Lean toolchain](../lean-toolchain), [dependency manifest](../lake-manifest.json), and [checks](../checks/). The [Lean verification workflow](../.github/workflows/docs.yml) records executable checks, and the [reader build guide](reader/README.en.md) explains how to regenerate and check the book.

[English chapter outline](README.en.md) · [Download the interactive proof atlas](https://github.com/substratum-labs/distributed-algorithms-in-lean/archive/refs/heads/main.zip) · [Copyright and sources](RIGHTS.md)
