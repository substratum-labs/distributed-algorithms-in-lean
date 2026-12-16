# Distributed Algorithms in Lean

Nancy A. Lynch’s _Distributed Algorithms_ is a foundational textbook on distributed systems. It develops mathematical models and proofs for core principles of distributed computation. Our goal is to formalize and verify the book’s core results in Lean 4, building a reusable foundation for the formal verification of distributed systems.

This library is developed independently of [CSLib](https://github.com/leanprover/cslib). When a proof uses a result from CSLib, we identify that result in the corresponding Lean source.

**[Browse the book](docs/README.en.md)** · [Theorem Map](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/theorems.en.html) · [Try ring election](docs/chapter-03.en.md) · [Verify locally](#quick-start) · [Coverage map](docs/coverage.en.md)

<p align="center">
  <a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars"><img src="docs/stars.svg" width="410" alt="Radial proof atlas with one colored sector per chapter and a highlighted shortest dependency path"></a>
  <br>
  <sub>Each sector is a chapter. Each point is a Lean declaration. Each line is a direct reference.</sub>
</p>

<a id="start-reading"></a>

## 📚 Start reading

| If you want to… | Start here |
| :--- | :--- |
| Follow the textbook | [Browse the 25-chapter outline](docs/README.en.md) |
| Learn through one example | [Read why a ring can or cannot elect a leader](docs/chapter-03.en.md) |
| Inspect a verified chapter | [Explore agreement in shared memory](docs/chapter-12.en.md) |
| Compare 50 results across all 25 chapters | [Explore concepts and Lean proof paths](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/theorems.en.html) |
| Trace proof dependencies | [Open the interactive atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars) or [explore chapters and modules offline](docs/README.en.md#interactive) |

<a id="example-leader-election-in-a-ring"></a>

### 🔍 Example: Leader election in a ring

An anonymous synchronous ring with at least two processes cannot elect a unique leader when all processes start together in identical states and use the same deterministic update. Processes see the same oriented communication environment and have no visible unique IDs. On a reliable unidirectional ring with pairwise distinct IDs, LCR elects the maximum ID in round `n`. It sends at most `n(n + 1)/2` messages, attaining the bound when IDs strictly decrease along the sending direction from the maximum in a run of at least `n` rounds.

[Chapter 3 guide](docs/chapter-03.en.md) · [Lean: symmetry](DistributedAlgorithms/Anonymous.lean#L24) · [Lean: LCR correctness](DistributedAlgorithms/LCR.lean#L104) · [Lean: message bound](DistributedAlgorithms/LCRComplexity.lean#L113)

<a id="coverage"></a>

## 📊 Coverage

The library formalizes selected results from all 25 chapters. The [coverage map](docs/coverage.en.md) lists the Lean evidence, assumptions, alternative models and omissions chapter by chapter. Standalone exercises are deferred.

The shared atlas shows annotated Lean declarations. An edge connects two displayed declarations when the first directly references the second in its proof or definition body. The graph excludes references found only in statement types and paths through unannotated intermediate declarations.

<a id="quick-start"></a>

## 🛠️ Quick start

Install [Elan](https://github.com/leanprover/elan), then run the following from the repository root. The [Lean toolchain](lean-toolchain) and [dependency revisions](lake-manifest.json) are pinned. The first build downloads the dependencies.

```sh
lake build
lake env lean checks/Ring.lean
```

The second command checks the ring-election examples and prints the axioms used by the main theorems. To use the library in Lean, write `import DistributedAlgorithms`.

For offline reading, [download](https://github.com/substratum-labs/distributed-algorithms-in-lean/archive/refs/heads/main.zip) and extract the source archive and open [`docs/index.en.html`](docs/index.en.html) in your browser. Select **Star atlas**, then choose a chapter or Lean module. [Reader build instructions](docs/reader/README.en.md) cover regeneration and consistency checks.

<a id="contributing"></a>

## 🤝 Contributing

Use [GitHub Issues](https://github.com/substratum-labs/distributed-algorithms-in-lean/issues) to report corrections or propose a formalization. A proof contribution should identify the textbook section, state the model and assumptions, and include the Lean check and the relevant reader entries. The [source library](DistributedAlgorithms/) contains the models and proofs. The [checks directory](checks/) contains Lean checks and executable comparisons.

<a id="sources-and-licenses"></a>

## 📄 Sources and licenses

This project is an independent companion to Nancy A. Lynch’s _Distributed Algorithms_ (Morgan Kaufmann, 1996). Original Lean source, software tooling, and the Lean excerpts in the reader use [Apache-2.0](LICENSE). Original explanatory prose uses [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [copyright and sources](docs/RIGHTS.md) for textbook attribution, license scope, and third-party notices.
