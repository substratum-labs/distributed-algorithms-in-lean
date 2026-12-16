# Build the reader

[Copyright and sources](../RIGHTS.md)

Use the pinned Lean toolchain, Lake and Python 3.9+ from the repository root:

```sh
python3 docs/reader/build.py
python3 docs/reader/build.py --check
lake env lean checks/Ring.lean
```

Open [the interactive reader](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html) online, or open `docs/index.en.html` from the source archive. GitHub also renders the [book outline](../README.en.md) and [chapter guide](../chapter-03.en.md). Commit changes to the reader inputs and generated pages together.

The contents inventory defines chapter order, and the question inventory selects a sequence of Lean declarations for each reading path. The build checks that each reading path points to a valid chapter and documented Lean declarations.

The extractor reads declaration ranges and compiled proof or definition bodies. The generator slices the source at those ranges and retains direct body references between documented declarations. The graph omits standard-library constants, references found only in statement types, and the transitive closure through compiler helpers. Use the graph controls to follow outgoing or incoming edges, include definitions, or return along the breadcrumb trail. The Markdown outline shows a smaller Mermaid projection from the same graph.

Open `#stars` in the interactive reader for the radial atlas. The overview groups declarations by chapter. Choose a chapter on the rim or in the index to reveal its Lean source modules. A module filter dims the rest of the graph while keeping the selected shortest path visible. A multi-source breadth-first search starts at every declaration with no incoming reference in the documented graph. Radius encodes the fewest reference steps from any entry; the gold path is one such shortest path. The standalone SVG uses the same nodes, edges, coordinates and chapter bands. When opened offline, its chapter sectors link to the interactive reader.

Every chapter thumbnail opens the same book-wide atlas. To add a chapter, import its Lean modules from the project entry point, register each fully qualified module and its chapter and display label in `atlas-modules.json`, and add its declaration notes. Set the chapter field on any guided questions. Rebuilding updates the shared graph, cross-chapter references and every thumbnail. Each declaration counts toward its owning module’s chapter.

Documented inductive types display their source. The inductive declaration itself has no value body and therefore has no outgoing body-reference edges; constructor signatures are not used to infer additional edges.

## Theorem Map

Open [Theorem Map](../theorems.en.html) from the reader or the source archive. The conceptual view compares models and guarantees. The proof view follows compiled Lean body references, including intermediate declarations omitted from the atlas.

The order in `theorem-map/selection.json` assigns stable IDs to the 50 theorems. The conceptual comparisons and proof diagram use those IDs. Keep their order when editing a title. The reader build finds shortest paths through the full source-located export, removes links already represented through another selected theorem, and embeds the source of each retained step. After changing a selection or proof, check the diagram layout and the paired explanations.
