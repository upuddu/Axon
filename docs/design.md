# How Axon works

A node is a named proposition. A goal can have several prerequisites, and different goals can use the same result. Axon stores one directed acyclic graph and renders trees rooted at any node. A root has no incoming edges. A leaf has no prerequisites. A shared node has one file and one proof regardless of how often the tree view reaches it.

## Two ways to work

**Start in Lean.** Write `Nodes/X.lean` with `Nodes.X.Claim` and an optional `Nodes.X.proof` or `Nodes.X.Plan`. Run `./axon sync`. Lean elaborates the modules and reads the declared premises in order. The CLI registers new claims, defaults new titles to the ID, preserves titles and citations, and updates edges. A signature with zero premises clears the edges. An open claim with no plan keeps its manually proposed edges. When a plan and theorem coexist they must agree. Removing the theorem alone reopens the node.

**Start with a graph.** Use `add` for claims, `link` to propose dependencies, and `show` for the expected Lean interface. Edit the file when you are ready to write a reduction. Existing imports and proofs stay under the author's control. If they disagree with the proposed edges, `check` fails. Review the diff before using `sync` to take Lean's version.

A citation records provenance. To reuse a published Lean proof, pin the library in Lake, import its module in a node, and prove the node's claim with the imported theorem. If you want another in-project claim to appear as a prerequisite, make that assumption explicit in the local theorem's type. Direct implementation references are not inferred. See [the checker contract](checker.md).

## Repository format

`axon.tsv` contains one UTF-8 row per node without a header. The four fields are tab-separated.

| Field | Rule |
| --- | --- |
| ID | 1–100 ASCII letters or digits, beginning with an uppercase letter |
| Prerequisites | Ordered IDs separated by spaces, empty for a leaf |
| Title | Nonempty single line without tabs |
| Source | HTTPS URL or `-` |

IDs determine both the file and namespace. Edit titles directly in the manifest. Use `source` to maintain citations. Files without a matching claim can hold supporting definitions. Discovery considers only direct children of `Nodes/` with valid IDs. Register each claim in its own file. To retire a node, first unlink incoming dependencies, run `forget`, then move its file out of `Nodes/` to prevent rediscovery. If a registered file goes missing, restore it or repair the row before running commands.

## Execution

1. The Bash entry point holds a project lock and runs the proved Rattle executable. A source change triggers a rebuild. The launcher also calls Lake because Rattle's program model is single-process.
2. The CLI indexes IDs, checks references and files, and uses an iterative depth-first traversal to detect cycles. A node is emitted once, on exit. Shared branches reuse its index. Run `order` to see the sequence.
3. For an audit, Axon generates a Lean module for the selected closure. Lean checks the local interfaces and constructs one certificate per node, deduplicating unresolved assumptions. The CLI checks the result order and recomputes proof states before reporting them. No proof status is persisted.
4. For discovery, Lean reads candidate files even when their claims are absent from the manifest. The CLI validates the proposed dependencies as a group before replacing the manifest. Use `sync --check` for read-only comparison. Follow discovery with `check` for certification.

Graph edits use a temporary file and rename. New Lean files use exclusive creation. Failure between creating a file and updating the manifest can leave an unregistered file. Inspect it and use `adopt` or `sync` to recover.

## Verification boundary

The [policy crate](../policy/src/lib.rt) has four total functions with AnTT contracts. They specify the traversal decision for each DFS color, the dependency fold step, the three-way proof state, and the readiness predicate. The Rattle program uses the Rust dialect for the CLI and the Rattle dialect for these contracts. The whole-program verdict checks safety under the [Rattle threat model](https://github.com/rattle-foundation/rattle/blob/v0.1.0-preview.3/rattle/docs/THREAT_MODEL.md). The installed kit supplies the compiler, logic, and standard library proofs. Neither this verdict nor a passing test suite establishes full functional correctness of parsing, storage, traversal, or shell orchestration.

The [Lean tests](../tests/checker.sh) exercise certificate composition and rejection of invalid assumptions. The [CLI tests](../tests/cli.sh) cover shared dependencies, reverse traversal, malformed edits, signature drift, discovery, failure atomicity, and the changing frontier. CI runs both suites on temporary fixtures and checks the repository graph. It accepts open research goals.
