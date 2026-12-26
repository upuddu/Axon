<p align="center"><img src="docs/axon.png" width="118" alt="Axon logo"></p>
<h1 align="center">Axon</h1>
<p align="center">Break a conjecture into smaller claims. Let Lean check how they fit together.</p>

Axon is a Rattle CLI for working on mathematical proofs from the leaves up. Each node has a Lean file. Multiple goals can share a lemma, and the graph can contain any number of roots. Declare the assumptions of a theorem in Lean and run `./axon sync` to turn them into edges.

- **Explore** with a tree view, reverse dependencies, or Mermaid diagrams.
- **Verify** a reduction while some of its premises are still open. Lean records the missing proofs as explicit parameters of a new theorem.
- **Find work** with `./axon frontier`. It lists the files where a local proof is missing and all prerequisites are already proved.

## Install

Use Linux x86-64 with AVX2, Bash, Python 3.11+, curl, xz, and flock. Install [Elan](https://lean-lang.org/install/) for the pinned Lean toolchain. Axon has no external Lean libraries. The [Rattle kit](https://github.com/rattle-foundation/rattle/releases/tag/v0.1.0-preview.3) is a research preview. The installer checks the archive's SHA-256 and installs into a new directory.

```sh
./tools/install-rattle
export PATH="$HOME/.local/axon-rattle:$PATH"
cargo-rattle prove --no-cache
./axon help
```

The first invocation of `./axon` builds the CLI if needed. Subsequent graph commands run the compiled binary without starting Lean. Verification commands use Lake's incremental build.

## Use a separate proof repository

The framework can check multiple independent Lake projects. Each keeps its own `Nodes/`, `axon.tsv` and Lean dependencies. Share the checker by linking `Axon.lean` and the matching toolchain into the project. Its Lake configuration should expose the `Axon` and `Nodes` libraries as in [lakefile.toml](lakefile.toml).

```sh
./axon --project /path/to/project sync
./axon --project /path/to/project roots
./axon --project /path/to/project frontier
```

Relative project paths are resolved from the directory containing the launcher. Pass an absolute path when invoking Axon from a different working directory.

## First claim

Run these commands in a working copy. The repository ships without any conjecture trees.

```sh
./axon add Reflexive 'Equality is reflexive' '∀ n : Nat, n = n'
./axon frontier
```

In `Nodes/Reflexive.lean`, add this declaration before `end Nodes.Reflexive`.

```lean
theorem proof : Claim := fun _ => rfl
```

Run `./axon closed Reflexive`. The output should end with `1 proved · 0 reduced · 0 open`.

To split a goal, use `./axon link Goal Lemma` after both nodes exist. An edge points **from a goal to a prerequisite**. Run `./axon show Goal` to see the imports and theorem signature. A local proof takes each prerequisite's claim in the listed order and proves the goal. Omit the theorem entirely while it is open. An unproved proposition needs no axiom or placeholder.

## Let Lean draw the edges

Use this route if you prefer to write mathematics first. In `Nodes/Goal.lean`, import the modules for your assumptions, give the goal a `Claim`, and state its intended reduction. The names below illustrate the format.

```lean
import Nodes.A
import Nodes.B

namespace Nodes.Goal
def Claim : Prop := Nodes.A.Claim ∧ Nodes.B.Claim
def Plan : Prop := Nodes.A.Claim → Nodes.B.Claim → Claim
end Nodes.Goal
```

With those premise files in place, run `./axon sync` and `./axon tree Goal`. Axon registers the goal and reads both edges from the elaborated type of `Plan`. The reduction stays open. When you have a proof, replace the plan with the theorem or keep both in agreement.

```lean
theorem proof (a : Nodes.A.Claim) (b : Nodes.B.Claim) : Claim := ⟨a, b⟩
```

Run `./axon sync` again, then `./axon check Goal`. Even if neither assumption is proved yet, Lean can certify the implication. Once the premises close, so does the goal.

Only explicit node assumptions become edges. Keep local hypotheses such as `n > 0` inside the proposition. This avoids turning every imported definition, tactic, or library lemma into a separate research task.

## Commands

Use `./axon` before each command. An optional ID limits the operation to one node and everything it depends on.

| Command | Result |
| --- | --- |
| `sync [--check]` | Discover claims and ordered assumptions from Lean. With `--check`, fail on drift without writing. |
| `add ID TITLE CLAIM [DEP ...]` | Create a Lean file with a proposition and register its ordered dependencies. Quote titles and Lean expressions. |
| `adopt ID TITLE [DEP ...]` | Register an existing `Nodes/ID.lean` without modifying it. |
| `source ID URL` | Attach an HTTPS citation. Use `-` to clear it. |
| `link ID DEP` / `unlink ID DEP` | Append or remove one edge. Print the new signature. Existing Lean code stays untouched. |
| `forget ID` | Unregister a root and preserve its file. Remove incoming edges first. |
| `roots` / `tree ID` | List goals or expand one. A return arrow marks a shared node already shown. |
| `why ID` / `show ID` | Trace all users of a lemma or inspect its local contract. |
| `leaves [ID]` / `order [ID]` | List structural leaves or every node in dependency-first order. |
| `mermaid [ID]` / `emit [ID]` | Print a Mermaid flowchart or a standalone Lean audit module for this project. |
| `validate` | Check IDs, files, references, duplicate edges, and cycles. |
| `check [ID]` | Build and audit. Open obligations are allowed. |
| `frontier [ID]` | Audit and print ready-to-prove nodes. |
| `closed [ID]` | Audit and fail if any obligation remains. |

## Guarantees

`open` means the node has no local proof. `reduced` means Lean accepted the local proof given the prerequisites, with obligations still open below it. `proved` means Lean checked the entire certificate with no missing graph premises. Status comes from a fresh audit. A citation never changes it.

The Rattle toolchain checks the program's safety and the explicit contracts in [policy](policy/src/lib.rt). The [Lean auditor](Axon.lean) checks claims, ordered dependencies, axiom use and composed certificates. File operations, command orchestration, graph traversal as a whole, and the interpretation of mathematical statements still require review and testing. Run only on trusted projects.

See [how certificates work](docs/checker.md) and [the framework design and test plan](docs/design.md).

## Development

```sh
cargo-rattle prove --no-cache
cargo-rattle status
lake build
./tests/checker.sh
./tests/cli.sh
./axon check
```

The tests use disposable fixtures. The default CI accepts work in progress. For a finished result, add `./axon closed ID` to CI.
