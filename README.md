<p align="center"><img src="docs/axon.png" width="118" alt="Axon logo"></p>
<h1 align="center">Axon</h1>
<p align="center">Break a conjecture into smaller claims. Let Lean check how they fit together.</p>

Axon is a Rattle CLI for working on mathematical proofs from the leaves up. Each node has a Lean file. Multiple goals can share a lemma, and the graph can contain any number of roots. Declare the assumptions of a theorem in Lean and run `./axon sync` to turn them into edges.

- **Explore** with a tree view, reverse dependencies, or Mermaid diagrams.
- **Verify** a reduction while some of its premises are still open. Lean records the missing proofs as explicit parameters of a new theorem.
- **Find work** with `./axon frontier`. It lists the files where a local proof is missing and all prerequisites are already proved.

## Explore the proof trees

Start with [Erdős–Straus](docs/egypt.md). Lean checks every input from **3 through 1,000,000** with three distinct positive denominators and proves several infinite families. The general conjecture is open. The [modulus induction](docs/modulus.md) explains why a fixed cutoff misses arbitrarily large prime solutions and gives a complete test for each individual odd prime.

| Study | Entry point | What Lean checks |
| --- | --- | --- |
| [Erdős–Straus](docs/egypt.md) | `Egypt` | Reduces the full question to [one open claim](Nodes/EgyptFrontier.lean) about pairs of divisors |
| [Induction on moduli](docs/modulus.md) | `PairBound`, `Late` | Exact stage bound at a given prime and gaps at every fixed stage |
| [Prime progressions](studies/primes) | `PrimeLate`, `PrimeTransfer`, `PrimeSpread` | Uses Dirichlet's theorem in Mathlib to analyze primes in these progressions |
| [Rectangles](docs/packing.md) and [blocked boards](docs/packing-masks.md) | `Packing`, `PackingSkyline`, `PackingGap` | Exact packing and covering on skylines, a factor-two construction with holes and a strict gap |
| [Periodic packing](docs/torus.md) | `Torus` | Cheapest full packing for arbitrary site costs on a periodic grid |
| [Weighted dominoes](docs/tiling.md) | `Tile` | Maximum total tiling weight over all permitted two-row hole layouts |
| [Moving sofa](studies/sofa) | `Sofa` | Gerver's motion and optimal area using Cao's formalization of Baek's proof |

The weighted packing and tiling problems were developed for this project. Publication priority is unestablished. Each study links to the relevant literature or upstream Lean source.

## Install

Use Linux x86-64 with AVX2, Bash, Python 3.11+, curl, xz, and flock. Install [Elan](https://lean-lang.org/install/) for the pinned Lean toolchain. The default graph uses only the Lean toolchain. The prime and sofa studies have separate Lake projects with pinned libraries. The [Rattle kit](https://github.com/rattle-foundation/rattle/releases/tag/v0.1.0-preview.3) is a research preview. The installer checks the archive's SHA-256 and installs into a new directory.

```sh
./tools/install-rattle
export PATH="$HOME/.local/axon-rattle:$PATH"
cargo-rattle prove --no-cache
./axon help
```

The first invocation of `./axon` builds the CLI if needed. Subsequent graph commands run the compiled binary without starting Lean. Verification commands use Lake's incremental build.

## Try it

```sh
./axon roots
./axon tree Egypt
./axon frontier Egypt
./axon closed RangeMillion
./axon closed PairBound
./axon --project studies/primes tree PrimeLate
./axon --project studies/sofa tree Sofa
```

The optional `--project DIR` selects another graph, node directory and Lake project. Use the instructions for [primes](studies/primes) or [sofa](studies/sofa) to download their dependencies before checking their proofs.

## Add a claim

Run these commands in a working copy. A new node with no edges starts its own tree.

```sh
./axon add Reflexive 'Equality is reflexive' '∀ n : Nat, n = n'
./axon frontier Reflexive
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
./tests/studies.sh
./axon sync --check
./axon check
```

The checker and CLI tests use disposable fixtures. The study tests verify the published certificate types, including both directions of the Erdős–Straus reduction. Additional open questions can coexist with completed results.
