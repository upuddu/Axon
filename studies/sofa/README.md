# The moving sofa problem

What is the largest area of a connected, closed shape that can move through a unit-width right-angled hallway? [Jineon Baek's paper](https://arxiv.org/abs/2411.19826) identifies Gerver's shape as optimal. This tree uses [Ruifeng Cao's Lean formalization](https://github.com/RuifengCao/sofa-formal/tree/6abd1d31986fce7dfa7966a142b5ced5a3f5153f) and [technical report](https://doi.org/10.5281/zenodo.23347251). The geometric result is due to the cited work.

The [root](Nodes/Sofa.lean) asks for both a concrete valid motion and equality between the supremum of attainable areas and Gerver's area. It makes no claim that every maximizer is congruent to Gerver's shape.

## Explore the argument

Run these commands from the repository root. The first command only needs Axon. Proof checking downloads Mathlib and builds dozens of geometry modules, so it has its own Lake project and [CI run](https://github.com/upuddu/Axon/actions/workflows/sofa.yml).

```sh
./axon --project studies/sofa tree Sofa
(cd studies/sofa && lake exe cache get)
./axon --project studies/sofa closed Sofa
```

- **Motion.** [SofaCorridor](Nodes/SofaCorridor.lean) inverts each position of the moving hallway. The shape lies in the intersection of those positions. [SofaConnected](Nodes/SofaConnected.lean) uses Cao's connectedness proof. [SofaMotion](Nodes/SofaMotion.lean) assembles the motion and checks both endpoints.
- **A lower bound.** Hammersley's notched family with radius $2/π$ gives a moving shape of area at least $π/2 + 2/π > 2.2$. [SofaBenchmark](Nodes/SofaBenchmark.lean) combines the construction, integration and exact inequality.
- **Reduction to a quarter turn.** Any competitor at least that large admits an angle in $[\arccos(5/11),π/2]$. Enlarge it to a monotone shape and express its area as a convex cap minus its niche. If the angle is smaller than a quarter turn, a balanced maximum cap and a rotation theorem give a quarter-turn competitor of at least the original area. [SofaTurn](Nodes/SofaTurn.lean) handles both cases.
- **Upper bound.** [SofaPeak](Nodes/SofaPeak.lean) applies that same reduction to the benchmark. This gives the area threshold needed to bound a maximizing cap by a quadratic functional. [SofaGerver](Nodes/SofaGerver.lean) imports the comparison with Gerver's area. [SofaUpper](Nodes/SofaUpper.lean) also deals with small competitors by comparing them to the benchmark.

The dependency URL on each node points into the pinned source or the paper. We import the proved definitions in `SofaSubmission.Defs` and the relevant proof modules. We exclude the challenge file with its placeholder theorems. As in the small trees, Axon audits axiom dependencies of the claims, local proofs and composed certificates.
