# How many kings fit on a board?

**Sixteen non-attacking kings fit on an 8 × 8 chessboard.** Divide the board into sixteen 2 × 2 blocks. Any two kings in the same block attack each other, and choosing the same corner of each block attains the limit.

[The root theorem](../Nodes/Packing.lean) generalizes this argument to all rectangles of integer width $w$ and height $h$, including empty ones. Require any two occupied cells to differ by at least $k$ in at least one coordinate, where $k$ is a positive integer. The maximum number of occupied cells is

$$
\left\lceil w/k \right\rceil \left\lceil h/k \right\rceil.
$$

At $k = 2$, a 5 × 3 board has three block columns and two block rows. The last column and last row are short, but each still contributes a corner.

```text
K · │ K · │ K
· · │ · · │ ·
────┼─────┼──
K · │ K · │ K
```

## Proof map

The [model](../Nodes/PackingModel.lean) uses zero-based coordinates and a list of occupied cells. The separation rule applies to every pair of entries. With $k > 0$ this excludes repetitions.

Both branches use [PackingGrid](../Nodes/PackingGrid.lean) to enumerate all block indices without repetition and [PackingBands](../Nodes/PackingBands.lean) to handle truncated edges. A block with index $i$ exists along a side of length $d$ precisely when $ik < d$.

- For the **[upper bound](../Nodes/PackingUpper.lean)**, map each occupied cell to the block obtained by dividing both coordinates by $k$ and rounding down. [PackingBlocks](../Nodes/PackingBlocks.lean) proves that separated cells receive different indices. [PackingCount](../Nodes/PackingCount.lean) removes one available index at a time to prove that the number used cannot exceed the number available.
- For the **[construction](../Nodes/PackingLower.lean)**, multiply every block index by $k$ in both coordinates. [PackingCorners](../Nodes/PackingCorners.lean) proves that the resulting cells meet the spacing requirement. The strip criterion puts them inside the board.

The leaf source links identify results from Lean's core library reused in these proofs. For example, [`Nat.add_div_right`](https://github.com/leanprover/lean4/blob/v4.33.1/src/Init/Data/Nat/Div/Basic.lean#L317) shows that adding one full block width increases the quotient by one.

## Run the construction

After building the modules, paste this example into a Lean file in the project. The two branches share the same grid and strip proofs.

```lean
import Nodes.Packing

open Nodes
open Nodes.PackingModel

theorem optimum : Packing.Claim :=
  Packing.proof
    (PackingUpper.proof PackingBlocks.proof PackingBands.proof PackingGrid.proof PackingCount.proof)
    (PackingLower.proof PackingCorners.proof PackingBands.proof PackingGrid.proof)

example : (∀ points, valid 8 8 2 points → points.length ≤ 16) ∧
    (∃ points, valid 8 8 2 points ∧ points.length = 16) := optimum 8 8 2 (by decide)

#eval lattice 5 3 2
-- [(0, 0), (0, 2), (2, 0), (2, 2), (4, 0), (4, 2)]
```

[Continue to irregular boards](packing-masks.md) for a construction that adapts to blocked cells and a five-cell example where the packing and covering numbers differ.
