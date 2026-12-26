# Packing around blocked cells

[Rectangular packing](packing.md) has a particularly useful feature. The same number counts the largest packing of cells and the smallest cover by squares. What happens when some cells are forbidden?

| Board | Lean result |
| --- | --- |
| Columns of arbitrary heights | [PackingSkyline](../Nodes/PackingSkyline.lean) computes both optima exactly. |
| Every allowed cell has an allowed cell at the bottom of its horizontal band | [PackingDuality](../Nodes/PackingDuality.lean) proves the same equality, even with holes. |
| Any set of allowed cells | [PackingFactorTwo](../Nodes/PackingFactorTwo.lean) produces a packing and a cover within a factor of two of each other. |
| Five cells on a 5 × 4 board | [PackingGap](../Nodes/PackingGap.lean) proves the maximum packing has two cells but the minimum cover takes three squares. |

Coordinates start at zero. A packing uses allowed cells that differ by at least $k$ in at least one coordinate for each pair, with $k > 0$. A cover uses axis-aligned squares of $k$ consecutive columns and $k$ consecutive rows. Squares can overlap, include forbidden cells, and extend past the board. We specify each square by its lower-left cell. [PackingBoxBound](../Nodes/PackingBoxBound.lean) assigns each packed cell to a square covering it. No two packed cells can share a square, so the packing size is at most the cover size.

## A skyline with seven places

Take column heights $1,5,4,0,2,6,3,1,7$ and spacing $k = 3$. The seven stars give an optimal placement. Each star also starts a covering square that extends right and up. Dots mark other allowed cells.

```text
6                  *
  ──────────────────
5            ·     ·
4    ·       ·     ·
3    * ·     *     *
  ──────────────────
2    · ·     · ·   ·
1    · ·   · · ·   ·
0  * · ·   * · · * ·
   0 1 2 3 4 5 6 7 8
```

Split the board into horizontal bands of height $k$. On the floor of each band, scan allowed columns left to right. Select the first available column and skip the next $k-1$ columns. In this example the three floors contribute 3, 3, and 1 selections.

- [PackingScanSpacing](../Nodes/PackingScanSpacing.lean) and [PackingSkyFit](../Nodes/PackingSkyFit.lean) prove separation within and across bands.
- [PackingScanCover](../Nodes/PackingScanCover.lean) proves that each eligible floor cell lies within $k-1$ columns to the right of a selection. [PackingSkyCover](../Nodes/PackingSkyCover.lean) lifts that interval to cover the cells above it.
- A skyline allows every cell below each permitted cell in its column. The proof needs only the floor cell directly underneath. The [model](../Nodes/PackingSkyModel.lean) gives this weaker condition the name `supported`.

The number of selections equals both optima because the construction attains the packing bound from its own cover. This argument shares [PackingBands](../Nodes/PackingBands.lean) and [PackingCount](../Nodes/PackingCount.lean) with the full rectangle.

## Arbitrary holes

If a band contains an allowed cell above a forbidden floor cell, [fill the vertical segment](../Nodes/PackingProjection.lean) in that column within the band. Record an original allowed cell as a witness. Compute the optimal packing and cover on the enlarged board. All those squares still cover the original board.

Restoring the selected cells to their original heights could bring cells in adjacent bands too close. [Keep whichever parity of bands has more selections](../Nodes/PackingHalf.lean), then restore the retained cells. [PackingParity](../Nodes/PackingParity.lean) proves that the intervening band gives enough clearance. The resulting packing has at least half as many cells as the cover has squares.

Write $P$ and $C$ for the constructed sizes and $P^*$ and $C^*$ for the two optima. The certificates give

$$
P \le P^* \le C^* \le C \le 2P.
$$

This guarantee concerns the [specific algorithm](../Nodes/PackingMaskModel.lean). It can lose a factor of two even on a board of one column with only rows 0 and 2 allowed at $k=2$. Both cells fit together, but retaining just one band parity selects one cell.

### An obstruction to equality

At $k = 3$, allow only the five labelled cells below. The conflicting pairs are exactly the edges of the cycle A–B–C–D–E–A.

```text
3  · · E · ·
2  · · · · ·
1  A · · · D
0  · B · C ·
   0 1 2 3 4
```

A and C fit together. [PackingGapUpper](../Nodes/PackingGapUpper.lean) checks that no three cells fit. The three squares based at $(0,0)$, $(3,0)$, and $(2,3)$ cover the board. [PackingGapLower](../Nodes/PackingGapLower.lean) rules out any two square origins using integer inequalities.

## Run the constructions

After `lake build +Nodes.PackingSkyline +Nodes.PackingGap`, run the following in a Lean file with `lake env lean`.

```lean
import Nodes.PackingSkyline
import Nodes.PackingGap

open Nodes.PackingSkyModel Nodes.PackingMaskModel Nodes.PackingGapModel

def heights (x : Nat) := [1,5,4,0,2,6,3,1,7][x]?.getD 0
#eval anchors 9 7 3 (skyline heights)
#eval score 9 7 3 (skyline heights)  -- 7
#eval placement 5 4 3 five            -- [(0, 1), (3, 0)]
#eval boxes 5 4 3 five                -- [(0, 0), (3, 0), (2, 3)]
#eval placement 1 3 2 (fun p => p.2 != 1)  -- [(0, 0)]
```

## Related work

Adrian Dumitrescu and Minghui Jiang discuss the factor-two bound and the five-cycle in Figure 1 of [*Piercing Translates and Homothets of a Convex Body*](https://arxiv.org/abs/0910.4172) ([journal article](https://doi.org/10.1007/s00453-010-9410-4)). Their Theorem 3(i) gives the stronger bound $2P^*-1$ for nonempty families of translates of a square.

To see the connection for $k > 1$, place a closed square of side $k-1$ at each allowed cell with that cell as its lower-left corner. Two such squares are disjoint exactly when their cells can share a packing. A point common to several such squares can be rounded down in each coordinate, since the endpoints are integers. The rounded point is the upper-right corner of a discrete covering square for those cells. Any negative lower-left coordinate can be moved to zero. This correspondence explains the citation. The Lean files prove the discrete results directly, including the alternating-band construction.
