# Which hole layouts maximize domino tilings?

Take a two-row strip with $n$ intact columns and $2q$ other columns, each missing exactly one cell, where $q ≥ 1$. Choose both the positions and the rows of the holes. Give each vertical domino weight $v$ and each horizontal domino weight $h$, both nonnegative integers. A tiling contributes the product of its domino weights. Add these products over all complete tilings.

[Tile](../Nodes/Tile.lean) proves the **exact maximum** over all such layouts. Put $W(0)=1$, $W(1)=v$ and $W(k+2)=vW(k+1)+h^2W(k)$. Then

$$
M(n,q)=
\begin{cases}
h^q & n=0,\\
h^q\max\{W(n),\ h W(n-1)\} & n\ge 1.
\end{cases}
$$

With unit weights the maximum is the Fibonacci number $F_{n+1}$, independent of the number of hole pairs. Other weights can favor splitting the holes. For $n=q=v=1$ and $h=4$, adjacent same-row holes give weight 4. Putting the holes in opposite rows with the intact column between them gives 16, the optimum.

## How the proof works

1. [The model](../Nodes/TileModel.lean) sums over all four possible horizontal-domino masks at every cut. Exact occupancy of both cells determines whether each transition is valid. Two empty cells force a vertical domino. Empty exterior masks forbid overhang. Each tiling determines its masks uniquely, and valid masks determine every domino. The formal theorem uses this cut representation.
2. [Encoding](../Nodes/TileEncode.lean) and [size preservation](../Nodes/TileSize.lean) justify pairing consecutive holes from left to right on every input. An intact stretch before the first hole contributes $W(k)$. A hole starts a forced zigzag that alternates rows across the intervening intact columns until it meets the next hole. An unmatched hole or a collision kills the entire term. [TileProduct](../Nodes/TileProduct.lean) proves this factorization.
3. [Merging](../Nodes/TileMerge.lean) the free stretches can only increase the sum, since concatenated tilings are allowed on the longer strip. A bridge with at least two intact columns can surrender two to the free stretch without loss, by $h^2W(k) ≤ W(k+2)$. Thus [only two candidates remain](../Nodes/TileEnvelope.lean).
4. [The witnesses](../Nodes/TileLower.lean) place the holes in adjacent same-row pairs followed by the free stretch. For the second candidate, use one opposite-row pair with exactly one intact column between its holes. This works even when a weight is zero.

## Reproduce

Run `./axon closed Tile`. To inspect the three possible outcomes in the small example, evaluate the following Lean file after building the nodes.

```lean
import Nodes.Tile
open Axon.Tile
#eval sweep 1 4 [some false, some false, none] .clear  -- 4
#eval sweep 1 4 [some false, none, some true] .clear   -- 16
#eval sweep 1 4 [some false, none, some false] .clear  -- 0
```

The ordinary Fibonacci count is classical, as recorded in [OEIS A000045](https://oeis.org/A000045). See also Klarner and Pollack on [fixed-width rectangle tilings](https://doi.org/10.1016/0012-365X(80)90098-9). The optimization over weighted puncture layouts was developed for Axon. Priority in the literature is unestablished.
