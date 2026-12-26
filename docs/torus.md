# The cheapest full packing on a periodic board

Take a $wk\times hk$ grid with opposite edges identified. Divide it into $w\times h$ blocks of $k\times k$ cells. Choose one cell in every block. The separation rule from [rectangular packing](packing.md) applies across seams too. In the repeated grid any two choices in distinct blocks must differ by at least $k$ in one coordinate. Assume $w,h,k>0$.

Let $P(i,j,a,b)$ be an arbitrary nonnegative integer cost for using the cell at offset $(a,b)$ in block $(i,j)$. [Torus](../Nodes/Torus.lean) proves that the following minimum is attainable and bounds the cost of **every** full packing from below.

$$
\min\left\{
\min_a\sum_i\min_b\sum_j P(i,j,a,b),\quad
\min_b\sum_j\min_a\sum_i P(i,j,a,b)
\right\}.
$$

Offsets range from 0 to $k-1$. The first expression fixes one horizontal offset for the whole grid and chooses a vertical offset independently for each column. The second swaps rows and columns. The formula evaluates $2whk^2$ site costs.

## Why these two choices suffice

1. **Look along a row.** The vertical distance between choices in adjacent blocks is less than $k$. Their horizontal offsets must therefore be nondecreasing. [Periodicity](../Nodes/TorusPeriod.lean) forces equality around the cycle. [TorusLines](../Nodes/TorusLines.lean) proves that horizontal offsets depend only on the row, vertical ones only on the column.
2. **Look across a diagonal.** If the row offsets vary, a step to the next row must decrease somewhere. The same applies to the column offsets. If both decrease, the two diagonally opposite choices at that crossing are closer than $k$ on both axes. [TorusRigid](../Nodes/TorusRigid.lean) therefore forces one offset to be constant everywhere.
3. **Choose the cheapest strips.** With a common horizontal offset, [every combination of column shifts works](../Nodes/TorusBuild.lean). [TorusStrips](../Nodes/TorusStrips.lean) constructs the minimum. [Transposition](../Nodes/TorusTranspose.lean) gives the other orientation.

The [model](../Nodes/TorusModel.lean) uses periodic functions on nonnegative block indices. Repetition checks the wraparound collisions without any special convention for a one-block side. The theorem assumes full occupancy and does not optimize the choice of empty blocks.

## A four-block example

Take $w=h=k=2$. In block $(i,j)$, the preferred offset is $(j,i)$. The four preferences are individually legal but jointly impossible. At least one coordinate must be constant, so at most two preferences can hold. The formula charges exactly two changes.

```lean
import Nodes.Torus
open Axon.Torus

def price : Cost := fun i j a b => if a == j && b == i then 0 else 1

#eval optimum 2 2 2 price  -- 2
example : optimum 2 2 2 price = 2 := by decide
```

Run `./axon closed Torus`. The weighted optimization and proof were developed for this project. Related background includes [packing on products of cycles](https://doi.org/10.1016/j.disc.2012.09.008) and [rigidity in cube tilings](https://doi.org/10.1007/s00454-007-9005-2). Priority for this formulation has not been established.
