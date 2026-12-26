# Divisor residues at small shifts

[FamilyPairs](../Nodes/FamilyPairs.lean) proves six families of the [distinct-denominator conjecture](egypt.md) on the progression $n\equiv1\pmod{24}$, $n\ge23$. Four of the tests restrict entire sets of divisor residues. For example, a counterexample must have **every divisor of $(n+7)/8$ in the classes $0,1,2,4$ modulo 7**. The tests apply to arbitrarily large integers. They do not prove that the remaining cases are empty.

## From divisors to three denominators

Choose a positive shift $h\le n$ such that $x=(n+h)/4$ is integral. Suppose $a>b>0$ divide $nx$ and $a+b=hs$. Then $a<hs\le ns$, and
$$
\frac4n=\frac1x+\frac{a}{nsx}+\frac{b}{nsx}.
$$
The three denominators $x,nsx/a,nsx/b$ are integral and strictly increasing. [FamilySplit](../Nodes/FamilySplit.lean) proves this using [EgyptSplit](../Nodes/EgyptSplit.lean).

At $h=15,19$, [PairCover](../Nodes/FamilyModel.lean) uses the test directly. At the four other shifts write $m=(h+1)/4$, $t=(n+h)/(h+1)$ and $M=nt$. Each $h+1$ divides 24, so $t$ is integral and $nx=mM$. Given $d,e\mid M$ and $i,j\mid m$, compare $id$ and $je$ modulo $h$. If their residues are distinct and opposite, the larger and smaller form a suitable pair. [FamilyCompatible](../Nodes/FamilyCompatible.lean) expresses the obstruction to every such choice.

## The four restrictions

Let $D$ be the set of residues modulo $h$ of all positive divisors of $M$, and $Q$ the set of squares modulo $h$, including zero. For each row a counterexample must have $D\subseteq Q$ or $D$ contained in **one** of the exceptional sets in that row. Zero may be added to each exceptional set. For primes $n>23$ it cannot occur, since $t\equiv n\pmod h$.

| $h$ | $M$ | Available multipliers $i,j$ | Exceptional sets |
| --- | --- | --- | --- |
| 3 | $n(n+3)/4$ | 1 | None |
| 7 | $n(n+7)/8$ | 1, 2 | None |
| 11 | $n(n+11)/12$ | 1, 3 | $\{1,2,6\},\ \{1,2,4\},\ \{1,6,3\}$ |
| 23 | $n(n+23)/24$ | 1, 2, 3, 6 | $\{1,5,14\},\ \{1,5,2\},\ \{1,14,12\}$ |

To see why the last row has three exceptions, compare each divisor with 1. Among the nonsquares only 5 and 14 can occur without producing a pair. Comparing with 5, when present, further limits the nonzero residues to $1,2,5,14$. Comparing with 14 limits them to $1,5,12,14$. Intersect the two lists if both are present. The same argument works modulo 11 using 2 and 6. [FamilyTable](../Nodes/FamilyTable.lean) checks the finite comparisons in Lean. [FamilySparse](../Nodes/FamilySparse.lean) handles the cases and [FamilyRestrictions](../Nodes/FamilyRestrictions.lean) applies them to $n$.

For example, the entire progression $n\equiv577\pmod{696}$ fails the first restriction. Here $29\mid(n+3)/4$ and $29\equiv2\pmod3$. Take $h=3$, $a=29$, $b=1$ and $s=10$.

## Examples and limits

The following numerical examples were checked separately with integer arithmetic. Each prime survives the six-class wheel and the divisor test on $n+4,n+1,4n+1$. The last column gives a divisor $d$ of $M$ whose residue lies outside all allowed sets. The two direct tests use $a,b$ alone.

| $n$ | $n\bmod840$ | $h$ | $x$ | $(a,b)$ | $d\bmod h$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1054321 | 121 | 3 | 263581 | (29, 1) | $29\equiv2$ |
| 1225849 | 289 | 7 | 306464 | (61, 16) | $61\equiv5$ |
| 1102921 | 1 | 11 | 275733 | (30637, 9) | $3308763\equiv7$ |
| 1001401 | 121 | 15 | 250354 | (13, 2) | — |
| 1113961 | 121 | 19 | 278495 | (109, 5) | — |
| 1019209 | 289 | 23 | 254808 | (3539, 72) | $3539\equiv20$ |

The prime $1248241$ escapes these six shifts. [FamilyExtra](../Nodes/FamilyExtra.lean) covers it by a seventh progression. Whenever $n\ge39$ and $113480\mid n+39$, the integer $x=(n+39)/4$ is a multiple of $28370$. Choose $a=2837$ and $b=10$, whose sum is $73\cdot39$. At $1248241$ this gives
$$
(x,y,z)=(312070,10023375230,2843631552751).
$$

Even this enlarged sieve has survivors. The prime $1249921$ escapes these tests but admits $h=31$, $x=312488$, $(a,b)=(88,67)$. Such examples demonstrate the distinction between failing to detect a solution with the chosen shifts and ruling out all solutions.

The argument uses elementary two-unit-fraction splitting. See [Elsholtz and Tao](https://arxiv.org/abs/1107.1010) for background on divisor parametrizations of the Erdős–Straus equation. No claim of historical priority is intended.
