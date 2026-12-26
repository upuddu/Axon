# Erdős–Straus with distinct denominators

The [root](../Nodes/Egypt.lean) asks whether every integer $n>2$ admits three positive integers $x<y<z$ satisfying

$$
\frac{4}{n}=\frac{1}{x}+\frac{1}{y}+\frac{1}{z}.
$$

[The Lean model](../Nodes/EgyptModel.lean) uses the natural-number identity $4xyz=n(xy+xz+yz)$ with the stated strict inequalities. Clearing denominators is valid because all four numbers are positive. This matches the distinct-denominator convention in [Erdős problem 242](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/242.lean#L39-L47). The external file supplies the problem statement only.

**The general conjecture is open.** Lean verified the entire interval $3 \le n \le 1{,}000{,}000$ and reduced the infinite problem to [one open statement](../Nodes/EgyptFrontier.lean). The [certificate test](../tests/studies.sh) checks both directions of this reduction.

```mermaid
flowchart TD
    E["Erdős–Straus · conditional"] --> P["Reduction to odd primes"]
    E --> S["Six classes modulo 840"]
    E --> R["Primes in those classes · conditional"]
    R --> F["All inputs through one million"]
    R --> D["Three divisor tests and the class 30 mod 47"]
    R --> H["Six small shifts and the shift 39 family"]
    R --> C["Solution iff coprime divisor pair"]
    R --> O["Open · find a pair for each remaining prime"]
    F --> S
    classDef unresolved fill:#fff3dc,stroke:#b56300,color:#572e00
    classDef done fill:#e6f7ee,stroke:#21865a,color:#08422a
    class E,R,O unresolved
    class P,S,F,D,H,C done
```

### What is left to prove?

Take any prime $p>1{,}000{,}000$ in the six classes below. Exclude inputs handled by the [three divisor tests and modulus 47](modulus.md) or the [small-shift families](families.md). Find a shift $0<h<p$ with $p+h=4x$ and coprime integers $a>b>0$ such that $ab\mid px$ and $h\mid a+b$. [EgyptExact](../Nodes/EgyptExact.lean) proves that a solution at an odd prime always gives such a pair and conversely.

For example, $p=1{,}249{,}921$ survives these filters. Take $h=31$, $x=312488$, $a=88$, $b=67$. Since $a+b=5h$, the denominators are $312488,22192347355,29148157720$. The same pair solves **every** $n>31$ congruent to $23553$ modulo $23584$. The [test suite](../tests/studies.sh) checks that whole progression.

- [Finite proof through one million](range.md) explains how Lean checks a bitmap of arithmetic progressions.
- [Can we induct from modulus a to a + 1?](modulus.md) gives the transfer obstruction, two refinements, and the precise per-prime bound.
- [Prime progressions](../studies/primes) strengthens the conclusions using Mathlib's proof of Dirichlet's theorem.

```sh
./axon closed RangeMillion
./axon closed PairBound
./axon tree Egypt
./axon frontier Egypt
```

## From local witnesses to the sieve

Two reusable lemmas build distinct denominators. In [EgyptOffset](../Nodes/EgyptOffset.lean) choose positive $k,c$ with $4c<n$, $c\mid k^2$ and $(4k-1)\mid(kn+c)$. Set

$$
x=\frac{kn+c}{4k-1},\quad y=kn,\quad z=\frac{knx}{c}.
$$

The [divisibility lemma](../Nodes/EgyptDivisor.lean) proves that $z$ is integral. Indeed, $kx=4k^2x-k^2n-kc$ is divisible by $c$. The bound on $c$ ensures $x>c$ and therefore $z>y$.

In [EgyptSplit](../Nodes/EgyptSplit.lean), choose a scale $s>0$ and write $s(4x-n)=a+b$ with $0<b<a<ns$. If both $a$ and $b$ divide $nsx$, then $y=nsx/a$ and $z=nsx/b$ complete the expansion. The scale allows short formulas even when $a$ does not divide $nx$.

| Branch | Construction |
| --- | --- |
| [Even](../Nodes/EgyptEven.lean), $n=2m$ | Take $m,m+1,m(m+1)$. |
| [3 modulo 4](../Nodes/EgyptFourth.lean) | Put $x=(n+1)/4$. Split the residual $1/(nx)$ into $1/(nx+1)$ and $1/(nx(nx+1))$. |
| [5 modulo 8](../Nodes/EgyptEighth.lean) | Use Split with $x=(n+3)/4$ and $(s,a,b)=(1,2,1)$. |
| [2 modulo 3](../Nodes/EgyptThird.lean) | Use Offset with $(k,c)=(1,1)$. |
| [2 or 3 modulo 5](../Nodes/EgyptFifth.lean), $n\equiv1\pmod8$ | For residue 2 use $x=(n+3)/4$ and $(2,5,1)$. For residue 3 use $x=(n+7)/4$ and $(1,5,2)$. |
| [3, 5 or 6 modulo 7](../Nodes/EgyptSeventh.lean), $n>16$ | Use $k=2$ and $c=1,4,2$, respectively. |
| [Multiples of 3, 5 or 7](../Nodes/EgyptSmallFactors.lean) | [Scale](../Nodes/EgyptScale.lean) the three denominators of the small factor by the cofactor. |

After the first four branches and the small factors, a survivor must be $1$ modulo 24, hence at least 25. This justifies the size restriction for modulus 7. The remaining branches leave residues $1,4$ modulo 5 and $1,2,4$ modulo 7. [EgyptWheel](../Nodes/EgyptWheel.lean) uses Lean's kernel to check the 35 candidates of the form $24i+1$ in a period of length 840. The survivors are

$$
1,121,169,289,361,529\pmod {840}.
$$

These classes are the starting point for [EgyptResidual](../Nodes/EgyptResidual.lean). A surviving residue does not mean that a particular integer lacks a solution. For instance, $1009$ is $169$ modulo 840 and Offset with $(k,c)=(3,9)$ gives $(276,3027,92828)$.

## Sources and scope

The six-class reduction is classical, due to L. J. Mordell, *Diophantine Equations* (1969), p. 288. See [the corresponding formal statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/242.lean#L61-L70) and [Elsholtz and Tao](https://arxiv.org/abs/1107.1010) for background on solution counts and congruence methods. The proofs here were written directly in Lean using its standard arithmetic tactics. This formalization makes no claim of priority for the number theory.
