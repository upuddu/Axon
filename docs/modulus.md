# Can we induct from modulus $a$ to $a+1$?

**Consecutive moduli alone cannot carry a partial cover forward.** A workable induction keeps the old tests and adds one new test at each stage. This proves [Erdős–Straus with distinct denominators](egypt.md) on infinitely many progressions. A proof for all inputs would also have to show that every relevant integer is eventually covered. Lean checks both a successful step at stage 11 and an example where this specific induction misses a prime forever.

## What carries over?

If “proved modulo $a$” means proved for **every** $n>2$ in **every** residue class modulo $a$, then for any fixed $a>0$ this already implies the conjecture. Just pick the class $n\bmod a$. If it means checking one representative per class, an extra argument is needed to extend a solution along the progression. [Scaling](../Nodes/EgyptScale.lean) extends solutions to multiples, which does not generally justify adding $a$.

Suppose instead that a set $R$ of old residues is known to work. [ModStepTransfer](../Nodes/ModStepTransfer.lean) shows that the old classes alone cover even one entire class $s$ modulo $a+1$ exactly when $R$ contains every residue modulo $a$. This remains true above any cutoff $B$. For each $0\le r<a$ and $0\le s<a+1$, [ModStepCross](../Nodes/ModStepCross.lean) constructs

$$
n=(a+1)r+a(a+1-s)+Ba(a+1).
$$

Then $n\ge B$, $n\equiv r\pmod a$ and $n\equiv s\pmod{a+1}$. Thus every new class meets every old gap. This obstruction concerns simple inclusion of progressions of integers. It leaves room for arithmetic arguments about the members of each intersection.

## A step that works

Use modulus $M_0=1$ and $M_{a+1}=M_a(a+1)$, so $M_a=a!$. A residue modulo $M_{a+1}$ determines both its old residue modulo $M_a$ and its new one modulo $a+1$. For natural numbers $n,q$ define a test $H(n,q)$ by

$$
q\equiv3\pmod4
\quad\text{and}\quad
(q\mid n+4\quad\text{or}\quad q\mid n+1\quad\text{or}\quad q\mid 4n+1).
$$

Start with $C_0$ false everywhere. At stage $a+1$, mark residue $r$ when

$$
C_{a+1}(r)=C_a(r\bmod M_a)\lor H(r\bmod(a+1),a+1).
$$

[ModStepRefine](../Nodes/ModStepRefine.lean) proves by induction that $C_a(n\bmod M_a)$ holds exactly when some $q\le a$ passes $H(n,q)$. [ModStepInduction](../Nodes/ModStepInduction.lean) proves that each marked odd input with $n>4$ has a solution. The factorial describes how the tests fit together. One can just check divisors directly without building a table of factorial size.

### Why these three expressions?

[ModStepOffset](../Nodes/ModStepOffset.lean) gives a progression for every $k,c>0$ with $c\mid k^2$ and $4c<n$. Write $q=4k-1$. If $q\mid n+4c$, then $k(n+4c)=kn+c+qc$ gives $q\mid kn+c$. The [offset construction](../Nodes/EgyptOffset.lean) supplies the strictly increasing denominators

$$
x=(kn+c)/q,\qquad y=kn,\qquad z=knx/c.
$$

[ModStepTriple](../Nodes/ModStepTriple.lean) chooses $c$ in three ways.

* If $q\mid n+4$, take $c=1$.
* If $q\mid n+1$, take $c=k$. Then $4c=q+1<n$ because the even number $n+1$ is at least $2q$.
* If $q\mid4n+1$, its cofactor is also $3$ modulo 4. Use the smaller of the two as $q$, and set $k=(q+1)/4$. The factors differ because $4n+1\equiv5\pmod8$ cannot be an odd square. Their [gap is at least four](../Nodes/ModStepFactors.lean), so $4n+1\ge q(q+4)$ implies $16k^2=(q+1)^2<4n$. Take $c=k^2$. Then $4(n+4c)\equiv4n+1\equiv0\pmod q$, and $q$ is odd.

## What the induction gains and misses

**A successful step.** [ModStepExample](../Nodes/ModStepExample.lean) proves that every $n\equiv1009\pmod{9240}$ lies in the $169\pmod{840}$ class, fails all the tests through stage 10, and succeeds at stage 11. Indeed $11\mid4n+1$. At $n=1009$ the denominators are $276,3027,92828$.

**A permanent gap in these tests.** [ModStepEscape](../Nodes/ModStepEscape.lean) proves that $2521$ is prime, is $1\pmod{840}$, and fails the three tests at every stage. The factorizations explain why.

$$
2525=5^2\cdot101,\qquad 2522=2\cdot13\cdot97,\qquad 10085=5\cdot2017.
$$

No divisor is $3\pmod4$. Yet [ModStep47](../Nodes/ModStep47.lean) solves every $n>64$ congruent to $30\pmod{47}$ by choosing $(k,c)=(12,16)$. For $2521$ this gives $644,30252,1217643$. This example separates the two tasks of adding useful tests and proving eventual coverage. The latter remains open for the full conjecture.

Run the three closed subtrees with

```sh
./axon closed ModStepTransfer
./axon closed ModStepExample
./axon closed ModStepEscape
```

## A stronger induction with a bound for each prime

The three tests are fast but incomplete. Can a different test find **every solution that exists**? The answer is yes at odd primes. This is a way of reformulating the remaining problem precisely.

For an odd prime $p$, [EgyptExact](../Nodes/EgyptExact.lean) proves that a solution exists exactly when we can find $h,x,a,b$ such that

$$
0<h<p,\quad p+h=4x,\quad 0<b<a,\quad \gcd(a,b)=1,\quad
ab\mid px,\quad h\mid a+b.
$$

For sufficiency put $s=(a+b)/h$. The denominators are $x,psx/a,psx/b$. For necessity, [EgyptSmallest](../Nodes/EgyptSmallest.lean) shows $4x<2p$ for the smallest denominator. The equation gives $p<4x$. Set $h=4x-p$. The remaining fraction $h/(px)$ is [in lowest terms](../Nodes/EgyptReduced.lean). Writing the other denominators as $gb,ga$ with $g$ their gcd gives $hgab=px(a+b)$. [Canceling coprime factors](../Nodes/EgyptExtract.lean) gives exactly the conditions above.

Now add one modulus $d$ per stage. For each factorization $d=4ab$ with $a>b>0$ coprime and each positive divisor $h$ of $a+b$, mark a residue $r$ when

$$
4\mid r+h,\qquad d\mid r(r+h).
$$

Keep the shift $h$ with that mark. To use it at $n$, require $h<n$. [PairTest](../Nodes/PairTest.lean) proves that these are exactly the conditions for the pair at $n$. [PairStep](../Nodes/PairStep.lean) carries all earlier tests forward by factorial refinement. This time a successful stage $A$ means precisely that a pair with $4ab\le A$ exists.

**The bound.** At $p$, every such pair satisfies $4ab\le 4px<2p^2$. Therefore [PairBound](../Nodes/PairBound.lean) proves

$$
\text{Solution}(p)\quad\Longleftrightarrow\quad
\text{the pair test succeeds by stage }2p^2-1.
$$

This does not prove that the right side is always true. It tells us exactly what a proof by coverage must show. The theorem concerns finite arithmetic tests. Computing huge factorials is unnecessary.

## Why no single cutoff will do

Fix a stage limit $4K$. [LateClass](../Nodes/LateClass.lean) sets $L=840(4K)!$, $q=L-1$, $d=Lq$ and $r=L(q-2)+1$. Then $r\equiv1\pmod L$ and $r+1=q(q-1)$, so $\gcd(r,d)=1$. Every $n>4$ in the class $r\bmod d$ has all four properties below.

1. For each $t\le 4K$ with $t>0$, $n\equiv1\pmod t$. The [three-divisor tests](../Nodes/LateAvoid.lean) could only see divisors of 2 or 5. Neither has a divisor that is 3 modulo 4.
2. Every [offset](../Nodes/LateNoOffset.lean) with $k\le K$ fails, including choices of $c$ beyond the three tests.
3. No [fixed pair](../Nodes/LateNoPair.lean) with period $4ab\le4K$ works. Otherwise $4ab\mid n(n+h)$ would give $4ab\mid 1+h$, impossible since $0<1+h\le1+a+b\le2a<4ab$.
4. The larger $q$ is 3 modulo 4 and divides $n+1$. The first induction now gives a solution.

[LateBand](../Nodes/LateBand.lean) proves these statements for the entire class. [PrimeLate](../studies/primes/Nodes/PrimeLate.lean) applies Dirichlet's theorem to obtain arbitrarily large **primes** in the class. By the bound above, each prime succeeds later in the second induction too. The order of the quantifiers matters. Every fixed cutoff misses some solvable primes. This leaves open whether every prime eventually succeeds.

## Passing solutions to other primes

The period $4ab$ can itself contain $p$. In that case the progression only reaches multiples of $p$. [EgyptMobile](../Nodes/EgyptMobile.lean) resolves this issue. If the pair, in either order, is $(pu,v)$, then $uv\mid x$. Use $d=4uvh$. For $m\equiv p\pmod d$ above $h$, the new pair $(mu,v)$ satisfies the splitting conditions. Its order is strict because $v\le(m+h)/4<m$. The split works even when the new pair has a common factor.

[EgyptClasses](../Nodes/EgyptClasses.lean) handles both cases, obtaining $0<d<2p^2$ with $\gcd(p,d)=1$. [PrimeSpread](../studies/primes/Nodes/PrimeSpread.lean) shows that the class contains arbitrarily large prime solutions. [PrimeTransfer](../studies/primes/Nodes/PrimeTransfer.lean) also proves the prime-only version of the original obstruction. Every reduced class modulo $a+1$ meets every reduced class modulo $a$ in arbitrarily large primes. A reduced class has residue coprime to its modulus.

```sh
./axon closed PairBound
./axon closed Late
./axon closed EgyptClasses
./axon --project studies/primes tree PrimeLate
```

See the [prime study](../studies/primes/README.md) to check the results that use Dirichlet's theorem. The tests and the proofs here concern this particular family of certificates. Other induction hypotheses may work differently.
