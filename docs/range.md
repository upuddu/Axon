# A finite Erdős–Straus proof through one million

[RangeMillion](../Nodes/RangeMillion.lean) proves that for every natural number $3\le n\le 1{,}000{,}000$ there are positive integers $x<y<z$ with $4xyz=n(xy+xz+yz)$. The upper endpoint is included. This finite theorem leaves the [unbounded problem](egypt.md) open.

```sh
lake build +Nodes.RangeMillion
./axon closed RangeMillion
```

## Encoding the remaining inputs

[EgyptSieve](../Nodes/EgyptSieve.lean) handles all inputs outside six classes modulo 840. Each remaining input has the form $n=24i+1$. Its index satisfies $i<41667$ and

$$
i\bmod 35\in\{0,5,7,12,15,22\}.
$$

[RangeModel](../Nodes/RangeModel.lean) uses bit $i$ of a natural number to represent index $i$. For a width $w$, a positive step $d$ and a start $a$, the mask

$$
2^a\frac{2^{d(\lfloor w/d\rfloor+1)}-1}{2^d-1}
$$

has ones at positions $a,a+d,a+2d,\ldots$ within the first $w$ bits. [RangeProgression](../Nodes/RangeProgression.lean) proves this equivalence by expanding a geometric series in base $2^d$. Taking the bitwise union of the six progressions above and keeping the low 41,667 bits gives the target mask.

## Two ways to cover a bit

**Factors.** For $f=6j\pm1$ with $1\le j\le167$, check $f>2$ and $f^2\equiv1\pmod{24}$. The progression starting at $\lfloor f^2/24\rfloor$ with step $f$ marks inputs $n=f^2+24ft$. Every such $n$ has proper divisor $f$. Strong induction gives a solution at $f$, and [EgyptScale](../Nodes/EgyptScale.lean) multiplies the denominators by $n/f$.

**Offsets.** For $1\le k\le84$, enumerate the divisors $c$ of $k^2$ in complementary pairs. An index $i$ works for [EgyptOffset](../Nodes/EgyptOffset.lean) if $4c<24i+1$ and

$$
k(24i+1)+c\equiv0\pmod{4k-1}.
$$

To find a progression, multiply by 4 and put $m=4k-1$, $g=\gcd(24,m)$ and $d=m/g$. Here $g$ is 1 or 3. If $g$ divides $4c+1$, solve $(24/g)i\equiv-(4c+1)/g\pmod d$. Since $d^2\equiv1\pmod{24/g}$, a starting residue is

$$
i\equiv\frac{4c+1}{g}\frac{d^2-1}{24/g}\pmod d.
$$

The search rounds that residue up by multiples of $d$ until the size condition holds. The proof checks the first term directly, together with $m\mid24d$, so it can accept a valid progression independently of how the start was found. For example, $n=954409$ has index $39767=237+335\cdot118$. The pair $(k,c)=(84,504)$ gives denominators $(239316,80170356,38067557374)$.

## Kernel check

The coverage mask is the union of both families and bit zero, which represents the excluded input $n=1$. [RangeCover](../Nodes/RangeCover.lean) proves `target &&& covered = target` by kernel reduction with `decide +kernel`. [RangeWitness](../Nodes/RangeWitness.lean) uses this equality and the bit interpretation to obtain a proper divisor or a valid offset at every required index. The calculation uses no external witness table.
