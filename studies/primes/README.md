# Erdős–Straus on prime progressions

This project asks what changes when the [modulus induction](../../docs/modulus.md) is restricted to odd primes. It links the elementary Lean files from the default project and adds one library result, [Dirichlet's theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/PrimesInAP.lean#L460-L465). [Dirichlet.lean](Nodes/Dirichlet.lean) translates Mathlib's primality and congruence notation into the same predicates used by the elementary proofs.

| Root | Conclusion |
| --- | --- |
| [PrimeTransfer](Nodes/PrimeTransfer.lean) | Every reduced residue class modulo $a+1$ meets every reduced class modulo $a$ in arbitrarily large primes. Coverage from the old classes alone requires every old reduced class. |
| [PrimeLate](Nodes/PrimeLate.lean) | For any fixed stage, arbitrarily large primes fail both tests through that stage and pass both later. |
| [PrimeSpread](Nodes/PrimeSpread.lean) | A solution at $p$ extends to a reduced progression of modulus below $2p^2$ with arbitrarily large prime solutions. |

The full conjecture remains open. Run these commands from the repository root. The first command only needs Axon. Proof checking downloads Mathlib artifacts.

```sh
./axon --project studies/primes tree PrimeLate
(cd studies/primes && lake exe cache get Mathlib.NumberTheory.LSeries.PrimesInAP)
./axon --project studies/primes sync --check
./axon --project studies/primes closed
```
