import Nodes.EgyptPrimes
import Nodes.EgyptSieve
import Nodes.EgyptResidual

namespace Nodes.Egypt
open Axon.Egypt

/-- Erdős–Straus with distinct denominators, in cleared-denominator form. -/
def Claim : Prop := ∀ n : Nat, 2 < n → Solution n

theorem proof : Nodes.EgyptPrimes.Claim → Nodes.EgyptSieve.Claim →
    Nodes.EgyptResidual.Claim → Claim := by
  intro primes sieve residual
  apply primes
  intro p hp prime
  by_cases remaining : Remaining p
  · exact residual p hp prime remaining
  · exact sieve p hp remaining

/-- Restricting the full target recovers the residual conjecture. -/
theorem restrict (h : Claim) : Nodes.EgyptResidual.Claim :=
  fun p hp _ _ => h p hp

theorem necessary (equiv : Nodes.EgyptExact.Claim) (h : Claim) : Nodes.EgyptFrontier.Claim :=
  Nodes.EgyptResidual.necessary equiv (restrict h)

end Nodes.Egypt
