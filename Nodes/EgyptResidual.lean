import Nodes.RangeMillion
import Nodes.ModStepTriple
import Nodes.ModStep47
import Nodes.FamilyPairs
import Nodes.FamilyExtra
import Nodes.EgyptExact
import Nodes.EgyptFrontier

namespace Nodes.EgyptResidual
open Axon.Egypt Nodes.ModStepRefine

/-- Solve the primes in Mordell's six residue classes. -/
def Claim : Prop := ∀ n : Nat, 2 < n → Prime n → Remaining n → Solution n

theorem proof : Nodes.RangeMillion.Claim → Nodes.ModStepTriple.Claim →
    Nodes.ModStep47.Claim → Nodes.FamilyPairs.Claim → Nodes.FamilyExtra.Claim →
    Nodes.EgyptExact.Claim → Nodes.EgyptFrontier.Claim → Claim := by
  intro small triple mod47 pairs extra equiv frontier n hn prime rem
  by_cases finite : n ≤ 1000000
  · exact small n hn finite
  have large : 1000000 < n := by omega
  by_cases first : ∃ q, hit n q
  · have odd : n % 2 = 1 := by unfold Remaining at rem; omega
    exact triple n (by omega) odd first
  by_cases next : PairCover n
  · exact pairs n next
  by_cases r : n % 47 = 30
  · exact mod47 n (by omega) r
  by_cases more : 113480 ∣ n + 39
  · exact extra n (by omega) more
  exact (equiv n hn prime).mpr
    (frontier n large prime rem (fun q test => first ⟨q, test⟩) next r more)

/-- No extra conjecture is being assumed. Every solution of the residual
problem yields the required divisors, using the *necessary* direction. -/
theorem necessary (equiv : Nodes.EgyptExact.Claim) (all : Claim) :
    Nodes.EgyptFrontier.Claim := by
  intro n large prime rem _ _ _ _
  have hn : 2 < n := by omega
  exact (equiv n hn prime).mp (all n hn prime rem)

end Nodes.EgyptResidual
