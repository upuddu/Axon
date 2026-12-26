import Nodes.EgyptPairModel
import Nodes.FamilyModel
import Nodes.ModStepRefine

namespace Nodes.EgyptFrontier
open Axon.Egypt Nodes.ModStepRefine

/-- Open. Find a shift and coprime opposed divisors for every prime
left after the finite check and the infinite families proved here.
The shift need not belong to any of the small families. -/
def Claim : Prop := ∀ n : Nat, 1000000 < n → Prime n → Remaining n →
  (∀ q : Nat, ¬ hit n q) → ¬ PairCover n → n % 47 ≠ 30 →
  ¬ (113480 ∣ n + 39) → HasPair n

end Nodes.EgyptFrontier
