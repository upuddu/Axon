import Nodes.EgyptSieve
import Nodes.EgyptScale
import Nodes.EgyptOffset
import Nodes.RangeWitness

namespace Nodes.RangeMillion
open Axon.Egypt

/-- All inputs through one million, including composite inputs and perfect squares. -/
def Claim : Prop := ∀ n : Nat, 2 < n → n ≤ 1000000 → Solution n

theorem proof : Nodes.EgyptSieve.Claim → Nodes.EgyptScale.Claim →
    Nodes.EgyptOffset.Claim → Nodes.RangeWitness.Claim → Claim := by
  intro sieve scale offset witness n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn limit
    by_cases rem : Remaining n
    · rcases witness n hn limit rem with ⟨f, hf, smaller, divides⟩ | ⟨k, c, ok⟩
      · exact scale f n (by omega) divides (ih f smaller hf (by omega))
      · exact offset n k c ok
    · exact sieve n hn rem

end Nodes.RangeMillion
