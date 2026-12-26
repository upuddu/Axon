import Nodes.EgyptSplit

namespace Nodes.EgyptEighth
open Axon.Egypt

def Claim : Prop := ∀ n, n % 8 = 5 → Solution n

theorem proof : Nodes.EgyptSplit.Claim → Claim := by
  intro split n h
  let t := n/8 + 1
  have ht : n+3 = 8*t := by unfold t; omega
  apply split n (2*t) 1 2 1
  exact ⟨by decide, by decide, by omega, by omega, ⟨n*t, by grind⟩, Nat.one_dvd _⟩

end Nodes.EgyptEighth
