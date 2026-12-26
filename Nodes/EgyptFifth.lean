import Nodes.EgyptSplit

namespace Nodes.EgyptFifth
open Axon.Egypt

def Claim : Prop := ∀ n, n % 8 = 1 → (n % 5 = 2 ∨ n % 5 = 3) → Solution n

theorem proof : Nodes.EgyptSplit.Claim → Claim := by
  intro split n h₈ h₅
  rcases h₅ with h | h
  · -- n = 20*t-3. Scale the pair of residual fractions by two.
    let t := n/20 + 1
    have ht : n+3 = 20*t := by unfold t; omega
    apply split n (5*t) 2 5 1
    exact ⟨by decide, by decide, by omega, by omega, ⟨2*n*t, by grind⟩, Nat.one_dvd _⟩
  · -- n = 40*t-7. The numerator 7 splits as 5 + 2.
    let t := n/40 + 1
    have ht : n+7 = 40*t := by unfold t; omega
    apply split n (10*t) 1 5 2
    exact ⟨by decide, by decide, by omega, by omega, ⟨2*n*t, by grind⟩, ⟨5*n*t, by grind⟩⟩

end Nodes.EgyptFifth
