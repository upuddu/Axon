import Nodes.EgyptEven
import Nodes.EgyptThird
import Nodes.EgyptFourth
import Nodes.EgyptFifth
import Nodes.EgyptSeventh
import Nodes.EgyptEighth
import Nodes.EgyptWheel
import Nodes.EgyptSmallFactors

namespace Nodes.EgyptSieve
open Axon.Egypt

/-- Mordell's sieve, retaining distinctness throughout. -/
def Claim : Prop := ∀ n : Nat, 2 < n → ¬ Remaining n → Solution n

theorem proof : Nodes.EgyptEven.Claim → Nodes.EgyptThird.Claim →
    Nodes.EgyptFourth.Claim → Nodes.EgyptFifth.Claim → Nodes.EgyptSeventh.Claim →
    Nodes.EgyptEighth.Claim → Nodes.EgyptWheel.Claim → Nodes.EgyptSmallFactors.Claim → Claim := by
  intro even third fourth fifth seventh eighth wheel factors n hn outside
  by_cases h : n%3 = 0 ∨ n%5 = 0 ∨ n%7 = 0
  · exact factors n (by omega) h
  have h₃₀ : n%3 ≠ 0 := fun h' => h (Or.inl h')
  have h₅₀ : n%5 ≠ 0 := fun h' => h (Or.inr (Or.inl h'))
  have h₇₀ : n%7 ≠ 0 := fun h' => h (Or.inr (Or.inr h'))
  clear h
  by_cases h₂ : n%2 = 0
  · exact even n hn h₂
  by_cases h₄ : n%4 = 3
  · exact fourth n h₄
  by_cases h₈ : n%8 = 5
  · exact eighth n h₈
  have one₈ : n%8 = 1 := by clear outside h₃₀ h₅₀ h₇₀; omega
  clear h₂ h₄ h₈
  by_cases h₃ : n%3 = 2
  · exact third n hn h₃
  have one₃ : n%3 = 1 := by
    clear outside h₅₀ h₇₀
    omega
  clear h₃
  have one₂₄ : n%24 = 1 := by
    have test : ∀ i : Fin 24, i.val % 3 = 1 → i.val % 8 = 1 → i.val = 1 := by decide
    specialize test ⟨_, Nat.mod_lt n (by decide : 0 < 24)⟩
    dsimp only at test
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24), Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24)] at test
    exact test one₃ one₈
  have large : 16 < n := by clear outside one₈ one₃ h₃₀ h₅₀ h₇₀; omega
  by_cases h₅ : n%5 = 2 ∨ n%5 = 3
  · exact fifth n one₈ h₅
  by_cases h₇ : n%7 = 3 ∨ n%7 = 5 ∨ n%7 = 6
  · exact seventh n large h₇
  refine False.elim (outside (wheel n one₂₄ ?_ ?_))
  · clear outside one₂₄ one₈ one₃ h₇ h₃₀ h₇₀
    omega
  · clear outside one₂₄ one₈ one₃ h₅ h₃₀ h₅₀
    omega

end Nodes.EgyptSieve
