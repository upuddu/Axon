import Nodes.EgyptOffset

namespace Nodes.EgyptSeventh
open Axon.Egypt

def Claim : Prop := ∀ n, 16 < n → (n%7 = 3 ∨ n%7 = 5 ∨ n%7 = 6) → Solution n

theorem proof : Nodes.EgyptOffset.Claim → Claim := by
  intro offset n hn h₇
  rcases h₇ with h | h | h
  · apply offset n 2 1
    exact ⟨by decide, by decide, by omega, by decide, Nat.dvd_iff_mod_eq_zero.mpr (by omega)⟩
  · apply offset n 2 4
    exact ⟨by decide, by decide, by omega, by decide, Nat.dvd_iff_mod_eq_zero.mpr (by omega)⟩
  · apply offset n 2 2
    exact ⟨by decide, by decide, by omega, by decide, Nat.dvd_iff_mod_eq_zero.mpr (by omega)⟩

end Nodes.EgyptSeventh
