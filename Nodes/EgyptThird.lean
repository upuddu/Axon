import Nodes.EgyptOffset

namespace Nodes.EgyptThird
open Axon.Egypt

def Claim : Prop := ∀ n, 2 < n → n % 3 = 2 → Solution n

theorem proof : Nodes.EgyptOffset.Claim → Claim := by
  intro offset n hn h
  apply offset n 1 1
  exact ⟨by decide, by decide, by omega, by decide, Nat.dvd_iff_mod_eq_zero.mpr (by omega)⟩

end Nodes.EgyptThird
