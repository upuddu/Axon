import Nodes.ModStepOffset

namespace Nodes.ModStep47
open Axon.Egypt

/-- An additional progression from k = 12 and c = 16. -/
def Claim : Prop := ∀ n : Nat, 64 < n → n % 47 = 30 → Solution n

theorem proof : Nodes.ModStepOffset.Claim → Claim := by
  intro offset n hn hr
  apply offset n 12 16 (by decide) (by decide) hn (by decide)
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

end Nodes.ModStep47
