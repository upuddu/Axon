import Nodes.FamilyRestrictions

namespace Nodes.FamilyPairs
open Axon.Egypt

/-- Solve six shifted divisor families in the 1 modulo 24 progression. -/
def Claim : Prop := ∀ n : Nat, PairCover n → Solution n

theorem proof : Nodes.FamilyRestrictions.Claim → Nodes.FamilySplit.Claim → Claim := by
  rintro restrict split n ⟨hn, h24, failed | pair⟩
  · exact Classical.byContradiction fun no => failed (restrict n hn h24 no)
  · obtain ⟨h, x, a, b, hh, hx, hb, lt, da, db, sum⟩ := pair
    exact split n h x a b (by omega) hx hb lt da db sum

end Nodes.FamilyPairs
