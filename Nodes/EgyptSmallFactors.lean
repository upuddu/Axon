import Nodes.EgyptScale
import Nodes.EgyptFourth
import Nodes.EgyptEighth

namespace Nodes.EgyptSmallFactors
open Axon.Egypt

def Claim : Prop := ∀ n : Nat, 0 < n → (n%3 = 0 ∨ n%5 = 0 ∨ n%7 = 0) → Solution n

theorem proof : Nodes.EgyptScale.Claim → Nodes.EgyptFourth.Claim →
    Nodes.EgyptEighth.Claim → Claim := by
  intro scale fourth eighth n hn h
  rcases h with h | h | h
  · exact scale 3 n hn (Nat.dvd_iff_mod_eq_zero.mpr h) (fourth 3 (by decide))
  · exact scale 5 n hn (Nat.dvd_iff_mod_eq_zero.mpr h) (eighth 5 (by decide))
  · exact scale 7 n hn (Nat.dvd_iff_mod_eq_zero.mpr h) (fourth 7 (by decide))

end Nodes.EgyptSmallFactors
