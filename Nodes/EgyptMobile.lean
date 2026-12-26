import Nodes.EgyptPairModel
import Nodes.FamilySplit

namespace Nodes.EgyptMobile
open Axon.Egypt

/-- Transport the pair (p*a,b) by replacing its first factor p with m.
The period enforces both integrality of the shifted quotient and opposition. -/
def Claim : Prop := ∀ p h x a b : Nat, 0 < h → h < p → p+h = 4*x →
  0 < a → 0 < b → a*b ∣ x → h ∣ p*a+b →
  ∀ m : Nat, h < m → m % (4*(a*b)*h) = p % (4*(a*b)*h) → Solution m

theorem proof : Nodes.FamilySplit.Claim → Claim := by
  intro split p h x a b _ _ hx ha hb ab sum m hm he
  let d := 4*(a*b)
  have ed : m%d = p%d := by
    rw [← Nat.mod_mul_right_mod m d h, ← Nat.mod_mul_right_mod p d h]
    exact congrArg (· % d) he
  have eh : m%h = p%h := by
    rw [← Nat.mod_mul_left_mod m d h, ← Nat.mod_mul_left_mod p d h]
    exact congrArg (· % h) he
  have div : d ∣ m+h := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ed, ← Nat.add_mod, hx,
      ← Nat.dvd_iff_mod_eq_zero]
    exact Nat.mul_dvd_mul_left _ ab
  obtain ⟨k, hk⟩ := div
  let t := a*b*k
  have ht : m+h = 4*t := by rw [hk]; exact Nat.mul_assoc 4 (a*b) k
  have at' : a ∣ t := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right a b) k
  have bt : b ∣ t := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left b a) k
  have order : b < m*a := by
    have := Nat.le_of_dvd (show 0 < t by omega) bt
    exact Nat.lt_of_lt_of_le (by omega : b < m) (Nat.le_mul_of_pos_right m ha)
  apply split m h t (m*a) b (Nat.le_of_lt hm) ht hb order
  · exact Nat.mul_dvd_mul_left m at'
  · exact Nat.dvd_mul_left_of_dvd bt m
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, eh, ← Nat.mul_mod,
      ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]
    exact sum

end Nodes.EgyptMobile
