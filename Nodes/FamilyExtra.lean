import Nodes.FamilySplit

namespace Nodes.FamilyExtra
open Axon.Egypt

/-- At shift 39, use the pair 2837 + 10 = 73 * 39.
This solves the whole progression containing 1248241. -/
def Claim : Prop := ∀ n : Nat, 39 ≤ n → 113480 ∣ n+39 → Solution n

theorem proof : Nodes.FamilySplit.Claim → Claim := by
  rintro split n hn ⟨t, ht⟩
  apply split n 39 (28370*t) 2837 10 hn (by omega) (by decide) (by decide)
  · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (by decide : 2837 ∣ 28370) t) n
  · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (by decide : 10 ∣ 28370) t) n
  · decide

end Nodes.FamilyExtra
