import Nodes.ModStepRefine
import Nodes.ModStep47

namespace Nodes.ModStepEscape
open Axon.Egypt Nodes.ModStepRefine

/-- Check both divisors in each pair by testing only the smaller one. -/
private theorem check_pairs (m : Nat) (P : Nat → Prop) (hm : 0 < m) (bound : m < 101*101)
    (test : ∀ i : Fin 101, i.val ∣ m → P i.val ∧ P (m / i.val)) :
    ∀ q : Nat, q ∣ m → P q := by
  rintro q ⟨r, hr⟩
  by_cases small : q < 101
  · exact (test ⟨q, small⟩ ⟨r, hr⟩).1
  have sm : r < 101 := by
    by_cases h : r < 101
    · exact h
    have le := Nat.mul_le_mul (show 101 ≤ q by omega) (show 101 ≤ r by omega)
    omega
  have pr : 0 < r := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq, Nat.mul_zero] at hr
    omega
  have t : P (m/r) := (test ⟨r, sm⟩ ⟨q, hr.trans (Nat.mul_comm _ _)⟩).2
  rwa [Nat.div_eq_of_eq_mul_left pr hr] at t

/-- This prime survives every stage. Another offset covers its entire
    progression above 64, including the prime itself. -/
def Claim : Prop := Prime 2521 ∧ Remaining 2521 ∧
  (∀ a : Nat, ¬ covered a (2521 % wheel a)) ∧
  Solution 2521 ∧ (∀ n : Nat, 64 < n → n % 47 = 30 → Solution n)

set_option maxHeartbeats 600000 in
theorem proof : Nodes.ModStepRefine.Claim → Nodes.ModStep47.Claim → Claim := by
  intro refine_table family
  refine ⟨⟨by decide, ?_⟩, by unfold Remaining; decide, ?_, family 2521 (by decide) (by decide), family⟩
  · exact check_pairs 2521 (fun q => q = 1 ∨ q = 2521) (by decide) (by decide) (by decide)
  · intro a h
    obtain ⟨q, _, hq, hd | hd | hd⟩ := (refine_table a 2521).mp h
    · exact check_pairs 2525 (fun t => t%4 ≠ 3) (by decide) (by decide) (by decide) q hd hq
    · exact check_pairs 2522 (fun t => t%4 ≠ 3) (by decide) (by decide) (by decide) q hd hq
    · exact check_pairs 10085 (fun t => t%4 ≠ 3) (by decide) (by decide) (by decide) q hd hq

end Nodes.ModStepEscape
