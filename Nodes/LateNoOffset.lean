import Nodes.EgyptDivisor
namespace Nodes.LateNoOffset
open Axon.Egypt

/-- The residue 1 defeats every allowed offset at its own modulus. -/
def Claim : Prop := ∀ n k c : Nat, 4*k-1 ∣ n-1 → ¬ Offset n k c

theorem proof : Nodes.EgyptDivisor.Claim → Claim := by
  rintro divide n k c h ⟨hk, hc, large, square, test⟩
  have product := Nat.dvd_mul_left_of_dvd h k
  have small : 4*k-1 ∣ k+c := by
    apply (Nat.dvd_add_iff_right product).mpr
    rw [← Nat.add_assoc, ← Nat.mul_succ, show (n-1).succ = n by omega]
    exact test
  obtain ⟨x, e⟩ := small
  have rel : 4*k*x = k*1+c+x := by
    rw [Nat.mul_one, e, ← Nat.succ_mul, show (4*k-1).succ = 4*k by omega]
  have hx : 0 < x := by
    by_cases hz : x = 0
    · rw [hz, Nat.mul_zero] at e; omega
    omega
  have d := divide 1 k c x square rel
  simp only [Nat.mul_one] at d rel
  have bound := Nat.le_of_dvd (Nat.mul_pos hk hx) d
  have lo := Nat.le_mul_of_pos_left x hk
  have hi := Nat.le_mul_of_pos_right k hx
  rw [Nat.mul_assoc] at rel
  omega

end Nodes.LateNoOffset
