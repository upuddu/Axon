import Nodes.EgyptModel

namespace Nodes.EgyptDivisor

/-- Clear the second denominator in the offset construction. -/
def Claim : Prop := ∀ n k c x : Nat,
  c ∣ k*k → 4*k*x = k*n+c+x → c ∣ k*n*x

theorem proof : Claim := by
  intro n k c x h eq
  have h₁ : c ∣ k*(4*k*x) := by
    rw [show k*(4*k*x) = k*k*(4*x) by grind]
    exact Nat.dvd_trans h (Nat.dvd_mul_right _ _)
  have h₂ : c ∣ k*(k*n+c) := by
    rw [Nat.mul_add, ←Nat.mul_assoc]
    exact Nat.dvd_add (Nat.dvd_trans h (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_left _ _)
  rw [eq, Nat.mul_add] at h₁
  have h₃ := (Nat.dvd_add_iff_right h₂).mpr h₁
  rw [show k*n*x = k*x*n by grind]
  exact Nat.dvd_trans h₃ (Nat.dvd_mul_right _ _)

end Nodes.EgyptDivisor
