/-! Arithmetic vocabulary for the distinct-denominator Erdős–Straus problem. -/
namespace Axon.Egypt

/-- Clear the positive denominator n*x*y*z in 4/n = 1/x + 1/y + 1/z. -/
def Solution (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ x < y ∧ y < z ∧ 4*x*y*z = n*(x*y + x*z + y*z)

/-- Elementary primality, using only the Lean standard library. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- After reserving 1/(k*n), test whether a small offset c splits the remainder. -/
def Offset (n k c : Nat) : Prop :=
  0 < k ∧ 0 < c ∧ 4*c < n ∧ c ∣ k*k ∧ 4*k-1 ∣ k*n+c

/-- Take 1/x first, then split the numerator s*(4*x-n) into a+b. -/
def Split (n x s a b : Nat) : Prop :=
  0 < b ∧ b < a ∧ a < n*s ∧ n*s+a+b = 4*x*s ∧ a ∣ n*s*x ∧ b ∣ n*s*x

/-- The six square units on Mordell's wheel. -/
def Remaining (n : Nat) : Prop :=
  n%840 = 1 ∨ n%840 = 121 ∨ n%840 = 169 ∨ n%840 = 289 ∨ n%840 = 361 ∨ n%840 = 529

end Axon.Egypt
