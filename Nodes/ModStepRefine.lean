import Nodes.EgyptModel

namespace Nodes.ModStepRefine

/-- At stage a store one residue modulo a!. -/
def wheel : Nat → Nat
  | 0 => 1
  | a+1 => wheel a * (a+1)

/-- The three-divisor test at a single modulus. -/
def hit (n q : Nat) : Prop :=
  q % 4 = 3 ∧ (q ∣ n + 4 ∨ q ∣ n + 1 ∨ q ∣ 4*n + 1)

/-- Refine the previous test and add the test at the new modulus. -/
def covered : Nat → Nat → Prop
  | 0, _ => False
  | a+1, r => covered a (r % wheel a) ∨ hit (r % (a+1)) (a+1)

private theorem local_test (n q : Nat) : hit (n % q) q ↔ hit n q := by
  unfold hit
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [Nat.add_mod (n%q) 4, Nat.add_mod (n%q) 1, Nat.add_mod (4*(n%q)) 1,
      Nat.add_mod n 4, Nat.add_mod n 1, Nat.add_mod (4*n) 1,
      Nat.mul_mod 4 (n%q), Nat.mul_mod 4 n, Nat.mod_mod]

/-- Exact invariant of the recursive refinement. -/
def Claim : Prop := ∀ a n : Nat, covered a (n % wheel a) ↔
  ∃ q : Nat, q ≤ a ∧ hit n q

theorem proof : Claim := by
  intro a
  induction a with
  | zero =>
    intro n
    simp [covered, hit]
  | succ a ih =>
    intro n
    rw [covered, wheel, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (wheel a) (a+1)),
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left (a+1) (wheel a)), ih, local_test]
    constructor
    · rintro (⟨q, hq, h⟩ | h)
      · exact ⟨q, by omega, h⟩
      · exact ⟨a+1, by omega, h⟩
    · rintro ⟨q, hq, h⟩
      by_cases last : q = a+1
      · exact Or.inr (last ▸ h)
      · exact Or.inl ⟨q, by omega, h⟩

end Nodes.ModStepRefine
