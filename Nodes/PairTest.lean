import Nodes.EgyptPairModel

namespace Nodes.PairTest
open Axon.Egypt

/-- At modulus d the table stores shifts. The only use of the original
input n is to discard shifts that are too large. -/
def matchesAt (n d r : Nat) : Prop :=
  ∃ h a b : Nat, 0 < h ∧ h < n ∧ 0 < b ∧ b < a ∧ a.Coprime b ∧
  h ∣ a+b ∧ d = 4*(a*b) ∧ 4 ∣ r+h ∧ d ∣ r*(r+h)

def Claim : Prop := ∀ n d : Nat, matchesAt n d (n % d) ↔
  ∃ h x a b : Nat, PairAt n h x a b ∧ d = 4*(a*b)

theorem proof : Claim := by
  intro n d
  have move (h : Nat) : d ∣ n%d*(n%d+h) ↔ d ∣ n*(n+h) := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [Nat.mul_mod n, Nat.mul_mod (n%d), Nat.add_mod (n%d), Nat.add_mod n, Nat.mod_mod]
  have four (a b h : Nat) (e : d = 4*(a*b)) : 4 ∣ n%d+h ↔ 4 ∣ n+h := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    rw [e, Nat.add_mod (n % _), Nat.mod_mul_right_mod, Nat.add_mod n]
  constructor
  · rintro ⟨h, a, b, pos, lt, bp, order, co, sum, eq, small, big⟩
    obtain ⟨x, ex⟩ := (four a b h eq).mp small
    have div := (move h).mp big
    rw [eq, ex, Nat.mul_left_comm n] at div
    have both := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) div
    exact ⟨h, x, a, b, ⟨pos, lt, ex, bp, order, co,
      Nat.dvd_trans (Nat.dvd_mul_right _ _) both,
      Nat.dvd_trans (Nat.dvd_mul_left _ _) both, sum⟩, eq⟩
  · rintro ⟨h, x, a, b, ⟨pos, lt, ex, bp, order, co, da, db, sum⟩, eq⟩
    refine ⟨h, a, b, pos, lt, bp, order, co, sum, eq, (four a b h eq).mpr ⟨x, ex⟩, (move h).mpr ?_⟩
    rw [eq, ex, Nat.mul_left_comm n]
    exact Nat.mul_dvd_mul_left _ (co.mul_dvd_of_dvd_of_dvd da db)

end Nodes.PairTest
