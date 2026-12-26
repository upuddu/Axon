import Nodes.EgyptPairModel
namespace Nodes.EgyptLift
open Axon.Egypt

/-- An opposed pair is a certificate for a whole progression. It can
be transported to either side of the starting prime, above the shift. -/
def Claim : Prop := ∀ n h x a b : Nat, PairAt n h x a b →
  0 < 4*(a*b) ∧ 4*(a*b) < 2*n*n ∧
  ∀ m : Nat, h < m → m % (4*(a*b)) = n % (4*(a*b)) →
    ∃ t, PairAt m h t a b

theorem proof : Claim := by
  rintro n h x a b ⟨hp, hl, eq, bp, order, co, da, db, sum⟩
  let d := 4*(a*b)
  have both : a*b ∣ n*x := co.mul_dvd_of_dvd_of_dvd da db
  have pos : 0 < n := by omega
  have dp : 0 < d := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) bp)
  have bound : d < 2*n*n := by
    have le := Nat.le_of_dvd (Nat.mul_pos pos (show 0 < x by omega)) both
    calc
      d ≤ 4*(n*x) := Nat.mul_le_mul_left _ le
      _ = (4*x)*n := by grind
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) pos
  refine ⟨dp, bound, ?_⟩
  intro m hm he
  have add : (m+h)%d = (n+h)%d := by rw [Nat.add_mod, Nat.add_mod n, he]
  have four : 4 ∣ m+h := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mul_right_mod (m+h) 4 (a*b), add,
      Nat.mod_mul_right_mod, eq, Nat.mul_mod_right]
  obtain ⟨t, ht⟩ := four
  have big : d ∣ m*(m+h) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, he, add, ← Nat.mul_mod, eq,
      Nat.mul_left_comm, ← Nat.dvd_iff_mod_eq_zero]
    exact Nat.mul_dvd_mul_left _ both
  rw [ht, Nat.mul_left_comm m] at big
  have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) big
  exact ⟨t, hp, hm, ht, bp, order, co, Nat.dvd_trans (Nat.dvd_mul_right _ _) div,
    Nat.dvd_trans (Nat.dvd_mul_left _ _) div, sum⟩
end Nodes.EgyptLift
