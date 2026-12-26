import Nodes.EgyptModel

namespace Nodes.EgyptSmallest
open Axon.Egypt

/-- At a prime input the smallest of three distinct denominators is below n/2. -/
def Claim : Prop := ∀ n x y z : Nat, 2 < n → Prime n → 0 < x → x < y → y < z →
  4*x*y*z = n*(x*y + x*z + y*z) → 2*x < n

private theorem coprime {n t : Nat} (prime : Prime n) (ht : 0 < t) (h : t < n) :
    n.Coprime t := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases prime.2 _ (Nat.gcd_dvd_left n t) with e | e
  · exact e
  · have d := Nat.gcd_dvd_right n t
    rw [e] at d
    exact False.elim (Nat.not_dvd_of_pos_of_lt ht h d)

theorem proof : Claim := by
  intro n x y z hn prime hx hxy hyz eq
  by_cases small : 2*x < n
  · exact small
  have two := coprime prime (by decide : 0 < 2) hn
  have odd : n % 2 ≠ 0 := by
    intro h
    exact (prime.2 2 (Nat.dvd_iff_mod_eq_zero.mpr h)).elim (by omega) (by omega)
  have nx : n+1 ≤ 2*x := by omega
  have hy : 0 < y := by omega
  have hz : 0 < z := by omega
  -- If y ≥ n, the three terms sum to strictly less than 4/n.
  have yn : y < n := by
    apply Classical.byContradiction
    intro h
    have a := Nat.mul_lt_mul_of_pos_right (show n < z by omega) (Nat.mul_pos hx hy)
    have b := Nat.mul_le_mul_right (x*z) (show n ≤ y by omega)
    have c := Nat.mul_le_mul_right (y*z) (show n ≤ 2*x by omega)
    grind
  have xy : n.Coprime (x*y) :=
    (coprime prime hx (by omega)).mul_right (coprime prime hy yn)
  have dz : n ∣ z := by
    have four : n.Coprime 4 := two.mul_right two
    apply (four.mul_right xy).dvd_of_dvd_mul_left
    rw [←Nat.mul_assoc 4 x y, eq]
    exact Nat.dvd_mul_right _ _
  -- Write z = n*k, cancel n, then reduce modulo n and cancel x*y.
  obtain ⟨k, rfl⟩ := dz
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e, Nat.mul_zero] at hz
    omega
  have rel : 4*k*(x*y) = x*y + n*(k*(x+y)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    calc
      _ = 4*x*y*(n*k) := by grind
      _ = _ := by rw [eq]; grind
  have dk : n ∣ 4*k-1 := by
    apply xy.dvd_of_dvd_mul_right
    suffices (4*k-1)*(x*y) = n*(k*(x+y)) from ⟨_, this⟩
    apply Nat.add_left_cancel (n := x*y)
    calc
      _ = (4*k-1+1)*(x*y) := by grind
      _ = _ := by rw [show 4*k-1+1 = 4*k by omega, rel]
  have nk : n+1 ≤ 4*k := by
    have := Nat.le_of_dvd (show 0 < 4*k-1 by omega) dk
    omega
  -- The first two terms total strictly less than 4/(n+1).
  have first : (n+1)*(x+y) < 4*(x*y) := by
    have a := Nat.mul_lt_mul_of_pos_right (show n+1 < 2*y by omega) hx
    have b := Nat.mul_le_mul_right y nx
    grind
  have impossible : (n+1)*(x*y + n*(k*(x+y))) < (n+1)*(4*k*(x*y)) := by
    calc
      _ = (n+1)*(x*y) + n*k*((n+1)*(x+y)) := by grind
      _ < 4*k*(x*y) + n*k*(4*(x*y)) := Nat.add_lt_add_of_le_of_lt
        (Nat.mul_le_mul_right _ nk) (Nat.mul_lt_mul_of_pos_left first hz)
      _ = _ := by grind
  rw [rel] at impossible
  exact False.elim (Nat.lt_irrefl _ impossible)

end Nodes.EgyptSmallest
