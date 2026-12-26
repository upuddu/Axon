import Nodes.LateWheel

namespace Nodes.LateClass
open Nodes.ModStepRefine

/-- A reduced class congruent to 1 at every small modulus, yet detected
    by a single larger divisor of n+1. -/
def Claim : Prop := ∀ K : Nat, ∃ d r q : Nat, 0 < d ∧ r.Coprime d ∧ 4*K < q ∧
  ∀ n : Nat, 4 < n → n % d = r % d → n % 840 = 1 ∧
    (∀ t, 0 < t → t ≤ 4*K → t ∣ n-1) ∧ hit n q

theorem proof : Nodes.LateWheel.Claim → Claim := by
  intro wheel_spec K
  obtain ⟨pos, small⟩ := wheel_spec (4*K)
  have bound : 4*K ≤ wheel (4*K) := by
    by_cases h : 0 < 4*K
    · exact Nat.le_of_dvd pos (small _ h (Nat.le_refl _))
    omega
  let L := 840 * wheel (4*K)
  let q := L-1
  let r := L*(q-2)+1
  have large : 840 ≤ L := by unfold L; omega
  have later : 4*K < q := by unfold q L; omega
  have mod4 : q % 4 = 3 := by unfold q L; omega
  have plus : q ∣ r+1 := by
    refine ⟨q-1, ?_⟩
    have e₁ : L = (q-2)+3 := by unfold q; omega
    have e₂ : q = (q-2)+2 := by unfold q; omega
    have e₃ : q-1 = (q-2)+1 := by unfold q; omega
    calc
      _ = ((q-2)+3)*(q-2)+1+1 := by unfold r; rw [e₁]
      _ = ((q-2)+2)*((q-2)+1) := by grind
      _ = _ := by rw [←e₂, ←e₃]
  have copL : r.Coprime L := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right r L) (q-2))).mpr
    exact Nat.gcd_dvd_left r L
  have copq : r.Coprime q := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_left r q)).mpr
      (Nat.dvd_trans (Nat.gcd_dvd_right r q) plus)
  refine ⟨L*q, r, q, Nat.mul_pos (by omega) (by omega), copL.mul_right copq, later, ?_⟩
  intro n _ eq
  have reduce : ∀ t : Nat, t ∣ L*q → n % t = r % t := by
    intro t ht
    rw [←Nat.mod_mod_of_dvd n ht, ←Nat.mod_mod_of_dvd r ht, eq]
  have one : n % L = 1 := by
    rw [reduce L (Nat.dvd_mul_right _ _)]
    unfold r
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < L)]
  have base : 840 ∣ L := Nat.dvd_mul_right _ _
  refine ⟨?_, ?_, mod4, Or.inr (Or.inl ?_)⟩
  · rw [←Nat.mod_mod_of_dvd n base, one]
  · intro t ht hle
    have hL : t ∣ L := Nat.dvd_mul_left_of_dvd (small t ht hle) 840
    apply Nat.dvd_trans hL
    have e := Nat.mod_add_div n L
    rw [one] at e
    exact ⟨n/L, by omega⟩
  · apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod n 1, reduce q (Nat.dvd_mul_left _ _), ←Nat.add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp plus

end Nodes.LateClass
