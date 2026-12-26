import Init
namespace Nodes.EgyptExtract

/-- Recover opposite divisor residues from two distinct unit fractions
h/N = 1/y + 1/z in lowest terms. -/
def Claim : Prop := ∀ h N y z : Nat, 0 < y → y < z → h.Coprime N →
  h*y*z = N*(y+z) →
  ∃ a b : Nat, 0 < b ∧ b < a ∧ a.Coprime b ∧ a ∣ N ∧ b ∣ N ∧ h ∣ a+b

theorem proof : Claim := by
  intro h N y z hy hyz reduced eq
  let g := Nat.gcd z y
  obtain ⟨a, ha⟩ : g ∣ z := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ y := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at hb; omega)
  have bp : 0 < b := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at hb; omega)
  have ba : b < a := Nat.lt_of_mul_lt_mul_left (a := g) (by rwa [←hb, ←ha])
  have cop : a.Coprime b := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [Nat.mul_one, ←Nat.gcd_mul_left, ←ha, ←hb]
  have clearG : h*g*b*a = N*(a+b) := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [ha, hb] at eq
    calc
      _ = h*(g*b)*(g*a) := by grind
      _ = _ := by rw [eq]; grind
  have divA : a ∣ N*(a+b) := clearG ▸ Nat.dvd_mul_left a (h*g*b)
  have divB : b ∣ N*(a+b) := by
    rw [←clearG, Nat.mul_right_comm]
    exact Nat.dvd_mul_left _ _
  have ac : a.Coprime (a+b) := by simpa [Nat.coprime_iff_gcd_eq_one] using cop
  have bc : b.Coprime (a+b) := by simpa [Nat.coprime_iff_gcd_eq_one] using cop.symm
  refine ⟨a, b, bp, ba, cop, ac.dvd_of_dvd_mul_right divA, bc.dvd_of_dvd_mul_right divB, ?_⟩
  apply reduced.dvd_of_dvd_mul_left
  rw [←clearG]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) _
end Nodes.EgyptExtract
