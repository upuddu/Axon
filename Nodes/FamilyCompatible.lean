import Nodes.FamilyModel
import Nodes.FamilySplit

namespace Nodes.FamilyCompatible
open Axon.Egypt

/-- If n has no solution then every two divisors of M pass the compatibility
test at the indicated shift whenever m*M = n*x. -/
def Claim : Prop := ∀ n h x m M : Nat, ∀ L : List Nat, h ≤ n → n+h = 4*x →
  0 < n → m*M = n*x → (∀ i ∈ L, i ∣ m) → ¬ Solution n →
  ∀ d e : Nat, d ∣ M → e ∣ M → Fits h L (d%h) (e%h)

theorem proof : Nodes.FamilySplit.Claim → Claim := by
  intro split n h x m M L hn hx pos eq scales no d e hd he i hi j hj ne bad
  have da : i*d ∣ n*x := eq ▸ Nat.mul_dvd_mul (scales i hi) hd
  have db : j*e ∣ n*x := eq ▸ Nat.mul_dvd_mul (scales j hj) he
  have pos' := Nat.mul_pos pos (show 0 < x by omega)
  have pa := Nat.pos_of_dvd_of_pos da pos'
  have pb := Nat.pos_of_dvd_of_pos db pos'
  rw [Nat.mul_mod_mod, Nat.mul_mod_mod] at ne
  have sum : h ∣ i*d + j*e := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [Nat.add_mod] at bad ⊢
    rw [Nat.mul_mod_mod, Nat.mul_mod_mod] at bad
    exact bad
  apply no
  rcases Nat.lt_trichotomy (j*e) (i*d) with lt | same | gt
  · exact split n h x _ _ hn hx pb lt da db sum
  · exact False.elim (ne (congrArg (· % h) same.symm))
  · rw [Nat.add_comm] at sum
    exact split n h x _ _ hn hx pa gt db da sum

end Nodes.FamilyCompatible
