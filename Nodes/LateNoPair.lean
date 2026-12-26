import Nodes.EgyptPairModel

namespace Nodes.LateNoPair

/-- A fixed pair cannot work in residue 1 modulo its period 4ab. -/
def Claim : Prop := ∀ n h x a b : Nat, 4*(a*b) ∣ n-1 → ¬ Axon.Egypt.PairAt n h x a b

theorem proof : Claim := by
  rintro n h x a b step ⟨_, hn, eq, hb, lt, co, da, db, sum⟩
  have both : a*b ∣ n*x := co.mul_dvd_of_dvd_of_dvd da db
  have shifted : 4*(a*b) ∣ n+h := by
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd step (n+h))).mpr
    rw [← Nat.succ_mul, show (n-1).succ = n by omega, eq, Nat.mul_left_comm n 4 x]
    exact Nat.mul_dvd_mul_left _ both
  have small : 4*(a*b) ∣ h+1 := by
    apply (Nat.dvd_add_iff_right step).mpr
    rwa [show n-1+(h+1) = n+h by omega]
  have lower := Nat.le_of_dvd (by omega : 0 < h+1) small
  have upper := Nat.le_of_dvd (by omega : 0 < a+b) sum
  have := Nat.le_mul_of_pos_right a hb
  omega

end Nodes.LateNoPair
