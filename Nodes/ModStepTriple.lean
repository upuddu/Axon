import Nodes.ModStepDivisor
import Nodes.ModStepFactors

namespace Nodes.ModStepTriple
open Axon.Egypt

/-- A single 3 mod 4 divisor in any of three expressions suffices. -/
def Claim : Prop := ∀ n : Nat, 4 < n → n % 2 = 1 →
  (∃ q : Nat, q % 4 = 3 ∧ (q ∣ n + 4 ∨ q ∣ n + 1 ∨ q ∣ 4*n + 1)) → Solution n

theorem proof : Nodes.ModStepDivisor.Claim → Nodes.ModStepFactors.Claim →
    Nodes.ModStepOffset.Claim → Claim := by
  rintro divisor factors offset n hn odd ⟨q, hq, hd | hd | hd⟩
  · exact divisor n hn ⟨q, hq, hd⟩
  · -- c = k. The even multiple n+1 of q is at least 2q.
    obtain ⟨r, hr⟩ := hd
    have hr₂ : 2 ≤ r := by
      by_cases h : r = 0
      · rw [h, Nat.mul_zero] at hr; omega
      by_cases h : r = 1
      · rw [h, Nat.mul_one] at hr; omega
      omega
    have bound := Nat.mul_le_mul_left q hr₂
    let k := q/4 + 1
    have eq : 4*k-1 = q := by unfold k; omega
    apply offset n k k (by omega) (by omega) (by omega) (Nat.dvd_mul_right k k)
    rw [eq, show n+4*k = q*(r+1) by rw [Nat.mul_succ q r, ←hr]; omega]
    exact Nat.dvd_mul_right _ _
  · -- c = k². The factor gap ensures 4k² < n for the smaller factor.
    obtain ⟨a, b, ha, gap, eq⟩ := factors n q odd hq hd
    let k := a/4 + 1
    have hk : 0 < k := by unfold k; omega
    have ek : 4*k = a+1 := by unfold k; omega
    have bound : 4*(k*k) < n := by
      have hs : 4*(4*(k*k)) = a*a + 2*a + 1 := by
        calc
          _ = (4*k)*(4*k) := by grind
          _ = _ := by rw [ek]; grind
      have le := Nat.mul_le_mul_left a gap
      rw [Nat.mul_add] at le
      omega
    apply offset n k (k*k) hk (Nat.mul_pos hk hk) bound (Nat.dvd_refl _)
    rw [show 4*k-1 = a by omega]
    have div : a ∣ n+k := by
      apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right a n)).mpr
      rw [show a*n + (n+k) = (4*n+1)*k by
        calc
          _ = (a+1)*n+k := by grind
          _ = _ := by rw [←ek]; grind]
      rw [eq, Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    rw [←Nat.mul_assoc, ek, Nat.succ_mul, show n+(a*k+k) = n+k+a*k by omega]
    exact Nat.dvd_add div (Nat.dvd_mul_right _ _)

end Nodes.ModStepTriple
