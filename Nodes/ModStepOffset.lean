import Nodes.EgyptOffset

namespace Nodes.ModStepOffset
open Axon.Egypt

/-- Turn the offset test into a single progression in n. -/
def Claim : Prop := ∀ n k c : Nat, 0 < k → 0 < c → 4*c < n →
  c ∣ k*k → 4*k-1 ∣ n + 4*c → Solution n

theorem proof : Nodes.EgyptOffset.Claim → Claim := by
  intro offset n k c hk hc hcn hdiv h
  apply offset n k c
  refine ⟨hk, hc, hcn, hdiv, ?_⟩
  apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right (4*k-1) c)).mpr
  rw [show (4*k-1)*c + (k*n+c) = (n+4*c)*k by
    have e : 4*k-1+1 = 4*k := by omega
    calc
      _ = (4*k-1+1)*c + k*n := by grind
      _ = _ := by rw [e]; grind]
  exact Nat.dvd_mul_right_of_dvd h k

end Nodes.ModStepOffset
