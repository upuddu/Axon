import Nodes.EgyptDivisor

namespace Nodes.EgyptOffset
open Axon.Egypt

def Claim : Prop := ∀ n k c, Offset n k c → Solution n

theorem proof : Nodes.EgyptDivisor.Claim → Claim := by
  rintro divisor n k c ⟨hk, hc, hcn, divides, ⟨x, eq⟩⟩
  have rel : 4*k*x = k*n+c+x := by
    rw [eq, ← Nat.succ_mul, Nat.succ_eq_add_one]
    rw [show 4*k-1+1 = 4*k by omega]
  have hkn := Nat.le_mul_of_pos_left n hk
  have h₁ := Nat.mul_le_mul_right x (show 4 ≤ 4*k by omega)
  have hxy : x < k*n := by omega
  have hcx : c < x := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4*k)
    calc
      _ = k*(4*c) := by grind
      _ < k*n := Nat.mul_lt_mul_of_pos_left hcn hk
      _ < _ := by omega
  obtain ⟨z, hz⟩ := divisor n k c x divides rel
  have hyz : k*n < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [←hz, Nat.mul_comm c]
    exact Nat.mul_lt_mul_of_pos_left hcx (by omega)
  refine ⟨x, k*n, z, by omega, hxy, hyz, ?_⟩
  calc
    _ = n*((4*k*x)*z) := by grind
    _ = n*((k*n+c+x)*z) := by rw [rel]
    _ = n*(k*n*z + c*z + x*z) := by grind
    _ = _ := by rw [←hz]; grind

end Nodes.EgyptOffset
