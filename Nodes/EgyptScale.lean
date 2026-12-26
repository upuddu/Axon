import Nodes.EgyptModel

namespace Nodes.EgyptScale
open Axon.Egypt

def Claim : Prop := ∀ n m : Nat, 0 < m → n ∣ m → Solution n → Solution m

theorem proof : Claim := by
  rintro n m hm ⟨k, rfl⟩ ⟨x, y, z, hx, hxy, hyz, eq⟩
  have hk : k ≠ 0 := by intro h; subst k; simp at hm
  have kp : 0 < k := by omega
  refine ⟨x*k, y*k, z*k, Nat.mul_pos hx kp,
    Nat.mul_lt_mul_of_pos_right hxy kp, Nat.mul_lt_mul_of_pos_right hyz kp, ?_⟩
  calc
    _ = 4*x*y*z * k^3 := by grind
    _ = _ := by rw [eq]; grind

end Nodes.EgyptScale
