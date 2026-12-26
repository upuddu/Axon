import Nodes.EgyptModel

namespace Nodes.EgyptFourth
open Axon.Egypt

def Claim : Prop := ∀ n, n % 4 = 3 → Solution n

theorem proof : Claim := by
  intro n h
  let x := n/4+1
  have he : n+1 = 4*x := by unfold x; omega
  have hx : 0 < x := by omega
  have h₁ := Nat.mul_le_mul_right x (show 3 ≤ n by omega)
  refine ⟨x, n*x+1, n*x*(n*x+1), hx, by omega, ?_, ?_⟩
  · simpa using Nat.mul_lt_mul_of_pos_right (show 1 < n*x by omega) (show 0 < n*x+1 by omega)
  · rw [←he]; grind

end Nodes.EgyptFourth
