import Nodes.PackingModel

namespace Nodes.PackingBands
open Nodes.PackingModel

def Claim : Prop :=
  ∀ d k i : Nat, 0 < k → (i < bands d k ↔ i * k < d)

theorem proof : Claim := by
  intro d k i hk
  unfold bands
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hk, Nat.add_mul, Nat.one_mul]
  omega

end Nodes.PackingBands
