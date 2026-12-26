import Nodes.PackingDuality

namespace Nodes.PackingSkyline
open Nodes.PackingSkyModel

/-- Arbitrary column heights, clipped to a rectangle. No monotonicity,
connectedness, or divisibility hypothesis is needed. -/
def Claim : Prop :=
  ∀ (w h k : Nat) (height : Nat → Nat), 0 < k → exactOptima w h k (skyline height)

theorem proof : Nodes.PackingDuality.Claim → Claim := by
  intro duality w h k height hk
  apply duality w h k (skyline height) hk
  intro p hp
  exact decide_eq_true (Nat.lt_of_le_of_lt (Nat.div_mul_le_self p.2 k) (of_decide_eq_true hp))

end Nodes.PackingSkyline
