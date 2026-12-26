import Nodes.TileModel

open Axon.Tile
namespace Nodes.TileMerge

/-- Concatenating freely tiled strips cannot decrease the weight. -/
def Claim : Prop := ∀ v h n m, W v h n * W v h m ≤ W v h (n+m)

theorem proof : Claim := by
  intro v h n m
  induction n using induction₂ with
  | zero => simp [W]
  | one =>
    rw [W, Nat.add_comm]
    cases m with
    | zero => simp [W]
    | succ m => rw [W.eq_3]; exact Nat.le_add_right _ _
  | more n ih jh =>
    rw [W, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.add_right_comm n 2 m,
        W.eq_3]
    rw [Nat.add_right_comm n 1 m] at jh
    exact Nat.add_le_add (Nat.mul_le_mul_left _ jh) (Nat.mul_le_mul_left _ ih)

end Nodes.TileMerge
