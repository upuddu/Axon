import Nodes.TileModel

open Axon.Tile
namespace Nodes.TileEnvelope

/-- A forced run can give up two columns to the free part without loss.
Only zero or one forced column can be necessary at an optimum. -/
def Claim : Prop := ∀ v h g n, h^g * W v h n ≤ envelope v h (g+n)

theorem proof : Claim := by
  intro v h g
  induction g using induction₂ with
  | zero =>
    intro n
    simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    cases n with
    | zero => exact Nat.le_refl 1
    | succ n => rw [envelope]; exact Nat.le_max_left _ _
  | one =>
    intro n
    rw [Nat.pow_one, Nat.add_comm, envelope]
    exact Nat.le_max_right _ _
  | more g ih _ =>
    intro n
    rw [show g+2+n = g+(n+2) by omega, Nat.pow_add, Nat.mul_assoc]
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (show h^2 * W v h n ≤ W v h (n+2) by
        rw [W]; exact Nat.le_add_left _ _)) (ih (n+2))

end Nodes.TileEnvelope
