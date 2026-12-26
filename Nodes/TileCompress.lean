import Nodes.TileMerge

open Axon.Tile
namespace Nodes.TileCompress

/-- After merging free runs, only the total number of bridge columns matters
for the upper bound. Incompatible layouts have zero weight. -/
def Claim : Prop := ∀ v h (b : Board), ∃ g n, g + n = b.intact ∧
  factors v h b ≤ h^(b.holes / 2) * (h^g * W v h n)

theorem proof : Nodes.TileMerge.Claim → Claim := by
  intro merge v h b
  induction b with
  | plain n => exact ⟨0, n, by simp [Board.intact], by simp [factors, Board.holes]⟩
  | lone n s k => exact ⟨0, n+k, by simp [Board.intact], Nat.zero_le _⟩
  | pair n s g t b ih =>
    obtain ⟨x, y, len, bound⟩ := ih
    refine ⟨g+x, n+y, by rw [Board.intact]; omega, ?_⟩
    rw [factors, Board.holes, show (2 + b.holes) / 2 = b.holes / 2 + 1 by omega]
    split
    · exact Nat.zero_le _
    · calc
        _ ≤ W v h n * (h^(g+1) * (h^(b.holes / 2) * (h^x * W v h y))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
        _ = h^(b.holes / 2 + 1) * (h^(g+x) * (W v h n * W v h y)) := by
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_add]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (merge v h n y))

end Nodes.TileCompress
