import Nodes.TileModel

open Axon.Tile
namespace Nodes.TilePad

/-- Prepending adjacent holes in the same row forces one horizontal. -/
def Claim : Prop := ∀ v h p (b : Board), ∃ c : Board,
  c.holes = 2*p + b.holes ∧ c.intact = b.intact ∧
  factors v h c = h^p * factors v h b

theorem proof : Claim := by
  intro v h p b
  induction p with
  | zero => exact ⟨b, by simp⟩
  | succ p ih =>
    obtain ⟨c, holes, intact, score⟩ := ih
    refine ⟨.pair 0 false 0 false c, ?_, by simp [Board.intact, intact], ?_⟩
    · rw [Board.holes, holes]; omega
    · simp [factors, zigzag, W, score, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm,
        Nat.mul_comm]

end Nodes.TilePad
