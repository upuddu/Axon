import Nodes.TilePad
import Nodes.TileProduct

open Axon.Tile
namespace Nodes.TileLower

/-- Two layouts attain the two candidates in the envelope. The second uses
one pair of holes in opposite rows separated by exactly one intact column. -/
def Claim : Prop := ∀ v h p n, ∃ b : Board,
  b.holes = 2*(p+1) ∧ b.intact = n ∧ weight v h b = h^(p+1) * envelope v h n

theorem proof : Nodes.TilePad.Claim → Nodes.TileProduct.Claim → Claim := by
  intro pad product v h p n
  by_cases free : envelope v h n = W v h n
  · obtain ⟨b, holes, intact, score⟩ := pad v h (p+1) (.plain n)
    exact ⟨b, by simpa [Board.holes] using holes, intact, by rw [product, score, free, factors]⟩
  cases n with
  | zero => exact False.elim (free (by simp [envelope, W]))
  | succ n =>
    have bridge : envelope v h (n+1) = h * W v h n := by
      rw [envelope] at *
      omega
    obtain ⟨b, holes, intact, score⟩ := pad v h p (.pair 0 false 1 true (.plain n))
    refine ⟨b, ?_, ?_, ?_⟩
    · simp [Board.holes] at holes; omega
    · simp [Board.intact] at intact; omega
    · rw [product, score, bridge]
      simp [factors, zigzag, W, Nat.pow_succ, Nat.mul_assoc]

end Nodes.TileLower
