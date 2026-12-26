import Nodes.TileCuts

open Axon.Tile
namespace Nodes.TileBridge

/-- A single incoming horizontal forces every intact column in the gap.
The exit row alternates, even when a weight is zero. -/
def Claim : Prop := ∀ v h g cs s,
  sweep v h (run g cs) (.single s) = h^g * sweep v h cs (.single (zigzag g s))

theorem proof : Nodes.TileCuts.Claim → Claim := by
  intro cuts v h g cs
  induction g with
  | zero => simp [run, zigzag]
  | succ g ih =>
    intro s
    rw [run, (cuts v h _ s false).2.2.1]
    rw [ih, zigzag, Nat.pow_succ, Nat.mul_comm (h^g) h, Nat.mul_assoc]

end Nodes.TileBridge
