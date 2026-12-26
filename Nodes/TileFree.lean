import Nodes.TileCuts

open Axon.Tile
namespace Nodes.TileFree

/-- An intact run before a boundary that cannot receive two horizontals
contributes a weighted Fibonacci factor. -/
def Claim : Prop := ∀ v h n cs, sweep v h cs .both = 0 →
  sweep v h (run n cs) .clear = W v h n * sweep v h cs .clear

theorem proof : Nodes.TileCuts.Claim → Claim := by
  intro cuts v h n cs boundary
  induction n using induction₂ with
  | zero => simp [run, W]
  | one => simp [run, (cuts v h cs false false).1, boundary, W]
  | more n ih jh =>
    rw [run, (cuts v h _ false false).1, jh, run,
        (cuts v h _ false false).2.1, ih, W, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]

end Nodes.TileFree
