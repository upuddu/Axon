import Nodes.TileFree
import Nodes.TileBridge

open Axon.Tile
namespace Nodes.TileProduct

/-- A product formula for the weighted partition function of any punctured strip. -/
def Claim : Prop := ∀ v h b, weight v h b = factors v h b

theorem proof : Nodes.TileCuts.Claim → Nodes.TileFree.Claim →
    Nodes.TileBridge.Claim → Claim := by
  intro cuts free bridge v h b
  unfold weight
  induction b with
  | plain n =>
    rw [Board.columns, free v h n [] rfl, factors]
    simp [sweep]
  | lone n s k =>
    rw [Board.columns, free v h n _ (cuts v h _ s false).2.2.2.2.1,
        (cuts v h _ s false).2.2.2.1, bridge]
    simp [sweep, factors]
  | pair n s g t b ih =>
    rw [Board.columns, free v h n _ (cuts v h _ s false).2.2.2.2.1,
        (cuts v h _ s false).2.2.2.1, bridge, (cuts v h _ t _).2.2.2.2.2,
        ih, factors]
    split
    · simp
    · rw [Nat.pow_succ, Nat.mul_comm (h^g) h, Nat.mul_assoc]

end Nodes.TileProduct
