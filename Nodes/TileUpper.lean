import Nodes.TileProduct
import Nodes.TileCompress
import Nodes.TileEnvelope

open Axon.Tile
namespace Nodes.TileUpper

def Claim : Prop := ∀ v h (b : Board),
  weight v h b ≤ h^(b.holes / 2) * envelope v h b.intact

theorem proof : Nodes.TileProduct.Claim → Nodes.TileCompress.Claim →
    Nodes.TileEnvelope.Claim → Claim := by
  intro product compress env v h b
  obtain ⟨g, n, len, bound⟩ := compress v h b
  rw [product, ← len]
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (env v h g n))

end Nodes.TileUpper
