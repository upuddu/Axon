import Nodes.TileEncode
import Nodes.TileSize
import Nodes.TileUpper
import Nodes.TileLower

open Axon.Tile
namespace Nodes.Tile

/-- Exact maximum weighted domino partition function over all two-row strips
with n intact columns and 2(p+1) columns each missing one cell. This includes
zero weights and the case with no intact columns. -/
def Claim : Prop := ∀ v h p n,
  let M := h^(p+1) * envelope v h n
  (∀ xs : List Column, xs.length = 2*(p+1)+n → xs.count none = n →
    sweep v h xs .clear ≤ M) ∧
  ∃ xs : List Column, xs.length = 2*(p+1)+n ∧ xs.count none = n ∧
    sweep v h xs .clear = M

theorem proof : Nodes.TileEncode.Claim → Nodes.TileSize.Claim →
    Nodes.TileUpper.Claim → Nodes.TileLower.Claim → Claim := by
  intro encode size upper lower v h p n
  constructor
  · intro xs len intact
    obtain ⟨b, rfl⟩ := encode xs
    obtain ⟨hb, ib⟩ := size b
    have holes : b.holes / 2 = p+1 := by omega
    have width : b.intact = n := by omega
    have bound := upper v h b
    rw [holes, width] at bound
    exact bound
  · obtain ⟨b, holes, intact, score⟩ := lower v h p n
    obtain ⟨hb, ib⟩ := size b
    exact ⟨b.columns, by rw [hb, holes, intact], by rw [ib, intact], score⟩

end Nodes.Tile
