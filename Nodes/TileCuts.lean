import Nodes.TileModel

open Axon.Tile
namespace Nodes.TileCuts

/-- Enumerate the legal cut transitions using the two cell occupancy tests. -/
def Claim : Prop := ∀ (v h : Nat) (cs : List Column) (s t : Bool),
  sweep v h (none :: cs) .clear =
    v * sweep v h cs .clear + h^2 * sweep v h cs .both ∧
  sweep v h (none :: cs) .both = sweep v h cs .clear ∧
  sweep v h (none :: cs) (.single s) = h * sweep v h cs (.single (!s)) ∧
  sweep v h (some s :: cs) .clear = h * sweep v h cs (.single (!s)) ∧
  sweep v h (some s :: cs) .both = 0 ∧
  sweep v h (some s :: cs) (.single t) =
    if t = s then 0 else sweep v h cs .clear

theorem proof : Claim := by
  intro v h cs s t
  cases s <;> cases t <;>
    simp [sweep, localWeight, used, Mask.has, Mask.size]

end Nodes.TileCuts
