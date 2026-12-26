import Nodes.PackingBlocks
import Nodes.PackingBands
import Nodes.PackingGrid
import Nodes.PackingCount

namespace Nodes.PackingUpper
open Nodes.PackingModel

def Claim : Prop :=
  ∀ w h k : Nat, 0 < k → ∀ points, valid w h k points → points.length ≤ capacity w h k

theorem proof : Nodes.PackingBlocks.Claim → Nodes.PackingBands.Claim →
    Nodes.PackingGrid.Claim → Nodes.PackingCount.Claim → Claim := by
  intro blocks bandsSpec gridSpec count w h k hk points hp
  obtain ⟨bounded, separated⟩ := hp
  obtain ⟨size, _, mem⟩ := gridSpec (bands w k) (bands h k)
  have unique : (points.map (block k)).Nodup :=
    List.pairwise_map.mpr (separated.imp fun sep => blocks k hk _ _ sep)
  have sub : points.map (block k) ⊆ grid (bands w k) (bands h k) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hx, hy⟩ := bounded p hp
    apply (mem _).mpr
    exact ⟨(bandsSpec w k _ hk).mpr (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hx),
           (bandsSpec h k _ hk).mpr (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hy)⟩
  have bound := count _ _ unique sub
  rw [List.length_map, size] at bound
  exact bound

end Nodes.PackingUpper
