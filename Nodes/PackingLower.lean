import Nodes.PackingCorners
import Nodes.PackingBands
import Nodes.PackingGrid

namespace Nodes.PackingLower
open Nodes.PackingModel

def Claim : Prop :=
  ∀ w h k : Nat, 0 < k → valid w h k (lattice w h k) ∧ (lattice w h k).length = capacity w h k

theorem proof : Nodes.PackingCorners.Claim → Nodes.PackingBands.Claim →
    Nodes.PackingGrid.Claim → Claim := by
  intro corners bandsSpec gridSpec w h k hk
  obtain ⟨size, unique, mem⟩ := gridSpec (bands w k) (bands h k)
  unfold lattice
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx, hy⟩ := (mem b).mp hb
    exact ⟨(bandsSpec w k _ hk).mp hx, (bandsSpec h k _ hk).mp hy⟩
  · apply List.pairwise_map.mpr
    exact (List.nodup_iff_pairwise_ne.mp unique).imp fun hne => corners k _ _ hne
  · rw [List.length_map]
    exact size

end Nodes.PackingLower
