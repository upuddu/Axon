import Nodes.PackingBands
import Nodes.PackingScanCover

namespace Nodes.PackingSkyCover
open Nodes.PackingModel Nodes.PackingSkyModel

/-- Project to the band floor. The interval covering the projection lifts
to a square covering the original cell. -/
def Claim : Prop :=
  ∀ (w h k : Nat) (mask : Mask), 0 < k → supported k mask →
    covers w h k mask (anchors w h k mask)

theorem proof : Nodes.PackingBands.Claim → Nodes.PackingScanCover.Claim → Claim := by
  intro strips scanCover w h k mask hk support p hp ok
  let j := p.2 / k
  have floor : j * k ≤ p.2 := Nat.div_mul_le_self _ _
  have top : p.2 < j * k + k := by
    rw [← Nat.succ_mul, ← Nat.div_lt_iff_lt_mul hk]
    exact Nat.lt_succ_self _
  have row : j ∈ List.range (bands h k) :=
    List.mem_range.mpr ((strips _ _ _ hk).mpr (Nat.lt_of_le_of_lt floor hp.2))
  have col : p.1 ∈ columns w k mask j :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hp.1, support p ok⟩
  have sorted : (columns w k mask j).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  obtain ⟨x, hx, left, right⟩ := scanCover k hk 0 _ sorted p.1 col (Nat.zero_le _)
  refine ⟨(x, j * k), ?_, left, right, floor, top⟩
  exact List.mem_flatMap.mpr ⟨j, row, List.mem_map.mpr ⟨x, hx, rfl⟩⟩

end Nodes.PackingSkyCover
