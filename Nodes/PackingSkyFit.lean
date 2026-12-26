import Nodes.PackingBands
import Nodes.PackingScanSpacing

namespace Nodes.PackingSkyFit
open Nodes.PackingModel Nodes.PackingSkyModel

/-- The selected cells are feasible even on masks with unsupported overhangs. -/
def Claim : Prop :=
  ∀ (w h k : Nat) (mask : Mask), 0 < k → fits w h k mask (anchors w h k mask)

theorem proof : Nodes.PackingBands.Claim → Nodes.PackingScanRange.Claim →
    Nodes.PackingScanSpacing.Claim → Claim := by
  intro strips rangeSpec spacing w h k mask hk
  have allowed (p) (hp : p ∈ anchors w h k mask) : inside w h p ∧ mask p = true := by
    obtain ⟨j, hj, row⟩ := List.mem_flatMap.mp hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp row
    obtain ⟨hxw, ok⟩ := List.mem_filter.mp (rangeSpec _ _ _ _ hx).1
    exact ⟨⟨List.mem_range.mp hxw, (strips h k j hk).mp (List.mem_range.mp hj)⟩, ok⟩
  refine ⟨⟨fun p hp => (allowed _ hp).1, ?_⟩, fun p hp => (allowed _ hp).2⟩
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    exact (spacing _ _ _).imp fun far => Or.inl far
  · apply List.pairwise_lt_range.imp
    intro i j hij p hp q hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hq
    have far : i * k + k ≤ j * k := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right k hij
    exact Or.inr (Or.inr (Or.inl far))

end Nodes.PackingSkyFit
