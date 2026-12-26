import Nodes.PackingBoxBound
import Nodes.PackingSkyFit
import Nodes.PackingSkyCover

namespace Nodes.PackingDuality
open Nodes.PackingModel Nodes.PackingSkyModel

/-- Exact packing and covering numbers on every floor-supported mask. -/
def Claim : Prop :=
  ∀ (w h k : Nat) (mask : Mask), 0 < k → supported k mask → exactOptima w h k mask

theorem proof : Nodes.PackingBoxBound.Claim → Nodes.PackingSkyFit.Claim →
    Nodes.PackingSkyCover.Claim → Claim := by
  intro bound fit cover w h k mask hk support
  have size : (anchors w h k mask).length = score w h k mask := by
    simp [anchors, List.length_flatMap, score]
  have packed := fit w h k mask hk
  have covered := cover w h k mask hk support
  refine ⟨size, packed, covered, ?_, ?_⟩
  · intro ps hp
    rw [← size]
    exact bound w h k mask ps _ hp covered
  · intro cs hc
    rw [← size]
    exact bound w h k mask _ cs packed hc

end Nodes.PackingDuality
