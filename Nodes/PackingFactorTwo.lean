import Nodes.PackingDuality
import Nodes.PackingProjection
import Nodes.PackingHalf
import Nodes.PackingParity

namespace Nodes.PackingFactorTwo
open Nodes.PackingModel Nodes.PackingSkyModel Nodes.PackingMaskModel

/-- An executable packing and cover on every finite mask, with a certified
ratio even when the exact packing and covering numbers are different. -/
def Claim : Prop :=
  ∀ (w h k : Nat) (mask : Mask), 0 < k →
    let ps := placement w h k mask
    let cs := boxes w h k mask
    fits w h k mask ps ∧ covers w h k mask cs ∧ cs.length ≤ 2 * ps.length ∧
    (∀ qs, fits w h k mask qs → qs.length ≤ cs.length) ∧
    (∀ ds, covers w h k mask ds → ps.length ≤ ds.length)

theorem proof : Nodes.PackingDuality.Claim → Nodes.PackingProjection.Claim →
    Nodes.PackingHalf.Claim → Nodes.PackingParity.Claim → Nodes.PackingBoxBound.Claim → Claim := by
  intro dual project half parity bound w h k mask hk
  let cs := boxes w h k mask
  obtain ⟨support, expand, back⟩ := project w h k mask hk
  obtain ⟨_, ⟨⟨insideAll, separated⟩, allowed⟩, cover, _, _⟩ :=
    dual w h k (filled h k mask) hk support
  obtain ⟨sub, size, same⟩ := half k cs
  have returned (p) (hp : p ∈ largerHalf k cs) :=
    back p (insideAll _ (sub.subset hp)) (allowed _ (sub.subset hp))
  have pack : fits w h k mask (placement w h k mask) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (returned _ hq).1
    · apply List.pairwise_map.mpr
      apply (separated.sublist sub).imp_of_mem
      intro p q hp hq sep
      obtain ⟨_, _, px, py⟩ := returned _ hp
      obtain ⟨_, _, qx, qy⟩ := returned _ hq
      exact parity k p q _ _ hk sep (same p hp q hq) px py qx qy
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (returned _ hq).2.1
  have covered : covers w h k mask cs :=
    fun p hp ok => cover p hp (expand _ hp ok)
  refine ⟨pack, covered, ?_, fun qs hq => bound _ _ _ _ _ _ hq covered,
          fun ds hd => bound _ _ _ _ _ _ pack hd⟩
  unfold placement
  rw [List.length_map]
  exact size

end Nodes.PackingFactorTwo
