import Nodes.PackingSkyModel
import Nodes.PackingCount

namespace Nodes.PackingBoxBound
open Nodes.PackingModel Nodes.PackingSkyModel

/-- Even on an arbitrary mask, every square cover bounds every packing. -/
def Claim : Prop :=
  ∀ (w h k : Nat) (mask : Mask) (ps cs : List Cell),
    fits w h k mask ps → covers w h k mask cs → ps.length ≤ cs.length

theorem proof : Nodes.PackingCount.Claim → Claim := by
  intro count w h k mask ps cs packing cover
  obtain ⟨⟨bounded, separated⟩, allowed⟩ := packing
  have assign (p : Cell) : ∃ a, p ∈ ps → a ∈ cs ∧ inBox k a p := by
    by_cases mem : p ∈ ps
    · obtain ⟨a, ha⟩ := cover p (bounded _ mem) (allowed _ mem)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨p, fun h => False.elim (mem h)⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice assign
  have unique : (ps.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply separated.imp_of_mem
    intro p q hp hq sep eq
    have cp := (hf _ hp).2
    have cq := (hf _ hq).2
    rw [eq] at cp
    unfold inBox at cp cq
    unfold apart at sep
    omega
  have sub : ps.map f ⊆ cs := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact (hf _ hp).1
  simpa using count _ _ unique sub

end Nodes.PackingBoxBound
