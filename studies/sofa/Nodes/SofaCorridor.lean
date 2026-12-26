import SofaSubmission.Defs

open MovingSofa Real Set
open scoped EuclideanGeometry

namespace Nodes.SofaCorridor

/-- A sofa made by intersecting moved hallways fits the actual hallway at
every angle when we undo that rigid motion. This works even for a
discontinuous path. The endpoint conditions give the two individual arms. -/
def Claim : Prop :=
  ∀ p : ℝ → ℝ²,
    let move := fun t : ℝ => (rotateTranslate t (p t)).symm
    let s := sofaOfRotateTranslatePath p
    move 0 '' s ⊆ horizontalHallway ∧
    (∀ t ∈ Icc (0 : ℝ) (π / 2), move t '' s ⊆ hallway) ∧
    move (π / 2) '' s ⊆ verticalHallway

theorem proof : Claim := by
  intro p
  have undo (f : E(2)) {s a : Set ℝ²} (h : s ⊆ f '' a) : f.symm '' s ⊆ a := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := h hz
    simpa using hw
  refine ⟨?_, ?_, ?_⟩
  · apply undo
    rw [Real.Angle.coe_zero]
    exact fun _ hz => hz.1.1
  · intro t ht
    apply undo
    exact fun _ hz => mem_iInter₂.mp hz.2 t ht
  · apply undo
    exact fun _ hz => hz.1.2

end Nodes.SofaCorridor
