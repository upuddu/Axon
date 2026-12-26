import Sofa.RotationBound
import Sofa.StdPos

open MovingSofa MeasureTheory Real Sofa
open scoped EuclideanGeometry

namespace Nodes.SofaAngles

/-- Large competitors admit a motion with a tightly constrained total turn. -/
def Claim : Prop :=
  ∀ (s : Set ℝ²) m, IsMovingSofa s m → ENNReal.ofReal 2.2 ≤ volume s →
    ∃ ω : ℝ, arccos (5 / 11) ≤ ω ∧ ω ≤ π / 2 ∧ IsSofaWithAngle s ω

theorem proof : Claim := by
  intro s m moves large
  obtain ⟨m', θ, moves', cont, start, rot, lo, hi⟩ :=
    exists_rotationAngle_mem_of_volume_ge moves large
  exact ⟨-θ 1, lo, hi, 0, m', θ, by rwa [tr_zero], cont, start, rot, (neg_neg _).symm⟩

end Nodes.SofaAngles
