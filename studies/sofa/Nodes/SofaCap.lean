import Sofa.CapThm

open MeasureTheory Real Sofa
open scoped EuclideanGeometry

namespace Nodes.SofaCap

/-- A monotone sofa has area equal to the area of its convex cap
minus the area of its niche. Finiteness matters when converting measures. -/
def Claim : Prop :=
  ∀ (s : Set ℝ²) (ω : ℝ), 0 < ω → ω ≤ π / 2 → IsMonotoneSofa s ω →
    IsCap (Ccap s ω) ω ∧ volume s = ENNReal.ofReal (sofaArea (Ccap s ω) ω)

theorem proof : Claim := by
  intro s ω pos hi mono
  refine ⟨mono.isCap_Ccap pos hi, ?_⟩
  rw [mono.sofaArea_Ccap pos hi]
  exact (ENNReal.ofReal_toReal
    (mono.isSofaWithAngle pos hi).isCompact.measure_lt_top.ne).symm

end Nodes.SofaCap
