import Sofa.NicheCore

open MeasureTheory MovingSofa Sofa Real
open scoped EuclideanGeometry

namespace Nodes.SofaQuadratic

/-- The area functional is bounded by the quadratic functional on its domain. -/
def Claim : Prop := ∀ (M : Set ℝ²) (φ : ℝ), IsBalancedMaxCap M (π / 2) →
  11 / 5 ≤ sofaArea M (π / 2) → 0 < φ → φ ≤ 1 / 25 →
  InL φ M (Bset φ M) (Dset φ M) ∧ sofaArea M (π / 2) ≤ Qfun φ M (Bset φ M) (Dset φ M)

theorem proof : Claim := fun _ _ hM area lo hi =>
  ⟨hM.inL area lo hi, hM.sofaArea_le_Qfun area lo hi⟩

end Nodes.SofaQuadratic
