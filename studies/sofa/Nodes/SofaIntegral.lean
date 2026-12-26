import Sofa.HammersleyArea

open MeasureTheory Sofa Real

namespace Nodes.SofaIntegral

/-- Integrating vertical sections gives the area bound used here. -/
def Claim : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 →
    ENNReal.ofReal (π / 2 + 2 * r - π * r ^ 2 / 2) ≤ volume (hsofa r)

theorem proof : Claim := fun _ h₀ h₁ => volume_hsofa_ge h₀ h₁

end Nodes.SofaIntegral
