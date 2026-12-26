import Sofa.HammersleySofa

open MovingSofa Sofa

namespace Nodes.SofaFamily

/-- Hammersley's family with a semicircular notch of radius r. -/
def Claim : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 1 → IsMovingSofa (hsofa r) (hmotion r)

theorem proof : Claim := fun _ h₀ h₁ => isMovingSofa_hsofa h₀ h₁

end Nodes.SofaFamily
