import Nodes.SofaRadius
import Nodes.SofaFamily
import Nodes.SofaIntegral

open MeasureTheory MovingSofa Real Sofa
open scoped EuclideanGeometry

namespace Nodes.SofaBenchmark

/-- Exhibit a competitor above the cutoff. This lets us ignore all
smaller competitors even before knowing the area of Gerver's sofa. -/
def Claim : Prop :=
  ∃ s : Set ℝ², ∃ m, IsMovingSofa s m ∧ ENNReal.ofReal 2.2 ≤ volume s

theorem proof :
    Nodes.SofaRadius.Claim → Nodes.SofaFamily.Claim → Nodes.SofaIntegral.Claim → Claim := by
  rintro ⟨pos, small, cutoff⟩ family area
  refine ⟨hsofa (2 / π), hmotion (2 / π), family _ pos small, ?_⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (area _ pos small)
  have heq : π / 2 + 2 * (2 / π) - π * (2 / π) ^ 2 / 2 = π / 2 + 2 / π := by
    field_simp
    ring
  exact cutoff.le.trans heq.ge

end Nodes.SofaBenchmark
