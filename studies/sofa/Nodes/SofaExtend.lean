import Sofa.Thm152

open MeasureTheory MovingSofa Sofa Real
open scoped EuclideanGeometry

namespace Nodes.SofaExtend

def Claim : Prop := ∀ (M : Set ℝ²) (ω : ℝ), IsBalancedMaxCap M ω →
  arccos (5 / 11) ≤ ω → ω < π / 2 → 2.2 ≤ sofaArea M ω →
  ∃ t, IsMonotoneSofa t (π / 2) ∧ ENNReal.ofReal (sofaArea M ω) ≤ volume t

theorem proof : Claim := fun _ _ hM => hM.exists_monotoneSofa_pi_div_two

end Nodes.SofaExtend
