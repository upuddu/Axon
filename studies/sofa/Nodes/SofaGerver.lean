import Sofa.Main

open MeasureTheory MovingSofa Sofa Real
open scoped EuclideanGeometry

namespace Nodes.SofaGerver

/-- Baek's comparison for Q, specialized to Gerver's angle. -/
def Claim : Prop := ∃ φ : ℝ, 0 < φ ∧ φ ≤ 1 / 25 ∧
  ∀ K B D : Set ℝ², InL φ K B D → ENNReal.ofReal (Qfun φ K B D) ≤ volume gerversSofa

theorem proof : Claim := ⟨GerversSofa.φ, gerver_Qfun_le⟩

end Nodes.SofaGerver
