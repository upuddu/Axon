import Sofa.BalancedMax

open MovingSofa Sofa Real
open scoped EuclideanGeometry

namespace Nodes.SofaBalanced

/-- At each positive angle a single balanced cap dominates every cap. -/
def Claim : Prop := ∀ ω : ℝ, 0 < ω → ω ≤ π / 2 →
  ∃ M, IsBalancedMaxCap M ω ∧ ∀ K, IsCap K ω → sofaArea K ω ≤ sofaArea M ω

theorem proof : Claim := by
  intro ω pos hi
  obtain ⟨M, hM⟩ := exists_isBalancedMaxCap pos hi
  exact ⟨M, hM, fun _ hK => hM.isMax pos hi hK⟩

end Nodes.SofaBalanced
