import Mathlib.Analysis.Real.Pi.Bounds

open Real

namespace Nodes.SofaRadius

/-- The radius 2/π is admissible and its area bound exceeds the
cutoff in the rotation theorem. No floating-point approximation. -/
def Claim : Prop :=
  0 < 2 / π ∧ 2 / π ≤ 1 ∧ (2.2 : ℝ) < π / 2 + 2 / π

theorem proof : Claim := by
  refine ⟨by positivity, (div_le_one pi_pos).mpr two_le_pi, ?_⟩
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ pi_pos]
  nlinarith [Real.pi_gt_d2, sq_nonneg (π - 3.14)]

end Nodes.SofaRadius
