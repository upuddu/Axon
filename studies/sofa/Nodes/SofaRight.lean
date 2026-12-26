import Nodes.SofaBalanced
import Nodes.SofaExtend

open MeasureTheory Real Sofa
open scoped EuclideanGeometry

namespace Nodes.SofaRight

/-- A cap with a smaller turn and large enough area is dominated by
a monotone sofa that makes a full right turn. See Baek, chapters 3–4. -/
def Claim : Prop :=
  ∀ (K : Set ℝ²) (ω : ℝ), arccos (5 / 11) ≤ ω → ω < π / 2 →
    IsCap K ω → 2.2 ≤ sofaArea K ω →
    ∃ t, IsMonotoneSofa t (π / 2) ∧ ENNReal.ofReal (sofaArea K ω) ≤ volume t

theorem proof : Nodes.SofaBalanced.Claim → Nodes.SofaExtend.Claim → Claim := by
  intro balanced extend K ω lo hi cap large
  have pos : 0 < ω := (arccos_pos.2 (by norm_num)).trans_le lo
  obtain ⟨M, hM, dominates⟩ := balanced ω pos hi.le
  have dom := dominates K cap
  obtain ⟨t, mono, bigger⟩ := extend M ω hM lo hi (large.trans dom)
  exact ⟨t, mono, (ENNReal.ofReal_le_ofReal dom).trans bigger⟩

end Nodes.SofaRight
