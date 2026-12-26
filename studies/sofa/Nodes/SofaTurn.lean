import Nodes.SofaAngles
import Nodes.SofaHull
import Nodes.SofaCap
import Nodes.SofaRight

open MovingSofa MeasureTheory Real Sofa
open scoped EuclideanGeometry

namespace Nodes.SofaTurn

/-- It suffices to bound the area of monotone quarter-turn sofas. -/
def Claim : Prop :=
  ∀ (s : Set ℝ²) m, IsMovingSofa s m → ENNReal.ofReal 2.2 ≤ volume s →
    ∃ t, IsMonotoneSofa t (π / 2) ∧ volume s ≤ volume t

theorem proof : Nodes.SofaAngles.Claim → Nodes.SofaHull.Claim → Nodes.SofaCap.Claim →
    Nodes.SofaRight.Claim → Claim := by
  intro angles hull cap right s m moves large
  obtain ⟨ω, lo, hi, motion⟩ := angles s m moves large
  have pos : 0 < ω := (arccos_pos.2 (by norm_num)).trans_le lo
  obtain ⟨t, mono, bigger⟩ := hull s ω pos hi motion
  rcases hi.lt_or_eq with short | rfl
  · obtain ⟨isCap, area⟩ := cap t ω pos short.le mono
    have bound := bigger.trans area.le
    have enough : 2.2 ≤ sofaArea (Ccap t ω) ω := by
      exact (ENNReal.ofReal_le_ofReal_iff'.mp (large.trans bound)).resolve_right (by norm_num)
    obtain ⟨u, full, dom⟩ := right _ ω lo short isCap enough
    exact ⟨u, full, bound.trans dom⟩
  · exact ⟨t, mono, bigger⟩

end Nodes.SofaTurn
