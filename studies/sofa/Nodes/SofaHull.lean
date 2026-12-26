import Sofa.MonoSofa

open MeasureTheory Real Sofa
open scoped EuclideanGeometry

namespace Nodes.SofaHull

/-- Translate to standard position and fill out the intersection of
supporting hallways. The angle stays fixed and the area cannot shrink. -/
def Claim : Prop :=
  ∀ (s : Set ℝ²) (ω : ℝ), 0 < ω → ω ≤ π / 2 → IsSofaWithAngle s ω →
    ∃ t, IsMonotoneSofa t ω ∧ volume s ≤ volume t

theorem proof : Claim := by
  intro s ω pos hi moves
  have std := stdPos_tr_stdVec moves.isCompact moves.nonempty pos hi
  have shifted := moves.tr' (stdVec s ω)
  have incl := (shifted.Imono_props std pos hi).2.2
  exact ⟨_, ⟨_, shifted, std, rfl⟩, (volume_tr _ _).symm.le.trans (measure_mono incl)⟩

end Nodes.SofaHull
