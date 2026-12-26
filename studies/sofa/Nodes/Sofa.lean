import Nodes.SofaMotion
import Nodes.SofaUpper

open MeasureTheory MovingSofa Sofa.GP
open scoped EuclideanGeometry

namespace Nodes.Sofa

/-- Gerver's shape moves through the hallway and attains the supremum. -/
def Claim : Prop :=
  IsMovingSofa gerversSofa gmotion ∧ sofaConstant = volume gerversSofa

theorem proof : Nodes.SofaMotion.Claim → Nodes.SofaUpper.Claim → Claim := by
  intro motion upper
  refine ⟨motion, le_antisymm upper ?_⟩
  exact le_iSup₂ (f := fun (s : Set ℝ²) (_ : ∃ m, IsMovingSofa s m) => volume s)
    gerversSofa ⟨gmotion, motion⟩

end Nodes.Sofa
