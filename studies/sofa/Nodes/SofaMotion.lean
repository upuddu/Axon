import Nodes.SofaCorridor
import Nodes.SofaConnected

open MovingSofa Real Sofa.GP
open scoped EuclideanGeometry

namespace Nodes.SofaMotion

def Claim : Prop := IsMovingSofa gerversSofa gmotion

theorem proof : Nodes.SofaCorridor.Claim → Nodes.SofaConnected.Claim → Claim := by
  intro corridor conn
  obtain ⟨start, during, finish⟩ := corridor GerversSofa.p
  refine ⟨conn, isClosed_gerversSofa, continuous_gmotion, gmotion_zero, ?_, ?_, ?_⟩
  · have h : gmotion 0 '' gerversSofa ⊆ horizontalHallway := by
      rw [gmotion, show ang 0 = 0 by simp [ang]]
      exact start
    intro z hz
    apply h
    exact ⟨z, hz, congrArg (fun f : E(2) => f z) gmotion_zero⟩
  · exact fun t => during (ang t) (ang_mem t)
  · rw [gmotion, show ang 1 = π / 2 by simp [ang]]
    exact finish

end Nodes.SofaMotion
