import Nodes.SofaBenchmark
import Nodes.SofaTurn
import Nodes.SofaCap
import Nodes.SofaPeak

open MovingSofa MeasureTheory Real
open scoped EuclideanGeometry

namespace Nodes.SofaUpper

def Claim : Prop := sofaConstant ≤ volume gerversSofa

theorem proof : Nodes.SofaBenchmark.Claim → Nodes.SofaTurn.Claim →
    Nodes.SofaCap.Claim → Nodes.SofaPeak.Claim → Claim := by
  intro benchmark turn cap peak
  have bound (s : Set ℝ²) (m) (moves : IsMovingSofa s m)
      (large : ENNReal.ofReal 2.2 ≤ volume s) : volume s ≤ volume gerversSofa := by
    obtain ⟨t, mono, bigger⟩ := turn s m moves large
    obtain ⟨isCap, area⟩ := cap t (π / 2) (by positivity) le_rfl mono
    exact bigger.trans (area.le.trans (peak _ isCap))
  refine iSup₂_le ?_
  rintro s ⟨m, moves⟩
  rcases le_total (ENNReal.ofReal 2.2) (volume s) with large | small
  · exact bound s m moves large
  · obtain ⟨b, f, fits, big⟩ := benchmark
    exact small.trans (big.trans (bound b f fits big))

end Nodes.SofaUpper
