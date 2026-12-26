import Nodes.SofaBalanced
import Nodes.SofaQuadratic
import Nodes.SofaGerver
import Nodes.SofaBenchmark
import Nodes.SofaTurn
import Nodes.SofaCap

open MovingSofa MeasureTheory Real Sofa
open scoped EuclideanGeometry

namespace Nodes.SofaPeak

/-- Control the cap functional for every quarter-turn cap. The hard part
is Baek's comparison with Gerver via the concave upper bound Q. -/
def Claim : Prop :=
  ∀ K : Set ℝ², IsCap K (π / 2) →
    ENNReal.ofReal (sofaArea K (π / 2)) ≤ volume gerversSofa

theorem proof : Nodes.SofaBalanced.Claim → Nodes.SofaQuadratic.Claim →
    Nodes.SofaGerver.Claim → Nodes.SofaBenchmark.Claim → Nodes.SofaTurn.Claim →
    Nodes.SofaCap.Claim → Claim := by
  intro balanced quad gerver benchmark turn cap K hK
  have pos : 0 < π / 2 := by positivity
  obtain ⟨M, hM, dominates⟩ := balanced (π / 2) pos le_rfl
  obtain ⟨b, f, fits, big⟩ := benchmark
  obtain ⟨t, mono, bigger⟩ := turn b f fits big
  obtain ⟨valid, area⟩ := cap t (π / 2) pos le_rfl mono
  have threshold : ENNReal.ofReal 2.2 ≤ ENNReal.ofReal (sofaArea M (π / 2)) :=
    big.trans (bigger.trans (area.le.trans (ENNReal.ofReal_le_ofReal (dominates _ valid))))
  have enough : 11 / 5 ≤ sofaArea M (π / 2) := by
    rcases ENNReal.ofReal_le_ofReal_iff'.mp threshold with ok | bad
    · norm_num at ok ⊢
      linarith
    · norm_num at bad
  obtain ⟨φ, lo, hi, compare⟩ := gerver
  obtain ⟨domain, bound⟩ := quad M φ hM enough lo hi
  exact (ENNReal.ofReal_le_ofReal ((dominates _ hK).trans bound)).trans (compare _ _ _ domain)

end Nodes.SofaPeak
