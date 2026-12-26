import Nodes.PackingFactorTwo
import Nodes.PackingGapUpper
import Nodes.PackingGapLower

namespace Nodes.PackingGap
open Nodes.PackingSkyModel Nodes.PackingGapModel Nodes.PackingMaskModel

/-- The factor-two algorithm attains both optima here, but the optima differ. -/
def Claim : Prop :=
  (∃ ps, fits 5 4 3 five ps ∧ ps.length = 2) ∧
  (∀ ps, fits 5 4 3 five ps → ps.length ≤ 2) ∧
  (∃ cs, covers 5 4 3 five cs ∧ cs.length = 3) ∧
  (∀ cs, covers 5 4 3 five cs → 3 ≤ cs.length)

theorem proof : Nodes.PackingFactorTwo.Claim → Nodes.PackingGapUpper.Claim →
    Nodes.PackingGapLower.Claim → Claim := by
  intro approx upper lower
  obtain ⟨pack, cover, _⟩ := approx 5 4 3 five (by decide)
  exact ⟨⟨placement 5 4 3 five, pack, by decide⟩, upper,
         ⟨boxes 5 4 3 five, cover, by decide⟩, lower⟩

end Nodes.PackingGap
