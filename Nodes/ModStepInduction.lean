import Nodes.ModStepRefine
import Nodes.ModStepTriple

namespace Nodes.ModStepInduction
open Axon.Egypt Nodes.ModStepRefine

/-- All solutions detected by the recursive table are sound, at every stage. -/
def Claim : Prop := ∀ n a : Nat, 4 < n → n % 2 = 1 →
  covered a (n % wheel a) → Solution n

theorem proof : Nodes.ModStepRefine.Claim → Nodes.ModStepTriple.Claim → Claim := by
  intro refine_table triple n a hn odd h
  obtain ⟨q, _, hq⟩ := (refine_table a n).mp h
  exact triple n hn odd ⟨q, hq⟩

end Nodes.ModStepInduction
