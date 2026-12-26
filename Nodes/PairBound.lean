import Nodes.PairStep
import Nodes.EgyptExact
import Nodes.EgyptLift

namespace Nodes.PairBound
open Axon.Egypt Nodes.PairStep Nodes.ModStepRefine

/-- For each odd prime separately, this explicit finite stage detects a
solution if and only if one exists. Whether it always fires is open. -/
def Claim : Prop := ∀ p : Nat, 2 < p → Prime p →
  (Solution p ↔ marked p (2*p*p-1) (p % wheel (2*p*p-1)))

theorem proof : Nodes.PairStep.Claim → Nodes.EgyptExact.Claim →
    Nodes.EgyptLift.Claim → Claim := by
  intro step exactPair lift p gt prime
  rw [step, exactPair p gt prime]
  constructor
  · rintro ⟨h,x,a,b,pair⟩
    have := (lift p h x a b pair).2.1
    exact ⟨h,x,a,b,pair,by omega⟩
  · rintro ⟨h,x,a,b,pair,_⟩
    exact ⟨h,x,a,b,pair⟩

end Nodes.PairBound
