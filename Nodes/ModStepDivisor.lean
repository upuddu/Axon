import Nodes.ModStepOffset

namespace Nodes.ModStepDivisor
open Axon.Egypt

/-- The offset c = 1 works with any divisor of n+4 congruent to 3 mod 4. -/
def Claim : Prop := ∀ n : Nat, 4 < n →
  (∃ q : Nat, q % 4 = 3 ∧ q ∣ n + 4) → Solution n

theorem proof : Nodes.ModStepOffset.Claim → Claim := by
  rintro offset n hn ⟨q, hq, hd⟩
  let k := q/4 + 1
  have eq : 4*k-1 = q := by unfold k; omega
  apply offset n k 1 (by unfold k; omega) (by decide) hn (Nat.one_dvd _)
  rw [eq]
  exact hd

end Nodes.ModStepDivisor
