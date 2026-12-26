import Nodes.PairTest
import Nodes.ModStepRefine

namespace Nodes.PairStep
open Axon.Egypt Nodes.PairTest Nodes.ModStepRefine

/-- Accumulate all coprime divisor-pair tests through modulus A.
The residue is taken modulo A!, and n is the cutoff for stored shifts. -/
def marked (n : Nat) : Nat → Nat → Prop
  | 0, _ => False
  | A+1, r => marked n A (r % wheel A) ∨ matchesAt n (A+1) (r % (A+1))

def Claim : Prop := ∀ A n : Nat, marked n A (n % wheel A) ↔
  ∃ h x a b : Nat, PairAt n h x a b ∧ 4*(a*b) ≤ A

theorem proof : Nodes.PairTest.Claim → Claim := by
  intro test A
  induction A with
  | zero =>
    intro n
    refine ⟨False.elim, ?_⟩
    rintro ⟨_, _, a, b, ⟨_, _, _, bp, order, _⟩, le⟩
    have := Nat.mul_pos (show 0 < a by omega) bp
    omega
  | succ A ih =>
    intro n
    rw [marked, wheel, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (wheel A) (A+1)),
        Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left (A+1) (wheel A)), ih, test]
    constructor
    · rintro (⟨h,x,a,b,pair,le⟩ | ⟨h,x,a,b,pair,eq⟩) <;> exact ⟨h,x,a,b,pair,by omega⟩
    · rintro ⟨h,x,a,b,pair,le⟩
      by_cases last : A+1 = 4*(a*b)
      · exact Or.inr ⟨h,x,a,b,pair,last⟩
      · exact Or.inl ⟨h,x,a,b,pair,by omega⟩

end Nodes.PairStep
