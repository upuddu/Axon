import Nodes.ModStepCross

namespace Nodes.ModStepTransfer

/-- Covering even one new progression by membership in old progressions
    requires all the old residues, even if a finite prefix is ignored. -/
def Claim : Prop := ∀ (a s B : Nat) (old : Nat → Prop), 0 < a → s < a+1 →
    ((∀ n : Nat, B ≤ n → n % (a+1) = s → old (n % a)) ↔
      ∀ r : Nat, r < a → old r)

theorem proof : Nodes.ModStepCross.Claim → Claim := by
  intro cross a s B old ha hs
  constructor
  · intro cover r hr
    obtain ⟨n, hn, h₁, h₂⟩ := cross a r s B hr hs
    rw [←h₁]
    exact cover n hn h₂
  · exact fun all n _ _ => all _ (Nat.mod_lt n ha)

end Nodes.ModStepTransfer
