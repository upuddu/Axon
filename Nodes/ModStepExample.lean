import Nodes.ModStepInduction

namespace Nodes.ModStepExample
open Axon.Egypt Nodes.ModStepRefine

/-- An entire subprogression of Mordell's 169 class first passes at stage 11. -/
def Claim : Prop := ∀ n : Nat, n % 9240 = 1009 →
    Remaining n ∧ ¬ covered 10 (n % wheel 10) ∧ covered 11 (n % wheel 11) ∧ Solution n

theorem proof : Nodes.ModStepRefine.Claim → Nodes.ModStepInduction.Claim → Claim := by
  intro refine_table solve n h
  have eleven : covered 11 (n % wheel 11) := by
    apply (refine_table 11 n).mpr
    refine ⟨11, by decide, by decide, Or.inr (Or.inr ?_)⟩
    exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  refine ⟨?_, ?_, eleven, solve n 11 (by omega) (by omega) eleven⟩
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · intro detect
    obtain ⟨q, bound, hq, hd⟩ := (refine_table 10 n).mp detect
    have choices : q = 3 ∨ q = 7 := by omega
    rcases choices with rfl | rfl <;> simp only [Nat.dvd_iff_mod_eq_zero] at hd <;> omega

end Nodes.ModStepExample
