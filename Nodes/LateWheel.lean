import Nodes.ModStepRefine
namespace Nodes.LateWheel
open Nodes.ModStepRefine

def Claim : Prop := ∀ a : Nat, 0 < wheel a ∧
  ∀ d : Nat, 0 < d → d ≤ a → d ∣ wheel a

theorem proof : Claim := by
  intro a
  induction a with
  | zero => exact ⟨by decide, fun d hd h => by omega⟩
  | succ a ih =>
    rw [wheel]
    refine ⟨Nat.mul_pos ih.1 (by omega), ?_⟩
    intro d hd h
    by_cases he : d = a+1
    · rw [he]; exact Nat.dvd_mul_left _ _
    exact Nat.dvd_mul_right_of_dvd (ih.2 d hd (by omega)) _
end Nodes.LateWheel
