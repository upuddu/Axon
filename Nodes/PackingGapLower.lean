import Nodes.PackingGapModel

namespace Nodes.PackingGapLower
open Nodes.PackingModel Nodes.PackingSkyModel Nodes.PackingGapModel

def Claim : Prop := ∀ cs, covers 5 4 3 five cs → 3 ≤ cs.length

private theorem twoSlots (cs : List Cell) (few : cs.length < 3) :
    ∃ a b : Cell, ∀ p ∈ cs, p = a ∨ p = b := by
  match cs with
  | [] => exact ⟨(0,0), (0,0), by simp⟩
  | [a] => exact ⟨a, a, by simp⟩
  | [a,b] => exact ⟨a, b, by simp⟩
  | _ :: _ :: _ :: _ => simp at few; omega

theorem proof : Claim := by
  intro cs covered
  apply Nat.le_of_not_gt
  intro few
  obtain ⟨a, b, casesAB⟩ := twoSlots cs few
  have hit (p) (hp : inside 5 4 p) (ok : five p) : inBox 3 a p ∨ inBox 3 b p := by
    obtain ⟨c, hc, cp⟩ := covered p hp ok
    rcases casesAB c hc with rfl | rfl
    · exact Or.inl cp
    · exact Or.inr cp
  have h₀ := hit (0,1) (by unfold inside; decide) (by decide)
  have h₁ := hit (1,0) (by unfold inside; decide) (by decide)
  have h₂ := hit (3,0) (by unfold inside; decide) (by decide)
  have h₃ := hit (4,1) (by unfold inside; decide) (by decide)
  have h₄ := hit (2,3) (by unfold inside; decide) (by decide)
  simp only [inBox] at h₀ h₁ h₂ h₃ h₄
  omega

end Nodes.PackingGapLower
