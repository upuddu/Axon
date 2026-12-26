import Nodes.TorusModel
open Axon.Torus

namespace Nodes.TorusMinimum

/-- An executable minimum over a nonempty interval has a realizing index. -/
def Claim : Prop := ∀ n : Nat, 0 < n → ∀ f : Nat → Nat,
  (∃ i, i < n ∧ f i = best n f) ∧ (∀ i, i < n → best n f ≤ f i)

theorem proof : Claim := by
  intro n hn f
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨⟨0, by decide, rfl⟩, fun i h => by rw [show i = 0 by omega]; exact Nat.le_refl _⟩
    | succ n =>
      obtain ⟨⟨i, hi, he⟩, hl⟩ := ih (by omega)
      rw [best]
      constructor
      · by_cases h : best (n+1) f ≤ f (n+1)
        · exact ⟨i, by omega, he.trans (Nat.min_eq_left h).symm⟩
        · exact ⟨n+1, by omega, (Nat.min_eq_right (by omega)).symm⟩
      · intro j hj
        by_cases h : j < n+1
        · exact Nat.le_trans (Nat.min_le_left _ _) (hl j h)
        · rw [show j = n+1 by omega]
          exact Nat.min_le_right _ _
end Nodes.TorusMinimum
