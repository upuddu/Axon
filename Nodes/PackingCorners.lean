import Nodes.PackingModel

namespace Nodes.PackingCorners
open Nodes.PackingModel

def Claim : Prop :=
  ∀ k : Nat, ∀ p q : Cell, p ≠ q → apart k (corner k p) (corner k q)

private theorem step {x y : Nat} (k : Nat) (h : x < y) : x * k + k ≤ y * k := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right k h

theorem proof : Claim := by
  intro k p q hne
  unfold apart corner
  rcases Nat.lt_trichotomy p.1 q.1 with h | hx | h
  · exact Or.inl (step k h)
  · rcases Nat.lt_trichotomy p.2 q.2 with h | hy | h
    · exact Or.inr (Or.inr (Or.inl (step k h)))
    · exact False.elim (hne (Prod.ext hx hy))
    · exact Or.inr (Or.inr (Or.inr (step k h)))
  · exact Or.inr (Or.inl (step k h))

end Nodes.PackingCorners
