import Nodes.TorusModel
open Axon.Torus

namespace Nodes.TorusTotals

def Claim : Prop :=
  (∀ n f g, (∀ i, i < n → f i ≤ g i) → total n f ≤ total n g) ∧
  (∀ w h p x y, cost w h p x y = cost h w (swap p) (fun i j => y j i) (fun i j => x j i))

private theorem sumAdd (n : Nat) (f g : Nat → Nat) :
    (total n fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

theorem proof : Claim := by
  constructor
  · intro n f g h
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))
  · intro w h p x y
    unfold cost swap
    induction w with
    | zero =>
      have hz (n : Nat) : (total n fun _ => 0) = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => exact ih
      exact (hz h).symm
    | succ w ih =>
      rw [total, ih]
      simp only [total, sumAdd]
end Nodes.TorusTotals
