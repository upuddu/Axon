import Nodes.PackingScanRange

namespace Nodes.PackingScanSpacing
open Nodes.PackingSkyModel

def Claim : Prop :=
  ∀ (k next : Nat) (xs : List Nat), (scan k next xs).Pairwise fun x y => x + k ≤ y

theorem proof : Nodes.PackingScanRange.Claim → Claim := by
  intro rangeSpec k next xs
  induction xs generalizing next with
  | nil => simp [scan]
  | cons x xs ih =>
    rw [scan]
    split
    · exact List.pairwise_cons.mpr ⟨fun y hy => (rangeSpec _ _ _ y hy).2, ih _⟩
    · exact ih _

end Nodes.PackingScanSpacing
