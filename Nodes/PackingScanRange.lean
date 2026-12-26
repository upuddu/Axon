import Nodes.PackingSkyModel

namespace Nodes.PackingScanRange
open Nodes.PackingSkyModel

def Claim : Prop :=
  ∀ (k next : Nat) (xs : List Nat), ∀ y ∈ scan k next xs, y ∈ xs ∧ next ≤ y

theorem proof : Claim := by
  intro k next xs
  induction xs generalizing next with
  | nil => simp [scan]
  | cons x xs ih =>
    intro y hy
    rw [scan] at hy
    split at hy
    · rcases List.mem_cons.mp hy with rfl | tail
      · exact ⟨List.mem_cons_self, by assumption⟩
      · obtain ⟨mem, bound⟩ := ih _ _ tail
        exact ⟨List.mem_cons_of_mem _ mem, by omega⟩
    · obtain ⟨mem, bound⟩ := ih _ _ hy
      exact ⟨List.mem_cons_of_mem _ mem, bound⟩

end Nodes.PackingScanRange
