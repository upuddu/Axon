import Nodes.PackingSkyModel

namespace Nodes.PackingScanCover
open Nodes.PackingSkyModel

/-- The scan covers every eligible input with a half-open interval of length k. -/
def Claim : Prop :=
  ∀ k : Nat, 0 < k → ∀ (next : Nat) (xs : List Nat), xs.Pairwise (· < ·) →
    ∀ y ∈ xs, next ≤ y → ∃ a ∈ scan k next xs, a ≤ y ∧ y < a + k

theorem proof : Claim := by
  intro k hk next xs
  induction xs generalizing next with
  | nil => simp
  | cons x xs ih =>
    intro sorted y hy bound
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    rw [scan]
    split
    · rcases List.mem_cons.mp hy with rfl | mem
      · exact ⟨_, List.mem_cons_self, Nat.le_refl _, by omega⟩
      · by_cases far : x + k ≤ y
        · obtain ⟨a, ha, hit⟩ := ih _ tail y mem far
          exact ⟨a, List.mem_cons_of_mem _ ha, hit⟩
        · exact ⟨x, List.mem_cons_self, Nat.le_of_lt (first _ mem), Nat.lt_of_not_le far⟩
    · rcases List.mem_cons.mp hy with rfl | mem
      · omega
      · exact ih _ tail y mem bound

end Nodes.PackingScanCover
