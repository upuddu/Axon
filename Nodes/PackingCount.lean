import Nodes.PackingModel

namespace Nodes.PackingCount
open Nodes.PackingModel

/-- A finite pigeonhole bound. The list of slots may even repeat entries. -/
def Claim : Prop :=
  ∀ used slots : List Cell, used.Nodup → used ⊆ slots → used.length ≤ slots.length

theorem proof : Claim := by
  intro used
  induction used with
  | nil => intro slots _ _; exact Nat.zero_le _
  | cons a rest ih =>
    intro slots hn hs
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hn
    have ha : a ∈ slots := hs (by simp)
    have sub : rest ⊆ slots.erase a := by
      intro b hb
      have hne : b ≠ a := by
        intro heq
        exact fresh (heq ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem _ hb))
    have bound := ih _ tail sub
    rw [List.length_erase_of_mem ha] at bound
    have pos := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

end Nodes.PackingCount
