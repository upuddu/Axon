import Nodes.PackingModel

namespace Nodes.PackingGrid
open Nodes.PackingModel

def Claim : Prop :=
  ∀ w h : Nat, (grid w h).length = w * h ∧ (grid w h).Nodup ∧
    ∀ p : Cell, p ∈ grid w h ↔ inside w h p

theorem proof : Claim := by
  intro w h
  unfold grid
  refine ⟨?_, ?_, ?_⟩
  · have size (xs : List Nat) :
        (xs.flatMap fun x => (List.range h).map fun y => (x, y)).length = xs.length * h := by
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
    simpa using size (List.range w)
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      exact List.pairwise_lt_range.imp fun h eq => Nat.ne_of_lt h (congrArg Prod.snd eq)
    · apply List.pairwise_lt_range.imp
      intro a b hab x hx y hy heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact Nat.ne_of_lt hab (congrArg Prod.fst heq)
  · rintro ⟨x, y⟩
    simp [inside]

end Nodes.PackingGrid
