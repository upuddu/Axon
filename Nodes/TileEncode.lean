import Nodes.TileModel

open Axon.Tile
namespace Nodes.TileEncode

/-- Pairing consecutive holes is lossless, even for an odd number of holes. -/
def Claim : Prop := ∀ xs : List Column, ∃ b : Board, b.columns = xs

theorem proof : Claim := by
  intro xs
  suffices agg :
      (∀ n, ∃ b : Board, b.columns = run n xs) ∧
      (∀ n s g, ∃ b : Board, b.columns = run n (some s :: run g xs)) from agg.1 0
  induction xs with
  | nil => exact ⟨fun n => ⟨.plain n, rfl⟩, fun n s g => ⟨.lone n s g, rfl⟩⟩
  | cons c xs ih =>
    cases c with
    | none =>
      have extend (k : Nat) : run k (none :: xs) = run (k+1) xs := by
        induction k with
        | zero => rfl
        | succ k h => exact congrArg (none :: ·) h
      constructor
      · intro n; rw [extend]; exact ih.1 (n+1)
      · intro n s g; rw [extend]; exact ih.2 n s (g+1)
    | some t =>
      refine ⟨fun n => ih.2 n t 0, ?_⟩
      intro n s g
      obtain ⟨b, hb⟩ := ih.1 0
      refine ⟨.pair n s g t b, ?_⟩
      rw [Board.columns, hb]
      rfl

end Nodes.TileEncode
