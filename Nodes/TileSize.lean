import Nodes.TileModel

open Axon.Tile
namespace Nodes.TileSize

/-- Both counters in the compressed board match counts on raw columns. -/
def Claim : Prop := ∀ b : Board,
  b.columns.length = b.holes + b.intact ∧ b.columns.count none = b.intact

theorem proof : Claim := by
  have length (n : Nat) (cs : List Column) : (run n cs).length = n + cs.length := by
    induction n with
    | zero => simp [run]
    | succ n ih => simp only [run, List.length_cons, ih]; omega
  have intact (n : Nat) (cs : List Column) : (run n cs).count none = n + cs.count none := by
    induction n with
    | zero => simp [run]
    | succ n ih => simp [run, ih]; omega
  intro b
  induction b with
  | plain n => simp [Board.columns, Board.holes, Board.intact, length, intact]
  | lone n s g => simp [Board.columns, Board.holes, Board.intact, length, intact]; omega
  | pair n s g t b ih =>
    simp [Board.columns, Board.holes, Board.intact, length, intact, ih]
    omega

end Nodes.TileSize
