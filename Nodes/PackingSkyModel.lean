import Nodes.PackingModel

/-! Masked boards. Sweep width-k intervals independently along each band floor.
The same list supplies a packing of cells and the origins of a square cover. -/

namespace Nodes.PackingSkyModel
open Nodes.PackingModel

abbrev Mask := Cell → Bool

/-- A mask for a board with arbitrary, possibly zero, column heights. -/
def skyline (height : Nat → Nat) : Mask :=
  fun p => decide (p.2 < height p.1)

/-- Every allowed cell has an allowed cell directly below it on its band's floor.
Intermediate cells may be missing. -/
def supported (k : Nat) (mask : Mask) : Prop :=
  ∀ p : Cell, mask p → mask (p.1, p.2 / k * k)

def fits (w h k : Nat) (mask : Mask) (ps : List Cell) : Prop :=
  valid w h k ps ∧ ∀ p ∈ ps, mask p = true

/-- The half-open square based at a. It can extend beyond the board. -/
def inBox (k : Nat) (a p : Cell) : Prop :=
  a.1 ≤ p.1 ∧ p.1 < a.1 + k ∧ a.2 ≤ p.2 ∧ p.2 < a.2 + k

def covers (w h k : Nat) (mask : Mask) (boxes : List Cell) : Prop :=
  ∀ p : Cell, inside w h p → mask p → ∃ a ∈ boxes, inBox k a p

/-- Select the first eligible column, then skip the next k − 1 columns. -/
def scan (k next : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if next ≤ x then x :: scan k (x + k) xs else scan k next xs

def columns (w k : Nat) (mask : Mask) (j : Nat) : List Nat :=
  (List.range w).filter fun x => mask (x, j * k)

def anchors (w h k : Nat) (mask : Mask) : List Cell :=
  (List.range (bands h k)).flatMap fun j =>
    (scan k 0 (columns w k mask j)).map fun x => (x, j * k)

def score (w h k : Nat) (mask : Mask) : Nat :=
  ((List.range (bands h k)).map fun j => (scan k 0 (columns w k mask j)).length).sum

/-- The maximum packing size and minimum square cover size coincide.
The algorithm supplies witnesses for both optima. -/
def exactOptima (w h k : Nat) (mask : Mask) : Prop :=
  let solution := anchors w h k mask
  let n := score w h k mask
  solution.length = n ∧ fits w h k mask solution ∧ covers w h k mask solution ∧
  (∀ ps, fits w h k mask ps → ps.length ≤ n) ∧
  (∀ cs, covers w h k mask cs → n ≤ cs.length)

end Nodes.PackingSkyModel
