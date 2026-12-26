import Nodes.PackingSkyModel

namespace Nodes.PackingMaskModel
open Nodes.PackingModel Nodes.PackingSkyModel

/-- Look for an allowed cell in the same column and horizontal band. -/
def witness (h k : Nat) (mask : Mask) (p : Cell) : Option Nat :=
  (List.range h).find? fun y => y / k == p.2 / k && mask (p.1, y)

def filled (h k : Nat) (mask : Mask) : Mask :=
  fun p => (witness h k mask p).isSome

def restore (h k : Nat) (mask : Mask) (p : Cell) : Cell :=
  (p.1, (witness h k mask p).getD p.2)

def evenBand (k : Nat) (p : Cell) : Bool := p.2 / k % 2 == 0

def largerHalf (k : Nat) (ps : List Cell) : List Cell :=
  let evens := ps.filter (evenBand k)
  let odds := ps.filter fun p => !evenBand k p
  if evens.length ≥ odds.length then evens else odds

def boxes (w h k : Nat) (mask : Mask) : List Cell :=
  anchors w h k (filled h k mask)

def placement (w h k : Nat) (mask : Mask) : List Cell :=
  (largerHalf k (boxes w h k mask)).map (restore h k mask)

end Nodes.PackingMaskModel
