import Init

/-! A finite packing uses one list entry per occupied cell. Positive separation
prevents repeats, so the list length counts occupied cells without multiplicity. -/

namespace Nodes.PackingModel

abbrev Cell := Nat × Nat

def inside (w h : Nat) (p : Cell) : Prop :=
  p.1 < w ∧ p.2 < h

/-- Chebyshev distance at least k, expressed without truncated subtraction. -/
def apart (k : Nat) (p q : Cell) : Prop :=
  p.1 + k ≤ q.1 ∨ q.1 + k ≤ p.1 ∨ p.2 + k ≤ q.2 ∨ q.2 + k ≤ p.2

def valid (w h k : Nat) (points : List Cell) : Prop :=
  (∀ p ∈ points, inside w h p) ∧ points.Pairwise (apart k)

/-- Number of strips, including a possible short final strip. -/
def bands (d k : Nat) : Nat := (d + k - 1) / k

def capacity (w h k : Nat) : Nat := bands w k * bands h k

def grid (w h : Nat) : List Cell :=
  (List.range w).flatMap fun x => (List.range h).map fun y => (x, y)

def block (k : Nat) (p : Cell) : Cell := (p.1 / k, p.2 / k)

def corner (k : Nat) (p : Cell) : Cell := (p.1 * k, p.2 * k)

/-- Construct a packing by selecting the low corner of every block. -/
def lattice (w h k : Nat) : List Cell :=
  (grid (bands w k) (bands h k)).map (corner k)

end Nodes.PackingModel
