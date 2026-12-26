/-! Weighted domino tilings of a two-row strip with at most one hole per column. -/
namespace Axon.Tile

/-- A column is intact or has a hole in the indicated row. -/
abbrev Column := Option Bool

/-- Horizontal dominoes across a cut occupy exactly this row set. -/
inductive Mask
  | clear
  | single (row : Bool)
  | both

def Mask.has : Mask → Bool → Nat
  | .clear, _ => 0
  | .single r, s => if r = s then 1 else 0
  | .both, _ => 1

def Mask.size : Mask → Nat
  | .clear => 0
  | .single _ => 1
  | .both => 2

def used (c : Column) (l r : Mask) (s : Bool) : Nat :=
  (if c = some s then 1 else 0) + l.has s + r.has s

/-- A vertical domino requires both cells unused. Otherwise each cell must
have exactly one occupant (a hole, an incoming half, or an outgoing half).
Charge horizontal dominoes on their left end only. -/
def localWeight (v h : Nat) (c : Column) (l r : Mask) : Nat :=
  if used c l r false = 0 ∧ used c l r true = 0 then v
  else if used c l r false = 1 ∧ used c l r true = 1 then h ^ r.size
  else 0

/-- Sum over all four masks at every cut. A nonempty final mask overhangs. -/
def sweep (v h : Nat) : List Column → Mask → Nat
  | [], l => match l with
    | .clear => 1
    | _ => 0
  | c :: cs, l =>
    let term := fun r => localWeight v h c l r * sweep v h cs r
    term .clear + term (.single false) + term (.single true) + term .both

def run : Nat → List Column → List Column
  | 0, cs => cs
  | n+1, cs => none :: run n cs

/-- Pair successive holes from left to right, allowing one final unmatched
hole. All lengths are counts of intact columns. -/
inductive Board
  | plain (n : Nat)
  | lone (n : Nat) (row : Bool) (last : Nat)
  | pair (n : Nat) (first : Bool) (gap : Nat) (second : Bool) (rest : Board)

def Board.columns : Board → List Column
  | .plain n => run n []
  | .lone n s k => run n (some s :: run k [])
  | .pair n s g t b => run n (some s :: run g (some t :: b.columns))

def Board.holes : Board → Nat
  | .plain _ => 0
  | .lone .. => 1
  | .pair _ _ _ _ b => 2 + b.holes

def Board.intact : Board → Nat
  | .plain n => n
  | .lone n _ k => n + k
  | .pair n _ g _ b => n + g + b.intact

def weight (v h : Nat) (b : Board) := sweep v h b.columns .clear

def W (v h : Nat) : Nat → Nat
  | 0 => 1
  | 1 => v
  | n+2 => v * W v h (n+1) + h^2 * W v h n

def zigzag : Nat → Bool → Bool
  | 0, s => s
  | n+1, s => zigzag n (!s)

/-- Closed product, independent of the four-mask sweep. -/
def factors (v h : Nat) : Board → Nat
  | .plain n => W v h n
  | .lone .. => 0
  | .pair n s g t b =>
    if zigzag g (!s) = t then 0 else W v h n * (h^(g+1) * factors v h b)

/-- Best weight apart from one compulsory horizontal domino per hole pair. -/
def envelope (v h : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => max (W v h (n+1)) (h * W v h n)

end Axon.Tile

theorem Axon.Tile.induction₂ {P : Nat → Prop} (n : Nat) (zero : P 0) (one : P 1)
    (more : ∀ i, P i → P (i+1) → P (i+2)) : P n := by
  suffices both : P n ∧ P (n+1) from both.1
  induction n with
  | zero => exact ⟨zero, one⟩
  | succ n ih => exact ⟨ih.2, more n ih.1 ih.2⟩
