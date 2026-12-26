import Nodes.PackingModel

/-! A w × h torus of k × k blocks. Work on its periodic lift so that
separation also tests all wraparound neighbors, including diagonal ones. -/
namespace Axon.Torus

abbrev Phase := Nat → Nat → Nat
abbrev Cost := Nat → Nat → Nat → Nat → Nat

def periodic (w h : Nat) (f : Phase) : Prop :=
  (∀ i j, f (i + w) j = f i j) ∧ (∀ i j, f i (j + h) = f i j)

def site (k : Nat) (x y : Phase) (i j : Nat) : Nat × Nat :=
  (i * k + x i j, j * k + y i j)

structure Full (w h k : Nat) (x y : Phase) : Prop where
  xlt : ∀ i j, x i j < k
  ylt : ∀ i j, y i j < k
  px : periodic w h x
  py : periodic w h y
  sep : ∀ i j u v, i ≠ u ∨ j ≠ v →
    Nodes.PackingModel.apart k (site k x y i j) (site k x y u v)

def constant (a : Nat) : Phase := fun _ _ => a
def col (w : Nat) (b : Nat → Nat) : Phase := fun i _ => b (i % w)
def row (h : Nat) (b : Nat → Nat) : Phase := fun _ j => b (j % h)

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

def best : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | 1, f => f 0
  | n+2, f => min (best (n+1) f) (f (n+1))

def cost (w h : Nat) (p : Cost) (x y : Phase) : Nat :=
  total w fun i => total h fun j => p i j (x i j) (y i j)

/-- Cost of one column at fixed horizontal phase a and vertical phase b. -/
def strip (h : Nat) (p : Cost) (a i b : Nat) := total h fun j => p i j a b

def columns (w h k : Nat) (p : Cost) : Nat :=
  best k fun a => total w fun i => best k (strip h p a i)

def swap (p : Cost) : Cost := fun i j a b => p j i b a

def optimum (w h k : Nat) (p : Cost) :=
  min (columns w h k p) (columns h w k (swap p))

end Axon.Torus
