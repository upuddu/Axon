import Nodes.EgyptModel

namespace Axon.Egypt

/-- All the divisor residues lie in a single specified list. -/
def Supported (M h : Nat) (classes : List Nat) : Prop :=
  ∀ d : Nat, d ∣ M → d % h ∈ classes

/-- Residues of divisors of M must avoid opposites after multiplication by
the scale factors in L. Ignore equal residues to ensure distinctness. -/
abbrev Fits (h : Nat) (L : List Nat) (r t : Nat) : Prop :=
  ∀ i ∈ L, ∀ j ∈ L, i*r % h ≠ j*t % h → (i*r+j*t) % h ≠ 0

/-- The square classes or one of three small exceptional sets.
Zero is included for inputs divisible by the modulus. -/
def Sparse (M h p q a b : Nat) (squares : List Nat) : Prop :=
  Supported M h squares ∨ Supported M h [0,1,p,q] ∨
  Supported M h [0,1,p,a] ∨ Supported M h [0,1,q,b]

/-- Four restrictions imposed by the shifts 3, 7, 11 and 23. -/
def FamilyRestrictions (n : Nat) : Prop :=
  Supported (n*((n+3)/4)) 3 [0,1] ∧
  Supported (n*((n+7)/8)) 7 [0,1,2,4] ∧
  Sparse (n*((n+11)/12)) 11 2 6 4 3 [0,1,3,4,5,9] ∧
  Sparse (n*((n+23)/24)) 23 5 14 2 12 [0,1,2,3,4,6,8,9,12,13,16,18]

/-- A failed restriction or a pair at either of the remaining two shifts. -/
def PairCover (n : Nat) : Prop :=
  23 ≤ n ∧ n % 24 = 1 ∧ (¬ FamilyRestrictions n ∨
    ∃ h x a b : Nat, (h = 15 ∨ h = 19) ∧ n+h = 4*x ∧
      0 < b ∧ b < a ∧ a ∣ n*x ∧ b ∣ n*x ∧ h ∣ a+b)

end Axon.Egypt
