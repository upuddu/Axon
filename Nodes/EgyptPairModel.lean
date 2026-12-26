import Nodes.EgyptModel
namespace Axon.Egypt

/-- A fixed shift and two opposed divisors. No unit fractions in this predicate. -/
def PairAt (n h x a b : Nat) : Prop :=
  0 < h ∧ h < n ∧ n+h = 4*x ∧ 0 < b ∧ b < a ∧
  a.Coprime b ∧ a ∣ n*x ∧ b ∣ n*x ∧ h ∣ a+b

def HasPair (n : Nat) : Prop := ∃ h x a b, PairAt n h x a b
end Axon.Egypt
