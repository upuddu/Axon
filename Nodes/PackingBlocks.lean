import Nodes.PackingModel

namespace Nodes.PackingBlocks
open Nodes.PackingModel

def Claim : Prop :=
  ∀ k : Nat, 0 < k → ∀ p q : Cell, apart k p q → block k p ≠ block k q

private theorem nextBand {x y k : Nat} (hk : 0 < k) (h : x + k ≤ y) :
    x / k < y / k := by
  have hdiv : (x + k) / k ≤ y / k := Nat.div_le_div_right h
  rw [Nat.add_div_right _ hk] at hdiv
  exact hdiv

theorem proof : Claim := by
  intro k hk p q sep heq
  have hx : p.1 / k = q.1 / k := congrArg Prod.fst heq
  have hy : p.2 / k = q.2 / k := congrArg Prod.snd heq
  rcases sep with h | h | h | h
  · exact Nat.ne_of_lt (nextBand hk h) hx
  · exact Nat.ne_of_lt (nextBand hk h) hx.symm
  · exact Nat.ne_of_lt (nextBand hk h) hy
  · exact Nat.ne_of_lt (nextBand hk h) hy.symm

end Nodes.PackingBlocks
