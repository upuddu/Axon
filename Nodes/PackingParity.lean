import Nodes.PackingMaskModel

namespace Nodes.PackingParity
open Nodes.PackingModel Nodes.PackingMaskModel

/-- Moving a separated pair within their vertical band segments is safe
when the two bands have the same parity. -/
def Claim : Prop :=
  ∀ (k : Nat) (p q a b : Cell), 0 < k → apart k p q → evenBand k p = evenBand k q →
    a.1 = p.1 → a.2 / k = p.2 / k → b.1 = q.1 → b.2 / k = q.2 / k → apart k a b

private theorem vertical {k x y u v : Nat} (hk : 0 < k) (gap : x + k ≤ y)
    (parity : (x / k % 2 == 0) = (y / k % 2 == 0))
    (hu : u / k = x / k) (hv : v / k = y / k) : u + k ≤ v := by
  have step : (x + k) / k ≤ y / k := Nat.div_le_div_right gap
  rw [Nat.add_div_right _ hk] at step
  have same : x / k % 2 = 0 ↔ y / k % 2 = 0 := by
    simpa using Bool.eq_iff_iff.mp parity
  apply Nat.le_of_not_gt
  intro h
  have bound : v / k ≤ (u + k) / k := Nat.div_le_div_right (Nat.le_of_lt h)
  rw [Nat.add_div_right _ hk] at bound
  omega

theorem proof : Claim := by
  intro k p q a b hk sep parity ax ay bx by'
  rcases sep with gap | gap | gap | gap
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (vertical hk gap parity ay by')))
  · exact Or.inr (Or.inr (Or.inr (vertical hk gap parity.symm by' ay)))

end Nodes.PackingParity
