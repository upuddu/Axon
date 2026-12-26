import Nodes.EgyptSplit

namespace Nodes.FamilySplit
open Axon.Egypt

/-- Any two distinct divisors with opposite residues give a split. -/
def Claim : Prop := ∀ n h x a b : Nat, h ≤ n → n+h = 4*x →
  0 < b → b < a → a ∣ n*x → b ∣ n*x → h ∣ a+b → Solution n

theorem proof : Nodes.EgyptSplit.Claim → Claim := by
  rintro split n h x a b hn hx hb hba ha' hb' ⟨s, hs⟩
  have bound := Nat.mul_le_mul_right s hn
  refine split n x s a b ⟨hb, hba, by omega, ?_, ?_, ?_⟩
  · rw [Nat.add_assoc, hs, ←Nat.add_mul, hx]
  · rw [Nat.mul_right_comm]
    exact Nat.dvd_mul_right_of_dvd ha' _
  · rw [Nat.mul_right_comm]
    exact Nat.dvd_mul_right_of_dvd hb' _

end Nodes.FamilySplit
