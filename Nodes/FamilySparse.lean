import Nodes.FamilyTable

namespace Nodes.FamilySparse
open Axon.Egypt

/-- Turn three checked rows into a restriction on the entire divisor set. -/
def Claim : Prop := ∀ M h p q a b : Nat, ∀ L sq : List Nat, 1 < h →
  Nodes.FamilyTable.Rows h L p q a b sq →
  (∀ d e : Nat, d ∣ M → e ∣ M → Fits h L (d%h) (e%h)) →
  Sparse M h p q a b sq

theorem proof : Claim := by
  intro M h p q a b L sq hh rows fit
  have row (d : Nat) (hd : d ∣ M) :=
    rows ⟨d%h, Nat.mod_lt d (by omega)⟩
      (by simpa only [Nat.mod_eq_of_lt hh] using fit d 1 hd (Nat.one_dvd _))
  have fromClass (c : Nat) (found : ∃ e, e ∣ M ∧ e % h = c)
      (d : Nat) (hd : d ∣ M) : Fits h L (d%h) c := by
    obtain ⟨e, he, rfl⟩ := found
    exact fit d e hd he
  by_cases hp : ∃ d, d ∣ M ∧ d % h = p
  · by_cases hq : ∃ d, d ∣ M ∧ d % h = q
    · exact Or.inr (Or.inl fun d hd =>
        (row d hd).2.2.2 (fromClass p hp d hd) (fromClass q hq d hd))
    · exact Or.inr (Or.inr (Or.inl fun d hd =>
        ((row d hd).2.1 (fromClass p hp d hd)).resolve_right fun eq => hq ⟨d,hd,eq⟩))
  · by_cases hq : ∃ d, d ∣ M ∧ d % h = q
    · exact Or.inr (Or.inr (Or.inr fun d hd =>
        ((row d hd).2.2.1 (fromClass q hq d hd)).resolve_right fun eq => hp ⟨d,hd,eq⟩))
    · left
      intro d hd
      rcases (row d hd).1 with sq | ep | eq
      · exact sq
      · exact False.elim (hp ⟨d,hd,ep⟩)
      · exact False.elim (hq ⟨d,hd,eq⟩)

end Nodes.FamilySparse
