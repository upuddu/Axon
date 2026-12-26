import Nodes.FamilySparse
import Nodes.FamilyCompatible

namespace Nodes.FamilyRestrictions
open Axon.Egypt

/-- Any counterexample that is 1 modulo 24 passes the four residue tests. -/
def Claim : Prop := ∀ n : Nat, 23 ≤ n → n % 24 = 1 → ¬ Solution n →
  Axon.Egypt.FamilyRestrictions n

theorem proof : Nodes.FamilyCompatible.Claim → Nodes.FamilyTable.Claim →
    Nodes.FamilySparse.Claim → Claim := by
  rintro compatible ⟨three, seven, eleven, twentyThree⟩ sparse n hn h24 no
  have fit (h m t : Nat) (L : List Nat) (hle : h ≤ n) (eq : n+h = 4*(m*t))
      (scales : ∀ i ∈ L, i ∣ m) :=
    compatible n h (m*t) m (n*t) L hle eq (by omega) (Nat.mul_left_comm _ _ _) scales no
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    apply three ⟨d%3, Nat.mod_lt _ (by decide)⟩
    exact fit 3 1 ((n+3)/4) [1] (by omega) (by omega) (by decide) d 1 hd (Nat.one_dvd _)
  · intro d hd
    apply seven ⟨d%7, Nat.mod_lt _ (by decide)⟩
    exact fit 7 2 ((n+7)/8) [1,2] (by omega) (by omega) (by decide) d 1 hd (Nat.one_dvd _)
  · exact sparse _ 11 _ _ _ _ _ _ (by decide) eleven
      (fit 11 3 ((n+11)/12) [1,3] (by omega) (by omega) (by decide))
  · exact sparse _ 23 _ _ _ _ _ _ (by decide) twentyThree
      (fit 23 6 ((n+23)/24) [1,2,3,6] (by omega) (by omega) (by decide))

end Nodes.FamilyRestrictions
