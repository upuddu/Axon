import Nodes.EgyptModel

namespace Nodes.EgyptWheel
open Axon.Egypt

def Claim : Prop := ∀ n : Nat, n%24 = 1 →
  (n%5 = 1 ∨ n%5 = 4) → (n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 4) → Remaining n

theorem proof : Claim := by
  intro n h h₅ h₇
  unfold Remaining
  have congr : n%840 = 24 * (n%840 / 24) + 1 := by
    have eq := Nat.mod_add_div (n%840) 24
    rw [Nat.mod_mod_of_dvd _ (by decide : 24 ∣ 840), h, Nat.add_comm] at eq
    exact eq.symm
  have bound : n%840 / 24 < 35 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 24)).mpr (Nat.mod_lt n (by decide : 0 < 840))
  have check : ∀ i : Fin 35,
      let r := 24*i.val + 1
      (r%5 = 1 ∨ r%5 = 4) → (r%7 = 1 ∨ r%7 = 2 ∨ r%7 = 4) →
      r = 1 ∨ r = 121 ∨ r = 169 ∨ r = 289 ∨ r = 361 ∨ r = 529 := by decide
  specialize check ⟨_, bound⟩
  dsimp only at check
  rw [←congr] at check
  rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 840), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 840)] at check
  exact check h₅ h₇

end Nodes.EgyptWheel
