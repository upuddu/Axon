import Nodes.FamilyModel

namespace Nodes.FamilyTable
open Axon.Egypt

/-- Constraints obtained from the rows for the residues 1, p and q. -/
abbrev Rows (h : Nat) (L : List Nat) (p q a b : Nat) (sq : List Nat) : Prop :=
  ∀ r : Fin h, Fits h L r.val 1 →
    (r.val ∈ sq ∨ r.val = p ∨ r.val = q) ∧
    (Fits h L r.val p → r.val ∈ [0,1,p,a] ∨ r.val = q) ∧
    (Fits h L r.val q → r.val ∈ [0,1,q,b] ∨ r.val = p) ∧
    (Fits h L r.val p → Fits h L r.val q → r.val ∈ [0,1,p,q])

/-- Kernel checks of small residue tables, independent of the size of n. -/
def Claim : Prop :=
  (∀ r : Fin 3, Fits 3 [1] r.val 1 → r.val ∈ [0,1]) ∧
  (∀ r : Fin 7, Fits 7 [1,2] r.val 1 → r.val ∈ [0,1,2,4]) ∧
  Rows 11 [1,3] 2 6 4 3 [0,1,3,4,5,9] ∧
  Rows 23 [1,2,3,6] 5 14 2 12 [0,1,2,3,4,6,8,9,12,13,16,18]

set_option maxHeartbeats 1000000 in
theorem proof : Claim := by
  unfold Claim
  exact ⟨by decide, by decide, by decide, by decide⟩

end Nodes.FamilyTable
