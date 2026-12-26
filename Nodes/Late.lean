import Nodes.LateBand

namespace Nodes.Late
open Nodes.LateBand

/-- No fixed stage exhausts even the inputs that the sieve eventually solves. -/
def Claim : Prop := ∀ K B : Nat, ∃ n : Nat, B < n ∧ 4 < n ∧ Delayed K n

theorem proof : Nodes.LateBand.Claim → Claim := by
  intro band K B
  obtain ⟨d,r,pos,_,all⟩ := band K
  have := Nat.le_mul_of_pos_right (B+5) pos
  exact ⟨r+(B+5)*d, by omega, by omega, all _ (by omega) (Nat.add_mul_mod_self_right _ _ _)⟩

end Nodes.Late
