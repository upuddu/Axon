import Nodes.EgyptModel

namespace Nodes.EgyptEven
open Axon.Egypt

def Claim : Prop := ∀ n, 2 < n → n % 2 = 0 → Solution n

theorem proof : Claim := by
  intro n hn h
  obtain ⟨m, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr h
  refine ⟨m, m+1, m*(m+1), by omega, by omega, ?_, by grind⟩
  simpa using Nat.mul_lt_mul_of_pos_right (show 1 < m by omega) (show 0 < m+1 by omega)

end Nodes.EgyptEven
