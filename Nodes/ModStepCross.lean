namespace Nodes.ModStepCross

/-- Every pair of residues for consecutive moduli occurs arbitrarily far out. -/
def Claim : Prop := ∀ a r s B : Nat, r < a → s < a+1 →
    ∃ n : Nat, B ≤ n ∧ n % a = r ∧ n % (a+1) = s

theorem proof : Claim := by
  intro a r s B hr hs
  let t := a+1-s
  let n := (a+1)*r + a*t + (a+1)*(B*a)
  refine ⟨n, ?_, ?_, ?_⟩
  · have h₁ := Nat.le_mul_of_pos_right B (show 0 < a by omega)
    have h₂ := Nat.le_mul_of_pos_left (B*a) (show 0 < a+1 by omega)
    unfold n
    omega
  · have eq : n = r + (r+t+(a+1)*B)*a := by unfold n; grind
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · have et : a*t = s + (a-s)*(a+1) := by
      have es : s+(a-s) = a := by omega
      have ht : t = (a-s)+1 := by unfold t; omega
      rw [ht]
      calc
        _ = a*(a-s) + a := by grind
        _ = _ := by rw [Nat.mul_succ (a-s) a, Nat.mul_comm a (a-s)]; omega
    have eq : n = s + (r+(a-s)+B*a)*(a+1) := by unfold n; rw [et]; grind
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

end Nodes.ModStepCross
