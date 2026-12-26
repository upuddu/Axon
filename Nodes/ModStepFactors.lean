namespace Nodes.ModStepFactors

/-- Order a factor pair of 4n+1. Both factors are 3 mod 4, and odd n
    rules out equality because an odd square is 1 mod 8. -/
def Claim : Prop := ∀ n q : Nat, n % 2 = 1 → q % 4 = 3 → q ∣ 4*n + 1 →
  ∃ a b : Nat, a % 4 = 3 ∧ a+4 ≤ b ∧ 4*n+1 = a*b

theorem proof : Claim := by
  rintro n q odd hq ⟨r, hr⟩
  have hr₄ : r % 4 = 3 := by
    have e := congrArg (· % 4) hr
    rw [Nat.mul_mod q, hq] at e
    omega
  have ne : q ≠ r := by
    intro eq
    subst r
    have e := congrArg (· % 8) hr
    rw [Nat.mul_mod q] at e
    have h : q % 8 = 3 ∨ q % 8 = 7 := by omega
    rcases h with h | h <;> rw [h] at e <;> omega
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact ⟨q, r, hq, by omega, hr⟩
  · exact ⟨r, q, hr₄, by omega, hr.trans (Nat.mul_comm q r)⟩

end Nodes.ModStepFactors
