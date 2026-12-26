import Nodes.EgyptEven
import Nodes.EgyptScale

namespace Nodes.EgyptPrimes
open Axon.Egypt

/-- It suffices to solve all odd primes. Work with divisors directly. -/
def Claim : Prop :=
  (∀ p, 2 < p → Prime p → Solution p) → ∀ n, 2 < n → Solution n

theorem proof : Nodes.EgyptEven.Claim → Nodes.EgyptScale.Claim → Claim := by
  intro even scale primes n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : n%2 = 0
    · exact even n hn h
    by_cases hp : Prime n
    · exact primes n hn hp
    have nontrivial : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro none
      apply hp
      refine ⟨by omega, ?_⟩
      intro d hd
      by_cases h₁ : d = 1
      · exact Or.inl h₁
      · exact Or.inr (Classical.byContradiction fun h₂ => none ⟨d, hd, h₁, h₂⟩)
    obtain ⟨d, hd, h₁, h₂⟩ := nontrivial
    have dle : d ≤ n := Nat.le_of_dvd (by omega) hd
    have dzero : d ≠ 0 := by intro hf; subst d; simp at hd; omega
    have dtwo : d ≠ 2 := by intro hf; subst d; exact h (Nat.dvd_iff_mod_eq_zero.mp hd)
    exact scale d n (by omega) hd (ih d (by omega) (by omega))

end Nodes.EgyptPrimes
