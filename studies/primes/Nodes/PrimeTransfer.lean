import Nodes.Dirichlet
import Nodes.ModStepCross

namespace Nodes.PrimeTransfer

/-- Among primes past both the old modulus and a cutoff, a new reduced
class is covered by old classes alone iff all old reduced classes work. -/
def Claim : Prop := ∀ (a s B : Nat) (old : Nat → Prop),
  0 < a → s < a+1 → s.Coprime (a+1) →
  ((∀ p : Nat, B < p → a < p → Axon.Egypt.Prime p → p % (a+1) = s → old (p % a)) ↔
    ∀ r : Nat, r < a → r.Coprime a → old r)

private theorem reduce (n d : Nat) : (n%d).Coprime d ↔ n.Coprime d := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [← Nat.gcd_rec, Nat.gcd_comm d n]

theorem proof : Nodes.Dirichlet.Claim → Nodes.ModStepCross.Claim → Claim := by
  intro dirichlet cross a s B old ha hs cop
  constructor
  · intro cover r hr rc
    obtain ⟨n,_,ra,sa⟩ := cross a r s 0 hr hs
    have left := (reduce n a).mp (ra.symm ▸ rc : (n%a).Coprime a)
    have right := (reduce n (a+1)).mp (sa.symm ▸ cop : (n%(a+1)).Coprime (a+1))
    obtain ⟨p,gt,prime,eq⟩ := dirichlet (B+a) (a*(a+1)) n
      (Nat.mul_pos ha (by omega)) (left.mul_right right)
    have same (t : Nat) (div : t ∣ a*(a+1)) : p%t = n%t := by
      rw [←Nat.mod_mod_of_dvd p div, ←Nat.mod_mod_of_dvd n div, eq]
    have pa := (same a (Nat.dvd_mul_right _ _)).trans ra
    have ps := (same (a+1) (Nat.dvd_mul_left _ _)).trans sa
    rw [←pa]
    exact cover p (by omega) (by omega) prime ps
  · intro all p _ gt prime _
    apply all (p%a) (Nat.mod_lt p ha)
    apply (reduce p a).mpr
    have le := Nat.gcd_le_right p ha
    exact (prime.2 (p.gcd a) (Nat.gcd_dvd_left p a)).resolve_right (by omega)

end Nodes.PrimeTransfer
