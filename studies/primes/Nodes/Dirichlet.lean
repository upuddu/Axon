import Mathlib.NumberTheory.LSeries.PrimesInAP
import Nodes.EgyptModel

namespace Nodes.Dirichlet

/-- Dirichlet's theorem in the elementary language of the Erdős–Straus tree. -/
def Claim : Prop := ∀ B d r : Nat, 0 < d → r.Coprime d →
  ∃ p : Nat, B < p ∧ Axon.Egypt.Prime p ∧ p % d = r % d

theorem proof : Claim := by
  intro B d r hd cop
  obtain ⟨p, gt, prime, residue⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B hd.ne' cop
  exact ⟨p, gt, ⟨prime.two_le, fun _ div => (Nat.dvd_prime prime).mp div⟩, residue⟩

end Nodes.Dirichlet
