import Nodes.Dirichlet
import Nodes.EgyptClasses

namespace Nodes.PrimeSpread
open Axon.Egypt

/-- From one solution at an odd prime, obtain a whole reduced class
with arbitrarily large prime solutions and an explicit period bound. -/
def Claim : Prop := ∀ p : Nat, 2 < p → Axon.Egypt.Prime p → Solution p →
  ∃ d h : Nat, 0 < d ∧ d < 2*p*p ∧ p.Coprime d ∧ h < p ∧
    (∀ m : Nat, h < m → m%d = p%d → Solution m) ∧
    ∀ B : Nat, ∃ q : Nat, B < q ∧ Axon.Egypt.Prime q ∧ q%d = p%d ∧ Solution q

theorem proof : Nodes.Dirichlet.Claim → Nodes.EgyptClasses.Claim → Claim := by
  intro dirichlet extend p gt prime solved
  obtain ⟨d,h,pos,lt,cop,small,all⟩ := (extend p gt prime).mp solved
  refine ⟨d,h,pos,lt,cop,small,all,?_⟩
  intro B
  obtain ⟨q,large,primeq,eq⟩ := dirichlet (B+h) d p pos cop
  exact ⟨q, by omega, primeq, eq, all q (by omega) eq⟩

end Nodes.PrimeSpread
