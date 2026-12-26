import Nodes.Dirichlet
import Nodes.LateBand
import Nodes.PairBound

namespace Nodes.PrimeLate
open Axon.Egypt Nodes.LateBand Nodes.PairStep Nodes.ModStepRefine

/-- For every fixed cutoff, arbitrarily large primes escape both
refinements up to that cutoff, then succeed in each of them. -/
def Claim : Prop := ∀ K B : Nat, ∃ p : Nat, B < p ∧ 4 < p ∧ Axon.Egypt.Prime p ∧
  Delayed K p ∧ 4*K < 2*p*p-1 ∧ marked p (2*p*p-1) (p % wheel (2*p*p-1))

theorem proof : Nodes.Dirichlet.Claim → Nodes.LateBand.Claim → Nodes.PairBound.Claim →
    Claim := by
  intro dirichlet band bound K B
  obtain ⟨d,r,pos,cop,all⟩ := band K
  obtain ⟨p,gt,prime,eq⟩ := dirichlet (B+4) d r pos cop
  have delayed := all p (by omega) eq
  have success := (bound p (by omega) prime).mp delayed.2.2.2.2.2
  exact ⟨p, by omega, by omega, prime, delayed,
    Nat.lt_of_not_ge (fun le => delayed.2.2.2.1 _ le success), success⟩

end Nodes.PrimeLate
