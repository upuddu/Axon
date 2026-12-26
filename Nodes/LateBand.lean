import Nodes.LateClass
import Nodes.LateAvoid
import Nodes.LateNoOffset
import Nodes.LateNoPair
import Nodes.ModStepInduction
import Nodes.PairStep

namespace Nodes.LateBand
open Axon.Egypt Nodes.ModStepRefine Nodes.PairStep

/-- A success that evades every one of three bounded searches. -/
def Delayed (K n : Nat) : Prop :=
  n%840 = 1 ∧
  (∀ a, a ≤ 4*K → ¬ covered a (n % wheel a)) ∧
  (∀ k c, k ≤ K → ¬ Offset n k c) ∧
  (∀ a, a ≤ 4*K → ¬ marked n a (n % wheel a)) ∧
  (∃ q, 4*K < q ∧ covered q (n % wheel q)) ∧ Solution n

def Claim : Prop := ∀ K : Nat, ∃ d r : Nat, 0 < d ∧ r.Coprime d ∧
  ∀ n : Nat, 4 < n → n % d = r % d → Delayed K n

theorem proof : Nodes.LateClass.Claim → Nodes.LateAvoid.Claim →
    Nodes.LateNoOffset.Claim → Nodes.LateNoPair.Claim → Nodes.ModStepRefine.Claim →
    Nodes.ModStepInduction.Claim → Nodes.PairStep.Claim → Claim := by
  intro build avoid noOffset noPair table sound step K
  obtain ⟨d,r,q,pos,cop,large,band⟩ := build K
  refine ⟨d,r,pos,cop,?_⟩
  intro n hn eq
  obtain ⟨rem, old, hitq⟩ := band n hn eq
  have success := (table q n).mpr ⟨q, Nat.le_refl _, hitq⟩
  have odd : n%2 = 1 := by
    rw [← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 840), rem]
  refine ⟨rem, ?_, ?_, ?_, ⟨q, large, success⟩, sound n q hn odd success⟩
  · intro a ha mark
    obtain ⟨t, le, test⟩ := (table a n).mp mark
    have := test.1
    exact avoid n t (by omega) (old t (by omega) (by omega)) test
  · intro k c le cert
    have := cert.1
    exact noOffset n k c (old _ (by omega) (by omega)) cert
  · intro A bound mark
    obtain ⟨h,x,a,b,pair,le⟩ := (step A n).mp mark
    have bp := pair.2.2.2.1
    have lt := pair.2.2.2.2.1
    have := Nat.mul_pos (show 0 < a by omega) bp
    exact noPair n h x a b (old _ (by omega) (by omega)) pair

end Nodes.LateBand
