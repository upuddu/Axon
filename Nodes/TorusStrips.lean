import Nodes.TorusMinimum
import Nodes.TorusTotals
import Nodes.TorusBuild
open Axon.Torus

namespace Nodes.TorusStrips

/-- With one common horizontal phase, minimize each column separately.
The lower bound only needs agreement on the fundamental rectangle. -/
def Claim : Prop := ∀ w h k p, 0 < k →
  (∀ a (b : Nat → Nat), a < k → (∀ i, b i < k) →
    columns w h k p ≤ cost w h p (constant a) (fun i _ => b i)) ∧
  (∃ x y, Full w h k x y ∧ cost w h p x y = columns w h k p)

theorem proof : Nodes.TorusMinimum.Claim → Nodes.TorusTotals.Claim →
    Nodes.TorusBuild.Claim → Claim := by
  intro minimum sums build w h k p hk
  let value := fun a => total w fun i => best k (strip h p a i)
  constructor
  · intro a b ha hb
    refine Nat.le_trans ((minimum k hk value).2 a ha) ?_
    exact sums.1 w _ _ fun i _ => (minimum k hk (strip h p a i)).2 (b i) (hb i)
  · obtain ⟨a, ha, he⟩ := (minimum k hk value).1
    have choices : ∀ i, ∃ b, b < k ∧ strip h p a i b = best k (strip h p a i) :=
      fun i => (minimum k hk (strip h p a i)).1
    let b := fun i => Classical.choose (choices i)
    have hb (i) : b i < k ∧ strip h p a i (b i) = best k (strip h p a i) :=
      Classical.choose_spec (choices i)
    refine ⟨constant a, col w b, build w h k a b ha (fun i => (hb i).1), ?_⟩
    change (total w fun i => strip h p a i (b (i%w))) = best k value
    rw [← he]
    have eq (i) (hi : i < w) : strip h p a i (b (i%w)) = best k (strip h p a i) := by
      rw [Nat.mod_eq_of_lt hi, (hb i).2]
    exact Nat.le_antisymm (sums.1 _ _ _ fun i hi => Nat.le_of_eq (eq i hi))
      (sums.1 _ _ _ fun i hi => Nat.le_of_eq (eq i hi).symm)

end Nodes.TorusStrips
