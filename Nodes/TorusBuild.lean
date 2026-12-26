import Nodes.TorusModel
open Axon.Torus

namespace Nodes.TorusBuild

def Claim : Prop := ∀ w h k a b, a < k → (∀ i, b i < k) →
  Full w h k (constant a) (col w b)

private theorem gap {i u : Nat} (hi : i < u) (k : Nat) :
    i * k + k ≤ u * k := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right k hi

theorem proof : Claim := by
  intro w h k a b ha hb
  refine ⟨fun _ _ => ha, fun i _ => hb (i%w), ⟨by intros; rfl, by intros; rfl⟩,
    ⟨?_, by intros; rfl⟩, ?_⟩
  · intro i j
    simp [col, Nat.add_mod_right]
  intro i j u v diff
  simp only [Nodes.PackingModel.apart, site, constant, col]
  rcases Nat.lt_trichotomy i u with h | rfl | h
  · have := gap h k; omega
  · rcases Nat.lt_or_gt_of_ne (diff.resolve_left (by simp)) with h | h
    · have := gap h k; omega
    · have := gap h k; omega
  · have := gap h k; omega

end Nodes.TorusBuild
