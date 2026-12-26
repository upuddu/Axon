import Nodes.PackingMaskModel

namespace Nodes.PackingProjection
open Nodes.PackingModel Nodes.PackingSkyModel Nodes.PackingMaskModel

def Claim : Prop :=
  ∀ (w h k : Nat) (mask : Mask), 0 < k →
    supported k (filled h k mask) ∧
    (∀ p, inside w h p → mask p → filled h k mask p) ∧
    (∀ p, inside w h p → filled h k mask p →
      let q := restore h k mask p
      inside w h q ∧ mask q ∧ q.1 = p.1 ∧ q.2 / k = p.2 / k)

theorem proof : Claim := by
  intro w h k mask hk
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simpa [filled, witness, Nat.mul_div_left _ hk] using hp
  · intro p hp ok
    unfold filled witness
    rw [List.isSome_find?]
    exact List.any_eq_true.mpr ⟨p.2, List.mem_range.mpr hp.2, by simp [ok]⟩
  · intro p hp ok
    unfold filled at ok
    unfold restore
    cases hw : witness h k mask p with
    | none => simp [hw] at ok
    | some y =>
      unfold witness at hw
      have hit := List.find?_some hw
      obtain ⟨band, allowed⟩ := Bool.and_eq_true_iff.mp hit
      exact ⟨⟨hp.1, List.mem_range.mp (List.mem_of_find?_eq_some hw)⟩, allowed, rfl,
             eq_of_beq band⟩

end Nodes.PackingProjection
