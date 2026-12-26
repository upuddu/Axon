import Nodes.PackingMaskModel

namespace Nodes.PackingHalf
open Nodes.PackingModel Nodes.PackingMaskModel

def Claim : Prop :=
  ∀ (k : Nat) (ps : List Cell),
    (largerHalf k ps).Sublist ps ∧ ps.length ≤ 2 * (largerHalf k ps).length ∧
    ∀ p ∈ largerHalf k ps, ∀ q ∈ largerHalf k ps, evenBand k p = evenBand k q

theorem proof : Claim := by
  intro k ps
  have size : (ps.filter (evenBand k)).length + (ps.filter fun p => !evenBand k p).length =
      ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases h : evenBand k p <;> simp [h] <;> omega
  unfold largerHalf
  dsimp only
  split
  · refine ⟨List.filter_sublist, by omega, ?_⟩
    intro p hp q hq
    exact (List.mem_filter.mp hp).2.trans (List.mem_filter.mp hq).2.symm
  · refine ⟨List.filter_sublist, by omega, ?_⟩
    intro p hp q hq
    have ep : evenBand k p = false := by simpa using (List.mem_filter.mp hp).2
    have eq : evenBand k q = false := by simpa using (List.mem_filter.mp hq).2
    exact ep.trans eq.symm

end Nodes.PackingHalf
