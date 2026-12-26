import Nodes.PackingGapModel

namespace Nodes.PackingGapUpper
open Nodes.PackingModel Nodes.PackingSkyModel Nodes.PackingGapModel

def Claim : Prop := ∀ ps, fits 5 4 3 five ps → ps.length ≤ 2

private theorem noTriple : ∀ a ∈ cycle, ∀ b ∈ cycle, ∀ c ∈ cycle,
    ¬ (apart 3 a b ∧ apart 3 a c ∧ apart 3 b c) := by
  unfold apart
  decide

theorem proof : Claim := by
  intro ps valid
  match ps with
  | [] | [_] | [_, _] => simp
  | a :: b :: c :: rest =>
    obtain ⟨⟨_, separated⟩, allowed⟩ := valid
    simp only [five, List.contains_iff_mem, List.forall_mem_cons] at allowed
    obtain ⟨ha, hb, hc, _⟩ := allowed
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp separated
    obtain ⟨second, _⟩ := List.pairwise_cons.mp tail
    exact False.elim (noTriple a ha b hb c hc
      ⟨first b (by simp), first c (by simp), second c (by simp)⟩)

end Nodes.PackingGapUpper
