import Nodes.PackingUpper
import Nodes.PackingLower

namespace Nodes.Packing
open Nodes.PackingModel

/-- Exact optimum for every rectangular board and every positive spacing. -/
def Claim : Prop :=
  ∀ w h k : Nat, 0 < k →
    (∀ points, valid w h k points → points.length ≤ capacity w h k) ∧
    (∃ points, valid w h k points ∧ points.length = capacity w h k)

theorem proof : Nodes.PackingUpper.Claim → Nodes.PackingLower.Claim → Claim := by
  intro upper lower w h k hk
  exact ⟨upper w h k hk, lattice w h k, lower w h k hk⟩

end Nodes.Packing
