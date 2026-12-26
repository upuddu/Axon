import Nodes.TorusStrips
import Nodes.TorusRigid
import Nodes.TorusTranspose
open Axon.Torus

namespace Nodes.Torus

/-- Minimum cost among all full k-separated periodic packings, with an
arbitrary natural cost at each site of the fundamental rectangle. -/
def Claim : Prop := ∀ w h k p, 0 < w → 0 < h → 0 < k →
  (∀ x y, Full w h k x y → optimum w h k p ≤ cost w h p x y) ∧
  ∃ x y, Full w h k x y ∧ cost w h p x y = optimum w h k p

theorem proof : Nodes.TorusStrips.Claim → Nodes.TorusRigid.Claim →
    Nodes.TorusTranspose.Claim → Nodes.TorusLines.Claim → Nodes.TorusTotals.Claim →
    Claim := by
  intro strips rigid flip lines sums w h k p hw hh hk
  obtain ⟨cl, ca⟩ := strips w h k p hk
  obtain ⟨rl, ra⟩ := strips h w k (swap p) hk
  unfold optimum
  constructor
  · intro x y cfg
    obtain ⟨rx, cy⟩ := lines _ _ _ _ _ hw hh cfg
    rcases rigid _ _ _ _ _ hw hh cfg with hX | hY
    · have hY : y = fun i _ => y i 0 := funext fun i => funext (cy i)
      rw [hX, hY]
      exact Nat.le_trans (Nat.min_le_left _ _) (cl _ _ (cfg.xlt 0 0) fun i => cfg.ylt i 0)
    · rw [sums.2, hY]
      have hX : (fun i j => x j i) = fun i _ => x 0 i :=
        funext fun i => funext fun j => rx j i
      rw [hX]
      exact Nat.le_trans (Nat.min_le_right _ _) (rl _ _ (cfg.ylt 0 0) fun i => cfg.xlt 0 i)
  · rcases Nat.le_total (columns w h k p) (columns h w k (swap p)) with lef | rig
    · rw [Nat.min_eq_left lef]; exact ca
    · obtain ⟨x, y, full, eq⟩ := ra
      refine ⟨_, _, flip _ _ _ _ _ full, ?_⟩
      rw [Nat.min_eq_right rig, sums.2]
      exact eq
end Nodes.Torus
