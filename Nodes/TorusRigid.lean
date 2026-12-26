import Nodes.TorusLines
open Axon.Torus

namespace Nodes.TorusRigid

/-- Two strict descents would meet at a forbidden diagonal pair. -/
def Claim : Prop := ∀ w h k x y, 0 < w → 0 < h → Full w h k x y →
  x = constant (x 0 0) ∨ y = constant (y 0 0)

theorem proof : Nodes.TorusLines.Claim → Nodes.TorusPeriod.Claim → Claim := by
  intro lines cyclic w h k x y hw hh cfg
  obtain ⟨rx, cy⟩ := lines _ _ _ _ _ hw hh cfg
  by_cases rising : ∀ j, x 0 j ≤ x 0 (j+1)
  · left
    funext i j
    exact (rx i j).trans (cyclic h (x 0) hh (cfg.px.2 0) rising j)
  right
  have up : ∀ i, y i 0 ≤ y (i+1) 0 := by
    intro i
    apply Classical.byContradiction
    intro down
    apply rising
    intro j
    have d := cfg.sep i j (i+1) (j+1) (Or.inl (by omega))
    simp only [Nodes.PackingModel.apart, site, Nat.succ_mul] at d
    rw [rx i j, cy i j, rx (i+1) (j+1), cy (i+1) (j+1)] at d
    have := cfg.xlt 0 j
    have := cfg.ylt i 0
    omega
  funext i j
  exact (cy i j).trans (cyclic w (fun s => y s 0) hw (fun s => cfg.py.1 s 0) up i)
end Nodes.TorusRigid
