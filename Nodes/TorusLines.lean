import Nodes.TorusModel
import Nodes.TorusPeriod
open Axon.Torus

namespace Nodes.TorusLines

def Claim : Prop := ∀ w h k x y, 0 < w → 0 < h → Full w h k x y →
  (∀ i j, x i j = x 0 j) ∧ (∀ i j, y i j = y i 0)

theorem proof : Nodes.TorusPeriod.Claim → Claim := by
  intro cyclic w h k x y hw hh cfg
  constructor
  · intro i j
    apply cyclic w (fun s => x s j) hw (fun s => cfg.px.1 s j) _ i
    intro s
    have d := cfg.sep s j (s+1) j (Or.inl (by omega))
    simp only [Nodes.PackingModel.apart, site, Nat.succ_mul] at d
    have := cfg.xlt s j
    have := cfg.ylt s j
    have := cfg.ylt (s+1) j
    omega
  · intro i j
    apply cyclic h (y i) hh (cfg.py.2 i) _ j
    intro s
    have d := cfg.sep i s i (s+1) (Or.inr (by omega))
    simp only [Nodes.PackingModel.apart, site, Nat.succ_mul] at d
    have := cfg.ylt i s
    have := cfg.xlt i s
    have := cfg.xlt i (s+1)
    omega
end Nodes.TorusLines
