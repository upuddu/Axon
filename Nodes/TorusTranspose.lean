import Nodes.TorusModel
open Axon.Torus

namespace Nodes.TorusTranspose

def Claim : Prop := ∀ w h k x y, Full w h k x y →
  Full h w k (fun i j => y j i) (fun i j => x j i)

theorem proof : Claim := by
  intro w h k x y cfg
  refine ⟨fun i j => cfg.ylt j i, fun i j => cfg.xlt j i,
    ⟨fun i j => cfg.py.2 j i, fun i j => cfg.py.1 j i⟩,
    ⟨fun i j => cfg.px.2 j i, fun i j => cfg.px.1 j i⟩, ?_⟩
  intro i j u v diff
  have d := cfg.sep j i v u diff.symm
  simp only [Nodes.PackingModel.apart, site] at *
  omega
end Nodes.TorusTranspose
