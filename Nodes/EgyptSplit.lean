import Nodes.EgyptModel

namespace Nodes.EgyptSplit
open Axon.Egypt

def Claim : Prop := ∀ n x s a b, Split n x s a b → Solution n

theorem proof : Claim := by
  rintro n x s a b ⟨hb, hba, han, hx, ⟨y, hy⟩, ⟨z, hz⟩⟩
  have hs : s ≠ 0 := by intro hf; subst s; simp at han
  have xpos : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro h
    subst x
    simp at hx
    omega
  have hxy : x < y := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    rw [←hy]
    exact Nat.mul_lt_mul_of_pos_right han xpos
  have hyz : y < z := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [←hz, hy]
    exact Nat.mul_lt_mul_of_pos_right hba (by omega)
  refine ⟨x, y, z, xpos, hxy, hyz, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < s by omega)
  calc
    _ = (n*s+a+b)*y*z := by rw [hx]; grind
    _ = n*s*y*z + (a*y)*z + (b*z)*y := by grind
    _ = _ := by rw [←hy, ←hz]; grind

end Nodes.EgyptSplit
