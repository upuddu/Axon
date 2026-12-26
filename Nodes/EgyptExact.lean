import Nodes.EgyptPairModel
import Nodes.EgyptSmallest
import Nodes.EgyptReduced
import Nodes.EgyptExtract
import Nodes.FamilySplit

namespace Nodes.EgyptExact
open Axon.Egypt

/-- At odd primes the shifted-divisor method is also necessary. -/
def Claim : Prop := ∀ n : Nat, 2 < n → Prime n → (Solution n ↔ HasPair n)

theorem proof : Nodes.EgyptSmallest.Claim → Nodes.EgyptReduced.Claim →
    Nodes.EgyptExtract.Claim → Nodes.FamilySplit.Claim → Claim := by
  intro small reduce extract split n hn prime
  constructor
  · rintro ⟨x, y, z, hx, lt, gt, eq⟩
    have low : n < 4*x := by
      apply Nat.lt_of_mul_lt_mul_right (a := y*z)
      rw [← Nat.mul_assoc (4*x) y z, eq]
      have := Nat.mul_pos hx (show 0 < y by omega)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have high := small n x y z hn prime hx lt gt eq
    let h := 4*x-n
    have pos : 0 < h := by unfold h; omega
    have bound : h < n := by unfold h; omega
    have sum : n+h = 4*x := by unfold h; omega
    have residual : h*y*z = n*x*(y+z) := by
      apply Nat.add_left_cancel (n := n*y*z)
      calc
        _ = (n+h)*y*z := by grind
        _ = _ := by rw [sum, eq]; grind
    obtain ⟨a, b, good⟩ := extract h (n*x) y z (by omega) gt (reduce n h x prime pos bound sum) residual
    exact ⟨h, x, a, b, pos, bound, sum, good⟩
  · rintro ⟨h, x, a, b, _, lt, eq, pos, order, _, da, db, sum⟩
    exact split n h x a b (by omega) eq pos order da db sum
end Nodes.EgyptExact
