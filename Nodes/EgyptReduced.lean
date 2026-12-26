import Nodes.EgyptModel
namespace Nodes.EgyptReduced
open Axon.Egypt

/-- Once n and the shift h are prime-to-each-other, so are h and n*x. -/
def Claim : Prop := ∀ n h x : Nat, Prime n → 0 < h → h < n → n+h = 4*x → h.Coprime (n*x)

theorem proof : Claim := by
  intro n h x prime hh lt eq
  have co : h.Coprime n := by
    have := Nat.gcd_le_left n hh
    exact (prime.2 (h.gcd n) (Nat.gcd_dvd_right _ _)).resolve_right (by omega)
  apply co.mul_right
  have dn : h.gcd x ∣ n := by
    apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_left h x)).mpr
    rw [eq]
    exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _
  have := Nat.gcd_le_left x hh
  exact (prime.2 _ dn).resolve_right (by omega)
end Nodes.EgyptReduced
