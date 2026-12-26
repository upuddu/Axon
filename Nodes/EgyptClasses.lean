import Nodes.EgyptExact
import Nodes.EgyptLift
import Nodes.EgyptMobile

namespace Nodes.EgyptClasses
open Axon.Egypt

/-- At every solved odd prime there is a *reduced* residue class of
explicitly bounded modulus on which the same construction works. -/
def Extends (p : Nat) : Prop :=
  ∃ d h : Nat, 0 < d ∧ d < 2*p*p ∧ p.Coprime d ∧ h < p ∧
    ∀ m : Nat, h < m → m%d = p%d → Solution m

def Claim : Prop := ∀ p : Nat, 2 < p → Prime p → (Solution p ↔ Extends p)

private theorem cop {p u : Nat} (prime : Prime p) (h : ¬ p ∣ u) : p.Coprime u := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  rcases prime.2 _ (Nat.gcd_dvd_left p u) with e | e
  · exact e
  · have := Nat.gcd_dvd_right p u
    rw [e] at this
    contradiction

theorem proof : Nodes.EgyptExact.Claim → Nodes.EgyptLift.Claim →
    Nodes.FamilySplit.Claim → Nodes.EgyptMobile.Claim → Claim := by
  intro exactPair lift split mobile p hp prime
  constructor
  · intro solution
    obtain ⟨h, x, a, b, pair⟩ := (exactPair p hp prime).mp solution
    obtain ⟨pos, bound, transport⟩ := lift p h x a b pair
    obtain ⟨hh,lt,eq,bp,order,co,da,db,sum⟩ := pair
    have both := co.mul_dvd_of_dvd_of_dvd da db
    have small (u : Nat) (hu : 0 < u) (le : u < p) : p.Coprime u :=
      cop prime (Nat.not_dvd_of_pos_of_lt hu le)
    have two := small 2 (by decide) hp
    have four : p.Coprime 4 := two.mul_right two
    -- If one divisor contains p, let that factor vary with the new input.
    have change (u v : Nat) (up : 0 < u) (vp : 0 < v) (dv : u*v ∣ p*x)
        (dh : h ∣ u+v) (du : p ∣ u) : Extends p := by
      obtain ⟨s,rfl⟩ := du
      have sp : 0 < s := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at up; omega)
      rw [Nat.mul_assoc] at dv
      have ds := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) dv
      have sv := Nat.mul_pos sp vp
      have le := Nat.le_of_dvd (by omega : 0 < x) ds
      have pos4 := Nat.mul_pos (by decide : 0 < 4) sv
      refine ⟨_, h, Nat.mul_pos pos4 hh, ?_,
        (four.mul_right (small (s*v) sv (by omega))).mul_right (small h hh lt),
        lt, mobile p h x s v hh lt eq sp vp ds dh⟩
      exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (show 4*(s*v) < 2*p by omega) hh)
        (Nat.mul_lt_mul_of_pos_left lt (by omega))
    by_cases ha : p ∣ a
    · exact change a b (by omega) bp both sum ha
    by_cases hb : p ∣ b
    · exact change b a bp (by omega) (by rwa [Nat.mul_comm b a]) (by rwa [Nat.add_comm b a]) hb
    refine ⟨_, h, pos, bound, four.mul_right ((cop prime ha).mul_right (cop prime hb)), lt, ?_⟩
    intro m hm he
    obtain ⟨t, _, _, rel, good, ord, _, d₁, d₂, hs⟩ := transport m hm he
    exact split m h t a b (by omega) rel good ord d₁ d₂ hs
  · rintro ⟨_, _, _, _, _, hl, all⟩
    exact all p hl rfl

end Nodes.EgyptClasses
