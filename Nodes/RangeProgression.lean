import Nodes.RangeModel

namespace Nodes.RangeProgression
open Axon.Egypt.Range

def Claim : Prop := ∀ w d a i : Nat, 0 < d → i < w →
  ((progression w d a).testBit i = true ↔ ∃ j, i = a + d*j)

private def series (d : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => 2^d * series d j + 1

private theorem geometric (d j : Nat) : series d j * (2^d-1) + 1 = 2^(d*j) := by
  induction j with
  | zero => simp [series]
  | succ j ih =>
    rw [series, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc,
      Nat.sub_add_cancel (Nat.two_pow_pos d), ← Nat.mul_succ, Nat.succ_eq_add_one, ih,
      Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

private theorem bit (d j i : Nat) (hd : 0 < d) :
    (series d j).testBit i = true ↔ ∃ t, t < j ∧ i = d*t := by
  induction j generalizing i with
  | zero => simp [series]
  | succ j ih =>
    rw [series, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_pow (by omega : d ≠ 0) (by decide)) i]
    split
    · rw [show 1 = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨0, by omega, by omega⟩
      · rintro ⟨t, _, ht⟩
        cases t with
        | zero => omega
        | succ t => rw [Nat.mul_succ] at ht; omega
    · rw [ih]
      constructor
      · rintro ⟨t, h, ht⟩
        exact ⟨t+1, by omega, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨t, h, ht⟩
        cases t with
        | zero => omega
        | succ t =>
          rw [Nat.mul_succ] at ht
          exact ⟨t, by omega, by omega⟩

theorem proof : Claim := by
  intro w d a i hd hi
  have pos := Nat.one_lt_pow (by omega : d ≠ 0) (by decide : 1 < 2)
  have eq : series d (w/d+1) = (2^(d*(w/d+1))-1)/(2^d-1) :=
    Nat.eq_div_of_mul_eq_left (by omega) (by have := geometric d (w/d+1); omega)
  rw [progression, ← eq, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, bit d _ _ hd]
  constructor
  · rintro ⟨_, j, _, hj⟩
    exact ⟨j, by omega⟩
  · rintro ⟨j, hj⟩
    refine ⟨by omega, j, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_), by omega⟩
    rw [Nat.mul_comm]
    omega

end Nodes.RangeProgression
