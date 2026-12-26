import Nodes.EgyptModel
import Nodes.RangeProgression
import Nodes.RangeCover

namespace Nodes.RangeWitness
open Axon.Egypt Axon.Egypt.Range

def Claim : Prop := ∀ n : Nat, 2 < n → n ≤ 1000000 → Remaining n →
  (∃ f, 2 < f ∧ f < n ∧ f ∣ n) ∨ ∃ k c, Offset n k c

private theorem target_bit (step : Nodes.RangeProgression.Claim)
    (n : Nat) (hn : n ≤ 1000000) (rem : Remaining n) :
    ∃ i, i < width ∧ n = 24*i+1 ∧ target.testBit i = true := by
  have eq := Nat.mod_add_div n 840
  unfold Remaining at rem
  have hi : n/24 < width := by unfold width; omega
  refine ⟨n/24, hi, by omega, ?_⟩
  have bits := fun a => step width 35 a (n/24) (by decide) hi
  simp only [target, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, Nat.testBit_or, Bool.or_eq_true, bits]
  refine ⟨hi, ?_⟩
  rcases rem with h|h|h|h|h|h
  · exact .inl (.inl (.inl (.inl (.inl ⟨n/840, by omega⟩))))
  · exact .inl (.inl (.inl (.inl (.inr ⟨n/840, by omega⟩))))
  · exact .inl (.inl (.inl (.inr ⟨n/840, by omega⟩)))
  · exact .inl (.inl (.inr ⟨n/840, by omega⟩))
  · exact .inl (.inr ⟨n/840, by omega⟩)
  · exact .inr ⟨n/840, by omega⟩

private theorem member (f : Nat → Nat) (lim i : Nat)
    (h : (collect f lim).testBit i = true) : ∃ j, (f j).testBit i = true := by
  induction lim with
  | zero => simp [collect] at h
  | succ lim ih =>
    rw [collect, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨_, h⟩) ih

private theorem factor_bit (step : Nodes.RangeProgression.Claim)
    (i f : Nat) (hi : i < width) (h : (factor f).testBit i = true) :
    2 < f ∧ f < 24*i+1 ∧ f ∣ 24*i+1 := by
  unfold factor at h
  split at h
  · rename_i guard
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at guard
    obtain ⟨j, hj⟩ := (step width f (f*f/24) i (by omega) hi).mp h
    have eq : 24*i+1 = f*f + 24*(f*j) := by have := Nat.mod_add_div (f*f) 24; omega
    rw [eq]
    have := Nat.mul_le_mul_right f guard.2
    exact ⟨guard.2, by omega, Nat.dvd_add (Nat.dvd_mul_right _ _)
      (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)⟩
  · simp at h

private theorem checked_bit (step : Nodes.RangeProgression.Claim)
    (i k c d a : Nat) (hi : i < width) (h : (checked k c d a).testBit i = true) :
    Offset (24*i+1) k c := by
  unfold checked at h
  dsimp only at h
  split at h
  · rename_i guard
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, ← Nat.dvd_iff_mod_eq_zero] at guard
    obtain ⟨⟨⟨⟨⟨⟨hstart, hbound⟩, hc2⟩, hperiod⟩, hd⟩, hc⟩, hk⟩ := guard
    obtain ⟨j, hj⟩ := (step width d a i hd hi).mp h
    refine ⟨hk, hc, by omega, hc2, ?_⟩
    rw [hj, show k*(24*(a+d*j)+1)+c = (k*(24*a+1)+c) + k*((24*d)*j) by grind]
    exact Nat.dvd_add hstart (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd hperiod j) k)
  · simp at h

theorem proof : Nodes.RangeProgression.Claim → Nodes.RangeCover.Claim → Claim := by
  intro step cover n hn limit rem
  obtain ⟨i, hi, eq, ht⟩ := target_bit step n limit rem
  have hc := congrArg (fun mask : Nat => mask.testBit i) cover
  change (target &&& covered).testBit i = target.testBit i at hc
  rw [Nat.testBit_and, ht, Bool.true_and, covered, Nat.testBit_or, Nat.testBit_or,
    Bool.or_eq_true, Bool.or_eq_true] at hc
  subst n
  rcases hc with (h|h)|h
  · left
    obtain ⟨j, hj⟩ := member _ _ _ h
    rw [Nat.testBit_or, Bool.or_eq_true] at hj
    exact hj.elim (fun t => ⟨_, factor_bit step _ _ hi t⟩)
      (fun t => ⟨_, factor_bit step _ _ hi t⟩)
  · right
    obtain ⟨k, hk⟩ := member _ _ _ h
    obtain ⟨c, hc⟩ := member _ _ _ hk
    split at hc
    · rw [Nat.testBit_or, Bool.or_eq_true] at hc
      have ok : ∀ b, (guess k b).testBit i = true → Offset (24*i+1) k b :=
        fun b => checked_bit step i k b _ _ hi
      exact hc.elim (fun t => ⟨k, _, ok _ t⟩) (fun t => ⟨k, _, ok _ t⟩)
    · simp at hc
  · rw [show 1 = 2^0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
    omega

end Nodes.RangeWitness
