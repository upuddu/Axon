import Nodes.ModStepRefine
namespace Nodes.LateAvoid
open Nodes.ModStepRefine

/-- At every old modulus, residue one makes the three tests reduce to
divisibility of 2 or 5. Neither has a divisor congruent to 3 modulo 4. -/
def Claim : Prop := ∀ n q : Nat, 0 < n → q ∣ n-1 → ¬ hit n q

theorem proof : Claim := by
  rintro n q hn h ⟨hq, hd⟩
  have no5 (d : q ∣ 5) : False := by
    have := Nat.le_of_dvd (by decide : 0 < 5) d
    have : q = 3 := by omega
    subst q
    exact (by decide : ¬ 3 ∣ 5) d
  rcases hd with hd | hd | hd
  · exact no5 (by simpa only [show n+4-(n-1) = 5 by omega] using Nat.dvd_sub hd h)
  · have d : q ∣ 2 := by simpa only [show n+1-(n-1) = 2 by omega] using Nat.dvd_sub hd h
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  · apply no5
    have d := Nat.dvd_sub hd (Nat.dvd_mul_left_of_dvd h 4)
    rwa [show 4*n+1 - 4*(n-1) = 5 by omega] at d

end Nodes.LateAvoid
