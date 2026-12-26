/-! Bit masks for the finite Erdős–Straus verification. Bit i represents n = 24*i + 1. -/
namespace Axon.Egypt.Range

/-- A geometric series in base 2^d, shifted to start at a. -/
def progression (w d a : Nat) : Nat :=
  ((2^(d*(w/d+1))-1)/(2^d-1)) <<< a

/-- Union over positive indices up to a given limit. -/
def collect (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f (i+1) ||| collect f i

def width : Nat := 41667

def target : Nat :=
  let step := progression width 35
  (2^width-1) &&& (step 0 ||| step 5 ||| step 7 ||| step 12 ||| step 15 ||| step 22)

/-- For f coprime to 6, mark f², f² + 24f, f² + 48f, ... -/
def factor (f : Nat) : Nat :=
  if Nat.beq (f*f%24) 1 && Nat.ble 3 f then progression width f (f*f/24) else 0

def factors : Nat :=
  collect (fun j => factor (6*j+1) ||| factor (6*j-1)) 167

/-- Check the first term and period directly, independently of the search formula. -/
def checked (k c d a : Nat) : Nat :=
  let m := 4*k-1
  if Nat.beq ((k*(24*a+1)+c)%m) 0 && Nat.ble (4*c) (24*a) &&
      Nat.beq (k*k%c) 0 && Nat.beq ((24*d)%m) 0 &&
      Nat.ble 1 d && Nat.ble 1 c && Nat.ble 1 k
  then progression width d a else 0

/-- Solve 24*a + 1 + 4*c ≡ 0 mod (4*k-1), rounding up to 24*a ≥ 4*c.
When g = 3 and 3 does not divide 4*c+1, the check will reject the guess. -/
def guess (k c : Nat) : Nat :=
  let m := 4*k-1
  let g := if Nat.beq (m%3) 0 then 3 else 1
  let d := m/g
  let r := ((4*c+1)/g*((d*d-1)/(24/g)))%d
  let lo := (c+5)/6
  checked k c d (r+((lo-r+d-1)/d)*d)

/-- Scan divisors of k² in pairs. -/
def offsets : Nat :=
  collect (fun k => collect
    (fun c => if Nat.beq (k*k%c) 0 then guess k c ||| guess k (k*k/c) else 0) k) 84

/-- Bit zero accounts for n = 1, outside the problem domain. -/
def covered : Nat := factors ||| offsets ||| 1

end Axon.Egypt.Range
