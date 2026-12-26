import Init
namespace Nodes.TorusPeriod

/-- A nondecreasing cyclic sequence cannot climb. -/
def Claim : Prop := ∀ (n : Nat) (f : Nat → Nat), 0 < n →
  (∀ i, f (i + n) = f i) → (∀ i, f i ≤ f (i+1)) → ∀ i, f i = f 0

theorem proof : Claim := by
  intro n f hn period step
  have grow (i d : Nat) : f i ≤ f (i+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans ih (step _)
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := grow (i+1) (n-1)
    rw [show i+1+(n-1) = i+n by omega, period] at h
    exact (Nat.le_antisymm h (step i)).trans ih
end Nodes.TorusPeriod
