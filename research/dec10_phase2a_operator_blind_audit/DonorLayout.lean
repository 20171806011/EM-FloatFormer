import Std

/- The row ordering theorem corresponding to native batch rotation (no learned parameters). -/
namespace Phase2DonorLayout

def cyc (n j : Nat) := (j + 1) % n
def flat (p m : Nat) := 2 * p + m
def separatedDonor (b p m : Nat) := flat (cyc b p) m

/-- In an even interleaved batch of q pairs, each m0 receives its own m1. -/
theorem train_zero_receives_its_twin {q p : Nat} (hp : p < q) :
    cyc (2*q) (flat p 0) = flat p 1 := by
  unfold cyc flat
  have h : 2 * p + 0 + 1 < 2 * q := by omega
  rw [Nat.mod_eq_of_lt h]

/-- Each m1 gets another parent's m0, including the last row (wraparound). -/
theorem train_one_receives_another {q p : Nat} (hq : 2 ≤ q) (hp : p < q) :
    cyc (2*q) (flat p 1) / 2 ≠ p ∧ cyc (2*q) (flat p 1) % 2 = 0 := by
  unfold cyc flat
  by_cases h : p + 1 = q
  · have e : 2 * p + 1 + 1 = 2 * q := by omega
    rw [e, Nat.mod_self]
    omega
  · have e : 2 * p + 1 + 1 < 2*q := by omega
    rw [Nat.mod_eq_of_lt e]
    omega

/-- The same nontrivial rotation on a member-separated batch never returns the receiver. -/
theorem cyc_other {b p : Nat} (hb : 2 ≤ b) (hp : p < b) : cyc b p ≠ p := by
  unfold cyc
  by_cases h : p + 1 = b
  · rw [h, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : p+1 < b)]
    omega

/-- On separated eval batches both twins share the same other donor and keep member position. -/
theorem eval_shared_other_parent {b p : Nat} (hb : 2 ≤ b) (hp : p < b) :
    separatedDonor b p 0 / 2 = separatedDonor b p 1 / 2 ∧
    separatedDonor b p 0 / 2 ≠ p ∧
    separatedDonor b p 0 % 2 = 0 ∧ separatedDonor b p 1 % 2 = 1 := by
  have h := cyc_other hb hp
  unfold separatedDonor flat
  omega

/-- Any donor derangement on complete parents yields a shared, non-self donor with matched roles. -/
theorem pair_level_repair (d : Nat → Nat) (p : Nat) (h : d p ≠ p) :
    flat (d p) 0 / 2 = flat (d p) 1 / 2 ∧ flat (d p) 1 / 2 ≠ p ∧
    flat (d p) 0 % 2 = 0 ∧ flat (d p) 1 % 2 = 1 := by
  unfold flat
  omega

#print axioms train_zero_receives_its_twin
#print axioms train_one_receives_another
#print axioms cyc_other
#print axioms eval_shared_other_parent
#print axioms pair_level_repair
end Phase2DonorLayout
