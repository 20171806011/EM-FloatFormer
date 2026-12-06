import Std

namespace Witness

def mag (x : Int) := max x (-x)

theorem mag_subadd (a b : Int) : mag (a+b) ≤ mag a + mag b := by
  simp [mag, Int.max_def]
  split <;> split <;> split <;> omega

theorem mag_add_of_same_side (a b : Int)
    (h : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    mag (a+b) = mag a + mag b := by
  simp [mag, Int.max_def]
  split <;> split <;> split <;> omega

def rawMass (xs : List (Int × Int)) : Int :=
  (xs.map fun ab => mag (ab.1 + ab.2)).sum
def leftMass (xs : List (Int × Int)) : Int := (xs.map fun ab => mag ab.1).sum
def rightMass (xs : List (Int × Int)) : Int := (xs.map fun ab => mag ab.2).sum

theorem raw_subadd (xs : List (Int × Int)) :
    rawMass xs ≤ leftMass xs + rightMass xs := by
  induction xs with
  | nil => simp [rawMass, leftMass, rightMass]
  | cons ab xs ih =>
    have h := mag_subadd ab.1 ab.2
    simp only [rawMass, leftMass, rightMass, List.map_cons, List.sum_cons] at *
    omega

/-- One bin, with integer masses for the two summands. This is the key
homogeneous inequality on a region of common pooled signs. -/
theorem common_sign_bin_subadd (xs : List (Int × Int)) (p q : Int)
    (h : (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0)) :
    rawMass xs - mag (p+q) ≤
      (leftMass xs - mag p) + (rightMass xs - mag q) := by
  rw [mag_add_of_same_side p q h]
  have h' := raw_subadd xs
  omega

/-- Positive-state mass a and total negative mass b, with common denominator.
The two upper bounds before clearing denominators are m*a/k and b. -/
theorem support_ceiling_cleared (k m a b : Int) (hk : 0 ≤ k) (hm : 0 ≤ m) :
    (k+m) * min (m*a) (k*b) ≤ (k*m) * (a+b) := by
  by_cases h : m*a ≤ k*b
  · have h' := Int.mul_le_mul_of_nonneg_left h hm
    simp only [Int.min_eq_left h, Int.add_mul, Int.mul_add, ← Int.mul_assoc] at *
    rw [Int.mul_comm m k] at h'
    omega
  · have h' : k*b ≤ m*a := by omega
    have h'' := Int.mul_le_mul_of_nonneg_left h' hk
    simp only [Int.min_eq_right h', Int.add_mul, Int.mul_add, ← Int.mul_assoc] at *
    rw [Int.mul_comm m k]
    omega

theorem support_ceiling_attained (k m : Int) :
    min (m*k) (k*m) = k*m := by
  rw [Int.mul_comm m k]
  simp

#print axioms mag_subadd
#print axioms mag_add_of_same_side
#print axioms raw_subadd
#print axioms common_sign_bin_subadd
#print axioms support_ceiling_cleared
#print axioms support_ceiling_attained
end Witness
