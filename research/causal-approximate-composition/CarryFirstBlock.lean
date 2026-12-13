import CarryPureOffers

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n : ℕ} [NeZero n] {x y : ℝ}

/-- Cost of missing the first t ranks in one block. -/
def frontPrice (n : ℕ) (x : ℝ) (t : ℕ) :=
  (1/3+x)*((2:ℝ)^t-1)*firstMass n

/-- s of the r omissions are isolated after that first block. -/
def splitPrice (n r s : ℕ) (x : ℝ) :=
  max (frontPrice n x (r-s)) (omitPrice n x (r+s-1))

theorem front_before (i : Fin n) :
    frontPrice n x i.val = (1/3+x)*before (geometricRow n) i := by
  have a := geometric_before i
  change (2:ℝ)^i.val*firstMass n = _ at a
  unfold frontPrice
  rw [mul_assoc,sub_mul,one_mul,a,add_sub_cancel_right]

theorem front_total (i : Fin n) :
    frontPrice n x (i.val+1) = (1/3+x)*cdf (geometricRow n) i := by
  have a := geometric_before i
  change (2:ℝ)^i.val*firstMass n = _ at a
  rw [frontPrice,geometric_prefix,pow_succ',mul_assoc,sub_mul,one_mul, mul_assoc,a]
  ring

theorem front_mono (n : ℕ) [NeZero n] (l : 0 ≤ x) : Monotone (frontPrice n x) := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (le_refl 1))
      (by linarith)) (mass_pos n).le

theorem front_shift (n : ℕ) [NeZero n] (t : ℕ) (k : x ≤ y) :
    frontPrice n x t ≤ frontPrice n y t := by
  have e : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr e)) (mass_pos n).le

theorem split_shift (n : ℕ) [NeZero n] (r s : ℕ) : Monotone (splitPrice n r s) := by
  intro x y h
  apply max_le_max (front_shift n _ h)
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_right h (by positivity)) _) (mass_pos n).le

theorem front_single (l : 0 ≤ x) (i : Fin n) :
    omitPrice n x i.val ≤ frontPrice n x (i.val+1) := by
  rw [← missing_charge x i,front_total]
  exact sub_le_self _ (mul_nonneg (by linarith) (before_nn _ _))

theorem front_double (l : 0 ≤ x) (i j : Fin n) (w : j.val+1 = i.val) :
    frontPrice n x i.val ≤
      (1/3+x)*cdf (geometricRow n) i-(2/3+x)*before (geometricRow n) j := by
  rw [front_before,geometric_prefix,← prefix_previous _ j i w,geometric_prefix]
  linarith [mul_nonneg l (before_nn (geometricRow n) j),mass_pos n,mul_nonneg l (mass_pos n).le]

end Carry

#print axioms Carry.front_before
#print axioms Carry.front_total
#print axioms Carry.front_mono
#print axioms Carry.front_shift
#print axioms Carry.split_shift
#print axioms Carry.front_single
#print axioms Carry.front_double
