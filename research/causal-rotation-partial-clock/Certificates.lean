import RecordWidths

/-! Exact integer tests for record denominators, derived from the
fixed rotation and not from a floating point approximation to π. -/
noncomputable section
namespace PhaseCost.Rotation
open PhaseCost.Angles Real

theorem gap_range (n : ℕ) : gap n * π ∈ Set.Icc (-(π/2)) (π/2) := by
  have h : gap n ≤ 1/2 := abs_sub_round _
  have z : 0 ≤ gap n := abs_nonneg _
  constructor
  · exact le_trans (by linarith [pi_pos] : -(π / 2) ≤ 0)
      (mul_nonneg z pi_pos.le)
  · linarith [mul_le_mul_of_nonneg_right h pi_pos.le]

theorem gap_sin (n : ℕ) : sin (gap n * π) = |sin (n*θ)| := by
  let j := round (n*β)
  have id : gap n * π = |n*θ - j*π| := error_scale n j
  have top := (gap_range n).2
  have nn : 0 ≤ sin (gap n * π) := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (abs_nonneg _) pi_pos.le) (by linarith [pi_pos])
  have shift : |sin (n*θ - j*π)| = |sin (n*θ)| := by
    rw [sin_sub_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  rw [id,← shift]
  rw [id] at nn
  rcases le_total 0 ((n:ℝ)*θ-j*π) with h|h
  · rw [abs_of_nonneg h] at nn ⊢
    exact (abs_of_nonneg nn).symm
  · rw [abs_of_nonpos h,sin_neg] at nn ⊢
    exact (abs_of_nonpos (by linarith)).symm

theorem gap_integer (n : ℕ) : sin (gap n * π) * (5:ℝ)^n = |(numerator n : ℝ)| := by
  rw [gap_sin, ← im_power, gaussian_eq, mul_pow, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, R_as_angle,
    ← cis_nat, cis_im, zero_mul, add_zero, abs_mul,abs_of_pos (by positivity : 0 < (5:ℝ)^n),
    mul_comm]

theorem compare_gap (q d : ℕ) :
    gap q < gap d ↔ |numerator q| * (5:ℤ)^d < |numerator d| * (5:ℤ)^q := by
  rw [← mul_lt_mul_iff_left₀ pi_pos, ← strictMonoOn_sin.lt_iff_lt (gap_range _) (gap_range _)]
  have pos : 0 < (5:ℝ)^q * 5^d := by positivity
  rw [← mul_lt_mul_iff_left₀ pos,← mul_assoc,gap_integer,
    mul_comm ((5:ℝ)^q),← mul_assoc,gap_integer]
  norm_cast

def IntegerRecord (q : ℕ) :=
  ∀ d : Fin q, 0 < d.val → |numerator q| * (5:ℤ)^d.val < |numerator d.val| * (5:ℤ)^q

theorem integer_iff (q : ℕ) : StrictRecord q ↔ IntegerRecord q := by
  constructor
  · exact fun h d hd => (compare_gap q d).mp (h d hd d.isLt)
  · exact fun h d hd lt => (compare_gap q d).mpr (h ⟨d,lt⟩ hd)

theorem example_records : StrictRecord 1 ∧ StrictRecord 3 ∧ StrictRecord 7 := by
  simp only [integer_iff,IntegerRecord]
  decide +kernel

#print axioms gap_range
#print axioms gap_sin
#print axioms gap_integer
#print axioms compare_gap
#print axioms integer_iff
#print axioms example_records

end PhaseCost.Rotation
