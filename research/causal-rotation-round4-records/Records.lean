import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real
namespace RotationRecord
/-- A strict record rules out a zero determinant of the two rounded approximants. -/
theorem error_lower (β : ℝ) {d q : ℕ} (hd : 0 < d) (hdq : d < q)
    (hr : |(q : ℝ) * β - round ((q : ℝ) * β)| <
          |(d : ℝ) * β - round ((d : ℝ) * β)|) :
    1 / (2 * (q : ℝ)) < |(d : ℝ) * β - round ((d : ℝ) * β)| := by
  let a := round ((d : ℝ) * β)
  let b := round ((q : ℝ) * β)
  let X := (d : ℝ) * β - a
  let Y := (q : ℝ) * β - b
  let Δ : ℤ := (d : ℤ) * b - (q : ℤ) * a
  have ident : (Δ : ℝ) = (q : ℝ) * X - (d : ℝ) * Y := by
    dsimp [Δ, X, Y]; push_cast; ring
  have d0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have dq : (d : ℝ) < q := by exact_mod_cast hdq
  have q0 := lt_trans d0 dq
  have YX : |Y| < |X| := hr
  have small : (d : ℝ) * |Y| < (q : ℝ) * |X| :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left YX d0)
      (mul_le_mul_of_nonneg_right dq.le (abs_nonneg X))
  have dn : Δ ≠ 0 := by
    intro e
    rw [e, Int.cast_zero] at ident
    have h : (q : ℝ) * X = (d : ℝ) * Y := by linarith
    have k := congrArg abs h
    rw [abs_mul, abs_mul, abs_of_pos d0, abs_of_pos q0] at k
    exact small.ne k.symm
  have l : (1 : ℝ) ≤ |(Δ : ℝ)| := by exact_mod_cast Int.one_le_abs dn
  rw [ident] at l
  have u := l.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_pos d0, abs_of_pos q0] at u
  change 1 / (2 * (q : ℝ)) < |X|
  rw [div_lt_iff₀ (by positivity : 0 < 2 * (q : ℝ))]
  linarith

/-- Interpolate at 0 and π/4, not at 0 and π/2. -/
theorem sine_quarter {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) :
    2 * √2 * x ≤ sin (π * x) := by
  have mid := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩
    (show π / 4 ∈ Set.Icc 0 π from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    (show 0 ≤ 1 - 4 * x by linarith) (show 0 ≤ 4 * x by linarith) (by ring)
  simp only [smul_eq_mul, sin_zero, sin_pi_div_four] at mid
  rw [show (1 - 4 * x) * 0 + 4 * x * (π / 4) = π * x by ring] at mid
  linarith

theorem sine_reduced (t : ℝ) :
    |sin (t * π)| = sin (π * |t - round t|) := by
  have nonneg : 0 ≤ sin (π * |t - round t|) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left (abs_sub_round t) pi_pos.le, pi_pos])
  have eq : |sin (π * (t - round t))| = |sin (t * π)| := by
    rw [show π * (t - round t) = t * π - (round t : ℝ) * π by ring,
      sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  rw [← eq, ← abs_of_nonneg nonneg]
  rcases le_or_gt 0 (t - (round t : ℝ)) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, mul_neg, sin_neg, abs_neg]

/-- T = 2q. The input is just the pair of inequalities actually used for this gap. -/
theorem strict_sine (β : ℝ) {d q : ℕ} (hd : 0 < d) (hdq : d < q)
    (hr : |(q : ℝ) * β - round ((q : ℝ) * β)| <
          |(d : ℝ) * β - round ((d : ℝ) * β)|) :
    2 * √2 / (2 * (q : ℝ)) < |sin ((d : ℝ) * β * π)| := by
  let x := |(d : ℝ) * β - round ((d : ℝ) * β)|
  have hq : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
  have ht : (0 : ℝ) < 2 * q := by linarith
  have h0 : (0 : ℝ) ≤ 1 / (2 * q) := by positivity
  have h4 : (1 : ℝ) / (2 * q) ≤ 1 / 4 := by rw [div_le_iff₀ ht]; linarith
  have xl : 1 / (2 * (q : ℝ)) < x := error_lower β hd hdq hr
  have xu : x ≤ 1 / 2 := abs_sub_round _
  rw [sine_reduced, show 2 * √2 / (2 * (q : ℝ)) = 2 * √2 * (1 / (2 * (q : ℝ))) by ring]
  refine (sine_quarter h0 h4).trans_lt (strictMonoOn_sin ?lo ?hi
    (mul_lt_mul_of_pos_left xl pi_pos))
  case lo =>
    constructor
    · linarith [mul_nonneg pi_pos.le h0, pi_pos]
    · linarith [mul_le_mul_of_nonneg_left h4 pi_pos.le, pi_pos]
  case hi =>
    constructor
    · linarith [mul_nonneg pi_pos.le (h0.trans xl.le), pi_pos]
    · linarith [mul_le_mul_of_nonneg_left xu pi_pos.le]

/-- Squared chord separation in the normalization used by the two combinatorial tests.
    The unordered pair of angles may include any common phase offset. -/
theorem record_arc (β a b σ : ℝ) {d q : ℕ} (hd : 0 < d) (hdq : d < q)
    (hr : |(q : ℝ) * β - round ((q : ℝ) * β)| <
          |(d : ℝ) * β - round ((d : ℝ) * β)|)
    (hs : σ^2 = 1 / (2 * (q : ℝ)))
    (gap : a - b = (d : ℝ) * β * π ∨ b - a = (d : ℝ) * β * π) :
    8 * σ^4 < (cos a - cos b)^2 + (sin a - sin b)^2 := by
  have h := strict_sine β hd hdq hr
  have hind : |sin ((d : ℝ) * β * π)| = |sin (a - b)| := by
    rcases gap with g | g
    · rw [g]
    · rw [← g, show b - a = -(a - b) by ring, sin_neg, abs_neg]
  rw [hind, show 2 * √2 / (2 * (q : ℝ)) = 2 * √2 * σ^2 by rw [hs]; ring] at h
  have hh := pow_lt_pow_left₀ h (by positivity) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hh
  have chord :
      (cos a - cos b)^2 + (sin a - sin b)^2 =
        sin (a - b)^2 + (cos (a - b) - 1)^2 := by
    have key := sin_sq_add_cos_sq (a - b)
    rw [cos_sub] at key ⊢
    linarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]
  rw [chord]
  linarith [sq_nonneg (cos (a - b) - 1)]

end RotationRecord

#print axioms RotationRecord.error_lower
#print axioms RotationRecord.sine_quarter
#print axioms RotationRecord.sine_reduced
#print axioms RotationRecord.strict_sine
#print axioms RotationRecord.record_arc
