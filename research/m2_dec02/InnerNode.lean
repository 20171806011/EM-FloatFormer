import InnerSum
import NormalConstant
import GaussianNodeBound

namespace M2Inner

theorem certified_node_lower {r : ℚ} (hr : 0 ≤ r) (hm : r ≤ 6) :
    value (lowerNode (gaussianBase 1 3072) r) ≤ M2Gaussian.overlap (r:ℝ) := by
  have hr' : (0:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  let b := gaussianBase 1 3072
  let c := correctedSum b r
  have htrap := twiceTrapezoid_sound hr hm
  have hc : (c:ℝ) ≤ trapezoidal_integral (M2Gaussian.inner (r:ℝ)) 3072 0 8 -
      8*(1+(r:ℝ)+(r:ℝ)^2/4)/(12*384^2) := by
    have he : (integrandError r : ℝ) = 8*(1+(r:ℝ)+(r:ℝ)^2/4)/(12*384^2) := by
      unfold integrandError
      push_cast
      norm_num [mesh]
      ring
    dsimp only [c, correctedSum, b]
    push_cast
    rw [he]
    exact sub_le_sub_right (by simpa [mesh] using htrap) _
  have hex := lowerExp_sound (y := r^2/8) (by positivity)
    (by nlinarith [mul_self_le_mul_self hr hm])
  have hp : value (lowerExp (r^2/8)) ≤ M2Gaussian.pref (r:ℝ) := by
    simpa [M2Gaussian.pref] using hex
  have hn : value normalization ≤ M2Gaussian.normalizer := by
    simpa [value, normalization, scale, M2Gaussian.normalizer] using
      M2Gaussian.normalizer_enclosure.1
  have hpre : value (lowerExp (r^2/8)) * value normalization ≤
      M2Gaussian.pref (r:ℝ) * M2Gaussian.normalizer :=
    mul_le_mul hp hn (by unfold value; positivity) (Real.exp_pos _).le
  apply down_le (M2Gaussian.overlap_pos _).le
  push_cast
  change value (lowerExp (r^2/8)) * value normalization * (c:ℝ) ≤ _
  by_cases hnon : 0 ≤ (c:ℝ)
  · apply le_trans _ (M2Gaussian.overlap_trapezoid_lower hr')
    exact mul_le_mul hpre hc hnon (by
      unfold M2Gaussian.pref M2Gaussian.normalizer
      positivity)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by unfold value; positivity)
      (le_of_not_ge hnon)).trans (M2Gaussian.overlap_pos _).le

theorem audit_nth (base : List Nat) (offset : Nat) (eta step : ℚ) (factor : Nat)
    (hs : List Nat) (ha : audit base offset eta step factor hs = true)
    (j : Nat) (hj : j < hs.length) :
    hs[j] * factor ≤ lowerNode base (eta + ((offset+j : Nat) : ℚ) * step) := by
  induction hs generalizing offset j with
  | nil => simp at hj
  | cons a rest ih =>
    have h := Bool.and_eq_true.mp ha
    cases j with
    | zero => simpa using of_decide_eq_true h.1
    | succ j =>
      have := ih (offset+1) h.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem audit_implies_overlap (base : List Nat) (hb : gaussianBase 1 3072 = base)
    (offset : Nat) (eta step : ℚ) (factor : Nat) (hs : List Nat)
    (ha : audit base offset eta step factor hs = true) (j : Nat) (hj : j < hs.length)
    (hr : 0 ≤ eta + ((offset+j : Nat) : ℚ) * step)
    (hm : eta + ((offset+j : Nat) : ℚ) * step ≤ 6) :
    value (hs[j]*factor) ≤ M2Gaussian.overlap ((eta + ((offset+j : Nat) : ℚ)*step : ℚ) : ℝ) := by
  have hi := audit_nth base offset eta step factor hs ha j hj
  rw [← hb] at hi
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg scale)).trans
    (certified_node_lower hr hm)

#print axioms certified_node_lower
#print axioms audit_nth
#print axioms audit_implies_overlap

end M2Inner
