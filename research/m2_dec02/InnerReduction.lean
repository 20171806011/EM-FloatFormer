import InnerBounds
import NormalConstant
import GaussianNodeBound

namespace M2Inner

theorem node_lower_of_trapezoid {r : ℚ} (hr : 0 ≤ r) (hm : r ≤ 6)
    (htrap : (twiceTrapezoid (gaussianBase 1 3072) r : ℝ) / (2*384*(scale:ℝ)) ≤
      trapezoidal_integral (M2Gaussian.inner (r:ℝ)) 3072 0 8) :
    value (lowerNode (gaussianBase 1 3072) r) ≤ M2Gaussian.overlap (r:ℝ) := by
  have hr' : (0:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  let b := gaussianBase 1 3072
  let c := correctedSum b r
  have hc : (c:ℝ) ≤ trapezoidal_integral (M2Gaussian.inner (r:ℝ)) 3072 0 8 -
      8*(1+(r:ℝ)+(r:ℝ)^2/4)/(12*384^2) := by
    have he : (integrandError r : ℝ) = 8*(1+(r:ℝ)+(r:ℝ)^2/4)/(12*384^2) := by
      unfold integrandError
      push_cast
      norm_num [mesh]
      ring
    dsimp only [c, correctedSum, b]
    push_cast
    have hmesh : (mesh : ℝ) = 384 := by unfold mesh; norm_num
    rw [he, hmesh]
    exact sub_le_sub_right htrap _
  have hex := lowerExp_sound (y := r^2/8) (by positivity)
    (by nlinarith only [hr, hm])
  have hp : value (lowerExp (r^2/8)) ≤ M2Gaussian.pref (r:ℝ) := by
    simpa [M2Gaussian.pref] using hex
  have hn : value normalization ≤ M2Gaussian.normalizer := by
    have h1 : value normalization = (398942280401432677 : ℝ) / 10 ^ 18 := by
      unfold value normalization scale
      norm_num
    rw [h1]
    exact M2Gaussian.normalizer_enclosure.1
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
    simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at ha
    cases j with
    | zero => simpa only [List.getElem_cons_zero, Nat.add_zero] using ha.1
    | succ j =>
      have hsub := ih (offset+1) ha.2 j (Nat.lt_of_succ_lt_succ hj)
      have hidx : offset + 1 + j = offset + (j + 1) := by omega
      simpa only [List.getElem_cons_succ, hidx] using hsub

#print axioms node_lower_of_trapezoid
#print axioms audit_nth

end M2Inner
