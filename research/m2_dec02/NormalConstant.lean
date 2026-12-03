import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace M2Gaussian

theorem normalizer_enclosure :
    398942280401432677 / 10^18 ≤ (Real.sqrt (2*Real.pi))⁻¹ ∧
    (Real.sqrt (2*Real.pi))⁻¹ ≤ 398942280401432678 / 10^18 := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hs := Real.sqrt_pos.2 hp
  have hs2 := Real.sq_sqrt hp.le
  rw [← one_div, le_div_iff₀ hs, div_le_iff₀ hs]
  constructor
  · by_contra! h
    have hh := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1) h
    nlinarith only [hh, hs2, Real.pi_lt_d20]
  · by_contra! h
    have hh := mul_self_lt_mul_self (by positivity : 0 ≤
      (398942280401432678 / 10^18 : ℝ) * Real.sqrt (2*Real.pi)) h
    nlinarith only [hh, hs2, Real.pi_gt_d20]

#print axioms normalizer_enclosure

end M2Gaussian
