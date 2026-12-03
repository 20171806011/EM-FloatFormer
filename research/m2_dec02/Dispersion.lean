import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace M2Dispersion

/-- The two-query estimate after multiplying by the square of the
denominator of the freely chosen squared error tolerance. -/
theorem two_query {p q d r C N : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (split : ∀ u v : ℝ, 0 < u → 0 < v →
      p^2*q*d*u*v ≤ 2*r^2*d*v^2 + C*N*u^2) :
    p^4*d*q^2 ≤ 8*C*N*r^2 := by
  have h := split (4*r^2) (p^2*q) (mul_pos (by norm_num) (sq_pos_of_pos hr))
    (mul_pos (sq_pos_of_pos hp) hq)
  apply le_of_mul_le_mul_right (a := 2*r^2) _ (mul_pos (by norm_num) (sq_pos_of_pos hr))
  nlinarith only [h]

/-- A concentration event of mass theta forces q ≥ theta*p²/2 at d=p/4. -/
theorem concentrated {p0 p q theta C N r : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ theta) (hm : theta*p^2/2 ≤ q)
    (pair : p0^4*(p/4)*q^2 ≤ 8*C*N*r^2) :
    p0^4*theta^2*p^5 ≤ 128*C*N*r^2 := by
  have hz : 0 ≤ theta*p^2/2 := div_nonneg (mul_nonneg ht (sq_nonneg _)) (by norm_num)
  have hs := mul_self_le_mul_self hz hm
  have hh := mul_le_mul_of_nonneg_left hs (mul_nonneg (by positivity : 0 ≤ p0^4) hp)
  nlinarith only [hh, pair]

#print axioms two_query
#print axioms concentrated

end M2Dispersion
