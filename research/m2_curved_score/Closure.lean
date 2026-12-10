import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace M2CurvedClosure
/-- Direct closure of the two coupled analytic inequalities: R is the fifth
root of the tube coordinate x^4 P, j the eighth root of the logarithm.
No a priori smallness of P relative to x is assumed. -/
theorem coupled_radius {P x K j R : ℝ} (hp : 0 ≤ P) (hx : 0 < x)
    (hk : 1 ≤ K) (hj : 1 ≤ j) (tube : R^5 ≤ x^4*P)
    (budget : P ≤ K*x+K*j^4*R) :
    P ≤ (2*K)^2*x*j^5 := by
  have hK : 0 < K := by linarith
  have hJ : 0 < j := by linarith
  have hj5 : 1 ≤ j^5 := one_le_pow₀ hj
  by_cases hs : P ≤ 2*K*x
  · have hk2 : 2*K ≤ (2*K)^2 := by nlinarith [sq_nonneg (K-1)]
    calc
      P ≤ 2*K*x := hs
      _ ≤ (2*K)^2*x := mul_le_mul_of_nonneg_right hk2 hx.le
      _ ≤ (2*K)^2*x*j^5 := le_mul_of_one_le_right (by positivity) hj5
  · have hP : 0 < P := by nlinarith [mul_pos hK hx]
    have hpow := pow_le_pow_left₀ hp (show P ≤ (2*K*j^4)*R by linarith) 5
    have hmul := mul_le_mul_of_nonneg_left tube (show 0 ≤ (2*K*j^4)^5 by positivity)
    have hfour : P^4 ≤ (2*K)^5*(j^20*x^4) := by
      apply le_of_mul_le_mul_right _ hP
      calc
        P^4*P = P^5 := by ring
        _ ≤ ((2*K*j^4)*R)^5 := hpow
        _ = (2*K*j^4)^5*R^5 := by ring
        _ ≤ (2*K*j^4)^5*(x^4*P) := hmul
        _ = (2*K)^5*(j^20*x^4)*P := by ring
    have hbase : 1 ≤ 2*K := by linarith
    have hkpow : (2*K)^5 ≤ (2*K)^8 :=
      pow_le_pow_right₀ hbase (by decide)
    have hfinal : P^4 ≤ ((2*K)^2*x*j^5)^4 := calc
      P^4 ≤ (2*K)^5*(j^20*x^4) := hfour
      _ ≤ (2*K)^8*(j^20*x^4) := mul_le_mul_of_nonneg_right hkpow (by positivity)
      _ = ((2*K)^2*x*j^5)^4 := by ring
    by_contra! hgt
    exact (not_lt_of_ge hfinal) (pow_lt_pow_left₀ hgt (by positivity) (by decide))

/-- Direct final count inequality; x^156 = r^(156/25), j^30=J^(15/4).
Contains both the unspecialized curvature converse and the radius bound, with
constant C retained. -/
theorem count {N B C P x j c : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ P)
    (radius : P ≤ C*x*j^5) (budget : B ≤ (x^25)^2*P^2)
    (curved : c ≤ N^4*B^3) :
    c ≤ N^4*C^6*x^156*j^30 := by
  have hP2 := pow_le_pow_left₀ hp radius 2
  have hB2 := budget.trans (mul_le_mul_of_nonneg_left hP2 (sq_nonneg _))
  have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hB2 3) (show 0 ≤ N^4 by positivity)
  calc
    c ≤ N^4*B^3 := curved
    _ ≤ N^4*((x^25)^2*(C*x*j^5)^2)^3 := hf
    _ = N^4*C^6*x^156*j^30 := by ring
end M2CurvedClosure
#print axioms M2CurvedClosure.coupled_radius
#print axioms M2CurvedClosure.count
