import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace BitGeometry

theorem master (p q kap : ℝ) :
    kap*q*(1-p)-kap*(1-q)*p = kap*(q-p) := by ring

theorem sigma_nonneg (p q lp lq kap : ℝ) (hk : 0≤kap)
    (h : 0≤(q-p)*(lq-lp)) :
    0 ≤ (kap*q*(1-p)-kap*(1-q)*p)*(lq-lp) := by
  rw [master,mul_assoc]; positivity

theorem nonequilibrium_balance (U0 U1 S0 S1 heat work beta : ℝ)
    (h : U1-U0=work+heat) :
    beta*work = (beta*U1-S1)-(beta*U0-S0)+(S1-S0-beta*heat) := by
  rw [← sub_eq_iff_eq_add] at h
  rw [← h]
  nlinarith

def Z (p a : ℝ) : ℝ := p*(1-p)*a^2+(1-2*p)*a-1

theorem Z_formula (p a : ℝ) (ha : a≠0) :
    a^2*(p+1/a)*(1-p-1/a)=Z p a := by
  unfold Z; field_simp; ring

theorem Z_strict_increasing (p a b : ℝ) (h0 : 0<p) (h1 : p<1)
    (ha : 1≤a*(1-p)) (hab : a<b) : Z p a < Z p b := by
  have h1p : 0<1-p := by linarith
  have hb : 1≤b*(1-p) := le_trans ha (mul_le_mul_of_nonneg_right (le_of_lt hab) (le_of_lt h1p))
  have a' := mul_le_mul_of_nonneg_left ha (le_of_lt h0)
  have b' := mul_le_mul_of_nonneg_left hb (le_of_lt h0)
  have hc : 0<p*(1-p)*(a+b)+1-2*p := by nlinarith
  have h := mul_pos (sub_pos.mpr hab) hc
  unfold Z
  nlinarith

theorem convex_slope_order (p a b : ℝ) (ha : 0<Z p a) (hab : Z p a < Z p b) :
    -1/Z p a < -1/Z p b := by
  rw [neg_div,neg_div,neg_lt_neg_iff]
  exact (div_lt_div_iff₀ (lt_trans ha hab) ha).mpr (by simpa)

theorem quadratic (p v eta : ℝ) (hq : 0 < (p+v)*(1-p-v)) :
    v^2/((p+v)*(1-p-v))=eta ↔
    (1+eta)*v^2-eta*(1-2*p)*v-eta*p*(1-p)=0 := by
  rw [div_eq_iff (ne_of_gt hq)]
  constructor <;> intro hh <;> nlinarith

theorem radicand (p eta : ℝ) :
    (eta*(1-2*p))^2+4*(1+eta)*eta*p*(1-p) = eta^2+4*eta*p*(1-p) := by ring

theorem price_forward (kap v ac price H : ℝ) (hv : 0<kap*v)
    (h : H≤ac+price/(kap*v)) : kap*v*H≤kap*v*ac+price := by
  have HH := mul_le_mul_of_nonneg_left h (le_of_lt hv)
  rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hv)] at HH
  exact HH

theorem price_nonforward (speed sigma price H : ℝ)
    (hv : speed≤0) (hs : 0≤sigma) (hp : 0<price) (hh : 0≤H) :
    speed*H<sigma+price := by
  have := mul_nonpos_of_nonpos_of_nonneg hv hh; linarith

theorem fisher_four (x : ℝ) (hx : 0<x*(1-x)) : 4≤1/(x*(1-x)) := by
  rw [le_div_iff₀ hx]; nlinarith [sq_nonneg (2*x-1)]

theorem fisher_decreasing (x y : ℝ) (hx : 0<x) (hxy : x<y) (hy : y≤1/2) :
    1/(y*(1-y))<1/(x*(1-x)) := by
  have hp : 0<x*(1-x) := mul_pos hx (by linarith)
  have hq : 0<y*(1-y) := mul_pos (lt_trans hx hxy) (by linarith)
  apply (div_lt_div_iff₀ hq hp).mpr
  have h := mul_pos (sub_pos.mpr hxy) (show 0<1-x-y by linarith)
  nlinarith

theorem second_order_cancels (a b : ℝ) (ha : 0<a) :
    (b/2)/a-b*(Real.sqrt a)^2/(2*a^2)=0 := by
  rw [Real.sq_sqrt (le_of_lt ha)]
  field_simp
  ring

theorem constant_fisher_cap (p speed : ℝ) (hp : p≤1/4) (hs : speed≤1/16) :
    p+speed≤5/16 ∧ p+speed<1/2 := by constructor <;> linarith

theorem exact_finite_gap (sigma Llo Lhi : ℝ)
    (h1 : sigma≤(87:ℝ)/1000)
    (h2 : (101:ℝ)/1000≤Llo) (h3 : Llo≤Lhi) : sigma<Lhi := by linarith

end BitGeometry
#print axioms BitGeometry.master
#print axioms BitGeometry.sigma_nonneg
#print axioms BitGeometry.nonequilibrium_balance
#print axioms BitGeometry.Z_formula
#print axioms BitGeometry.Z_strict_increasing
#print axioms BitGeometry.convex_slope_order
#print axioms BitGeometry.quadratic
#print axioms BitGeometry.radicand
#print axioms BitGeometry.price_forward
#print axioms BitGeometry.price_nonforward
#print axioms BitGeometry.fisher_four
#print axioms BitGeometry.fisher_decreasing
#print axioms BitGeometry.second_order_cancels
#print axioms BitGeometry.constant_fisher_cap
#print axioms BitGeometry.exact_finite_gap
