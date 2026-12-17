import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Installed

theorem meter_identity (rho cap d run retention diss : ℝ) :
    diss + retention + rho*(cap*run-retention) + rho*cap*(d-run) =
      rho*cap*d + diss + (1-rho)*retention := by ring

theorem clock_change (r t m : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) :
    r*(1/(r*t)+m*(r*t)) = 1/t+r^2*m*t := by field_simp

theorem clock_deadline (r t d : ℝ) (hr : 0<r) :
    t≤d ↔ r*t≤r*d := by exact (mul_le_mul_iff_right₀ hr).symm

theorem path_first_price (N h : ℕ) (D fee : ℝ) (hd : 0<D)  :
    (((2*N-1:ℕ):ℝ)+2*h)^2/D + ((N:ℝ)-h)*(D+fee) -
      ((2*N-1:ℕ):ℝ)^2/D - N*(D+fee) =
      (h:ℝ)*(4*((2*N-1:ℕ)+h)-D*(D+fee))/D := by
  field_simp
  ring

theorem first_price_cert (N h D fee : ℝ) (hd : 0<D) (hh : 1 ≤ h)
    (hprice : D*(D+fee) ≤ 8*N) :
    0 ≤ h*(4*(2*N-1+h)-D*(D+fee))/D := by
  have h0 : 0≤4*(2*N-1+h)-D*(D+fee) := by linarith
  positivity

theorem first_price_cert_strict (N h D fee : ℝ) (hd : 0<D) (hh : 1 ≤ h)
    (hprice : D*(D+fee) < 8*N ∨ 1<h ∧ D*(D+fee) ≤ 8*N) :
    0 < h*(4*(2*N-1+h)-D*(D+fee))/D := by
  have h0 : 0<4*(2*N-1+h)-D*(D+fee) := by rcases hprice with h|⟨h,h'⟩ <;> linarith
  positivity

theorem one_price_boundary (N D fee : ℝ) (hd : 0<D) :
    0 ≤ (8*N-D*(D+fee))/D ↔ D*(D+fee)≤8*N := by
  rw [le_div_iff₀ hd]; constructor <;> intro h <;> linarith

theorem high_ratio_shorter (h : ℝ) (hh : 1 ≤ h) :
    h*(168/(25/2)-(999/1000)*(25/2)) - (1/1000)*(881/82)*(25/2) ≥ (4:ℝ)/5 := by
  norm_num at *
  linarith

theorem low_ratio_clock (q : ℝ) (hq : 0 ≤ q) (h : q^2=(25/2)^2*(19/20)) :
    (121:ℝ)/10 < q := by
  have hp : 0 ≤ (121:ℝ)/10 := by norm_num
  apply (sq_lt_sq₀ hp hq).mp
  rw [h]; norm_num

theorem interior_quadratic (q b t d u : ℝ) (ht : 0<t)
    (hq : q=d+(1-u)/t) (hb : b=t-d) (hu : u=d*(2*t+d)) :
    2*t^2+(q-3*b)*t+b^2=1 := by
  have h : (1-u)/t=q-d := by linarith
  have h1 := (div_eq_iff (ne_of_gt ht)).mp h
  rw [hb,hu] at *
  nlinarith

theorem quadratic_increasing (q b t v : ℝ)
    (hq : 0<q) (hb : 0≤b) (ht : b≤t) (hv : t<v) :
    2*t^2+(q-3*b)*t+b^2 < 2*v^2+(q-3*b)*v+b^2 := by
  have h : 0<(v-t)*(2*(v+t)+q-3*b) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

theorem lower_edge_sign (rho c c0 lam : ℝ) (hp : 0<c0)
    (h : lam*c0=rho*c^2) :
    0≤lam-16/c0 ↔ 16≤rho*c^2 := by
  rw [sub_nonneg,div_le_iff₀ hp,h]

theorem upper_edge_sign (rho c c0 lam : ℝ) (h : 0<c0)
    (hh : c0^2=c^2*(1-rho)) (hl : lam*c0=rho*c^2) :
    lam-8/c0+3*c0/2≤0 ↔ c^2*(3-rho)≤16 := by
  have mul : lam-8/c0+3*c0/2≤0 ↔ (lam-8/c0+3*c0/2)*c0≤0 := by
    constructor
    · intro hx; exact mul_nonpos_of_nonpos_of_nonneg hx (le_of_lt h)
    · intro hx; by_contra! hn; exact (not_le_of_gt (mul_pos hn h)) hx
  rw [mul]
  have he : (lam-8/c0+3*c0/2)*c0 = lam*c0-8+3*c0^2/2 := by
    field_simp
  rw [he,hl,hh]
  constructor <;> intro hx <;> nlinarith

theorem quadratic_minimum (c u v : ℝ) (hc : 0<c) (hv : v=2-c^2/8) :
    ((4-2*u)^2/c+c*u)-((4-2*v)^2/c+c*v)=4*(u-v)^2/c := by
  rw [hv]; field_simp; ring

end Installed
#print axioms Installed.meter_identity
#print axioms Installed.clock_change
#print axioms Installed.clock_deadline
#print axioms Installed.path_first_price
#print axioms Installed.first_price_cert
#print axioms Installed.first_price_cert_strict
#print axioms Installed.one_price_boundary
#print axioms Installed.high_ratio_shorter
#print axioms Installed.low_ratio_clock
#print axioms Installed.interior_quadratic
#print axioms Installed.quadratic_increasing
#print axioms Installed.lower_edge_sign
#print axioms Installed.upper_edge_sign
#print axioms Installed.quadratic_minimum
