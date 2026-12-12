import Probability
import Upper
import Markers
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace TapeGap
set_option maxRecDepth 4096
noncomputable section
variable {n K : ℕ} {x : ℝ}

/-- Pick the one-step no-reset probability by specifying its n-th power. -/
theorem select (pos : 0≤x) (le : x≤1) (ln : 0<n) :
    ∃ q : ℝ, 0≤q ∧ q≤1 ∧ q^n=x := by
  let q := x^((n:ℝ)⁻¹)
  exact ⟨q,Real.rpow_nonneg pos _,Real.rpow_le_one pos le (inv_nonneg.mpr (Nat.cast_nonneg _)),
    Real.rpow_inv_natCast_pow pos ln.ne'⟩

def p760 : ℝ := (9913/10000:ℝ)^761
theorem pow_760 :
    p760 < (999/1000)*(9913/10000-99/100) := by
  unfold p760
  have x : (9913/10000:ℝ)^76 < 51475/100000 := by norm_num
  have h := pow_le_pow_left₀ (by positivity : 0≤(9913/10000:ℝ)^76) x.le 10
  rw [show 761=76*10+1 by decide,pow_succ,pow_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤9913/10000)) (by norm_num)
attribute [local irreducible] p760

theorem risk_760 {L : ℕ} (len : 0<n) (large : n*760≤L) :
    ∃ p : ℝ, 0≤p ∧ p≤1 ∧ 99/100 < (1-(1-p)^L)*(1-p)^n := by
  obtain ⟨q,qn,ql,eq⟩ := select (x:=9913/10000) (by norm_num) (by norm_num) len
  refine ⟨1-q,by linarith,by linarith,?_⟩
  rw [sub_sub_cancel,eq]
  have upper := pow_le_pow_of_le_one qn ql large
  rw [pow_mul,eq] at upper
  have b := mul_le_mul_of_nonneg_right upper (by norm_num : (0:ℝ)≤9913/10000)
  rw [←pow_succ] at b
  have cmp : q^L*(9913/10000)≤p760 := by unfold p760; exact b
  linarith only [cmp,pow_760]

theorem small_power {u : ℝ} (bound : u≤1) (m : ℕ) :
    (1-u)^m*(1+(m:ℝ)*u) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (1-u)*(1+((m:ℝ)+1)*u) ≤ 1+(m:ℝ)*u := by
      have q : (0:ℝ) ≤ (m:ℝ)+1 := by positivity
      linarith [mul_nonneg q (sq_nonneg u)]
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left e (pow_nonneg (sub_nonneg.mpr bound) _)) ih

theorem small_risk {m L : ℕ} (pos : 0<m) (len : 0<n) (large : n*(4*m^2)≤L) :
    ∃ p : ℝ, 0≤p ∧ p≤1 ∧
      1-1/(m:ℝ) < (1-(1-p)^L)*(1-p)^n := by
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast pos
  let u : ℝ := 1/(2*(m:ℝ))
  have up : 0<u := one_div_pos.mpr (by linarith)
  have ub : u≤1 := (div_le_iff₀ (by linarith : (0:ℝ)<2*m)).mpr (by linarith)
  obtain ⟨q,qn,ql,eq⟩ := select (sub_nonneg.mpr ub) (sub_le_self _ up.le) len
  have upper := pow_le_pow_of_le_one qn ql large
  rw [pow_mul,eq] at upper
  have est := small_power ub (4*m^2)
  have den : (2*(m:ℝ))*u=1 := mul_one_div_cancel (by linarith)
  have aux : ((4*m^2 : ℕ):ℝ)*u=2*m := by
    push_cast
    linarith [congrArg (fun v => 2*(m:ℝ)*v) den]
  rw [aux] at est
  have below : q^L<u := by
    apply lt_of_mul_lt_mul_right _ (by linarith : (0:ℝ)≤1+2*m)
    apply lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right upper (by linarith)) est)
    linarith
  have e2 : 1/(m:ℝ) = 2*u := by
    apply (div_eq_iff (by linarith : (m:ℝ)≠0)).mpr
    linarith
  refine ⟨1-q,by linarith,by linarith,?_⟩
  rw [sub_sub_cancel,eq,e2]
  nlinarith [mul_nonneg (pow_nonneg qn L) up.le]

#print axioms select
#print axioms pow_760
#print axioms risk_760
#print axioms small_power
#print axioms small_risk
end
end TapeGap
