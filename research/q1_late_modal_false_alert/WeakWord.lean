import BinaryRisk
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Q1LateModal
open Real Set
noncomputable def phi (x : ℝ) : ℝ :=
    ((1+x)*log (1+x)+(1-x)*log (1-x))/2
noncomputable def phiSlope (x : ℝ) : ℝ := (log (1+x)-log (1-x))/2
noncomputable def phiCurv (x : ℝ) : ℝ := 1/(1-x^2)
noncomputable def contractionGap (rho x : ℝ) : ℝ := rho^2*phi x-phi (rho*x)
noncomputable def gapSlope (rho x : ℝ) : ℝ := rho^2*phiSlope x-rho*phiSlope (rho*x)
noncomputable def gapCurv (rho x : ℝ) : ℝ := rho^2*(phiCurv x-phiCurv (rho*x))

theorem phi_continuous : Continuous phi := by
  unfold phi
  have p := continuous_mul_log.comp ((continuous_id : Continuous (@id ℝ)).const_add 1)
  have m := continuous_mul_log.comp ((continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).sub continuous_id)
  exact (p.add m).div_const 2

theorem phi_derivative (x : ℝ) (H : |x| < 1) : HasDerivAt phi (phiSlope x) x := by
  obtain ⟨a,b⟩ := abs_lt.mp H
  have p := (hasDerivAt_mul_log (x := 1+x) (by linarith)).comp x ((hasDerivAt_id x).const_add 1)
  have m := (hasDerivAt_mul_log (x := 1-x) (by linarith)).comp x ((hasDerivAt_id x).const_sub 1)
  have Q := (p.add m).div_const 2
  have e : (log (1+x)+1)*1+(log (1-x)+1)*(-1) = log (1+x)-log (1-x) := by ring
  change HasDerivAt (fun y : ℝ => ((1+y)*log (1+y)+(1-y)*log (1-y))/2) ((log (1+x)-log (1-x))/2) x
  simpa only [e,Pi.add_def,Function.comp_apply,id_eq] using Q

theorem phi_slope_derivative (x : ℝ) (H : |x| < 1) :
    HasDerivAt phiSlope (phiCurv x) x := by
  obtain ⟨a,b⟩ := abs_lt.mp H
  have hp : 1+x ≠ 0 := by linarith
  have hm : 1-x ≠ 0 := by linarith
  have hr : 1-x^2 ≠ 0 := by
    rw [show 1-x^2=(1+x)*(1-x) by ring]
    exact mul_ne_zero hp hm
  have p := (hasDerivAt_log hp).comp x ((hasDerivAt_id x).const_add 1)
  have m := (hasDerivAt_log hm).comp x ((hasDerivAt_id x).const_sub 1)
  have G : ((1+x)⁻¹*1-(1-x)⁻¹*(-1))/2 = 1/(1-x^2) := by
    field_simp [hp,hm,hr]
    ring
  change HasDerivAt (fun y : ℝ => (log (1+y)-log (1-y))/2) (1/(1-x^2)) x
  simpa only [G,Pi.sub_def,Function.comp_apply,id_eq] using (p.sub m).div_const 2

theorem contracted_abs (rho x : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) :
    |rho*x| ≤ |x| := by
  rw [abs_mul,abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg x) h1

theorem gap_first (rho x : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) (H : |x| < 1) :
    HasDerivAt (contractionGap rho) (gapSlope rho x) x := by
  have p := (phi_derivative x H).const_mul (rho^2)
  have m := (phi_derivative (rho*x) ((contracted_abs rho x h0 h1).trans_lt H)).comp x
    ((hasDerivAt_id x).const_mul rho)
  change HasDerivAt (fun y : ℝ => rho^2*phi y-phi (rho*y)) (rho^2*phiSlope x-rho*phiSlope (rho*x)) x
  simpa only [Pi.sub_def,Function.comp_apply,id_eq,mul_one,
    mul_comm rho (phiSlope (rho*x))] using p.sub m

theorem gap_second (rho x : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) (H : |x| < 1) :
    HasDerivAt (gapSlope rho) (gapCurv rho x) x := by
  have p := (phi_slope_derivative x H).const_mul (rho^2)
  have m := ((phi_slope_derivative (rho*x) ((contracted_abs rho x h0 h1).trans_lt H)).comp x
    ((hasDerivAt_id x).const_mul rho)).const_mul rho
  have w : rho^2*phiCurv x-rho*(phiCurv (rho*x)*(rho*1)) = gapCurv rho x := by
    unfold gapCurv
    ring
  change HasDerivAt (fun y : ℝ => rho^2*phiSlope y-rho*phiSlope (rho*y)) (gapCurv rho x) x
  simpa only [Pi.sub_def,Function.comp_apply,id_eq,w] using p.sub m

theorem gap_nonnegative_curvature (rho x : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) (H : |x| < 1) :
    0 ≤ gapCurv rho x := by
  obtain ⟨a,b⟩ := abs_lt.mp H
  have hp : 0 < 1-x^2 := by
    rw [show 1-x^2=(1+x)*(1-x) by ring]
    exact mul_pos (by linarith) (by linarith)
  have hx := sq_le_sq.mpr (contracted_abs rho x h0 h1)
  have hq : 1-x^2 ≤ 1-(rho*x)^2 := by linarith
  exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_div_le_one_div_of_le hp hq))

theorem single_uniform_bit_BSC (rho x : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) (H : |x| ≤ 1) :
    phi (rho*x) ≤ rho^2*phi x := by
  have cc : Continuous (contractionGap rho) := by
    unfold contractionGap
    exact (continuous_const.mul phi_continuous).sub
      (phi_continuous.comp (continuous_const.mul continuous_id))
  have c := convexOn_of_hasDerivWithinAt2_nonneg
    (D := Icc (-1:ℝ) 1) (f' := gapSlope rho) (f'' := gapCurv rho) (convex_Icc _ _)
    cc.continuousOn
    (fun y hy => (gap_first rho y h0 h1 (by
      rwa [interior_Icc,mem_Ioo,← abs_lt] at hy)).hasDerivWithinAt)
    (fun y hy => (gap_second rho y h0 h1 (by
      rwa [interior_Icc,mem_Ioo,← abs_lt] at hy)).hasDerivWithinAt)
    (fun y hy => gap_nonnegative_curvature rho y h0 h1 (by
      rwa [interior_Icc,mem_Ioo,← abs_lt] at hy))
  have X : x ∈ Icc (-1:ℝ) 1 := abs_le.mp H
  have X' : -x ∈ Icc (-1:ℝ) 1 := abs_le.mp (by rwa [abs_neg])
  have half : 0 ≤ (1:ℝ)/2 := by norm_num
  have both : (1:ℝ)/2+1/2=1 := by norm_num
  have w := c.2 X X' half half both
  simp only [smul_eq_mul] at w
  have w0 : (1:ℝ)/2*x+1/2*(-x)=0 := by ring
  have ee (t : ℝ) : phi (-t)=phi t := by
    unfold phi
    rw [show 1+(-t)=1-t by ring,sub_neg_eq_add,add_comm]
  have g : contractionGap rho (-x)=contractionGap rho x := by
    simp only [contractionGap,mul_neg,ee]
  rw [w0,g,show contractionGap rho 0=0 by simp [contractionGap,phi]] at w
  unfold contractionGap at w
  linarith

theorem phi_equal_binary_nats (x : ℝ) : phi x = binaryD ((1+x)/2) (1/2) := by
  unfold phi binaryD
  have a : (1+x)/2/(1/2)=1+x := by ring
  have b : 1-(1+x)/2=(1-x)/2 := by ring
  have c : (1-x)/2/(1-1/2)=1-x := by ring
  rw [a,b,c]
  ring

theorem one_uniform_bit_exact_contraction (rho x : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1) (H : |x| ≤ 1) :
    binaryD ((1+rho*x)/2) (1/2) ≤ rho^2*binaryD ((1+x)/2) (1/2) := by
  rw [← phi_equal_binary_nats,← phi_equal_binary_nats]
  exact single_uniform_bit_BSC rho x h0 h1 H

#print axioms phi_continuous
#print axioms phi_derivative
#print axioms phi_slope_derivative
#print axioms contracted_abs
#print axioms gap_first
#print axioms gap_second
#print axioms gap_nonnegative_curvature
#print axioms single_uniform_bit_BSC
#print axioms phi_equal_binary_nats
#print axioms one_uniform_bit_exact_contraction
end Q1LateModal
