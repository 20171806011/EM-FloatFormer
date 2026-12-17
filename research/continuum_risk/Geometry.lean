import Curvature
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace ContinuumRisk
open A2Curvature

/-- Exact relation between the true target and sensor at a freely chosen action. -/
theorem sensor_target_identity (s s' v v' z z' s₀ a t : ℝ) :
    slope 1 s₀ * (sensor a s' v' - sensor a s v) =
      (target 1 t s' z' - target 1 t s z) -
      ((z'-slope 1 s₀*v')-(z-slope 1 s₀*v)) +
      t*((F 1 s'-F 1 s₀-slope 1 s₀*(s'-s₀))-
         (F 1 s-F 1 s₀-slope 1 s₀*(s-s₀))) +
      (t-a)*slope 1 s₀*(s'-s) := by
  unfold sensor target
  ring

/-- Actual exponential remainder, uniformly inside one anchor. -/
theorem local_remainder {s s' s₀ h σ : ℝ} (hh : 0≤h) (hh1 : h≤1)
    (he : Real.exp s₀≤2) (hs : |s-s₀|≤h) (hs' : |s'-s₀|≤h)
    (hscale : 4*h^2≤σ) :
    |(F 1 s'-F 1 s₀-slope 1 s₀*(s'-s₀))-
       (F 1 s-F 1 s₀-slope 1 s₀*(s-s₀))|≤σ := by
  have h1 := remainder_bound (show (0:ℝ)≤1 by norm_num) he (hs.trans hh1)
  have h2 := remainder_bound (show (0:ℝ)≤1 by norm_num) he (hs'.trans hh1)
  have hsq : (s-s₀)^2≤h^2 := by nlinarith [abs_le.mp hs,sq_abs (s-s₀)]
  have hsq' : (s'-s₀)^2≤h^2 := by nlinarith [abs_le.mp hs',sq_abs (s'-s₀)]
  exact (abs_sub _ _).trans (by nlinarith)

/-- The near-query action allowance is absolute, and does not divide by action gaps. -/
theorem sensor_close {c dT dW dR ds a t h σ μ : ℝ}
    (hc : 2≤c) (hc3 : c≤3) (hσ : 0≤σ) (hh : 0<h)
    (ht : t∈Set.Icc (0:ℝ) 1)
    (hT : |dT|≤σ) (hW : |dW|≤σ) (hR : |dR|≤σ)
    (hs : |ds|≤h) (ha : |t-a|≤σ/h)
    (hid : c*μ=dT-dW+t*dR+(t-a)*c*ds) : |μ|≤3*σ := by
  have hc0 : 0<c := by linarith
  have hb : |(t-a)*c*ds|≤3*σ := by
    rw [abs_mul,abs_mul,abs_of_pos hc0]
    have hp := mul_le_mul ha hs (abs_nonneg ds) (by positivity : 0≤σ/h)
    have hid' : σ/h*h=σ := by field_simp
    rw [hid'] at hp
    nlinarith [mul_nonneg (abs_nonneg (t-a)) (abs_nonneg ds)]
  have hr : |t*dR|≤σ := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left hR ht.1).trans
      (by nlinarith [ht.2])
  have hb' : |c*μ|≤6*σ := by
    rw [hid]
    calc
      _ ≤ |dT-dW+t*dR|+|(t-a)*c*ds| := abs_add_le _ _
      _ ≤ |dT-dW|+|t*dR|+|(t-a)*c*ds| := by gcongr; exact abs_add_le _ _
      _ ≤ 6*σ := by linarith [abs_sub dT dW]
  rw [abs_mul,abs_of_pos hc0] at hb'
  nlinarith [abs_nonneg μ]

/-- The entire crossing window is inside the same revealed-query interval. -/
theorem crossing_window {D A σ : ℝ} (hσ : 0<σ) (hD : 4*σ≤D)
    (hA0 : D/4≤A) (hA1 : A≤3*D/4) :
    0≤A/D+σ/(2*D) ∧ A/D+σ/D≤1 ∧
    (A/D+σ/D)-(A/D+σ/(2*D))=σ/(2*D) := by
  have hDp : 0<D := by linarith
  have hlo : 0≤A/D := div_nonneg (by linarith) hDp.le
  have hup : A/D+σ/D≤1 := by
    rw [← add_div,div_le_one hDp]
    linarith
  refine ⟨by positivity,hup,?_⟩
  field_simp
  <;> ring

/-- Every query in the window has a real answer gap, rather than a mere guard violation. -/
theorem crossing_target {D A σ t : ℝ} (hD : 0<D) (hσ : 0≤σ)
    (ht : t∈Set.Icc (A/D+σ/(2*D)) (A/D+σ/D)) :
    σ/2≤|A-t*D| ∧ |A-t*D|≤σ := by
  have hl := mul_le_mul_of_nonneg_right ht.1 hD.le
  have hu := mul_le_mul_of_nonneg_right ht.2 hD.le
  have hi : (A/D+σ/(2*D))*D=A+σ/2 := by field_simp <;> ring
  have hi' : (A/D+σ/D)*D=A+σ := by field_simp
  rw [hi] at hl
  rw [hi'] at hu
  rw [abs_of_nonpos (by linarith : A-t*D≤0)]
  constructor <;> linarith

/-- Exact window integration; there is no precision-dependent hidden constant. -/
theorem crossing_integral (D A σ κ : ℝ) (hD : D≠0) :
    (∫ _ in (A/D+σ/(2*D))..(A/D+σ/D), κ*σ^2/8) = κ*σ^3/(16*D) := by
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp
  <;> ring

/-- Positive-mass rectangles supply crossing pairs without assuming point atoms. -/
theorem rectangle_crossing {D u₀ z₀ u u' z z' σ : ℝ}
    (hσ : 0<σ) (hD : 8*σ≤D)
    (hu : u∈Set.Icc u₀ (u₀+D/16))
    (hu' : u'∈Set.Icc (u₀+D) (u₀+D+D/16))
    (hz : z∈Set.Icc z₀ (z₀+D/16))
    (hz' : z'∈Set.Icc (z₀+D/2) (z₀+D/2+D/16)) :
    4*σ≤u'-u ∧ (u'-u)/4≤z'-z ∧ z'-z≤3*(u'-u)/4 := by
  rcases hu with ⟨hu0,hu1⟩
  rcases hu' with ⟨hu'0,hu'1⟩
  rcases hz with ⟨hz0,hz1⟩
  rcases hz' with ⟨hz'0,hz'1⟩
  constructor
  · linarith
  constructor <;> linarith

/-- Algebraic critical-scale consequence, written with a positive fourth root u. -/
theorem critical_crossing_mass {β κ R u : ℝ} (hu : 0<u) (hκ : 0<κ)
    (hl : κ*β*(u^2)^3/(96*(u/2))≤R) (hr : R≤(u^4)^2) :
    β≤48*u^3/κ := by
  have hden : 0<96*(u/2) := by positivity
  have hh := (div_le_iff₀ hden).mp (hl.trans hr)
  apply (le_div_iff₀ hκ).mpr
  have hp : 0<u^6 := by positivity
  have he : (u^4)^2*(96*(u/2))=48*u^3*u^6 := by ring
  have he' : κ*β*(u^2)^3=(β*κ)*u^6 := by ring
  rw [he',he] at hh
  exact (mul_le_mul_iff_left₀ hp).mp (by simpa [mul_comm] using hh)
end ContinuumRisk

#print axioms ContinuumRisk.sensor_target_identity
#print axioms ContinuumRisk.local_remainder
#print axioms ContinuumRisk.sensor_close
#print axioms ContinuumRisk.crossing_window
#print axioms ContinuumRisk.crossing_target
#print axioms ContinuumRisk.crossing_integral
#print axioms ContinuumRisk.rectangle_crossing
#print axioms ContinuumRisk.critical_crossing_mass
