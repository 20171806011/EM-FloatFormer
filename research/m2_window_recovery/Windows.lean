import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped BigOperators

namespace M2Windows

/-- The signed Gaussian cross term uses only centering and monotonicity.
Applying this to the physical Gaussian noise uses its usual integrability. -/
theorem monotone_centered_noise (μ : Measure ℝ) (f : ℝ → ℝ) (hf : Monotone f)
    (hi : Integrable (fun x : ℝ => x*f x) μ)
    (hx : Integrable (fun x : ℝ => x) μ) (hz : ∫ x : ℝ, x ∂μ = 0) :
    0 ≤ ∫ x : ℝ, x*f x ∂μ := by
  have hp : ∀ x : ℝ, 0≤x*(f x-f 0) := by
    intro x
    by_cases h : 0≤x
    · exact mul_nonneg h (sub_nonneg.mpr (hf h))
    · have h' : x≤0 := le_of_lt (lt_of_not_ge h)
      exact mul_nonneg_of_nonpos_of_nonpos h' (sub_nonpos.mpr (hf h'))
  have hconst : Integrable (fun x : ℝ => x*f 0) μ := hx.mul_const (f 0)
  have h := integral_nonneg (μ:=μ) hp
  simp_rw [mul_sub] at h
  rw [integral_sub hi hconst, integral_mul_const, hz, zero_mul, sub_zero] at h
  exact h

/-- For constant density on the rectangle, this is the length of a
one-dimensional section, up to the scale along the section. -/
theorem rectangle_projection_mass (a b x : ℝ) 
    :
    min a x - max 0 (x-b) = min (min a b) (min x (a+b-x)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- Uniform two-slope arithmetic: fixed colour i+j has centre step w+t h.
Values i,j are real representatives of the integer bin indices. -/
theorem antidiagonal_centres (s v h w t i j i' j' : ℝ)
    (hc : i+j=i'+j') :
    ((v+j'*w)-t*(s+i'*h))-((v+j*w)-t*(s+i*h)) = (j'-j)*(w+t*h) := by
  have hh : i'-i= -(j'-j) := by linarith only [hc]
  calc
    _ = (j'-j)*w-t*(i'-i)*h := by ring
    _ = _ := by rw [hh]; ring

/-- When measurements remain strictly in a true centre's half-gap,
any other admissible colour centre is farther away. -/
theorem nearest_of_margin (x y z d : ℝ)
    (hneighbour : 2*d≤|y-z|) (hcorrect : |x-y|<d) :
    |x - y| < |x - z| := by
  have htri : |y-z|≤|x-y|+|x-z| := by
    calc
      |y-z| = |(y-x)+(x-z)| := by ring_nf
      _ ≤ |y-x|+|x-z| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm y x]
  linarith

/-- Recognition regions can be probabilistic. A unit total output probability
at each y implies a common budget on their physical observation-window mass. -/
theorem recognition_capacity {ι : Type*} (s : Finset ι) (μ : Measure ℝ)
    (u : ι → ℝ → ℝ) (hu : ∀ i ∈ s, Integrable (u i) μ)
    (hone : Integrable (fun _ : ℝ => (1:ℝ)) μ)
    (hcap : ∀ y, (∑ i ∈ s, u i y) ≤ 1) :
    (∑ i ∈ s, ∫ y, u i y ∂μ) ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := by
  rw [←integral_finsetSum s hu]
  exact integral_mono (integrable_finsetSum s hu) hone hcap

/-- The two endpoint projected widths divided by the V width are exactly the
count for the narrower physical side. No uniform aspect ratio is assumed. -/
theorem narrower_count (h w : ℝ) (hh : 0<h) (hw : 0<w) :
    max h w / w = h / min h w := by
  rcases le_total h w with hle|hle
  · rw [max_eq_right hle, min_eq_left hle, div_self hw.ne', div_self hh.ne']
  · rw [max_eq_left hle, min_eq_right hle]

/-- p is a root variable (p^7=r²), which avoids using approximate decimal
exponents in the exact two-arm count check. -/
theorem two_arm_count (x : ℝ) :
    x^5*x^7=x^12 ∧ x^4*x^8=x^12 ∧ x^2*x^14=x^16 := by
  constructor
  · ring
  · constructor <;> ring

/-- The asymptotic rate bound without a power-law ansatz for N or W.
The supplied square logarithmic factor gives a sixth power here. -/
theorem cardinality_power (c N W C L r : ℝ) (hN : 0≤N) (hW : 0≤W)
    (hlow : c≤N^4*W^3) (hhigh : W≤C*(L^2*N*r^4)) :
    c≤C^3*L^6*N^7*r^12 := by
  have hb := pow_le_pow_left₀ hW hhigh 3
  apply hlow.trans
  calc
    N^4*W^3≤N^4*(C*(L^2*N*r^4))^3 := mul_le_mul_of_nonneg_left hb (pow_nonneg hN 4)
    _ = _ := by ring

/-- Tunable Young absorption for the part of the curvature/noise cross term
not accounted for by the monotone reference. -/
theorem cross_absorb (x y η : ℝ) (he : 0<η) :
    2*x*y ≤ η*x^2+y^2/η := by
  have hm : (2*x*y-η*x^2)*η ≤ y^2 := by nlinarith only [sq_nonneg (η*x-y)]
  have h := (le_div_iff₀ he).2 hm
  linarith only [h]

/-- The large-window correction in the left-anchor noise comparison is
paid by the window score budget. -/
theorem large_window_noise_credit (r m : ℝ) (hr : 0<r) (hm : r≤m) :
    r^4/m^2 ≤ r^3/m := by
  have hmp : 0<m := lt_of_lt_of_le hr hm
  apply (div_le_div_iff₀ (sq_pos_of_pos hmp) hmp).2
  have hx := mul_le_mul_of_nonneg_left hm (show 0≤r^3*m by positivity)
  nlinarith only [hx]

end M2Windows

#print axioms M2Windows.monotone_centered_noise
#print axioms M2Windows.rectangle_projection_mass
#print axioms M2Windows.antidiagonal_centres
#print axioms M2Windows.nearest_of_margin
#print axioms M2Windows.recognition_capacity
#print axioms M2Windows.narrower_count
#print axioms M2Windows.two_arm_count
#print axioms M2Windows.cardinality_power

#print axioms M2Windows.cross_absorb
#print axioms M2Windows.large_window_noise_credit
