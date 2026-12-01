import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
Hermite projection, Gaussian translation, and endpoint slope estimates.
The moment assumptions are explicit. In the real Gaussian L² space the
vectors `s` and `t` are the first two probabilists' Hermite polynomials.
-/

namespace M2SteinClosure

open scoped InnerProductSpace BigOperators

/-- Completing the square for two translated unnormalized Gaussian
densities. Integration gives the Hermite Gram generating function
`exp (h*k)`, and the specialization `h=k` gives the shift second moment. -/
theorem gaussian_tilt_product (x h k : ℝ) :
    Real.exp (-((x-h)^2)/2) * Real.exp (-((x-k)^2)/2) / Real.exp (-(x^2)/2) =
      Real.exp (h*k) * Real.exp (-((x-h-k)^2)/2) := by
  simp only [← Real.exp_add, ← Real.exp_sub]
  congr 1
  ring

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact two-mode expansion, including the full higher-mode remainder. -/
theorem hermite_two_mode_remainder (x s t : E)
    (hs : ⟪s, s⟫_ℝ = 1) (ht : ⟪t, t⟫_ℝ = 2) (hst : ⟪s, t⟫_ℝ = 0) :
    ‖x - ⟪x, s⟫_ℝ • s - (⟪x, t⟫_ℝ / 2) • t‖ ^ 2 =
      ‖x‖ ^ 2 - ⟪x, s⟫_ℝ ^ 2 - ⟪x, t⟫_ℝ ^ 2 / 2 := by
  have hts : ⟪t, s⟫_ℝ = 0 := (real_inner_comm s t).trans hst
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hs, ht, hst, hts,
    real_inner_comm x s, real_inner_comm x t]
  ring

/-- Conditional risk controls the first two ordinary heat derivatives,
given their Gaussian score representations for the centered reader. -/
theorem risk_controls_two_derivatives (x s t : E) (σ slope curvature bias : ℝ)
    (hs : ⟪s, s⟫_ℝ = 1) (ht : ⟪t, t⟫_ℝ = 2) (hst : ⟪s, t⟫_ℝ = 0)
    (h₁ : ⟪x, s⟫_ℝ = σ * slope) (h₂ : ⟪x, t⟫_ℝ = σ^2 * curvature) :
    bias^2 + σ^2 * slope^2 + σ^4 * curvature^2 / 2 ≤ bias^2 + ‖x‖^2 := by
  have h := hermite_two_mode_remainder x s t hs ht hst
  have hn := sq_nonneg ‖x - ⟪x,s⟫_ℝ • s - (⟪x,t⟫_ℝ / 2) • t‖
  rw [h, h₁, h₂] at hn
  linarith

/-- Cauchy--Schwarz for the centered likelihood ratio of a Gaussian shift. -/
theorem translated_mean_bridge (x ratio : E) (jump χ : ℝ)
    (hj : jump = ⟪x, ratio⟫_ℝ) (hχ : ‖ratio‖^2 = χ) :
    jump^2 ≤ ‖x‖^2 * χ := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ratio) 2
  simpa only [hj, sq_abs, mul_pow, hχ] using h

/-- The portion of a likelihood ratio beyond its first two Hermite modes
controls the error of the quadratic shift formula at the base mean. -/
theorem quadratic_translation_bridge (x ratio s t : E) (h χ : ℝ)
    (hs : ⟪s, s⟫_ℝ = 1) (ht : ⟪t, t⟫_ℝ = 2) (hst : ⟪s, t⟫_ℝ = 0)
    (h₁ : ⟪ratio, s⟫_ℝ = h) (h₂ : ⟪ratio, t⟫_ℝ = h^2)
    (hm : ‖ratio‖^2 = χ) :
    (⟪x,ratio⟫_ℝ - h * ⟪x,s⟫_ℝ - (h^2 / 2) * ⟪x,t⟫_ℝ)^2 ≤
      ‖x‖^2 * (χ - h^2 - h^4 / 2) := by
  have hrem := hermite_two_mode_remainder ratio s t hs ht hst
  rw [h₁, h₂, hm] at hrem
  have hnorm : ‖ratio - h • s - (h^2 / 2) • t‖^2 = χ - h^2 - h^4 / 2 := by
    rw [hrem]
    ring
  apply translated_mean_bridge x (ratio - h • s - (h^2 / 2) • t) _ _ _ hnorm
  simp only [inner_sub_right, real_inner_smul_right]

omit [InnerProductSpace ℝ E] in
/-- Reverse triangle inequality after contracting the endpoint slope. -/
theorem strict_slope_deficit (f u weighted : E) (κ : ℝ) (hk : 0 < κ)
    (hc : ‖weighted‖ ≤ ‖u‖) (hb : κ * ‖u‖ ≤ 1) (he : 1 < κ * ‖f‖) :
    0 < ‖f‖ - 1/κ ∧ ‖f‖ - 1/κ ≤ ‖f - weighted‖ := by
  have hu : ‖u‖ ≤ 1/κ := (le_div_iff₀ hk).2 (by linarith)
  have hf : 1/κ < ‖f‖ := (div_lt_iff₀ hk).2 (by linarith)
  have hd := norm_sub_norm_le f weighted
  constructor <;> linarith

/-- Minimum risk of removing a single periodic mode. For the sine comb,
`noise = σG` and `mode = sin(ωσG)` at each lattice center. -/
theorem single_mode_risk (noise mode : E) (gain : ℝ) :
    ‖noise - gain • mode‖^2 =
      ‖noise‖^2 - 2 * gain * ⟪noise, mode⟫_ℝ + gain^2 * ‖mode‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

end Hilbert

/-- For an arbitrary discrete source measure no lower density bound is
needed to transfer the action contraction to the quadratic slope budget. -/
theorem weighted_action_contraction {ι : Type*} (I : Finset ι)
    (mass a₀ a₁ u : ι → ℝ) (hm : ∀ i ∈ I, 0 ≤ mass i)
    (ha₀ : ∀ i ∈ I, a₀ i ∈ Set.Icc (0 : ℝ) 1)
    (ha₁ : ∀ i ∈ I, a₁ i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ I, mass i * ((a₁ i - a₀ i) * u i)^2 ≤ ∑ i ∈ I, mass i * (u i)^2 := by
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hl₀, hu₀⟩ := ha₀ i hi
  obtain ⟨hl₁, hu₁⟩ := ha₁ i hi
  have hsq : (a₁ i - a₀ i)^2 ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ 1 - (a₁ i - a₀ i) by linarith)
      (show 0 ≤ 1 + (a₁ i - a₀ i) by linarith)
    nlinarith
  apply mul_le_mul_of_nonneg_left _ (hm i hi)
  rw [mul_pow]
  simpa using mul_le_mul_of_nonneg_right hsq (sq_nonneg (u i))

/-- Exact minimization of the risk quadratic, also giving the excess
risk for every gain. Here `v` is the second moment of the periodic mode. -/
theorem periodic_gain_excess (energy cross v gain : ℝ) (hv : 0 < v) :
    energy - 2 * gain * cross + gain^2 * v =
      (energy - cross^2 / v) + v * (gain - cross/v)^2 := by
  field_simp [ne_of_gt hv]
  ring

/-- Exact MSE at a sine-comb center after choosing the least-squares
gain, using the Gaussian single- and double-frequency moments. -/
theorem lattice_sine_minimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (noise mode : E) (σ x : ℝ) (hx : 0 < x)
    (hnoise : ‖noise‖^2 = σ^2)
    (hcross : ⟪noise,mode⟫_ℝ = σ*x*Real.exp (-(x^2)/2))
    (hmode : ‖mode‖^2 = (1 - Real.exp (-2*x^2))/2) :
    ‖noise - (⟪noise,mode⟫_ℝ / ‖mode‖^2) • mode‖^2 =
      σ^2 * (1 - 2*x^2*Real.exp (-(x^2)) / (1-Real.exp (-2*x^2))) := by
  have hsmall : Real.exp (-2*x^2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith only [sq_pos_of_pos hx])
  have hv : 0 < ‖mode‖^2 := by rw [hmode]; linarith
  rw [single_mode_risk, periodic_gain_excess _ _ _ _ hv, sub_self, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, hnoise, hcross, hmode]
  have he : (Real.exp (-(x^2)/2))^2 = Real.exp (-(x^2)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [mul_pow, he]
  field_simp [ne_of_gt (sub_pos.mpr hsmall)]

/-- A two-state decoder pays the harmonic overlap at each sensor value.
The remaining square vanishes exactly at the local posterior mean. -/
theorem overlap_risk_decomposition (p q a b y : ℝ) (h : 0 < p + q) :
    p * (y-a)^2 + q * (y-b)^2 =
      (p*q/(p+q)) * (a-b)^2 + (p+q) * (y-(p*a+q*b)/(p+q))^2 := by
  field_simp [ne_of_gt h]
  ring

/-- The centered second difference of the hinge potential is exactly a
tent with the same center. This identity includes atoms at all three knots. -/
theorem hinge_second_difference (x y h : ℝ) (hh : 0 ≤ h) :
    max (x+h-y) 0 + max (x-h-y) 0 - 2 * max (x-y) 0 =
      max (h - |x-y|) 0 := by
  rcases le_total y x with hy | hy
  · rw [abs_of_nonneg (sub_nonneg.mpr hy), max_eq_left (sub_nonneg.mpr hy),
      max_eq_left (show 0 ≤ x+h-y by linarith)]
    rcases le_total h (x-y) with ha | ha
    · rw [max_eq_left (show 0 ≤ x-h-y by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (show x-h-y ≤ 0 by linarith), max_eq_left (by linarith)]
      ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hy), max_eq_right (sub_nonpos.mpr hy),
      max_eq_right (show x-h-y ≤ 0 by linarith)]
    rcases le_total h (y-x) with ha | ha
    · rw [max_eq_right (show x+h-y ≤ 0 by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_left (show 0 ≤ x+h-y by linarith), max_eq_left (by linarith)]
      ring

/-- A lower supporting affine function for the signed hinge potential
gives a nonnegative tent integral at every admissible radius. -/
theorem supported_tent_mass {ι : Type*} (I : Finset ι) (w y : ι → ℝ)
    (x h slope : ℝ) (hh : 0 ≤ h)
    (hl : (∑ i ∈ I, w i * max (x-y i) 0) - slope*h ≤
      ∑ i ∈ I, w i * max (x-h-y i) 0)
    (hr : (∑ i ∈ I, w i * max (x-y i) 0) + slope*h ≤
      ∑ i ∈ I, w i * max (x+h-y i) 0) :
    0 ≤ ∑ i ∈ I, w i * max (h - |x-y i|) 0 := by
  have he : (∑ i ∈ I, w i * max (h - |x-y i|) 0) =
      (∑ i ∈ I, w i * max (x+h-y i) 0) + (∑ i ∈ I, w i * max (x-h-y i) 0) -
        2 * ∑ i ∈ I, w i * max (x-y i) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hinge_second_difference x (y i) h hh]
    ring
  linarith

/-- Sharp maximum of the normalized cubic at a positive peak `t`
satisfying `B*t^2 = 24`. The argument permits an arbitrary local mass. -/
theorem tent_cubic_peak (K B M t : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (ht : 0 ≤ t) (hpeak : B*t^2 = 24) :
    3 * K * (M - K^2 * B * M^3 / 72) ≤ 2*t := by
  have hrest := mul_nonneg (mul_nonneg hB (sq_nonneg (K*M-t)))
    (show 0 ≤ K*M+2*t by positivity)
  nlinarith only [hrest, congrArg (· * (K*M)) hpeak, congrArg (· * t) hpeak]

/-- Sum of sharp cubic bounds. Choosing `t i = sqrt (24 / B i)`
gives the finite-mesh tent certificate without selecting the masses. -/
theorem tent_mesh_certificate {ι : Type*} (I : Finset ι) (Δ B M t : ι → ℝ)
    (K d : ℝ) (hK : 0 ≤ K) (hΔ : ∀ i ∈ I, 0 ≤ Δ i)
    (hB : ∀ i ∈ I, 0 ≤ B i) (hM : ∀ i ∈ I, 0 ≤ M i)
    (ht : ∀ i ∈ I, 0 ≤ t i) (hp : ∀ i ∈ I, B i * (t i)^2 = 24)
    (hcoll : 2*d^2/3 ≤ ∑ i ∈ I, Δ i * (M i - K^2 * B i * (M i)^3 / 72)) :
    K*d^2 ≤ ∑ i ∈ I, Δ i * t i := by
  have hsum : (3*K) * (∑ i ∈ I, Δ i * (M i - K^2 * B i * (M i)^3 / 72)) ≤
      2 * ∑ i ∈ I, Δ i * t i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left
      (tent_cubic_peak K (B i) (M i) (t i) hK (hB i hi) (hM i hi) (ht i hi) (hp i hi))
      (hΔ i hi)
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hcoll (show 0 ≤ 3*K by positivity)
  linarith

/-- Pool a consecutive block at its length-weighted mean. Nonpositive
prefix deviations and nondecreasing weights (the prefix masses cubed)
ensure pooling only decreases the weighted cubic cost. -/
theorem monotone_prefix_pool (n : ℕ) (width value weight deviation : ℕ → ℝ)
    (avg : ℝ) (hz : deviation 0 = 0) (he : deviation n = 0)
    (hprefix : ∀ j ≤ n, deviation j ≤ 0)
    (hweight : ∀ j < n, weight j ≤ weight (j+1))
    (hinc : ∀ j < n, deviation (j+1) - deviation j = width j * (value j - avg)) :
    avg * (∑ j ∈ Finset.range n, width j * weight j) ≤
      ∑ j ∈ Finset.range n, width j * value j * weight j := by
  have hpartial : ∀ k ≤ n, weight k * deviation k ≤
      ∑ j ∈ Finset.range k, weight j * (deviation (j+1) - deviation j) := by
    intro k
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      intro hk
      have hstep := mul_le_mul_of_nonpos_right (hweight k hk) (hprefix (k+1) hk)
      have hprev := ih (Nat.le_of_succ_le hk)
      rw [Finset.sum_range_succ]
      linarith
  have hfinal := hpartial n le_rfl
  rw [he, mul_zero] at hfinal
  have hsum : (∑ j ∈ Finset.range n, weight j * (deviation (j+1) - deviation j)) =
      (∑ j ∈ Finset.range n, width j * value j * weight j) -
        avg * ∑ j ∈ Finset.range n, width j * weight j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hinc j (Finset.mem_range.mp hj)]
    ring
  linarith

end M2SteinClosure

#print axioms M2SteinClosure.gaussian_tilt_product
#print axioms M2SteinClosure.hermite_two_mode_remainder
#print axioms M2SteinClosure.risk_controls_two_derivatives
#print axioms M2SteinClosure.translated_mean_bridge
#print axioms M2SteinClosure.quadratic_translation_bridge
#print axioms M2SteinClosure.strict_slope_deficit
#print axioms M2SteinClosure.single_mode_risk
#print axioms M2SteinClosure.weighted_action_contraction
#print axioms M2SteinClosure.periodic_gain_excess
#print axioms M2SteinClosure.lattice_sine_minimum
#print axioms M2SteinClosure.overlap_risk_decomposition
#print axioms M2SteinClosure.hinge_second_difference
#print axioms M2SteinClosure.supported_tent_mass
#print axioms M2SteinClosure.tent_cubic_peak
#print axioms M2SteinClosure.tent_mesh_certificate
#print axioms M2SteinClosure.monotone_prefix_pool
