import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cache refinement and the final uniform-in-query contradiction. -/
open MeasureTheory
namespace M2Assembly

/-- Cancelling both source density factors leaves the desired label weight. -/
theorem flatten (s v β amplitude carrier : ℝ) :
    Real.exp s * Real.exp (β*v) *
    (Real.exp (-(s+β*v)) * (1+amplitude*carrier)/8) = (1+amplitude*carrier)/8 := by
  rw [← Real.exp_add]
  rw [show Real.exp (s+β*v) * (Real.exp (-(s+β*v)) * (1+amplitude*carrier)/8)
        = Real.exp (s+β*v) * Real.exp (-(s+β*v)) * (1+amplitude*carrier)/8 by ring,
      ← Real.exp_add]
  simp

/-- Unnormalized source measure weighted by the observation likelihood
and the cache-cell indicator. -/
noncomputable def law {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → NNReal) : Measure X := μ.withDensity (fun x => (w x : ENNReal))

/-- Normalization gives a probability law, and its true mean is the
likelihood-weighted numerator divided by the mass. -/
theorem likelihood_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → NNReal) (hw : Measurable w) (f : X → ℝ)
    (h₀ : law μ w Set.univ ≠ 0) (hfin : law μ w Set.univ ≠ ⊤) :
    IsProbabilityMeasure ((law μ w Set.univ)⁻¹ • law μ w) ∧
    (∫ x, f x ∂((law μ w Set.univ)⁻¹ • law μ w)) =
      (∫ x, (w x:ℝ)*f x ∂μ)/(law μ w Set.univ).toReal := by
  constructor
  · exact ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h₀ hfin]⟩
  · rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, div_eq_inv_mul]
    congr 1
    change (∫ x, f x ∂(μ.withDensity fun x => (w x:ENNReal))) = _
    rw [integral_withDensity_eq_integral_smul hw]
    rfl

/-- Minimization in a genuine posterior probability law, at each observed
(message,read). Integrating this inequality over the observations compares
against the old decoder which simply ignores the new tag. -/
theorem posterior_minimizes {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (old : ℝ) (hf : Integrable f μ)
    (hb : Integrable (fun x => (f x - (∫ y, f y ∂μ))^2) μ) :
    (∫ x, (f x-(∫ y, f y ∂μ))^2 ∂μ) ≤ ∫ x, (f x-old)^2 ∂μ := by
  let b := ∫ y, f y ∂μ
  have hc : Integrable (fun x => f x-b) μ := hf.sub (integrable_const b)
  have hzero : (∫ x, (f x-b) ∂μ) = 0 := by
    rw [integral_sub hf (integrable_const _), integral_const]
    simp [b]
  have eq (x : X) : (f x-old)^2 =
      (f x-b)^2 + (2*(b-old))*(f x-b) + (b-old)^2 := by ring
  have h₁ : Integrable (fun x => (f x-b)^2) μ := hb
  have h₂ : Integrable (fun x => (2*(b-old))*(f x-b)) μ := hc.const_mul _
  have h₃ : Integrable (fun x => (f x-b)^2+(2*(b-old))*(f x-b)) μ := h₁.add h₂
  simp_rw [eq]
  rw [integral_add h₃ (integrable_const ((b-old)^2)),
    integral_add h₁ h₂, integral_const_mul, hzero, integral_const]
  simp [b, sq_nonneg]

/-- r=x^14. The screened source lower bound is of order x^6 while N*u
is at most order x^8. This finite comparison also applies after choosing
the query as a function of the protocol or the resolution. -/
theorem ratio_gap {x c C N u L : ℝ} (hx : 0 < x) (hC : 0 < C)
    (hc : 0 ≤ c) (hNu : 0 < N*u) (hl : c*x^6 ≤ L) (hu : N*u ≤ C*x^8) :
    c/(C*x^2) ≤ L/(N*u) := by
  apply (div_le_div_iff₀ (by positivity) hNu).mpr
  have h := mul_le_mul_of_nonneg_left hu hc
  have k := mul_le_mul_of_nonneg_left hl (show 0 ≤ C*x^2 by positivity)
  nlinarith only [h, k]

/-- A pointwise source bound valid at every query implies the same
violation after averaging against every finite positive query law. -/
theorem query_integral {T : Type*} [MeasurableSpace T] (ν : Measure T)
    [IsFiniteMeasure ν] (L : T → ℝ) {b : ℝ} (hi : Integrable L ν)
    (hl : ∀ t, b ≤ L t) : ν.real Set.univ * b ≤ ∫ t, L t ∂ν := by
  have h := integral_mono (integrable_const b) hi hl
  simpa [integral_const, smul_eq_mul] using h

#print axioms likelihood_mean
#print axioms flatten
#print axioms posterior_minimizes
#print axioms ratio_gap
#print axioms query_integral
end M2Assembly
