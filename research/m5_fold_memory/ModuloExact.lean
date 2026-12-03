module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The wrapped observation experiment and the Gaussian sign test.
The minimax theorem takes a supremum over the closed parameter interval.
The sign test conditions on a known radius and equal sign probabilities. -/

@[expose] public section
noncomputable section
namespace M5.ModuloExact
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

def wrapped (a x : ℝ) : ℝ := Int.fract (x + a)

/-- The two endpoint experiments agree for every noise realization and every encoder. -/
theorem endpoint_transcript {M : Type*} (a b n₀ n₁ : ℝ) (encode : ℝ → M) :
    (encode (wrapped a 0 + n₀), wrapped b 0 + n₁) =
    (encode (wrapped a 1 + n₀), wrapped b 1 + n₁) := by
  simp [wrapped, Int.fract_one_add]

def estimate {Ω M : Type*} (a b : ℝ) (n₀ n₁ : Ω → ℝ)
    (encode : ℝ → M) (decode : M × ℝ → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  decode (encode (wrapped a x + n₀ ω), wrapped b x + n₁ ω)

def stateRisk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℝ → Ω → ℝ) (x : ℝ) : ℝ := ∫ ω, (d x ω - x)^2 ∂μ

/-- The endpoint converse applies to any joint noise law, including the two
independent Gaussians, and to any number of cache messages. -/
theorem wrap_minimax_lower {Ω M : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℝ) (n₀ n₁ : Ω → ℝ)
    (encode : ℝ → M) (decode : M × ℝ → ℝ)
    (h₀ : Integrable (fun ω ↦ (estimate a b n₀ n₁ encode decode 0 ω - 0)^2) μ)
    (h₁ : Integrable (fun ω ↦ (estimate a b n₀ n₁ encode decode 1 ω - 1)^2) μ) :
    1/4 ≤ max (stateRisk μ (estimate a b n₀ n₁ encode decode) 0)
      (stateRisk μ (estimate a b n₀ n₁ encode decode) 1) := by
  let d := estimate a b n₀ n₁ encode decode
  have eq (ω : Ω) : d 0 ω = d 1 ω := congrArg decode (endpoint_transcript a b _ _ encode)
  have h : (∫ _ : Ω, (1/2 : ℝ) ∂μ) ≤
      ∫ ω, ((d 0 ω - 0)^2 + (d 1 ω - 1)^2) ∂μ := by
    apply integral_mono (integrable_const _) (h₀.add h₁)
    intro ω
    rw [eq]
    nlinarith [sq_nonneg (d 1 ω - 1/2)]
  rw [integral_add h₀ h₁] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  change 1/4 ≤ max (stateRisk μ d 0) (stateRisk μ d 1)
  change 1/2 ≤ stateRisk μ d 0 + stateRisk μ d 1 at h
  linarith [le_max_left (stateRisk μ d 0) (stateRisk μ d 1),
    le_max_right (stateRisk μ d 0) (stateRisk μ d 1)]

/-- A constant decoder attains the matching bound everywhere. -/
theorem wrap_minimax_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    stateRisk μ (fun _ _ ↦ 1/2) x ≤ 1/4 := by
  simp [stateRisk]
  nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

/-- Additive Gaussian first-read laws coincide exactly when their means coincide. -/
theorem sign_law_eq_iff (f : ℝ → ℝ) (c u : ℝ) (v : ℝ≥0) :
    gaussianReal (f (c+u)) v = gaussianReal (f (c-u)) v ↔ f (c+u) = f (c-u) := by
  constructor
  · intro h
    rw [← integral_id_gaussianReal (μ := f (c+u)) (v := v), h, integral_id_gaussianReal]
  · intro h
    rw [h]

/-- With equal original likelihoods, every cache has equal pushforward laws. -/
theorem symmetric_cache {M : Type*} [MeasurableSpace M]
    (f : ℝ → ℝ) (c u : ℝ) (v : ℝ≥0) (encode : ℝ → M)
    (h : f (c+u) = f (c-u)) :
    (gaussianReal (f (c+u)) v).map encode = (gaussianReal (f (c-u)) v).map encode := by
  rw [h]

/-- The set S marks observations decoded as the larger mean. This is twice
the equal-prior classification error. -/
def twiceSignError (l r : ℝ) (v : ℝ≥0) (S : Set ℝ) : ℝ≥0∞ :=
  gaussianReal l v S + gaussianReal r v Sᶜ

theorem sign_density_order (l r y : ℝ) (v : ℝ≥0) (hlr : l ≤ r)
    (hy : (l+r)/2 ≤ y) : gaussianPDF l v y ≤ gaussianPDF r v y := by
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hlr) (show 0 ≤ 2*y-r-l by linarith)]

theorem sign_density_order_left (l r y : ℝ) (v : ℝ≥0) (hlr : l ≤ r)
    (hy : y ≤ (l+r)/2) : gaussianPDF r v y ≤ gaussianPDF l v y := by
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hlr) (show 0 ≤ r+l-2*y by linarith)]

/-- Exact MAP converse against every measurable decision set. -/
theorem midpoint_optimal (l r : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hlr : l ≤ r)
    (S : Set ℝ) (hS : MeasurableSet S) :
    twiceSignError l r v (Ici ((l+r)/2)) ≤ twiceSignError l r v S := by
  classical
  unfold twiceSignError
  simp only [gaussianReal_apply _ hv]
  rw [← lintegral_piecewise measurableSet_Ici.nullMeasurableSet,
    ← lintegral_piecewise hS.nullMeasurableSet]
  apply lintegral_mono
  intro y
  by_cases h : y ∈ Ici ((l+r)/2) <;> by_cases s : y ∈ S <;> simp [piecewise, h, s]
  · exact sign_density_order _ _ _ _ hlr h
  · exact sign_density_order_left _ _ _ _ hlr (le_of_lt (lt_of_not_ge h))

def variance (σ : ℝ) : ℝ≥0 := ⟨σ^2, sq_nonneg _⟩

theorem affine_standard_normal (m σ : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ σ*z+m) = gaussianReal m (variance σ) := by
  have heq : (fun z : ℝ ↦ σ*z+m) = (fun z ↦ z+m) ∘ (fun z ↦ σ*z) := rfl
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  simp [variance]

def normalTail (t : ℝ) : ℝ≥0∞ := gaussianReal 0 1 (Ici t)

/-- At the optimal sign threshold each conditional error is the standard
normal upper tail at the mean separation divided by twice the noise SD. -/
theorem midpoint_exact (l r σ : ℝ) (hσ : 0 < σ) :
    twiceSignError l r (variance σ) (Ici ((l+r)/2)) =
      normalTail ((r-l)/(2*σ)) + normalTail ((r-l)/(2*σ)) := by
  have hvar : variance σ ≠ 0 := by
    intro h
    have h' : σ^2 = 0 := congrArg NNReal.toReal h
    nlinarith
  haveI : NullSingletonClass (gaussianReal r (variance σ)) :=
    nullSingletonClass_gaussianReal hvar
  rw [twiceSignError, compl_Ici, measure_congr (Iio_ae_eq_Iic (μ := gaussianReal r (variance σ)))]
  have reflect : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have right : (gaussianReal 0 1).map (fun z : ℝ ↦ σ * (-z) + r) =
      gaussianReal r (variance σ) := by
    change (gaussianReal 0 1).map ((fun z ↦ σ*z+r) ∘ (fun z ↦ -z)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), reflect, affine_standard_normal]
  rw [← affine_standard_normal l σ, ← right, Measure.map_apply (by fun_prop) measurableSet_Ici,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 1 <;> apply congrArg (gaussianReal 0 1) <;> ext z <;>
    simp only [mem_preimage, mem_Ici, mem_Iic, div_le_iff₀ (by positivity : 0 < 2*σ)] <;>
    constructor <;> intro h <;> nlinarith

/-- A smooth fold can have a nonzero odd part at order three. -/
theorem cubic_perturbation_gap (a u : ℝ) :
    (u^2 + a*u^3) - ((-u)^2 + a*(-u)^3) = 2*a*u^3 := by ring

#print axioms endpoint_transcript
#print axioms wrap_minimax_lower
#print axioms wrap_minimax_upper
#print axioms sign_law_eq_iff
#print axioms symmetric_cache
#print axioms sign_density_order
#print axioms sign_density_order_left
#print axioms midpoint_optimal
#print axioms affine_standard_normal
#print axioms midpoint_exact
#print axioms cubic_perturbation_gap
end M5.ModuloExact
