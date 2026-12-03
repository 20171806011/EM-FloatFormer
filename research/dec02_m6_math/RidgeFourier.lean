module
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Ring

/-! Fourier slicing for two real-input readers. The phase convention is
in radians; the transform in mathlib uses exp(-2πi x ξ). -/

public section
open MeasureTheory Filter FourierTransform
open scoped Convolution ComplexConjugate Topology

namespace M6.RidgeFourier
noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

def correlation (f g : ℝ → ℂ) (d : ℝ) : ℂ := ∫ t, f t * conj (g (t-d))

def spectrum (f g : ℝ → ℂ) (ξ : ℝ) : ℂ := 𝓕 f ξ * conj (𝓕 g ξ)

private def reflect (g : ℝ → ℂ) (x : ℝ) : ℂ := conj (g (-x))

private theorem transform_reflect (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (reflect g) ξ = conj (𝓕 g ξ) := by
  change 𝓕 (fun x => (fun t => conj (g t)) (-x)) ξ = _
  rw [← Real.fourierInv_eq_fourier_comp_neg (fun t : ℝ => conj (g t)), Real.fourierInv_eq',
    Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

private theorem as_convolution (f g : ℝ → ℂ) :
    correlation f g = f ⋆[ContinuousLinearMap.mul ℂ ℂ] reflect g := by
  funext x
  simp only [correlation, convolution_def, ContinuousLinearMap.mul_apply', reflect, neg_sub]

private theorem reflected_integrable {g : ℝ → ℂ} (hg : Integrable g) :
    Integrable (reflect g) := by
  have hn : Integrable (fun x : ℝ => g (-x)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hg
  exact (Complex.conjCLE.integrable_comp_iff).2 hn

/-- An L¹ first reader and a bounded measurable second reader continuous
almost everywhere have continuous cross-correlation. This includes finite steps. -/
theorem continuous_correlation {f g : ℝ → ℂ} (hf : Integrable f) (hg : Measurable g)
    {b : ℝ} (bound : ∀ x, ‖g x‖ ≤ b) (regular : ∀ᵐ x, ContinuousAt g x) :
    Continuous (correlation f g) := by
  apply continuous_iff_continuousAt.mpr
  intro d
  apply continuousAt_of_dominated (bound := fun t => ‖f t‖*b)
  · exact Eventually.of_forall (fun x => hf.aestronglyMeasurable.mul
      (Complex.continuous_conj.measurable.comp (hg.comp (measurable_id.sub measurable_const))).aestronglyMeasurable)
  · exact Eventually.of_forall (fun x => Eventually.of_forall (fun t => by
      simp only [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)))
  · exact hf.norm.mul_const b
  · have shifted := (measurePreserving_add_right (volume : Measure ℝ) (-d)).quasiMeasurePreserving.ae regular
    filter_upwards [shifted] with t ht
    have ct : ContinuousAt g (t-d) := by simpa only [sub_eq_add_neg] using ht
    exact continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp
      (ct.comp (continuousAt_const.sub continuousAt_id)))

theorem correlation_inverse {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (continuousCorr : Continuous (correlation f g)) (hi : Integrable (spectrum f g)) (d : ℝ) :
    correlation f g d = ∫ ξ, phase (2*Real.pi*(ξ*d)) * spectrum f g ξ := by
  have rf := reflected_integrable hg
  have hhat : 𝓕 (correlation f g) = spectrum f g := by
    funext ξ
    rw [as_convolution, Real.fourier_mul_convolution_eq hf rf, transform_reflect, spectrum]
  have hc : Integrable (correlation f g) := by
    rw [as_convolution]
    exact hf.integrable_convolution _ rf
  have hinv := hc.fourierInv_fourier_eq (hhat ▸ hi) (continuousCorr.continuousAt (x := d))
  rw [hhat, Real.fourierInv_eq'] at hinv
  simpa only [phase, Real.inner_apply, smul_eq_mul] using hinv.symm

/-- Integrate over u after taking the Fourier slice in v. The integrability
hypotheses concern the two ordinary functions W and the spectral product. -/
theorem slice {f g W : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hc : Continuous (correlation f g)) (hs : Integrable (spectrum f g)) (hW : Integrable W)
    (a₀ a₁ : ℝ) :
    (∫ u, W u * (∫ v, f (v-a₀*u) * conj (g (v-a₁*u)))) =
    ∫ ξ, spectrum f g ξ * (∫ u, W u * phase ((2*Real.pi*(a₁-a₀)*ξ)*u)) := by
  let η (ξ : ℝ) := 2*Real.pi*(a₁-a₀)*ξ
  let k (u ξ : ℝ) := phase (η ξ * u)
  have corr (u : ℝ) : (∫ v, f (v-a₀*u) * conj (g (v-a₁*u))) =
      ∫ ξ, k u ξ * spectrum f g ξ := by
    calc
      _ = correlation f g ((a₁-a₀)*u) := by
        have tr := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun v : ℝ =>
          f v * conj (g (v-(a₁-a₀)*u))) (-(a₀*u))
        simpa only [correlation, ← sub_eq_add_neg,
          show ∀ v : ℝ, v-a₀*u-(a₁-a₀)*u = v-a₁*u by intro v; ring] using tr
      _ = _ := by
        rw [correlation_inverse hf hg hc hs]
        apply integral_congr_ae
        filter_upwards with ξ
        change phase _ * _ = phase _ * _
        congr 2
        dsimp [η]
        ring
  let K (u ξ : ℝ) := W u * spectrum f g ξ * k u ξ
  have hk : Continuous (Function.uncurry k) := by
    dsimp [Function.uncurry,k,phase,η]
    fun_prop
  have hK : Integrable (Function.uncurry K) (volume.prod volume) :=
    (hW.mul_prod hs).mul_bdd hk.aestronglyMeasurable
      (Eventually.of_forall (fun p => (norm_phase _).le))
  calc
    _ = ∫ u, ∫ ξ, K u ξ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [corr, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp only [K]
      ring
    _ = ∫ ξ, ∫ u, K u ξ := integral_integral_swap hK
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      change W u * spectrum f g ξ * k u ξ = spectrum f g ξ * (W u * k u ξ)
      ring

#print axioms continuous_correlation
#print axioms correlation_inverse
#print axioms slice
end
end M6.RidgeFourier
