module
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourier slicing for two real-input readers. The phase convention is
in radians; the transform in mathlib uses exp(-2πi x ξ). -/

@[expose] public section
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

/-- Ordinary Fourier integrals, including discontinuous bounded steps. -/
theorem parseval_square_of_integrable {f : ℝ → ℂ} (hf : Integrable f) (hfm : Measurable f)
    {b : ℝ} (bound : ∀ x, ‖f x‖ ≤ b) (regular : ∀ᵐ x, ContinuousAt f x)
    (hs : Integrable (fun ξ => ‖𝓕 f ξ‖^2)) :
    (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 := by
  have cast : ∀ x, spectrum f f x = ((‖𝓕 f x‖^2 : ℝ) : ℂ) := fun x => by
    rw [spectrum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hspec : Integrable (spectrum f f) := by
    rw [funext cast]
    exact hs.ofReal (𝕜 := ℂ)
  have eq := correlation_inverse hf hf (continuous_correlation hf hfm bound regular) hspec 0
  simp only [correlation, sub_zero, phase, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, cast, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    integral_complex_ofReal] at eq
  exact Complex.ofReal_injective eq.symm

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
#print axioms parseval_square_of_integrable
#print axioms slice
private def window (b t : ℝ) : ℝ := Real.exp (-(Real.pi*b)*t^2)

private theorem window_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (window b) := integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hb)

/-- The Fourier image of a Gaussian window stays on one complex ray. Fourier
inversion at zero therefore identifies its L¹ norm with the value 1. -/
private theorem norm_window_hat {b : ℝ} (hb : 0 < b) :
    Integrable (𝓕 (fun t => (window b t : ℂ))) ∧
    (∫ x, ‖𝓕 (fun t => (window b t : ℂ)) x‖) = 1 := by
  let k (x : ℝ) : ℂ := window b x
  let c : ℂ := 1 / (b : ℂ)^(1/2 : ℂ)
  let q (x : ℝ) := Real.exp (-(Real.pi/b)*x^2)
  have hq : Integrable q := integrable_exp_neg_mul_sq (div_pos Real.pi_pos hb)
  have formula : 𝓕 k = fun x => c*(q x : ℂ) := by
    have source : k = fun x : ℝ => Complex.exp (-(Real.pi : ℂ)*(b : ℂ)*(x : ℂ)^2) := by
      funext x
      simp [k,window,Complex.ofReal_exp]
    rw [source, fourier_gaussian_pi (by simpa using hb : 0 < (b : ℂ).re)]
    funext x
    simp [c,q,Complex.ofReal_exp, neg_div, neg_mul]
  have hi : Integrable (𝓕 k) := formula ▸ hq.ofReal.const_mul c
  refine ⟨hi, ?_⟩
  have cont : Continuous k := by dsimp [k,window]; fun_prop
  have zero := ((window_integrable hb).ofReal.fourierInv_fourier_eq hi (cont.continuousAt (x := 0)))
  rw [Real.fourierInv_eq',formula] at zero
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    integral_const_mul, integral_complex_ofReal] at zero
  have pos : 0 ≤ ∫ x, q x := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have nr := congrArg norm zero
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg pos] at nr
  change (∫ x, ‖𝓕 k x‖) = 1
  rw [formula]
  have qpos (x : ℝ) : 0 ≤ q x := (Real.exp_pos _).le
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qpos _),
    integral_const_mul]
  simpa [k,window] using nr

private theorem flip (h k : ℝ → ℂ) (hh : Integrable h) (hk : Integrable k) :
    (∫ x, 𝓕 h x * k x) = ∫ t, h t * 𝓕 k t := by
  have eqn := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hh hk
  have symm : (innerₗ ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    exact real_inner_comm a b
  rw [symm] at eqn
  exact eqn

private theorem ordinary_continuous {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

/-- For a bounded L¹ reader, positivity of its ordinary autocorrelation spectrum
and a Gaussian window bound all truncated Fourier energies uniformly. -/
theorem integrable_spectrum_square {f : ℝ → ℂ} (hf : Integrable f) {b : ℝ}
    (bound : ∀ x, ‖f x‖ ≤ b) : Integrable (fun ξ => ‖𝓕 f ξ‖^2) := by
  let H := correlation f f
  let E (ξ : ℝ) := ‖𝓕 f ξ‖^2
  have continuousE : Continuous E := (ordinary_continuous hf).norm.pow 2
  have hH : Integrable H := by
    change Integrable (correlation f f)
    rw [as_convolution]
    exact hf.integrable_convolution _ (reflected_integrable hf)
  have hhat : ∀ ξ, 𝓕 H ξ = (E ξ : ℂ) := by
    intro ξ
    change 𝓕 (correlation f f) ξ = _
    rw [as_convolution, Real.fourier_mul_convolution_eq hf (reflected_integrable hf),
      transform_reflect, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let A := (∫ x, ‖f x‖)*b
  have hA (x : ℝ) : ‖H x‖ ≤ A := by
    calc
      _ ≤ ∫ t, ‖f t * conj (f (t-x))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖f t‖*b := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hf.norm.mul_const b) (Eventually.of_forall fun t => by
          simp only [norm_mul, RCLike.norm_conj]
          exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _))
      _ = _ := integral_mul_const _ _
  have weighted (c : ℝ) (hc : 0 < c) : (∫ ξ, E ξ * window c ξ) ≤ A := by
    let k (x : ℝ) : ℂ := window c x
    obtain ⟨hkw, hkn⟩ := norm_window_hat hc
    have eqn := flip H k hH (window_integrable hc).ofReal
    simp only [hhat, k, ← Complex.ofReal_mul, integral_complex_ofReal] at eqn
    calc
      _ ≤ |∫ ξ, E ξ * window c ξ| := le_abs_self _
      _ = ‖∫ t, H t * 𝓕 k t‖ :=
        (Complex.norm_real _).symm.trans (congrArg norm eqn)
      _ ≤ ∫ x, ‖H x * 𝓕 k x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, A * ‖𝓕 k x‖ := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (hkw.norm.const_mul A) (Eventually.of_forall fun x => by
          change ‖H x * 𝓕 k x‖ ≤ A * ‖𝓕 k x‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _))
      _ = A := by rw [integral_const_mul, hkn, mul_one]
  let cover : AECover (volume : Measure ℝ) atTop (fun R : ℝ => Set.Icc (-R) R) :=
    aecover_Icc tendsto_neg_atTop_atBot tendsto_id
  apply cover.integrable_of_integral_bounded_of_nonneg_ae (A / Real.exp (-Real.pi))
    (fun R => continuousE.integrableOn_Icc) (Eventually.of_forall (fun x => sq_nonneg (‖𝓕 f x‖)))
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  change 0 < R at hR
  let c := (R^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have minW (x : ℝ) (hx : x ∈ Set.Icc (-R) R) : Real.exp (-Real.pi) ≤ window c x := by
    apply Real.exp_monotone
    have h2 : x^2 ≤ R^2 := sq_le_sq' hx.1 hx.2
    have hh := mul_le_mul_of_nonneg_left h2 (mul_nonneg Real.pi_pos.le hc.le)
    have hcR : c*R^2 = 1 := inv_mul_cancel₀ (by positivity)
    rw [mul_assoc Real.pi c (R^2), hcR, mul_one] at hh
    linarith
  apply (le_div_iff₀ (Real.exp_pos _)).2
  rw [← integral_mul_const]
  let maxE := (∫ x, ‖f x‖)^2
  have hmax : ∀ ξ, ‖E ξ‖ ≤ maxE := fun ξ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm _ _) _
  have hprod : Integrable (fun ξ => E ξ * window c ξ) := (window_integrable hc).bdd_mul
    continuousE.aestronglyMeasurable (Eventually.of_forall hmax)
  exact (setIntegral_mono_on (continuousE.integrableOn_Icc.mul_const _) hprod.integrableOn
    measurableSet_Icc (fun x hx => mul_le_mul_of_nonneg_left (minW x hx) (sq_nonneg _))).trans
    ((setIntegral_le_integral hprod (Eventually.of_forall fun x =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).trans (weighted c hc))

theorem parseval_square {f : ℝ → ℂ} (hf : Integrable f) (hfm : Measurable f)
    {b : ℝ} (bound : ∀ x, ‖f x‖ ≤ b) (regular : ∀ᵐ x, ContinuousAt f x) :
    (∫ ξ, ‖𝓕 f ξ‖^2) = ∫ x, ‖f x‖^2 :=
  parseval_square_of_integrable hf hfm bound regular (integrable_spectrum_square hf bound)

theorem integrable_spectrum {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    {b₀ b₁ : ℝ} (bf : ∀ x, ‖f x‖ ≤ b₀) (bg : ∀ x, ‖g x‖ ≤ b₁) :
    Integrable (spectrum f g) := by
  apply ((integrable_spectrum_square hf bf).add (integrable_spectrum_square hg bg)).mono'
    (((ordinary_continuous hf).mul
      (Complex.continuous_conj.comp (ordinary_continuous hg))).aestronglyMeasurable)
  filter_upwards with ξ
  change ‖𝓕 f ξ * conj (𝓕 g ξ)‖ ≤ ‖𝓕 f ξ‖^2 + ‖𝓕 g ξ‖^2
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖𝓕 f ξ‖-‖𝓕 g ξ‖), sq_nonneg ‖𝓕 f ξ‖, sq_nonneg ‖𝓕 g ξ‖]

/-- Slicing with only input-side integrability, boundedness and a.e. continuity.
No Fourier-side estimate is required as an assumption. -/
theorem slice_bounded {f g W : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hgm : Measurable g) {b₀ b₁ : ℝ} (bf : ∀ x, ‖f x‖ ≤ b₀) (bg : ∀ x, ‖g x‖ ≤ b₁)
    (regular : ∀ᵐ x, ContinuousAt g x) (hW : Integrable W) (a₀ a₁ : ℝ) :
    (∫ u, W u * (∫ v, f (v-a₀*u) * conj (g (v-a₁*u)))) =
    ∫ ξ, spectrum f g ξ * (∫ u, W u * phase ((2*Real.pi*(a₁-a₀)*ξ)*u)) :=
  slice hf hg (continuous_correlation hf hgm bg regular) (integrable_spectrum hf hg bf bg) hW a₀ a₁

#print axioms integrable_spectrum_square
#print axioms parseval_square
#print axioms integrable_spectrum
#print axioms slice_bounded
end
end M6.RidgeFourier
