module
public import GaussianBins
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith

/-! Translation energy of bounded, constant-output steps on the real line.
Repeated thresholds are allowed. Both tails of the step function may be nonzero. -/
public section
namespace M6.StepFourier
open MeasureTheory FourierTransform Set
open scoped ComplexInnerProductSpace
noncomputable section

private def cover (d : ℝ) : List ℝ → ℝ → ℝ
  | [] => fun _ => 0
  | t :: ts => fun x => (Icc (t-d) (t+d)).indicator (fun _ => (1:ℝ)) x + cover d ts x

private theorem cover_nonneg (d : ℝ) (ts : List ℝ) (x : ℝ) : 0 ≤ cover d ts x := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) ih

private theorem one_le_cover (d : ℝ) (ts : List ℝ) (x : ℝ) (hx : x ∈ GaussianBins.bands d ts) :
    1 ≤ cover d ts x := by
  induction ts with
  | nil => exact hx.elim
  | cons t ts ih =>
    change 1 ≤ (Icc (t-d) (t+d)).indicator _ x + cover d ts x
    rcases hx with first | later
    · rw [Set.indicator_of_mem first]
      linarith [cover_nonneg d ts x]
    · exact (ih later).trans (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ => zero_le_one) x))

private theorem cover_integrable (d : ℝ) (ts : List ℝ) : Integrable (cover d ts) := by
  induction ts with
  | nil => exact integrable_zero _ _ _
  | cons t ts ih =>
    exact ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (measure_Icc_lt_top.ne))).add ih

private theorem integral_cover (d : ℝ) (hd : 0 ≤ d) (ts : List ℝ) :
    (∫ x, cover d ts x) = ts.length * (2*d) := by
  induction ts with
  | nil => simp [cover]
  | cons t ts ih =>
    simp only [cover]
    rw [integral_add ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (measure_Icc_lt_top.ne))) (cover_integrable d ts),
      integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith), ih]
    push_cast [List.length_cons]
    simp only [smul_eq_mul, mul_one]
    ring

def increment (f : ℝ → ℂ) (h x : ℝ) : ℂ := f (x+h) - f x

/-- Each jump can affect only a band of width 2|h|, and each squared difference
is at most four. This estimate includes the two unbounded terminal cells. -/
theorem translation_energy (ts : List ℝ) (out : Fin (ts.length+1) → ℂ)
    (bounded : ∀ i, ‖out i‖ ≤ 1) (h : ℝ) :
    (∫ x, ‖increment (fun y => out (GaussianBins.bin ts y)) h x‖^2) ≤ 8*ts.length*|h| := by
  calc
    _ ≤ ∫ x, 4 * cover |h| ts x := by
      apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        ((cover_integrable |h| ts).const_mul 4)
      apply ae_of_all
      intro x
      by_cases hx : x ∈ GaussianBins.bands |h| ts
      · have hs := one_le_cover |h| ts x hx
        have hb := (norm_sub_le (out (GaussianBins.bin ts (x+h))) (out (GaussianBins.bin ts x))).trans
          (add_le_add (bounded _) (bounded _))
        dsimp only [increment]
        nlinarith [norm_nonneg (out (GaussianBins.bin ts (x+h)) - out (GaussianBins.bin ts x))]
      · have eq := GaussianBins.bin_eq_off_bands ts (x := x) (y := x+h) (by simp) hx
        simp only [increment, ← eq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (by norm_num) (cover_nonneg _ _ _)
    _ = _ := by rw [integral_const_mul, integral_cover _ (abs_nonneg _)]; ring

private theorem norm_sq_toLp {f : ℝ → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖^2 = ∫ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K]

/-- Plancherel transfers the same budget to the Fourier transform of the actual
translated difference, in the L² normalization used by Mathlib. -/
theorem fourier_increment_energy (ts : List ℝ) (out : Fin (ts.length+1) → ℂ)
    (bounded : ∀ i, ‖out i‖ ≤ 1) (h : ℝ)
    (hf : MemLp (increment (fun y => out (GaussianBins.bin ts y)) h) 2) :
    ‖𝓕 (hf.toLp _)‖^2 ≤ 8*ts.length*|h| := by
  rw [Lp.norm_fourier_eq, norm_sq_toLp]
  exact translation_energy ts out bounded h

abbrev Two := Lp ℂ 2 (volume : Measure ℝ)

private def phase (h ξ : ℝ) : ℂ := (Real.fourierChar (h*ξ) : ℂ)

private theorem phase_top (h : ℝ) : MemLp (phase h) ⊤ := by
  apply memLp_top_of_bound (C := 1)
  · have hc : Continuous (phase h) := by unfold phase; fun_prop
    exact hc.aestronglyMeasurable
  · exact ae_of_all _ fun x => (Circle.norm_coe _).le

private def phaseOp (h : ℝ) : Two →L[ℂ] Two :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 ((phase_top h).toLp _)

private theorem phaseOp_ae (h : ℝ) (f : Two) :
    (phaseOp h f : ℝ → ℂ) =ᵐ[volume] fun x => phase h x * f x := by
  have h₁ := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) ((phase_top h).toLp _) f
  filter_upwards [h₁, (phase_top h).coeFn_toLp] with x hx he
  simpa only [he, ContinuousLinearMap.mul_apply'] using hx

def shift (h : ℝ) : Two →+ Two :=
  Lp.compMeasurePreserving (fun x : ℝ => x+h) (measurePreserving_add_right volume h)

private theorem shift_schwartz (h : ℝ) (f : SchwartzMap ℝ ℂ) :
    shift h (f.toLp 2) = (SchwartzMap.compSubConstCLM ℂ (-h) f).toLp 2 := by
  apply Lp.ext
  have mp := measurePreserving_add_right (volume : Measure ℝ) h
  filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2) mp,
    mp.quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2),
    (SchwartzMap.compSubConstCLM ℂ (-h) f).coeFn_toLp 2] with x a b c
  simpa only [shift, Function.comp_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add] using
    a.trans (b.trans (by simpa only [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add] using c.symm))

private theorem covariance (h : ℝ) (f : Two) : 𝓕 (shift h f) = phaseOp h (𝓕 f) := by
  apply DenseRange.induction_on (p := fun g : Two => 𝓕 (shift h g) = phaseOp h (𝓕 g))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp
      (Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume h)).continuous)
      ((phaseOp h).continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
  · intro g
    change 𝓕 (shift h (g.toLp 2)) = phaseOp h (𝓕 (g.toLp 2))
    rw [shift_schwartz, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [(𝓕 (SchwartzMap.compSubConstCLM ℂ (-h) g)).coeFn_toLp 2,
      phaseOp_ae h ((𝓕 g).toLp 2), (𝓕 g).coeFn_toLp 2] with x a b c
    rw [a, b, c]
    have eq := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
      (innerₗ ℝ) (g : ℝ → ℂ) h) x
    simpa only [SchwartzMap.fourier_coe, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add,
      phase, Circle.smul_def, smul_eq_mul, real_inner_comm h] using eq

/-- Modulation identity for the L² Fourier transform of a translated difference. -/
theorem fourier_increment_ae (h : ℝ) (f : Two) :
    (𝓕 (shift h f - f) : ℝ → ℂ) =ᵐ[volume]
      fun ξ => ((Real.fourierChar (h*ξ) : ℂ) - 1) * (𝓕 f) ξ := by
  rw [fourier_sub, covariance]
  filter_upwards [Lp.coeFn_sub (phaseOp h (𝓕 f)) (𝓕 f), phaseOp_ae h (𝓕 f)] with x a b
  simp only [Pi.sub_apply, b, phase] at a
  rw [a]
  ring

/-- One Fourier shell. The upper endpoint is excluded so that dyadic shells partition a tail. -/
def shell (B : ℝ) : Set ℝ := {ξ | B ≤ |ξ| ∧ |ξ| < 2*B}

private theorem shell_measurable (B : ℝ) : MeasurableSet (shell B) :=
  (measurableSet_le measurable_const measurable_abs).inter (measurableSet_lt measurable_abs measurable_const)

private theorem shell_multiplier {B ξ : ℝ} (hB : 0 < B) (hξ : ξ ∈ shell B) :
    1 ≤ ‖(Real.fourierChar ((4*B)⁻¹ * ξ) : ℂ) - 1‖ := by
  obtain ⟨hl, hu⟩ := hξ
  let θ := 2*Real.pi*((4*B)⁻¹*ξ)
  have angle : |θ| = Real.pi * (|ξ| / B) / 2 := by
    simp only [θ, abs_mul, abs_inv, abs_of_pos hB, abs_of_pos Real.pi_pos, abs_ofNat]
    field_simp
    <;> ring
  have lo : 1 ≤ |ξ|/B := (one_le_div hB).mpr hl
  have hi : |ξ|/B < 2 := (div_lt_iff₀ hB).mpr hu
  have hc : Real.cos θ ≤ 0 := by
    rw [← Real.cos_abs, angle]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]
  have hr : (Real.fourierChar ((4*B)⁻¹*ξ) : ℂ).re ≤ 0 := by
    simpa only [Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, θ] using hc
  have bound := Complex.abs_re_le_norm ((Real.fourierChar ((4*B)⁻¹*ξ) : ℂ)-1)
  rw [Complex.sub_re, Complex.one_re, abs_of_nonpos (by linarith)] at bound
  linarith

private theorem lp_norm_sq (f : Two) : ‖f‖^2 = ∫ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), L2.inner_def, ← integral_complex_ofReal]
  simp only [inner_self_eq_norm_sq_to_K]

/-- A single physical shift by a quarter wavelength controls the entire dyadic shell. -/
theorem shell_energy (f : Two) (B : ℝ) (hB : 0 < B) :
    (∫ ξ in shell B, ‖(𝓕 f) ξ‖^2) ≤ ‖shift (4*B)⁻¹ f - f‖^2 := by
  let h := (4*B)⁻¹
  let g := shift h f - f
  have fi := (Lp.memLp (𝓕 f)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have gi := (Lp.memLp (𝓕 g)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  calc
    _ ≤ ∫ ξ in shell B, ‖(𝓕 g) ξ‖^2 := by
      apply setIntegral_mono_on_ae fi.integrableOn gi.integrableOn (shell_measurable _)
      filter_upwards [fourier_increment_ae h f] with ξ eq
      intro hξ
      change (𝓕 g) ξ = _ at eq
      rw [eq, norm_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) (shell_multiplier hB hξ)) 2
    _ ≤ ∫ ξ, ‖(𝓕 g) ξ‖^2 := setIntegral_le_integral gi (ae_of_all _ fun _ => sq_nonneg _)
    _ = _ := by rw [← lp_norm_sq, Lp.norm_fourier_eq]

#print axioms translation_energy
#print axioms fourier_increment_energy
#print axioms fourier_increment_ae
#print axioms shell_energy
end
end M6.StepFourier
