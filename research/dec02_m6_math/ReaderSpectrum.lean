import ProjectedSource
import GaussianRisk
import RidgeFourier
import StepFourier

/-! Physical characteristic function of the projected source. Both factors in
the correlation are ordinary Fourier transforms of finite, windowed ADCs. -/
namespace M6.ReaderSpectrum
open MeasureTheory Set Complex GaussianRisk ProjectedSource RidgeFourier
open scoped ComplexConjugate FourierTransform ENNReal
noncomputable section

private theorem rank_shift (ts : List ℝ) (h x : ℝ) :
    GaussianBins.rank (ts.map (fun c => c-h)) x = GaussianBins.rank ts (x+h) := by
  induction ts with
  | nil => rfl
  | cons c ts ih => simp only [List.map_cons, GaussianBins.rank, sub_le_iff_le_add, ih]

theorem shifted_step {J : ℕ} {g : ℝ → ℝ} (s : Step J g) (h : ℝ) :
    Step J (fun x => g (x+h)) := by
  obtain ⟨ts,short,l,ok⟩ := s
  exact ⟨ts.map (fun c => c-h),by simpa using short,l,fun x => (ok _).trans (by rw [rank_shift])⟩

def axis (B ω : ℝ) (ts : List ℝ) (l : ℕ → ℝ) :=
  StepFourier.windowStep (-B) B ts (fun i => phase (-ω*l i))

def weight (ω : ℝ) : ℝ → ℂ := (Ioc (-1:ℝ) 2).indicator
  (fun u => (Stage8Kernel.window u : ℂ)*phase (ω*(u+Real.exp u)))

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, ofReal_add, add_mul, Complex.exp_add]

private theorem conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]

private theorem weight_integrable (ω : ℝ) : Integrable (weight ω) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  have hc : Continuous (fun u : ℝ => (Stage8Kernel.window u : ℂ) * phase (ω*(u+Real.exp u))) := by
    unfold phase
    exact (Complex.continuous_ofReal.comp Stage8Kernel.window_cont).mul (by fun_prop)
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem integrate_weight (ω η : ℝ) :
    (∫ u, weight ω u * phase (η*u)) = Stage8Kernel.K ω η := by
  rw [show (fun u => weight ω u * phase (η*u)) = (Ioc (-1:ℝ) 2).indicator
      (fun u => (Stage8Kernel.window u : ℂ) * phase (ω*(u+Real.exp u)+η*u)) by
    funext u
    by_cases hu : u ∈ Ioc (-1:ℝ) 2 <;> simp [weight,hu,phase_add,mul_assoc]]
  rw [integral_indicator measurableSet_Ioc]
  exact (intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 2)).symm

/-- Choose an outer second-reader window large enough for every x in the
first window and every u in the integration range [-1,2]. -/
theorem spectrum_identity (B S d ω : ℝ) (hs : B+2*|d| ≤ S)
    (ts₀ ts₁ : List ℝ) (l₀ l₁ : ℕ → ℝ) :
    let f := fun x => l₀ (GaussianBins.rank ts₀ x)
    let g := fun x => l₁ (GaussianBins.rank ts₁ x)
    SmallBallFourier.characteristic (planeLaw B) (gap d f g) ω =
      ∫ ξ, RidgeFourier.spectrum (axis B ω ts₀ l₀) (axis S ω ts₁ l₁) ξ * Stage8Kernel.K ω (-2*Real.pi*d*ξ) := by
  intro f g
  let F := axis B ω ts₀ l₀
  let G := axis S ω ts₁ l₁
  have hf : Measurable f := (measurable_of_countable l₀).comp (GaussianBins.measurable_rank ts₀)
  have hg : Measurable g := (measurable_of_countable l₁).comp (GaussianBins.measurable_rank ts₁)
  let Q := fun p => SmallBallFourier.wave ω (gap d f g p)
  have hint : Integrable Q (planeLaw B) := (integrable_const (1:ℝ)).mono'
    (by unfold Q SmallBallFourier.wave; have := measurable_gap hf hg d; fun_prop)
    (Filter.Eventually.of_forall (fun p => (SmallBallFourier.norm_wave ..).le))
  have phys (u : ℝ) (hu : u ∈ Ioc (-1:ℝ) 2) :
      (Stage8Kernel.window u : ℂ) * (∫ x in Icc (-B) B, Q (x,u)) =
      weight ω u * (∫ x, F (x-0*u) * conj (G (x-(-d)*u))) := by
    have inner : (fun x => F (x-0*u) * conj (G (x-(-d)*u))) =
        (Icc (-B) B).indicator (fun x => phase (-ω*f x) * phase (ω*g (x+d*u))) := by
      funext x
      by_cases hx : x ∈ Icc (-B) B
      · have ha : |x| ≤ B := abs_le.mpr hx
        have hu' : |u| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1],hu.2⟩
        have sum : |x+d*u| ≤ S := (abs_add_le _ _).trans (by
          rw [abs_mul]
          nlinarith [mul_le_mul_of_nonneg_left hu' (abs_nonneg d)])
        have hy : x+d*u ∈ Icc (-S) S := abs_le.mp sum
        simp [F,G,axis,StepFourier.windowStep,hx,hy,f,g,conj_phase]
      · simp [F,axis,StepFourier.windowStep,hx]
    rw [inner, integral_indicator measurableSet_Icc, weight, indicator_of_mem hu]
    rw [mul_assoc, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    change _ * phase (ω*(u+Real.exp u-f x+g (x+d*u))) = _
    rw [show ω*(u+Real.exp u-f x+g (x+d*u)) =
        ω*(u+Real.exp u)+(-ω*f x+ω*g (x+d*u)) by ring, phase_add, phase_add]
  have idPhysical : SmallBallFourier.characteristic (planeLaw B) (gap d f g) ω =
      ∫ u, weight ω u * (∫ x, F (x-0*u) * conj (G (x-(-d)*u))) := by
    change (∫ p, Q p ∂(volume.restrict (Icc (-B) B)).prod wlaw) = _
    rw [integral_prod_symm Q hint]
    unfold wlaw
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun u => ENNReal.ofReal (Stage8Kernel.window u)) from
        ENNReal.measurable_ofReal.comp Stage8Kernel.window_cont.measurable)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    by_cases hu : u ∈ Ioc (-1:ℝ) 2
    · rw [indicator_of_mem hu, ENNReal.toReal_ofReal (Stage8Kernel.window_nonneg u), Complex.real_smul]
      exact phys u hu
    · simp [weight,hu]
  have hFi : Integrable F := StepFourier.integrable_windowStep _ _ _ _ (fun _ => (norm_phase _).le)
  have hGi : Integrable G := StepFourier.integrable_windowStep _ _ _ _ (fun _ => (norm_phase _).le)
  have hGm : Measurable G := StepFourier.measurable_windowStep ..
  have hFb : ∀ x, ‖F x‖ ≤ 1 := StepFourier.bounded_windowStep _ _ _ _ (fun _ => (norm_phase _).le)
  have hGb : ∀ x, ‖G x‖ ≤ 1 := StepFourier.bounded_windowStep _ _ _ _ (fun _ => (norm_phase _).le)
  have hGr : ∀ᵐ x, ContinuousAt G x := StepFourier.regular_windowStep ..
  rw [idPhysical, slice_bounded hFi hGi hGm hFb hGb hGr (weight_integrable ω) 0 (-d)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ξ
  rw [integrate_weight]
  dsimp only [F, G]
  congr 2
  ring

#print axioms shifted_step
#print axioms spectrum_identity
end
end M6.ReaderSpectrum

