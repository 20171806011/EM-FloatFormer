module
public import RidgeFourier
public import StepFourier
public import Stage8Kernel
public import FrequencyEnvelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split spatial frequency at |ω|/[2(1+2πD)]. This treats zero slope
difference without a division by d and both signs of temporal frequency. -/
@[expose] public section
namespace M6.SpectralSplit
open MeasureTheory FourierTransform Set RidgeFourier StepFourier Stage8Kernel
noncomputable section

def constant (D S : ℝ) : ℝ :=
  1 + (243 + lowConstant + highConstant)*(4*S) + 32*(1+2*Real.pi*D)*highConstant

private theorem low_nonneg : 0 ≤ lowConstant := by dsimp [lowConstant]; positivity
private theorem high_nonneg : 0 ≤ highConstant := by dsimp [highConstant]; positivity

theorem constant_pos {D S : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) : 0 < constant D S := by
  have := low_nonneg
  have := high_nonneg
  unfold constant
  positivity

private theorem coarse {sp : ℝ → ℂ} (hs : Integrable sp) {F : ℝ → ℂ} {U : ℝ}
    (hu : ∀ ξ, ‖F ξ‖ ≤ U) :
    ‖∫ ξ, sp ξ * F ξ‖ ≤ U * ∫ ξ, ‖sp ξ‖ := by
  calc
    _ ≤ ∫ ξ, ‖sp ξ * F ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, U*‖sp ξ‖ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hs.norm.const_mul U) (Filter.Eventually.of_forall fun ξ => by
        dsimp only
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hu ξ) (norm_nonneg _))
    _ = _ := integral_const_mul _ _

private theorem two_ranges {sp : ℝ → ℂ} (hs : Integrable sp) {F : ℝ → ℂ}
    {U V R : ℝ} (hU : 0 ≤ U) (hu : ∀ ξ, |ξ| < R → ‖F ξ‖ ≤ U) (hv : ∀ ξ, ‖F ξ‖ ≤ V) :
    ‖∫ ξ, sp ξ * F ξ‖ ≤ U*(∫ ξ, ‖sp ξ‖) + V*(∫ ξ in {t : ℝ | R ≤ |t|}, ‖sp ξ‖) := by
  let t := {x : ℝ | R ≤ |x|}
  have ht : MeasurableSet t := measurableSet_le measurable_const continuous_abs.measurable
  calc
    _ ≤ ∫ ξ, ‖sp ξ * F ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, U*‖sp ξ‖ + t.indicator (fun x => V*‖sp x‖) ξ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((hs.norm.const_mul U).add ((hs.norm.const_mul V).indicator ht))
        (Filter.Eventually.of_forall fun ξ => by
          dsimp only
          rw [norm_mul, mul_comm]
          by_cases hx : ξ ∈ t
          · rw [indicator_of_mem hx]
            exact (mul_le_mul_of_nonneg_right (hv ξ) (norm_nonneg _)).trans
              (le_add_of_nonneg_left (mul_nonneg hU (norm_nonneg _)))
          · rw [indicator_of_notMem hx, add_zero]
            exact mul_le_mul_of_nonneg_right (hu ξ (lt_of_not_ge hx)) (norm_nonneg _))
    _ = _ := by
      rw [integral_add (hs.norm.const_mul U) ((hs.norm.const_mul V).indicator ht),
        integral_const_mul, integral_indicator ht, integral_const_mul]

/-- Analytic split for any spectral density obeying the stated mass and tail bounds. -/
theorem of_energy {sp : ℝ → ℂ} (hs : Integrable sp) {J D S d : ℝ}
    (hJ : 1 ≤ J) (hD : 0 ≤ D) (hS : 0 ≤ S) (hd : |d| ≤ D)
    (full : (∫ ξ, ‖sp ξ‖) ≤ 4*S)
    (tail : ∀ R : ℝ, 0 < R → (∫ ξ in {t : ℝ | R ≤ |t|}, ‖sp ξ‖) ≤ 16*J/R)
    (ω : ℝ) : ‖∫ ξ, sp ξ * K ω (2*Real.pi*d*ξ)‖ ≤ constant D S * FrequencyEnvelope.profile J ω := by
  let W := |ω|
  let scale := 1+2*Real.pi*D
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hsHi : 0 ≤ (1+2*Real.pi*D)*highConstant := mul_nonneg hscale.le high_nonneg
  have lo := low_nonneg
  have hi := high_nonneg
  have c₀ : 243*(4*S) ≤ constant D S := by
    unfold constant
    nlinarith [mul_nonneg lo hS, mul_nonneg hi hS, hsHi]
  have c₁ : highConstant*(4*S) ≤ constant D S := by
    unfold constant
    nlinarith [mul_nonneg lo hS, hsHi]
  have c₂ : lowConstant*(4*S) ≤ constant D S := by
    unfold constant
    nlinarith [mul_nonneg hi hS, hsHi]
  have c₃ : 32*scale*highConstant ≤ constant D S := by
    unfold constant scale
    nlinarith [mul_nonneg hi hS, mul_nonneg lo hS]
  by_cases small : |ω| ≤ 1
  · rw [FrequencyEnvelope.profile_low hJ small, mul_one]
    exact (coarse hs (fun ξ => uniform_bound ω (2*Real.pi*d*ξ))).trans
      ((mul_le_mul_of_nonneg_left full (by norm_num : (0:ℝ) ≤ 243)).trans c₀)
  have pos : 0 < W := by dsimp [W]; linarith
  have hω : ω ≠ 0 := abs_pos.mp pos
  have root := Real.sqrt_pos.mpr pos
  have cp := (constant_pos hD hS).le
  by_cases mid : |ω| ≤ J
  · rw [FrequencyEnvelope.profile_mid (lt_of_not_ge small) mid]
    apply (coarse hs (fun ξ => high_frequency ω (2*Real.pi*d*ξ) hω)).trans
    calc
      _ ≤ highConstant / Real.sqrt W * (4*S) :=
        mul_le_mul_of_nonneg_left full (div_nonneg hi root.le)
      _ = (highConstant*(4*S))*(1 / Real.sqrt W) := by ring
      _ ≤ constant D S * (1/Real.sqrt W) := mul_le_mul_of_nonneg_right c₁ (by positivity)
      _ ≤ constant D S * (1/W^2+1/Real.sqrt W) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) cp
  · rw [FrequencyEnvelope.profile_high hJ (lt_of_not_ge mid)]
    let R := W/(2*scale)
    have hR : 0 < R := by dsimp [R]; positivity
    have cut (ξ : ℝ) (hξ : |ξ| < R) : |2*Real.pi*d*ξ| ≤ W/2 := by
      have hξ' := (lt_div_iff₀ (by positivity : 0 < 2*scale)).mp hξ
      calc
        _ = (2*Real.pi*|d|)*|ξ| := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
        _ ≤ (2*Real.pi*D)*|ξ| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (abs_nonneg _)
        _ ≤ W/2 := by dsimp [scale] at hξ'; nlinarith [abs_nonneg ξ]
    have hlow (ξ : ℝ) (hξ : |ξ| < R) : ‖K ω (2*Real.pi*d*ξ)‖ ≤ lowConstant/W^2 :=
      (le_div_iff₀ (sq_pos_of_pos pos)).2 (low_frequency ω _ hω (cut ξ hξ))
    apply (two_ranges hs (div_nonneg lo (sq_nonneg W)) hlow
      (fun ξ => high_frequency ω (2*Real.pi*d*ξ) hω)).trans
    calc
      _ ≤ lowConstant/W^2*(4*S) + highConstant/Real.sqrt W*(16*J/R) :=
        add_le_add (mul_le_mul_of_nonneg_left full (div_nonneg lo (sq_nonneg W)))
          (mul_le_mul_of_nonneg_left (tail R hR) (div_nonneg hi root.le))
      _ = (lowConstant*(4*S))*(1/W^2) + (32*scale*highConstant)*(J/(W*Real.sqrt W)) := by
        dsimp [R]
        field_simp [pos.ne', root.ne', hscale.ne']
        ring
      _ ≤ constant D S * (1/W^2) + constant D S * (J/(W*Real.sqrt W)) :=
        add_le_add (mul_le_mul_of_nonneg_right c₂ (by positivity))
          (mul_le_mul_of_nonneg_right c₃ (div_nonneg (by linarith) (mul_nonneg pos.le root.le)))
      _ = _ := by ring

private theorem energy_dom (f g : ℝ → ℂ) (ξ : ℝ) :
    ‖RidgeFourier.spectrum f g ξ‖ ≤ ‖𝓕 f ξ‖^2 + ‖𝓕 g ξ‖^2 := by
  rw [RidgeFourier.spectrum, norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖𝓕 f ξ‖-‖𝓕 g ξ‖), sq_nonneg ‖𝓕 f ξ‖, sq_nonneg ‖𝓕 g ξ‖]

private theorem window_total (a b S : ℝ) (hS : 0 ≤ S) (sub : Icc a b ⊆ Icc (-S) S)
    (ts : List ℝ) (label : ℕ → ℂ) (bd : ∀ i, ‖label i‖ ≤ 1) :
    (∫ ξ, ‖𝓕 (windowStep a b ts label) ξ‖^2) ≤ 2*S := by
  have normBound := bounded_windowStep a b ts label bd
  rw [parseval_square (integrable_windowStep a b ts label bd) (measurable_windowStep a b ts label)
    normBound (regular_windowStep a b ts label)]
  calc
    _ ≤ ∫ x, (Icc (-S) S).indicator (fun _ => (1:ℝ)) x :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne))
        (Filter.Eventually.of_forall (fun x => by
          by_cases h : x ∈ Icc (-S) S
          · rw [indicator_of_mem h]
            simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (normBound x) 2
          · have hout : x ∉ Icc a b := fun hx => h (sub hx)
            simp [windowStep, hout, h]))
    _ = 2*S := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp [Real.volume_real_Icc_of_le (by linarith : -S ≤ S)]
      ring

/-- Each endpoint may have its own cuts, labels and support interval. -/
theorem window_bound {J : ℕ} (hJ : 0 < J) {D S : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S)
    (a₀ b₀ a₁ b₁ : ℝ) (box₀ : Icc a₀ b₀ ⊆ Icc (-S) S) (box₁ : Icc a₁ b₁ ⊆ Icc (-S) S)
    (t₀ t₁ : List ℝ) (n₀ : t₀.length < J) (n₁ : t₁.length < J)
    (l₀ l₁ : ℕ → ℂ) (bd₀ : ∀ i, ‖l₀ i‖ ≤ 1) (bd₁ : ∀ i, ‖l₁ i‖ ≤ 1)
    (d ω : ℝ) (hd : |d| ≤ D) :
    ‖∫ ξ, spectrum (windowStep a₀ b₀ t₀ l₀) (windowStep a₁ b₁ t₁ l₁) ξ *
      K ω (2*Real.pi*d*ξ)‖ ≤ constant D S * FrequencyEnvelope.profile J ω := by
  let f := windowStep a₀ b₀ t₀ l₀
  let g := windowStep a₁ b₁ t₁ l₁
  have hf := integrable_windowStep a₀ b₀ t₀ l₀ bd₀
  have hg := integrable_windowStep a₁ b₁ t₁ l₁ bd₁
  have bf := bounded_windowStep a₀ b₀ t₀ l₀ bd₀
  have bg := bounded_windowStep a₁ b₁ t₁ l₁ bd₁
  have ef := integrable_spectrum_square hf bf
  have eg := integrable_spectrum_square hg bg
  have mass (μ : Measure ℝ) (ef' : Integrable (fun ξ => ‖𝓕 f ξ‖^2) μ)
      (eg' : Integrable (fun ξ => ‖𝓕 g ξ‖^2) μ) :
      (∫ ξ, ‖spectrum f g ξ‖ ∂μ) ≤ (∫ ξ, ‖𝓕 f ξ‖^2 ∂μ) + ∫ ξ, ‖𝓕 g ξ‖^2 ∂μ := by
    rw [← integral_add ef' eg']
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (ef'.add eg') (Filter.Eventually.of_forall (energy_dom f g))
  apply of_energy (integrable_spectrum hf hg bf bg) (Nat.one_le_cast.mpr hJ) hD hS hd _ _ ω
  · apply (mass _ ef eg).trans
    have e₀ := window_total a₀ b₀ S hS box₀ t₀ l₀ bd₀
    have e₁ := window_total a₁ b₁ S hS box₁ t₁ l₁ bd₁
    change (∫ ξ, ‖𝓕 f ξ‖^2) ≤ _ at e₀
    change (∫ ξ, ‖𝓕 g ξ‖^2) ≤ _ at e₁
    linarith
  · intro R hR
    apply (mass _ ef.integrableOn eg.integrableOn).trans
    have e₀ := window_tail a₀ b₀ t₀ l₀ bd₀ R hR
    have e₁ := window_tail a₁ b₁ t₁ l₁ bd₁ R hR
    have h₀ : (t₀.length : ℝ)+2 ≤ 2*J := by exact_mod_cast (show t₀.length+2 ≤ 2*J by omega)
    have h₁ : (t₁.length : ℝ)+2 ≤ 2*J := by exact_mod_cast (show t₁.length+2 ≤ 2*J by omega)
    apply (add_le_add e₀ e₁).trans
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hR.le

#print axioms constant_pos
#print axioms of_energy
#print axioms window_bound
end
end M6.SpectralSplit
