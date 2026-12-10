import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bochner risk of the row refinement, first over the fresh sensor
noise and then over the source and the independent protocol seeds. -/
open MeasureTheory Set Filter
namespace M2LiftMeasure

/-- Convert the success-event absolute bound and the Gaussian tilt
bound on the residual into a squared loss bound. -/
theorem success_sq {x e R r η : ℝ} (h : |x| ≤ η * (r + |e|))
    (he : e^2 ≤ 2*R) : x^2 ≤ 2*η^2*(r^2+2*R) := by
  have ht : 0 ≤ η*(r+|e|) := le_trans (abs_nonneg _) h
  have h1 := mul_self_le_mul_self (abs_nonneg _) h
  have h2 : (r+|e|)^2 ≤ 2*(r^2+2*R) := by
    nlinarith [sq_nonneg (r-|e|), sq_abs e]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg η)
  nlinarith [sq_abs x]

theorem clipped_sq {x H : ℝ} (h : |x| ≤ H) : x^2 ≤ H^2 := by
  have := mul_self_le_mul_self (abs_nonneg _) h
  nlinarith [sq_abs x]

section Noise
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- At one source and frozen seed, integrate the actual squared loss.
The bad event is a measurable set of sensor draws; H bounds the
clipped output error. The readout only needs to be AE measurable. -/
theorem noise_risk (f : Ω → ℝ) (bad : Set Ω) (T e R r η H δ : ℝ)
    (hf : AEMeasurable f ν) (hm : MeasurableSet bad) (hp : ν.real bad ≤ δ)
    (hs : ∀ᵐ w ∂ν, w ∉ bad → |f w-T| ≤ η*(r+|e|))
    (hc : ∀ᵐ w ∂ν, |f w-T| ≤ H)
    (he : e^2 ≤ 2*R) :
    (∫ w, (f w-T)^2 ∂ν) ≤ 2*η^2*(r^2+2*R) + H^2*δ := by
  let C := 2*η^2*(r^2+2*R)
  have hR : 0 ≤ R := by nlinarith [sq_nonneg e]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hi : Integrable (fun w => (f w-T)^2) ν :=
    (integrable_const (μ := ν) (H^2)).mono_nonneg
      ((hf.sub aemeasurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) (hc.mono fun _ h => clipped_sq h)
  have hind : Integrable (bad.indicator (fun _ : Ω => H^2)) ν :=
    (integrable_const _).indicator hm
  calc
    (∫ w, (f w-T)^2 ∂ν) ≤ ∫ w, C + bad.indicator (fun _ : Ω => H^2) w ∂ν := by
      apply integral_mono_ae hi ((integrable_const _).add hind)
      filter_upwards [hs,hc] with w good cap
      change (f w-T)^2 ≤ C + bad.indicator (fun _ : Ω => H^2) w
      by_cases hb : w ∈ bad
      · rw [Set.indicator_of_mem hb]; linarith [clipped_sq cap]
      · rw [Set.indicator_of_notMem hb, add_zero]
        exact success_sq (good hb) he
    _ = C + ν.real bad * H^2 := by
      rw [integral_add (integrable_const _) hind, integral_indicator_const _ hm]
      simp
    _ ≤ _ := by dsimp [C]; nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg H)]

end Noise

section Source
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable (P : Measure X) [IsProbabilityMeasure P] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Use the source law times the independent sensor law. Joint
measurability of the readout and a uniform clipping bound establish
product integrability, hence measurability and integrability of the
noise-averaged risk. The source risk R may be large on individual
states; only its integral is constrained. -/
theorem joint_risk (f : X × Ω → ℝ) (T e R : X → ℝ) (bad : X → Set Ω)
    (r η H δ : ℝ) (hf : Measurable f) (hT : Measurable T)
    (hm : ∀ x, MeasurableSet (bad x)) (hp : ∀ x, ν.real (bad x) ≤ δ)
    (hs : ∀ x, ∀ᵐ w ∂ν, w ∉ bad x → |f (x,w)-T x| ≤ η*(r+|e x|))
    (hc : ∀ x w, |f (x,w)-T x| ≤ H)
    (he : ∀ x, (e x)^2 ≤ 2*R x)
    (hR : Integrable R P) (hbudget : (∫ x, R x ∂P) ≤ r^2) :
    (∫ z, (f z - T z.1)^2 ∂(P.prod ν)) ≤ 6*η^2*r^2+H^2*δ := by
  let loss : X × Ω → ℝ := fun z => (f z-T z.1)^2
  have joint : Integrable loss (P.prod ν) :=
    (integrable_const (μ := P.prod ν) (H^2)).mono_nonneg
      ((hf.sub (hT.comp measurable_fst)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall fun z => clipped_sq (hc z.1 z.2))
  have bound (x : X) : (∫ w, loss (x,w) ∂ν) ≤ 2*η^2*(r^2+2*R x)+H^2*δ :=
    noise_risk ν (fun w => f (x,w)) (bad x) (T x) (e x) (R x) r η H δ
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (hm x) (hp x) (hs x) (Eventually.of_forall (hc x)) (he x)
  let base := 2*η^2*r^2+H^2*δ
  let coef := 4*η^2
  have hcoef : 0 ≤ coef := by dsimp [coef]; positivity
  have major (x : X) : (∫ w, loss (x,w) ∂ν) ≤ base+coef*R x := by
    dsimp [base,coef]; linarith only [bound x]
  change (∫ z, loss z ∂(P.prod ν)) ≤ _
  rw [integral_prod _ joint]
  calc
    (∫ x, ∫ w, loss (x,w) ∂ν ∂P) ≤ ∫ x, base+coef*R x ∂P :=
      integral_mono joint.integral_prod_left
        ((integrable_const _).add (hR.const_mul _)) major
    _ = base + coef*(∫ x, R x ∂P) := by
      rw [integral_add (integrable_const _) (hR.const_mul _), integral_const_mul]
      simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hbudget hcoef
      dsimp [coef,base] at *
      linarith only [h]

end Source
#print axioms success_sq
#print axioms clipped_sq
#print axioms noise_risk
#print axioms joint_risk
end M2LiftMeasure
