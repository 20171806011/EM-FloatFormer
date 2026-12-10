import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Phase selection among eight labels and integration over the actual
uniform source residual used to implement their conditional probabilities. -/
open Set MeasureTheory
namespace M2BayesGain

theorem signed_component (z : ℂ) :
    ∃ phase : ℂ, (phase = 1 ∨ phase = -1 ∨ phase = Complex.I ∨ phase = -Complex.I) ∧
      ‖z‖ / 2 ≤ (phase*z).re := by
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  by_cases hr : |z.im| ≤ |z.re|
  · have h : ‖z‖/2 ≤ |z.re| := by linarith
    by_cases hp : 0 ≤ z.re
    · exact ⟨1, Or.inl rfl, by simpa [abs_of_nonneg hp] using h⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by simpa [abs_of_neg (lt_of_not_ge hp)] using h⟩
  · have h : ‖z‖/2 ≤ |z.im| := by linarith [lt_of_not_ge hr]
    by_cases hp : 0 ≤ z.im
    · exact ⟨-Complex.I, Or.inr (Or.inr (Or.inr rfl)), by simpa [Complex.mul_re, abs_of_nonneg hp] using h⟩
    · exact ⟨Complex.I, Or.inr (Or.inr (Or.inl rfl)), by simpa [Complex.mul_re, abs_of_neg (lt_of_not_ge hp)] using h⟩

/-- The same favorable sign works after multiplying by the true sensor phase. -/
theorem eight_labels (P Q χ : ℂ) (a : ℝ) (hχ : ‖χ‖ = 1)
    (h : a ≤ max ‖P‖ ‖Q‖) :
    ∃ A phase : ℂ, (A=P ∨ A=Q) ∧
      (phase=1 ∨ phase= -1 ∨ phase=Complex.I ∨ phase= -Complex.I) ∧
      a/2 ≤ (phase*(A*χ)).re := by
  obtain ⟨A, ha, hA⟩ : ∃ A : ℂ, (A=P ∨ A=Q) ∧ a ≤ ‖A‖ := by
    rcases le_total ‖P‖ ‖Q‖ with o | o
    · exact ⟨Q, Or.inr rfl, (max_eq_right o ▸ h)⟩
    · exact ⟨P, Or.inl rfl, (max_eq_left o ▸ h)⟩
  obtain ⟨phase, hp, he⟩ := signed_component (A*χ)
  rw [norm_mul, hχ, mul_one] at he
  exact ⟨A, phase, ha, hp, by linarith⟩

noncomputable def screened (d gain biasSq u : ℝ) : ℝ :=
  if biasSq ≤ u then (max (d^2-gain^2) 0)^2 else 0

theorem favorable_gain {d d₀ gain decrement error a biasSq u : ℝ}
    (hd : 2 ≤ d₀) (hanchor : d₀ ≤ d) (ha : 0 ≤ a) (hlower : a ≤ decrement)
    (hupper : decrement ≤ 1) (he : |error| ≤ a/2)
    (hg : gain=d₀-decrement+error) (hs : biasSq ≤ u) :
    a^2 ≤ screened d gain biasSq u := by
  obtain ⟨hm,hp⟩ := abs_le.mp he
  have hg₀ : 0 ≤ gain := by linarith
  have hl : a/2 ≤ d-gain := by linarith
  have hd' : 2 ≤ d+gain := by linarith
  have hdiff : a ≤ d^2-gain^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ d+gain by linarith),
      mul_nonneg ha (sub_nonneg.mpr hd')]
  unfold screened
  rw [ite_eq_left hs, max_eq_left (ha.trans hdiff)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hdiff) (show 0 ≤ (d^2-gain^2)+a by linarith)]

/-- Exact threshold of the original four-phase test, including the tangent
and residual constants and an explicit allowance for the smaller terms. -/
theorem bias_budget {b scale Δ curv remainder : ℝ}
    (hx : |b| ≤ Δ/2 + curv + remainder)
    (hΔ : Δ = scale/4) (hc : curv = scale/16) (herr : remainder ≤ 5*scale/16) :
    b^2 ≤ scale^2/4 := by
  have h : |b| ≤ scale/2 := by linarith
  nlinarith [sq_abs b, mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ scale/2+|b| by linarith [abs_nonneg b])]

theorem pair_budget {b₁ b₂ scale : ℝ}
    (h₁ : b₁^2 ≤ scale^2/4) (h₂ : b₂^2 ≤ scale^2/4) :
    b₁^2+b₂^2 ≤ scale^2/2 := by linarith

def band (a b : ℝ) : Set ℝ := Ioc (-b) (-a) ∪ Ioc a b

theorem band_measurable (a b : ℝ) : MeasurableSet (band a b) :=
  measurableSet_Ioc.union measurableSet_Ioc

theorem band_disjoint {a b : ℝ} (ha : 0 ≤ a) : Disjoint (Ioc (-b) (-a)) (Ioc a b) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  linarith [hx.2,hx'.1]

theorem band_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (band a b) = 2*(b-a) := by
  rw [band, measureReal_union (band_disjoint ha) measurableSet_Ioc
    (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioc]),
    Real.volume_real_Ioc_of_le (neg_le_neg hab), Real.volume_real_Ioc_of_le hab]
  ring

theorem band_first_moment {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in band a b, x = 0 := by
  have hi (x y : ℝ) (hxy : x ≤ y) : IntegrableOn (fun z : ℝ => z) (Ioc x y) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp (continuous_id.intervalIntegrable x y)
  rw [band, setIntegral_union (band_disjoint ha) measurableSet_Ioc
    (hi _ _ (neg_le_neg hab)) (hi _ _ hab),
    ← intervalIntegral.integral_of_le (neg_le_neg hab), ← intervalIntegral.integral_of_le hab,
    integral_id, integral_id]
  ring

/-- Generic real noise-free source integral. f includes the actual small-bias
indicator, and is extended by zero beyond the physical residual interval.
The law of the normalized signed residual is Lebesgue / 2 on [-1,1]. -/
theorem band_lower_integral (f : ℝ → ℝ) (hi : Integrable f volume)
    {a b lower : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hn : ∀ x, 0 ≤ f x) (hf : ∀ x ∈ band a b, lower ≤ f x) :
    2*(b-a)*lower ≤ ∫ x, f x := by
  let E := band a b
  have hE : MeasurableSet E := band_measurable a b
  have hfin : volume E ≠ ⊤ := by
    exact measure_ne_top_of_subset (show E ⊆ Icc (-b) b from by
      intro x hx; rcases hx with h|h <;> constructor <;> linarith [h.1,h.2]) measure_Icc_lt_top.ne
  have hleft : Integrable (E.indicator (fun _ => lower)) volume :=
    (integrable_indicator_iff hE).mpr (integrableOn_const (C := lower) hfin)
  have hr (x : ℝ) : E.indicator (fun _ => lower) x ≤ f x := by
    by_cases hx : x ∈ E
    · simpa only [indicator_of_mem hx] using hf x hx
    · simpa only [indicator_of_notMem hx] using hn x
  have h := integral_mono hleft hi hr
  rw [integral_indicator_const lower hE, smul_eq_mul] at h
  simpa [E, band_mass ha hab] using h

/-- Each pair of macroscopic source coordinates may use a different winning
label. The witnesses need not be selected measurably in this lower bound. -/
theorem source_lower {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X × ℝ → ℝ) (hf : Integrable f (μ.prod volume))
    (hn : ∀ x e, 0 ≤ f (x,e)) {A : Set X} (hA : MeasurableSet A)
    {w ell : ℝ} (hell : 0 ≤ ell)
    (cover : ∀ x ∈ A, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ w ≤ b-a ∧
      ∀ e ∈ band a b, ell ≤ f (x,e)) :
    μ.real A * (2*w*ell) ≤ ∫ p, f p ∂μ.prod volume := by
  rw [integral_prod f hf]
  have hle : A.indicator (fun _ => 2*w*ell) ≤ᵐ[μ] (fun x => ∫ e, f (x,e)) := by
    filter_upwards [hf.prod_right_ae] with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_mem h]
      obtain ⟨a,b,ha,hab,hw,hb⟩ := cover x h
      refine le_trans ?_ (band_lower_integral _ hx ha hab (hn x) hb)
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) hell]
    · rw [indicator_of_notMem h]
      exact integral_nonneg (hn x)
  have bound := integral_mono_ae ((integrable_const (2*w*ell)).indicator hA)
    hf.integral_prod_left hle
  rw [integral_indicator_const _ hA, smul_eq_mul] at bound
  exact bound

#print axioms bias_budget
#print axioms pair_budget
#print axioms signed_component
#print axioms eight_labels
#print axioms favorable_gain
#print axioms band_mass
#print axioms band_measurable
#print axioms band_disjoint
#print axioms band_first_moment
#print axioms band_lower_integral
#print axioms source_lower
end M2BayesGain
