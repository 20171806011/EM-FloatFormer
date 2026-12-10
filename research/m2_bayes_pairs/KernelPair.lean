import Gain
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The phase test is joint: a single physical residual band must pass
both inequalities. Its full source mass contributes to either screened
two-query moment. The residual coordinate is 2e/Δ; its probability
law on [-1,1] is Lebesgue measure divided by two. -/

open Set MeasureTheory
namespace M2PairKernel

theorem label_weight {k amplitude c : ℝ} (hk : 0 ≤ k)
    (ha : 0 ≤ amplitude) (h : |c| ≤ 1) :
    k*(1-amplitude)/4 ≤ k*(1+amplitude*c)/4 := by
  have hc : -1 ≤ c := (abs_le.mp h).1
  have h' := mul_le_mul_of_nonneg_left hc ha
  nlinarith [mul_nonneg hk (show 0 ≤ amplitude+amplitude*c by linarith)]

/-- Three simultaneous candidate symbols fit in the original unsigned rank
interval. Unused mass goes to the fourth (inactive) symbol. -/
theorem three_weights {k c₀ c₁ c₂ : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1)
    (h₀ : c₀ ≤ 1) (h₁ : c₁ ≤ 1) (h₂ : c₂ ≤ 1) :
    k*(1+c₀/4)/4 + k*(1+c₁/4)/4 + k*(1+c₂/4)/4 ≤ 15/16 := by
  nlinarith [mul_nonneg hk (sub_nonneg.mpr h₀), mul_nonneg hk (sub_nonneg.mpr h₁),
    mul_nonneg hk (sub_nonneg.mpr h₂)]

/-- Linearity for actual complex source integrals, including the centered
curvature harmonic when the two input functions already contain it. -/
theorem combine_projection {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q : X → ℂ) (η : ℂ) (hp : Integrable p μ) (hq : Integrable q μ) :
    (∫ x, (p x + η*q x)/2 ∂μ) =
    ((∫ x, p x ∂μ) + η*(∫ x, q x ∂μ))/2 := by
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_add hp (hq.const_mul η), integral_const_mul]

/-- Aggregate the first Gaussian denominator over the actual anchor law. -/
theorem mean_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (c : X → ℂ) (hc : Integrable c μ) (z : ℂ) :
    (∫ s, 1+(z*c s).re ∂μ) = 1+(z*(∫ s, c s ∂μ)).re := by
  have h : Integrable (fun s => z*c s) μ := hc.const_mul _
  have hi : Integrable (fun s => (z*c s).re) μ := h.re
  have hre : (∫ s, (z*c s).re ∂μ) = (∫ s, z*c s ∂μ).re := integral_re h
  rw [integral_add (integrable_const (1:ℝ)) hi, hre, integral_const_mul, integral_const]
  simp

theorem curvature_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (c : X → ℂ) (R : X → ℝ) (z : ℂ)
    (hc : Integrable c μ) (hr : Integrable R μ)
    (hB : Integrable (fun s => ((R s-(∫ j, R j ∂μ) : ℝ):ℂ)*c s) μ) :
    (∫ s, R s*(1+(z*c s).re) ∂μ) =
      (∫ s, R s ∂μ)*(1+(z*(∫ s, c s ∂μ)).re) +
      (z*∫ s, ((R s-(∫ j, R j ∂μ):ℝ):ℂ)*c s ∂μ).re := by
  let m := ∫ s, R s ∂μ
  let B := fun s => ((R s-m : ℝ):ℂ)*c s
  have hZ : Integrable (fun s => z*c s) μ := hc.const_mul _
  have hZB : Integrable (fun s => z*B s) μ := hB.const_mul _
  have h₁ : Integrable (fun s => m*(1+(z*c s).re)) μ :=
    ((integrable_const (1:ℝ)).add hZ.re).const_mul _
  have h₂ : Integrable (fun s => R s-m) μ := hr.sub (integrable_const m)
  have h₃ : Integrable (fun s => m*(1+(z*c s).re)+(R s-m)) μ := h₁.add h₂
  have he (s : X) : R s*(1+(z*c s).re) =
      m*(1+(z*c s).re)+(R s-m)+(z*B s).re := by
    dsimp [B]
    rw [mul_left_comm z]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have him : Integrable (fun s => (z*B s).re) μ := hZB.re
  have hre : (∫ s, (z*B s).re ∂μ) = (∫ s, z*B s ∂μ).re := integral_re hZB
  simp_rw [he]
  rw [integral_add h₃ him, integral_add h₁ h₂, integral_const_mul,
    mean_density μ c hc z, integral_sub hr (integrable_const m), integral_const,
    hre, integral_const_mul]
  simp [m,B]

noncomputable def deficit (d g : ℝ) : ℝ := max (d^2-g^2) 0

/-- Actual signed derivative, including the uniform remainder at its source mean. -/
theorem deficit_from_drop {d anchor g drop err a : ℝ} (hd : 2 ≤ anchor)
    (hs : anchor ≤ d) (ha : 0 ≤ a) (hl : a ≤ drop) (hu : drop ≤ 1)
    (herror : |err| ≤ a/2) (hgain : g = anchor-drop+err) :
    a ≤ deficit d g := by
  have hh := M2BayesGain.favorable_gain hd hs ha hl hu herror hgain
    (le_rfl : (0:ℝ) ≤ 0)
  change a^2 ≤ (if (0:ℝ) ≤ 0 then (deficit d g)^2 else 0) at hh
  rw [ite_eq_left le_rfl] at hh
  have hpos : 0 ≤ deficit d g := le_max_right _ _
  nlinarith [sq_nonneg (a-deficit d g)]

/-- Every e in one label band uses the same two favorable physical
derivatives. This quantifier cannot be recovered from two marginal bounds. -/
theorem both_queries {d anchor a U budget : ℝ} {g drop err : Bool → ℝ}
    (hd : 2 ≤ anchor) (hs : anchor ≤ d) (ha : 0 ≤ a)
    (hdrop : ∀ i, a ≤ drop i ∧ drop i ≤ 1)
    (he : ∀ i, |err i| ≤ a/2) (hg : ∀ i, g i = anchor-drop i+err i)
    (hU : U ≤ budget) :
    U ≤ budget ∧ a ≤ deficit d (g false) ∧ a ≤ deficit d (g true) := by
  exact ⟨hU, deficit_from_drop hd hs ha (hdrop false).1 (hdrop false).2 (he false) (hg false),
    deficit_from_drop hd hs ha (hdrop true).1 (hdrop true).2 (he true) (hg true)⟩

/-- The macro-event A can depend on the query pair. Each point of A has
one actual positive-width residual band contained in the joint event E.
No measurable choice of the winning label as a function of x is needed. -/
theorem common_band_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {E : Set (X × ℝ)} (hE : MeasurableSet E)
    (hfin : (μ.prod volume) E ≠ ⊤) {w : ℝ}
    (hit : ∀ x ∈ A, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ w ≤ b-a ∧
      ∀ e ∈ M2BayesGain.band a b, (x,e) ∈ E) :
    μ.real A * (2*w) ≤ (μ.prod volume).real E := by
  let f := E.indicator (fun _ : X × ℝ => (1:ℝ))
  have hf : Integrable f (μ.prod volume) :=
    (integrable_indicator_iff hE).mpr (integrableOn_const hfin)
  have hpos : ∀ x e, 0 ≤ f (x,e) := fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hcover : ∀ x ∈ A, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ w ≤ b-a ∧
      ∀ e ∈ M2BayesGain.band a b, 1 ≤ f (x,e) := by
    intro x hx
    obtain ⟨a,b,ha,hab,hw,hh⟩ := hit x hx
    exact ⟨a,b,ha,hab,hw,fun e he => by simp [f, hh e he]⟩
  have h := M2BayesGain.source_lower μ f hf hpos hA zero_le_one hcover
  simpa [f, integral_indicator_const _ hE, smul_eq_mul] using h

/-- Integrate a nonnegative quantity only on the all-query bias screen.
The verified joint event is included in this screen. -/
theorem screened_lower {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {E screen : Set X} (hE : MeasurableSet E) (sub : E ⊆ screen)
    (f : X → ℝ) (hf : Integrable (screen.indicator f) μ) (hn : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : ∀ x ∈ E, b ≤ f x) :
    μ.real E * b ≤ ∫ x, screen.indicator f x ∂μ := by
  have hle : E.indicator (fun _ : X => b) ≤ screen.indicator f := by
    intro x
    by_cases h : x ∈ E
    · simpa [h, sub h] using hb x h
    · simpa [h] using (indicator_nonneg (fun x _ => hn x) x : 0 ≤ screen.indicator f x)
  have h := integral_mono ((integrable_const b).indicator hE) hf hle
  simpa [integral_indicator_const _ hE, smul_eq_mul] using h

/-- Both joint statistics use a single probability mass μ(E). -/
theorem common_moments {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {E screen : Set X} (hE : MeasurableSet E) (sub : E ⊆ screen)
    (v w : X → ℝ) (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x)
    {a : ℝ} (ha : 0 ≤ a) (hit : ∀ x ∈ E, a ≤ v x ∧ a ≤ w x)
    (hmin : Integrable (screen.indicator fun x => (min (v x) (w x))^2) μ)
    (hprod : Integrable (screen.indicator fun x => v x*w x) μ) :
    μ.real E * a^2 ≤ ∫ x, screen.indicator (fun x => (min (v x) (w x))^2) x ∂μ ∧
    μ.real E * a^2 ≤ ∫ x, screen.indicator (fun x => v x*w x) x ∂μ := by
  constructor
  · apply screened_lower μ hE sub _ hmin (fun x => sq_nonneg _)
    intro x hx
    exact pow_le_pow_left₀ ha (le_min (hit x hx).1 (hit x hx).2) 2
  · apply screened_lower μ hE sub _ hprod (fun x => mul_nonneg (hv x) (hw x))
    intro x hx
    simpa [pow_two] using mul_le_mul (hit x hx).1 (hit x hx).2 ha (hv x)

#print axioms mean_density
#print axioms curvature_mean
#print axioms combine_projection
#print axioms three_weights
#print axioms label_weight
#print axioms deficit_from_drop
#print axioms both_queries
#print axioms common_band_mass
#print axioms screened_lower
#print axioms common_moments
end M2PairKernel
