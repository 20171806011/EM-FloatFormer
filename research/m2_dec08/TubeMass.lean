import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three-dimensional mass of a sheared tube. All integrals are taken
against Lebesgue measure or an explicitly weighted Lebesgue measure. -/
namespace M2TubeMass
open MeasureTheory Set
open scoped ENNReal

abbrev State := ℝ × ℝ × ℝ

noncomputable def lebesgue3 : Measure State :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))

/-- Coordinates are (s, v, z). The function center includes the z intercept. -/
def tube (lo hi v₀ w : ℝ) (center : ℝ → ℝ) : Set State :=
  {p | p.1 ∈ Icc lo hi ∧ p.2.1 ∈ Icc (v₀-w) (v₀+w) ∧
    (center p.1 - w ≤ p.2.2 ∧ p.2.2 ≤ center p.1 + w)}

theorem measurable_tube (lo hi v₀ w : ℝ) {center : ℝ → ℝ} (hc : Measurable center) :
    MeasurableSet (tube lo hi v₀ w center) := by
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)).inter
    ((measurableSet_le ((hc.comp measurable_fst).sub_const _) (measurable_snd.comp measurable_snd)).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) ((hc.comp measurable_fst).add_const _))))

theorem slice_volume (lo hi v₀ w : ℝ) (center : ℝ → ℝ) (s : ℝ) :
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Prod.mk s ⁻¹' tube lo hi v₀ w center) =
    (Icc lo hi).indicator (fun _ => (ENNReal.ofReal (2*w))^2) s := by
  by_cases h : s ∈ Icc lo hi
  · have sec : Prod.mk s ⁻¹' tube lo hi v₀ w center =
        Icc (v₀-w) (v₀+w) ×ˢ Icc (center s-w) (center s+w) := by
      ext x
      change ((s ∈ Icc lo hi) ∧ _ ∧ _) ↔ _ ∧ _
      exact ⟨fun h' => h'.2, fun h' => ⟨h,h'⟩⟩
    rw [sec, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, indicator_of_mem h]
    ring_nf
  · have sec : Prod.mk s ⁻¹' tube lo hi v₀ w center = ∅ := by
      ext x
      change ((s ∈ Icc lo hi) ∧ _ ∧ _) ↔ False
      exact ⟨fun h' => h h'.1, False.elim⟩
    rw [sec, measure_empty, indicator_of_notMem h]

theorem volume_formula (lo hi v₀ w : ℝ) {center : ℝ → ℝ} (hc : Measurable center) :
    lebesgue3 (tube lo hi v₀ w center) =
      (ENNReal.ofReal (2*w))^2 * ENNReal.ofReal (hi-lo) := by
  unfold lebesgue3
  rw [Measure.prod_apply (measurable_tube lo hi v₀ w hc)]
  simp_rw [slice_volume]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]

theorem volume_real (lo hi v₀ w : ℝ) {center : ℝ → ℝ} (hc : Measurable center)
    (hlen : lo ≤ hi) (hw : 0 ≤ w) :
    (lebesgue3 (tube lo hi v₀ w center)).toReal = 4*(hi-lo)*w^2 := by
  rw [volume_formula lo hi v₀ w hc, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*w),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlen)]
  ring

/-- The lower and upper densities only need to hold inside the tube. -/
theorem prior_mass (lo hi v₀ w : ℝ) {center : ℝ → ℝ} (hc : Measurable center)
    (density : State → ℝ≥0∞) (lower upper : ℝ≥0∞)
    (hb : ∀ p ∈ tube lo hi v₀ w center, lower ≤ density p ∧ density p ≤ upper) :
    let vol := (ENNReal.ofReal (2*w))^2 * ENNReal.ofReal (hi-lo)
    lower * vol ≤ (lebesgue3.withDensity density) (tube lo hi v₀ w center) ∧
      (lebesgue3.withDensity density) (tube lo hi v₀ w center) ≤ upper * vol := by
  let T := tube lo hi v₀ w center
  have ht : MeasurableSet T := measurable_tube lo hi v₀ w hc
  have small : (∫⁻ _ in T, lower ∂lebesgue3) ≤ ∫⁻ p in T, density p ∂lebesgue3 :=
    setLIntegral_mono' ht (fun p hp => (hb p hp).1)
  have large : (∫⁻ p in T, density p ∂lebesgue3) ≤ ∫⁻ _ in T, upper ∂lebesgue3 :=
    setLIntegral_mono' ht (fun p hp => (hb p hp).2)
  dsimp only
  rw [← volume_formula lo hi v₀ w hc, withDensity_apply _ ht]
  rw [setLIntegral_const] at small large
  exact ⟨small,large⟩

/-- Open transverse slices, as used in the geometric counterexample. -/
def openTube (lo hi v₀ w : ℝ) (center : ℝ → ℝ) : Set State :=
  {p | p.1 ∈ Icc lo hi ∧ p.2.1 ∈ Ioo (v₀-w) (v₀+w) ∧
    (center p.1 - w < p.2.2 ∧ p.2.2 < center p.1 + w)}

theorem measurable_openTube (lo hi v₀ w : ℝ) {center : ℝ → ℝ} (hc : Measurable center) :
    MeasurableSet (openTube lo hi v₀ w center) := by
  exact (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_Ioo.preimage (measurable_fst.comp measurable_snd)).inter
    ((measurableSet_lt ((hc.comp measurable_fst).sub_const _) (measurable_snd.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) ((hc.comp measurable_fst).add_const _))))

theorem open_slice_volume (lo hi v₀ w : ℝ) (center : ℝ → ℝ) (s : ℝ) :
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (Prod.mk s ⁻¹' openTube lo hi v₀ w center) =
    (Icc lo hi).indicator (fun _ => (ENNReal.ofReal (2*w))^2) s := by
  by_cases h : s ∈ Icc lo hi
  · have sec : Prod.mk s ⁻¹' openTube lo hi v₀ w center =
        Ioo (v₀-w) (v₀+w) ×ˢ Ioo (center s-w) (center s+w) := by
      ext x
      change ((s ∈ Icc lo hi) ∧ _ ∧ _) ↔ _ ∧ _
      exact ⟨fun h' => h'.2, fun h' => ⟨h,h'⟩⟩
    rw [sec, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, indicator_of_mem h]
    ring_nf
  · have sec : Prod.mk s ⁻¹' openTube lo hi v₀ w center = ∅ := by
      ext x
      change ((s ∈ Icc lo hi) ∧ _ ∧ _) ↔ False
      exact ⟨fun h' => h h'.1, False.elim⟩
    rw [sec, measure_empty, indicator_of_notMem h]

theorem open_volume_formula (lo hi v₀ w : ℝ) {center : ℝ → ℝ} (hc : Measurable center) :
    lebesgue3 (openTube lo hi v₀ w center) =
      (ENNReal.ofReal (2*w))^2 * ENNReal.ofReal (hi-lo) := by
  unfold lebesgue3
  rw [Measure.prod_apply (measurable_openTube lo hi v₀ w hc)]
  simp_rw [open_slice_volume]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]

theorem open_prior_mass (lo hi v₀ w : ℝ) {center : ℝ → ℝ} (hc : Measurable center)
    (density : State → ℝ≥0∞) (lower upper : ℝ≥0∞)
    (hb : ∀ p ∈ openTube lo hi v₀ w center, lower ≤ density p ∧ density p ≤ upper) :
    let vol := (ENNReal.ofReal (2*w))^2 * ENNReal.ofReal (hi-lo)
    lower * vol ≤ (lebesgue3.withDensity density) (openTube lo hi v₀ w center) ∧
      (lebesgue3.withDensity density) (openTube lo hi v₀ w center) ≤ upper * vol := by
  let T := openTube lo hi v₀ w center
  have ht : MeasurableSet T := measurable_openTube lo hi v₀ w hc
  have small : (∫⁻ _ in T, lower ∂lebesgue3) ≤ ∫⁻ p in T, density p ∂lebesgue3 :=
    setLIntegral_mono' ht (fun p hp => (hb p hp).1)
  have large : (∫⁻ p in T, density p ∂lebesgue3) ≤ ∫⁻ _ in T, upper ∂lebesgue3 :=
    setLIntegral_mono' ht (fun p hp => (hb p hp).2)
  dsimp only
  rw [← open_volume_formula lo hi v₀ w hc, withDensity_apply _ ht]
  rw [setLIntegral_const] at small large
  exact ⟨small,large⟩

#print axioms measurable_openTube
#print axioms open_slice_volume
#print axioms open_volume_formula
#print axioms open_prior_mass
#print axioms measurable_tube
#print axioms slice_volume
#print axioms volume_formula
#print axioms volume_real
#print axioms prior_mass
end M2TubeMass
