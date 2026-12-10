import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lebesgue volume for a sensor-mean bin, a source interval and a
target-error slice with arbitrary measurable center. -/
namespace M2PackingVolume
open MeasureTheory Set
open scoped ENNReal

abbrev State := (ℝ × ℝ) × ℝ

noncomputable def lebesgue3 : Measure State :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)

def slab (y₀ y₁ s₀ s₁ η : ℝ) (g : ℝ × ℝ → ℝ) : Set State :=
  {p | p.1 ∈ Icc y₀ y₁ ×ˢ Icc s₀ s₁ ∧ (g p.1-η ≤ p.2 ∧ p.2 ≤ g p.1+η)}

theorem measurable_slab (y₀ y₁ s₀ s₁ η : ℝ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    MeasurableSet (slab y₀ y₁ s₀ s₁ η g) :=
  ((measurableSet_Icc.prod measurableSet_Icc).preimage measurable_fst).inter
    ((measurableSet_le ((hg.comp measurable_fst).sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd ((hg.comp measurable_fst).add_const _)))

theorem slice_length (y₀ y₁ s₀ s₁ η : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (volume : Measure ℝ) (Prod.mk p ⁻¹' slab y₀ y₁ s₀ s₁ η g) =
    (Icc y₀ y₁ ×ˢ Icc s₀ s₁).indicator (fun _ => ENNReal.ofReal (2*η)) p := by
  by_cases h : p ∈ Icc y₀ y₁ ×ˢ Icc s₀ s₁
  · have sec : Prod.mk p ⁻¹' slab y₀ y₁ s₀ s₁ η g = Icc (g p-η) (g p+η) := by
      ext z
      change (_ ∧ _) ↔ _
      exact ⟨And.right, fun hz => ⟨h,hz⟩⟩
    rw [sec, Real.volume_Icc, indicator_of_mem h]
    ring_nf
  · have sec : Prod.mk p ⁻¹' slab y₀ y₁ s₀ s₁ η g = ∅ := by
      ext z
      change (_ ∧ _) ↔ False
      exact ⟨fun hz => h hz.1, False.elim⟩
    rw [sec, measure_empty, indicator_of_notMem h]

theorem volume_formula (y₀ y₁ s₀ s₁ η : ℝ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    lebesgue3 (slab y₀ y₁ s₀ s₁ η g) =
      ENNReal.ofReal (2*η) * (ENNReal.ofReal (y₁-y₀) * ENNReal.ofReal (s₁-s₀)) := by
  unfold lebesgue3
  rw [Measure.prod_apply (measurable_slab y₀ y₁ s₀ s₁ η hg)]
  simp_rw [slice_length]
  rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), setLIntegral_const,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

theorem volume_real (y₀ y₁ s₀ s₁ η : ℝ) {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hy : y₀ ≤ y₁) (hs : s₀ ≤ s₁) (he : 0 ≤ η) :
    (lebesgue3 (slab y₀ y₁ s₀ s₁ η g)).toReal = (y₁-y₀)*(s₁-s₀)*(2*η) := by
  rw [volume_formula _ _ _ _ _ hg, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*η), ENNReal.toReal_ofReal (sub_nonneg.mpr hy),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hs)]
  ring

/-- Any retained set can be used. The intervals need not be disjoint,
and individual slabs may even use different measurable target centers. -/
theorem retained_volume {k : ℕ} (y₀ y₁ δ η : ℝ) (s : Fin k → ℝ)
    (g : Fin k → ℝ × ℝ → ℝ) (hg : ∀ i, Measurable (g i)) (retained : Set State)
    (cover : retained ⊆ ⋃ i, slab y₀ y₁ (s i-δ) (s i+δ) η (g i)) :
    lebesgue3 retained ≤ (k : ℝ≥0∞) *
      (ENNReal.ofReal (2*η) * (ENNReal.ofReal (y₁-y₀) * ENNReal.ofReal (2*δ))) := by
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le lebesgue3 _).trans ?_)
  have width (i : Fin k) : s i+δ-(s i-δ) = 2*δ := by ring
  simp [volume_formula _ _ _ _ _ (hg _), width]

/-- The first pair now denotes the original (s,v), followed by z.
The resulting coordinates are ((y,s),z) with y=v−as. -/
def sensorCoordinates (a : ℝ) (p : State) : State :=
  ((p.1.2-a*p.1.1,p.1.1),p.2)

theorem sensor_preserves_volume (a : ℝ) :
    MeasurePreserving (sensorCoordinates a) lebesgue3 lebesgue3 := by
  let μ := (volume : Measure ℝ)
  have shift : MeasurePreserving (fun p : ℝ × ℝ => (p.1,p.2-a*p.1)) (μ.prod μ) (μ.prod μ) := by
    apply (MeasurePreserving.id μ).skew_product (g := fun s v : ℝ => v-a*s)
    · change Measurable (fun p : ℝ × ℝ => p.2-a*p.1)
      fun_prop
    · filter_upwards with s
      simpa only [sub_eq_add_neg] using (measurePreserving_add_right μ (-(a*s))).map_eq
  have swap : MeasurePreserving (@Prod.swap ℝ ℝ) (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  exact (swap.comp shift).prod (MeasurePreserving.id μ)

theorem source_cover_volume {k : ℕ} (a y₀ y₁ δ η : ℝ) (s : Fin k → ℝ)
    (g : Fin k → ℝ × ℝ → ℝ) (hg : ∀ i, Measurable (g i)) (source : Set State)
    (cover : source ⊆ sensorCoordinates a ⁻¹' (⋃ i, slab y₀ y₁ (s i-δ) (s i+δ) η (g i))) :
    lebesgue3 source ≤ (k : ℝ≥0∞) *
      (ENNReal.ofReal (2*η) * (ENNReal.ofReal (y₁-y₀) * ENNReal.ofReal (2*δ))) := by
  have hm := MeasurableSet.iUnion (fun i => measurable_slab y₀ y₁ (s i-δ) (s i+δ) η (hg i))
  refine (measure_mono cover).trans ?_
  rw [(sensor_preserves_volume a).measure_preimage hm.nullMeasurableSet]
  exact retained_volume y₀ y₁ δ η s g hg _ (Set.Subset.refl _)

#print axioms sensor_preserves_volume
#print axioms source_cover_volume
#print axioms measurable_slab
#print axioms slice_length
#print axioms volume_formula
#print axioms volume_real
#print axioms retained_volume
end M2PackingVolume
