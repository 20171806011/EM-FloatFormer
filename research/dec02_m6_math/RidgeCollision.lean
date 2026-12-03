module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deterministic two-endpoint collisions for the original target s + exp s.
The coordinates are (mean, s, z), with mean = v − a₀ s. Fixed additive
noise shifts can be incorporated into each readout function. -/

public section
open MeasureTheory Set
open scoped ENNReal Interval

namespace M6.RidgeCollision

/-- At a fixed first read mean, x is the zeroth answer and y(s) the other answer. -/
def sectionSet (x : ℝ) (y : ℝ → ℝ) (e : ℝ) : Set (ℝ × ℝ) :=
  {p | |x - p.2| ≤ e ∧ |y p.1 - (p.2 - (p.1 + Real.exp p.1))| ≤ e}

/-- The good section for two fixed answers fits inside an 8e by 2e rectangle.
This compares two arbitrary successful source points, without differentiating
a readout or assuming that the source encoder's cells are intervals. -/
theorem fixed_answers (x y : ℝ) {e : ℝ} (he : 0 ≤ e) :
    volume (sectionSet x (fun _ => y) e) ≤ ENNReal.ofReal (16*e^2) := by
  classical
  let S := sectionSet x (fun _ => y) e
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hs (q : ℝ × ℝ) (hq : q ∈ S) :
        q.1 ∈ Icc (p.1-4*e) (p.1+4*e) ∧ q.2 ∈ Icc (x-e) (x+e) := by
      obtain ⟨hp0,hp1⟩ := hp
      obtain ⟨hq0,hq1⟩ := hq
      rw [abs_le] at hp0 hp1 hq0 hq1
      have diff : -(4*e) ≤ (q.1+Real.exp q.1) - (p.1+Real.exp p.1) ∧
          (q.1+Real.exp q.1) - (p.1+Real.exp p.1) ≤ 4*e := by
        constructor <;> linarith [hp0.1, hp0.2, hp1.1, hp1.2, hq0.1, hq0.2, hq1.1, hq1.2]
      constructor
      · rcases le_total p.1 q.1 with h | h
        · have hex := Real.exp_monotone h
          constructor <;> linarith [diff.2]
        · have hex := Real.exp_monotone h
          constructor <;> linarith [diff.1]
      · constructor <;> linarith [hq0.1,hq0.2]
    calc
      volume (sectionSet x (fun _ => y) e) ≤
          volume ((Icc (p.1-4*e) (p.1+4*e)) ×ˢ Icc (x-e) (x+e)) := measure_mono (by
            intro q hq
            exact hs q hq)
      _ = ENNReal.ofReal (16*e^2) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 1
        ring
  · have h : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    change volume S ≤ _
    simp [h]

/-- Mixed slopes: for each first mean u the other answer may vary arbitrarily
with s among J real values. This genuine geometric bound costs only one J. -/
theorem finite_answers {J : ℕ} (x : ℝ) (labels : Fin J → ℝ) (answer : ℝ → Fin J)
    {e : ℝ} (he : 0 ≤ e) :
    volume (sectionSet x (fun s => labels (answer s)) e) ≤ J * ENNReal.ofReal (16*e^2) := by
  let cell (j : Fin J) := sectionSet x (fun _ => labels j) e
  calc
    _ ≤ volume (⋃ j, cell j) := measure_mono (by
      intro p hp
      exact Set.mem_iUnion.mpr ⟨answer p.1, hp⟩)
    _ ≤ ∑' j, volume (cell j) := measure_iUnion_le _
    _ ≤ ∑' _j : Fin J, ENNReal.ofReal (16*e^2) :=
      tsum_le_tsum (fun j => fixed_answers x (labels j) he)
    _ = _ := by simp

/-- Equal slopes: integrate the exact section bound over the possible first
means μ. The second endpoint can have an arbitrary real readout at each μ. -/
theorem equalSlopeVolume (g₀ g₁ : ℝ → ℝ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    (∫⁻ μ in Icc (-B) B, volume (sectionSet (g₀ μ) (fun _ => g₁ μ) e)) ≤
      ENNReal.ofReal (32*B*e^2) := by
  calc
    _ ≤ ∫⁻ _μ in Icc (-B) B, ENNReal.ofReal (16*e^2) :=
      lintegral_mono (fun μ => fixed_answers (g₀ μ) (g₁ μ) he)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul' (by linarith)]
      congr 1
      ring

/-- With different slopes, the second reader receives μ+(a₀−a₁)s.
The bin assignment below can be completely arbitrary. -/
theorem mixedSlopeVolume {J : ℕ} (g₀ : ℝ → ℝ) (labels : Fin J → ℝ)
    (bin : ℝ → Fin J) (a₀ a₁ : ℝ) {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e) :
    (∫⁻ μ in Icc (-B) B, volume (sectionSet (g₀ μ)
      (fun s => labels (bin (μ+(a₀-a₁)*s))) e)) ≤ J * ENNReal.ofReal (32*B*e^2) := by
  calc
    _ ≤ ∫⁻ _μ in Icc (-B) B, (J : ℝ≥0∞)*ENNReal.ofReal (16*e^2) :=
      lintegral_mono (fun μ => finite_answers (g₀ μ) labels (fun s => bin (μ+(a₀-a₁)*s)) he)
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, mul_assoc, ← ENNReal.ofReal_mul' (by linarith)]
      congr 2
      ring

#print axioms fixed_answers
#print axioms finite_answers
#print axioms equalSlopeVolume
#print axioms mixedSlopeVolume

/-- The three source coordinates are ordered (v,(s,z)). -/
abbrev Source := ℝ × (ℝ × ℝ)

def cube (L : ℝ) : Set Source :=
  {p | p.1 ∈ Icc 0 L ∧ p.2.1 ∈ Icc 0 L ∧ p.2.2 ∈ Icc 0 1}

def endpointEvent (L a₀ a₁ e : ℝ) (g₀ g₁ : ℝ → ℝ) : Set Source :=
  {p | p ∈ cube L ∧ |g₀ (p.1-a₀*p.2.1) - p.2.2| ≤ e ∧
    |g₁ (p.1-a₁*p.2.1) - (p.2.2-(p.2.1+Real.exp p.2.1))| ≤ e}

private def shear (a : ℝ) (p : Source) : Source := (p.1-a*p.2.1,p.2)

private theorem shear_preserving (a : ℝ) : MeasurePreserving (shear a) volume volume := by
  let g (p : ℝ × ℝ) (v : ℝ) := v + (-(a*p.1))
  have hm : Measurable (Function.uncurry g) := by
    change Measurable (fun p : (ℝ × ℝ) × ℝ => p.2 + (-(a*p.1.1)))
    fun_prop
  have ht (p : ℝ × ℝ) : Measure.map (g p) volume = volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (-(a*p.1))).map_eq
  have hp := (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product hm
    (Filter.Eventually.of_forall ht)
  have sw : MeasurePreserving (@Prod.swap ℝ (ℝ × ℝ)) volume volume := Measure.measurePreserving_swap
  have back : MeasurePreserving (@Prod.swap (ℝ × ℝ) ℝ) volume volume := Measure.measurePreserving_swap
  exact back.comp (hp.comp sw)

private theorem in_box {a L : ℝ} {p : Source} (hp : p ∈ cube L) :
    p.1-a*p.2.1 ∈ Icc (-((1+|a|)*L)) ((1+|a|)*L) := by
  obtain ⟨hv,hs,_⟩ := hp
  apply abs_le.mp
  calc
    _ ≤ |p.1| + |-(a*p.2.1)| := by simpa only [sub_eq_add_neg] using abs_add_le p.1 (-(a*p.2.1))
    _ = p.1 + |a| * p.2.1 := by rw [abs_neg, abs_mul, abs_of_nonneg hv.1, abs_of_nonneg hs.1]
    _ ≤ L + |a| * L := add_le_add hv.2 (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))
    _ = _ := by ring

/-- Shear and disintegrate the original source volume. The upper integration
domain contains the sheared source cube, including its boundary. -/
theorem unsheared_volume (L a₀ a₁ e : ℝ) (g₀ g₁ : ℝ → ℝ) (h₀ : Measurable g₀)
    (h₁ : Measurable g₁) :
    volume (endpointEvent L a₀ a₁ e g₀ g₁) ≤
      ∫⁻ μ in Icc (-((1+|a₀|)*L)) ((1+|a₀|)*L), volume (sectionSet (g₀ μ)
        (fun s => g₁ (μ+(a₀-a₁)*s)) e) := by
  let B := (1+|a₀|)*L
  let S (μ : ℝ) := sectionSet (g₀ μ) (fun s => g₁ (μ+(a₀-a₁)*s)) e
  let E : Set Source := {p | p.1 ∈ Icc (-B) B ∧ p.2 ∈ S p.1}
  have hex : Measurable Real.exp := Real.exp_monotone.measurable
  have hE : MeasurableSet E := by
    change MeasurableSet ((Prod.fst ⁻¹' Icc (-B) B) ∩ {p : Source | p.2 ∈ S p.1})
    apply (measurable_fst measurableSet_Icc).inter
    change MeasurableSet ({p : Source | |g₀ p.1-p.2.2| ≤ e} ∩
      {p : Source | |g₁ (p.1+(a₀-a₁)*p.2.1)-(p.2.2-(p.2.1+Real.exp p.2.1))| ≤ e})
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  calc
    _ ≤ volume (shear a₀ ⁻¹' E) := measure_mono (by
      rintro p ⟨hp,hp₀,hp₁⟩
      refine ⟨in_box hp, hp₀, ?_⟩
      change |g₁ (p.1-a₀*p.2.1+(a₀-a₁)*p.2.1) - (p.2.2-(p.2.1+Real.exp p.2.1))| ≤ e
      rwa [show p.1-a₀*p.2.1+(a₀-a₁)*p.2.1 = p.1-a₁*p.2.1 by ring])
    _ = volume E := (shear_preserving a₀).measure_preimage hE.nullMeasurableSet
    _ = _ := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hE, ← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro μ
      by_cases hm : μ ∈ Icc (-B) B
      · have h : Prod.mk μ ⁻¹' E = S μ := by
          ext p
          exact ⟨fun h => h.2, fun h => ⟨hm,h⟩⟩
        rw [h, Set.indicator_of_mem hm]
      · have h : Prod.mk μ ⁻¹' E = ∅ := by
          ext p
          exact ⟨fun h => (hm h.1).elim, False.elim⟩
        rw [h, measure_empty, Set.indicator_of_notMem hm]

theorem unsheared_equal (L a e : ℝ) (hL : 0 ≤ L) (he : 0 ≤ e) (g₀ g₁ : ℝ → ℝ)
    (h₀ : Measurable g₀) (h₁ : Measurable g₁) :
    volume (endpointEvent L a a e g₀ g₁) ≤ ENNReal.ofReal (32*((1+|a|)*L)*e^2) := by
  apply (unsheared_volume L a a e g₀ g₁ h₀ h₁).trans
  simpa only [sub_self, zero_mul, add_zero] using
    equalSlopeVolume g₀ g₁ (B := (1+|a|)*L) (mul_nonneg (by positivity) hL) he

theorem unsheared_mixed {J : ℕ} (L a₀ a₁ e : ℝ) (hL : 0 ≤ L) (he : 0 ≤ e)
    (g₀ : ℝ → ℝ) (labels : Fin J → ℝ) (bin : ℝ → Fin J)
    (h₀ : Measurable g₀) (h₁ : Measurable (fun v => labels (bin v))) :
    volume (endpointEvent L a₀ a₁ e g₀ (fun v => labels (bin v))) ≤
      J * ENNReal.ofReal (32*((1+|a₀|)*L)*e^2) :=
  (unsheared_volume _ _ _ _ _ _ h₀ h₁).trans
    (mixedSlopeVolume g₀ labels bin a₀ a₁ (mul_nonneg (by positivity) hL) he)

#print axioms unsheared_volume
#print axioms unsheared_equal
#print axioms unsheared_mixed

/-- The original Stage 8 source density on [0,log 2]² × [0,1]. -/
noncomputable def tiltedSource : Measure Source :=
  (volume.restrict (cube (Real.log 2))).withDensity
    (fun p => ENNReal.ofReal (Real.exp (p.1+p.2.1)))

/-- A density ceiling for the actual tilted source, with its exact box retained. -/
theorem tiltedSource_le :
    tiltedSource ≤ (4 : ℝ≥0∞) • volume.restrict (cube (Real.log 2)) := by
  unfold tiltedSource
  rw [← withDensity_const]
  apply withDensity_mono
  have box : MeasurableSet (cube (Real.log 2)) :=
    (measurable_fst measurableSet_Icc).inter
      (((measurable_fst.comp measurable_snd) measurableSet_Icc).inter
        ((measurable_snd.comp measurable_snd) measurableSet_Icc))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Source)) box] with p hp
  obtain ⟨hv,hs,_⟩ := hp
  have hb : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hm := mul_le_mul (Real.exp_monotone hv.2) (Real.exp_monotone hs.2)
    (Real.exp_pos _).le (Real.exp_pos _).le
  rw [hb] at hm
  change ENNReal.ofReal (Real.exp (p.1+p.2.1)) ≤ 4
  rw [Real.exp_add]
  exact (ENNReal.ofReal_le_ofReal hm).trans (by norm_num)

#print axioms tiltedSource_le

/-- Each tilted coordinate has mass ∫₀ˡᵒᵍ² exp(x) dx = 1. Tonelli gives
unit mass for the three-coordinate source without a normalization constant. -/
theorem tiltedSource_univ : tiltedSource Set.univ = 1 := by
  let L := Real.log 2
  let ν := (volume : Measure ℝ).restrict (Icc 0 L)
  let zVol := (volume : Measure ℝ).restrict (Icc 0 1)
  let f (x : ℝ) := ENNReal.ofReal (Real.exp x)
  have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable
  have mass : ∫⁻ x, f x ∂ν = 1 := by
    have hint : Integrable Real.exp ν := Real.continuous_exp.continuousOn.integrableOn_Icc
    have oned : ∫ x in (0 : ℝ)..L, Real.exp x = Real.exp L - Real.exp 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_exp x)
        (Real.continuous_exp.intervalIntegrable _ _)
    change ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂ν = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos x).le))]
    change ENNReal.ofReal (∫ x in Icc (0 : ℝ) L, Real.exp x) = 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL, oned,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_zero]
    norm_num
  have zmass : (∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂zVol) = 1 := by simp [zVol, Real.volume_Icc]
  have pair : (∫⁻ p : ℝ × ℝ, f p.1 ∂ν.prod zVol) = 1 := by
    have h := lintegral_prod_mul (μ := ν) (ν := zVol) hf.aemeasurable
      (g := fun _ : ℝ => (1 : ℝ≥0∞)) aemeasurable_const
    simpa only [mul_one, mass, zmass] using h
  have prod : (volume : Measure Source).restrict (cube L) = ν.prod (ν.prod zVol) := by
    simp only [ν, zVol, Measure.prod_restrict]
    rfl
  rw [tiltedSource, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ p, ENNReal.ofReal (Real.exp (p.1+p.2.1)) ∂volume.restrict (cube L)) = 1
  rw [prod]
  simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact (lintegral_prod_mul (μ := ν) (ν := ν.prod zVol) hf.aemeasurable
    (hf.comp measurable_fst).aemeasurable).trans (by
      change (∫⁻ x, f x ∂ν) * (∫⁻ p : ℝ × ℝ, f p.1 ∂ν.prod zVol) = 1
      rw [mass, pair, mul_one])

#print axioms tiltedSource_univ

end M6.RidgeCollision
