import RidgeCollision
import Stage8Kernel
import SmallBallFourier
import Mathlib.MeasureTheory.Measure.Prod

/-! Two volume-preserving shears separate out the target coordinate z. On
the remaining plane we enlarge the source only under a nonnegative weight. -/
namespace M6.ProjectedSource
open MeasureTheory Set
open scoped ENNReal
noncomputable section

abbrev Plane := ℝ × ℝ  -- (first read mean, source coordinate u)

def width (A : ℝ) := 1+(1+A)*Real.log 2
def gap (d : ℝ) (f g : ℝ → ℝ) (p : Plane) : ℝ :=
  p.2 + Real.exp p.2 - f p.1 + g (p.1 + d*p.2)

def wlaw : Measure ℝ := (volume.restrict (Ioc (-1:ℝ) 2)).withDensity
  (fun u => ENNReal.ofReal (Stage8Kernel.window u))

instance wlaw_finite : IsFiniteMeasure wlaw := by
  have h : wlaw ≤ (81:ℝ≥0∞) • (volume.restrict (Ioc (-1:ℝ) 2)) := by
    rw [wlaw, ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
    have b := (le_abs_self (Stage8Kernel.window u)).trans (Stage8Kernel.window_bounds u ⟨hu.1.le,hu.2⟩).1
    exact (ENNReal.ofReal_le_ofReal b).trans (by norm_num)
  constructor
  apply (h univ).trans_lt
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

def planeLaw (B : ℝ) := (volume.restrict (Icc (-B) B)).prod wlaw
instance plane_finite (B : ℝ) : IsFiniteMeasure (planeLaw B) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (-B) B)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  unfold planeLaw
  infer_instance

theorem measurable_gap {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (d : ℝ) :
    Measurable (gap d f g) := by unfold gap; fun_prop

private theorem dominated : volume.restrict (Icc (0:ℝ) (Real.log 2)) ≤ wlaw := by
  let D := Icc (0:ℝ) (Real.log 2)
  let U := Ioc (-1:ℝ) 2
  let w := fun u => ENNReal.ofReal (Stage8Kernel.window u)
  have incl : D ⊆ U := by
    intro x hx
    have hl : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2); linarith
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  change volume.restrict D ≤ (volume.restrict U).withDensity w
  calc
    _ = (volume.restrict D).withDensity 1 := withDensity_one.symm
    _ ≤ (volume.restrict D).withDensity w := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := D) measurableSet_Icc] with x hx
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Stage8Kernel.window x)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Stage8Kernel.window_dominates_source hx)
    _ ≤ _ := by
      rw [← restrict_withDensity measurableSet_Icc, ← restrict_withDensity measurableSet_Ioc]
      exact Measure.restrict_mono incl le_rfl

private def lowerShear (f : ℝ → ℝ) (p : Plane × ℝ) := (p.1, p.2-f p.1.1)
private theorem lower_preserving (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurePreserving (lowerShear f) volume volume := by
  let shift (p : Plane) (z : ℝ) := z + -(f p.1)
  have hm : Measurable (Function.uncurry shift) := by
    change Measurable (fun p : Plane × ℝ => p.2 + -(f p.1.1))
    fun_prop
  exact (MeasurePreserving.id (volume : Measure Plane)).skew_product hm
    (Filter.Eventually.of_forall (fun p => (measurePreserving_add_right (volume : Measure ℝ) (-(f p.1))).map_eq))

/-- The z-fiber costs at most 2e. The remaining constraint is a single
small-ball probability for a finite positive measure on the plane. -/
theorem project (a b A e : ℝ) (ha : |a| ≤ A) (_he : 0 ≤ e)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    volume (RidgeCollision.endpointEvent (Real.log 2) a b e f g) ≤
      (planeLaw (width A)) {p | |gap (a-b) f g p| ≤ 2*e} * ENNReal.ofReal (2*e) := by
  let L := Real.log 2
  let B := width A
  let U := Icc (-B) B
  let D := Icc (0:ℝ) L
  let E := {p : Plane | |gap (a-b) f g p| ≤ 2*e}
  let P := E ∩ (U ×ˢ D)
  let Y := P ×ˢ Icc (-e) e
  have hm : MeasurableSet E := measurableSet_le (continuous_abs.measurable.comp (measurable_gap hf hg _)) measurable_const
  have hY : MeasurableSet Y := (hm.inter (measurableSet_Icc.prod measurableSet_Icc)).prod measurableSet_Icc
  let assoc := (MeasurableEquiv.prodAssoc : Plane × ℝ ≃ᵐ RidgeCollision.Source).symm
  let transform := lowerShear f ∘ assoc ∘ RidgeCollision.shear a
  have mp : MeasurePreserving transform volume volume := (lower_preserving f hf).comp
    (volume_preserving_prodAssoc.symm.comp (RidgeCollision.shear_preserving a))
  have incl : RidgeCollision.endpointEvent L a b e f g ⊆ transform ⁻¹' Y := by
    rintro p ⟨hp,hf0,hg1⟩
    have bound := RidgeCollision.in_box (a := a) hp
    have hL : 0 ≤ L := Real.log_nonneg (by norm_num)
    have widen := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) ha) hL
    change (((p.1-a*p.2.1,p.2.1) ∈ E ∧ (p.1-a*p.2.1 ∈ U ∧ p.2.1 ∈ D)) ∧
      p.2.2 - f (p.1-a*p.2.1) ∈ Icc (-e) e)
    obtain ⟨c₁,c₂⟩ := abs_le.mp hf0
    obtain ⟨c₃,c₄⟩ := abs_le.mp hg1
    refine ⟨⟨?_,⟨?_,hp.2.1⟩⟩,⟨by linarith,by linarith⟩⟩
    · change |p.2.1+Real.exp p.2.1-f (p.1-a*p.2.1)+g (p.1-a*p.2.1+(a-b)*p.2.1)| ≤ 2*e
      rw [show p.1-a*p.2.1+(a-b)*p.2.1 = p.1-b*p.2.1 by ring]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · change -(1+(1+A)*L) ≤ _ ∧ _ ≤ 1+(1+A)*L
      exact ⟨by linarith [bound.1],by linarith [bound.2]⟩
  have hplane : volume P ≤ planeLaw B E := by
    change volume (E ∩ (U ×ˢ D)) ≤ _
    rw [← Measure.restrict_apply hm, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Measure.prod_mono (le_refl _) dominated E
  calc
    _ ≤ volume (transform ⁻¹' Y) := measure_mono incl
    _ = volume Y := mp.measure_preimage hY.nullMeasurableSet
    _ = volume P * ENNReal.ofReal (2*e) := by
      change volume (P ×ˢ Icc (-e) e) = _
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_left hplane _

#print axioms project
end
end M6.ProjectedSource

