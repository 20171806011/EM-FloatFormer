import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace M2CurvedTube
open MeasureTheory Set
open scoped ENNReal
abbrev Domain := (ℝ × ℝ) × ℝ

noncomputable def vol : Measure Domain :=
  ((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)

def strip (c : ℝ × ℝ → ℝ) (w : ℝ) : Set Domain :=
  {p | p.1 ∈ Icc (0:ℝ) 1 ×ˢ Icc (-3:ℝ) 3 ∧
       c p.1 - w ≤ p.2 ∧ p.2 ≤ c p.1 + w}

theorem measurable_strip (w : ℝ) {c : ℝ × ℝ → ℝ} (hc : Measurable c) :
    MeasurableSet (strip c w) :=
  ((measurableSet_Icc.prod measurableSet_Icc).preimage measurable_fst).inter
    ((measurableSet_le ((hc.comp measurable_fst).sub_const _) measurable_snd).inter
      (measurableSet_le measurable_snd ((hc.comp measurable_fst).add_const _)))

theorem fiber (w : ℝ) (c : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    volume (Prod.mk p ⁻¹' strip c w) =
      (Icc (0:ℝ) 1 ×ˢ Icc (-3:ℝ) 3).indicator (fun _ => ENNReal.ofReal (2*w)) p := by
  by_cases h : p ∈ Icc (0:ℝ) 1 ×ˢ Icc (-3:ℝ) 3
  · have hsec : Prod.mk p ⁻¹' strip c w = Icc (c p-w) (c p+w) := by
      ext q
      change (_ ∧ _) ↔ _
      exact ⟨And.right, fun x => ⟨h,x⟩⟩
    rw [hsec, Real.volume_Icc, indicator_of_mem h]
    ring_nf
  · have hsec : Prod.mk p ⁻¹' strip c w = ∅ := by
      ext q
      change (_ ∧ _) ↔ False
      exact ⟨fun a => h a.1, False.elim⟩
    rw [hsec, measure_empty, indicator_of_notMem h]

/-- For any measurable center depending on t,y, the actual tube volume is exactly
12 times its radius; no bound on continuity, derivative, or range of the center. -/
theorem tube_volume {c : ℝ × ℝ → ℝ} (hc : Measurable c) {w : ℝ} (hw : 0 ≤ w) :
    (vol (strip c w)).toReal = 12*w := by
  unfold vol
  rw [Measure.prod_apply (measurable_strip w hc)]
  simp_rw [fiber]
  rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), setLIntegral_const,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp only [ENNReal.toReal_mul]
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*w)]
  norm_num
  ring

/-- Conditional density times its absolute noise score can be replaced by the
absolute derivative on the tube. The actual L² inequality, not a pointwise bound. -/
theorem tube_score_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (D : α → ℝ) (density score : α → ℝ) (σ : ℝ)
    (hid : ∀ᵐ a ∂μ, density a*|score a|=σ*|D a|)
    (hD : MemLp (fun x => |D x|) (ENNReal.ofReal 2) μ) (hσ : 0 ≤ σ) :
    ∫ x, density x*|score x| ∂μ ≤
      σ * (μ.real univ)^((1:ℝ)/2) * (∫ x, |D x|^(2:ℝ) ∂μ)^((1:ℝ)/2) := by
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ)
    (f:=fun _ : α => (1:ℝ)) (g:=fun x => |D x|) Real.HolderConjugate.two_two
    (ae_of_all _ (fun _ => zero_le_one)) (ae_of_all _ (fun x => abs_nonneg (D x)))
    (memLp_const 1) hD
  simp only [one_mul, Real.one_rpow, integral_const, smul_eq_mul, mul_one] at hcs
  rw [integral_congr_ae hid, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs hσ

end M2CurvedTube
#print axioms M2CurvedTube.measurable_strip
#print axioms M2CurvedTube.fiber
#print axioms M2CurvedTube.tube_volume
#print axioms M2CurvedTube.tube_score_bound
