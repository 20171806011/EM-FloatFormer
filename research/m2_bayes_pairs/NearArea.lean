import FarPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Actual source-rectangle measure for two nearby centered complex projections. -/
open MeasureTheory Set intervalIntegral M2FarPhase
namespace M2NearArea
noncomputable section

def sensor (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem sensor_projection (x : ℝ) (z : ℂ) :
    (sensor x * z).re = ‖z‖ * Real.cos (x + z.arg) := by
  have hp : sensor x*z = (‖z‖ : ℂ)*sensor (x+z.arg) := by
    unfold sensor
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, mul_comm (‖z‖ : ℂ),
      mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  rw [hp, Complex.re_ofReal_mul, sensor, Complex.exp_ofReal_mul_I_re]

theorem sensor_transfer (x : ℝ) (z w : ℂ) (m e : ℝ)
    (hz : m ≤ ‖z‖) (he : ‖w-z‖ ≤ e)
    (hx : (7:ℝ)/8 ≤ Real.cos (x+z.arg)) :
    7/8*m ≤ (sensor x*z).re ∧ 7/8*m-e ≤ (sensor x*w).re := by
  have h : 7/8*m ≤ (sensor x*z).re := by
    rw [sensor_projection, mul_comm]
    exact mul_le_mul hz hx (by norm_num) (norm_nonneg _)
  have hd := Complex.abs_re_le_norm (sensor x*(w-z))
  have hs : ‖sensor x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hs, one_mul, mul_sub, Complex.sub_re] at hd
  exact ⟨h, by linarith [(abs_le.mp (hd.trans he)).1]⟩

/-- Each centered amplitude may depend measurably on the true source position.
Their magnitude and distance are imposed only on the physical anchor.
Both evaluations use exactly the same physical sensor position v. -/
theorem near_area (a H b J l m e : ℝ) (A B : ℝ → ℂ)
    (hA : Measurable A) (hB : Measurable B)
    (amp : ∀ s ∈ Ioc a (a+H), m ≤ ‖A s‖)
    (err : ∀ s ∈ Ioc a (a+H), ‖B s-A s‖ ≤ e)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (hl : 0 < l) (hcycle : 4*Real.pi ≤ l*J) :
    H*(J/(8*Real.pi)) ≤ (rectLaw a H b J).real {p |
      7/8*m ≤ (sensor (l*p.2)*A p.1).re ∧
      7/8*m-e ≤ (sensor (l*p.2)*B p.1).re} := by
  let μ : Measure ℝ := volume.restrict (Ioc a (a+H))
  let ν : Measure ℝ := volume.restrict (Ioc b (b+J))
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
  let _ : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  let E : Set (ℝ × ℝ) := {p | 7/8*m ≤ (sensor (l*p.2)*A p.1).re ∧
    7/8*m-e ≤ (sensor (l*p.2)*B p.1).re}
  have hE : MeasurableSet E := by
    change MeasurableSet ({p : ℝ × ℝ | 7/8*m ≤ (sensor (l*p.2)*A p.1).re} ∩
      {p : ℝ × ℝ | 7/8*m-e ≤ (sensor (l*p.2)*B p.1).re})
    unfold sensor
    apply MeasurableSet.inter <;> apply measurableSet_le measurable_const <;> fun_prop
  let f : ℝ × ℝ → ℝ := E.indicator (fun _ => 1)
  have hfm : Measurable f := measurable_const.indicator hE
  have hbd (p : ℝ × ℝ) : ‖f p‖ ≤ 1 := by
    by_cases h : p ∈ E <;> simp [f, h]
  have hf := bounded_integrable (μ.prod ν) f hfm hbd
  have he : ∫ p, f p ∂(μ.prod ν) = (μ.prod ν).real E := by
    simp [f, MeasureTheory.integral_indicator hE, smul_eq_mul]
  change _ ≤ (μ.prod ν).real E
  rw [← he, integral_prod f hf]
  have mass : (∫ _x : ℝ, J/(8*Real.pi) ∂μ) = H*(J/(8*Real.pi)) := by
    rw [← integral_of_le (a:=a) (b:=a+H) (by linarith)]
    simp [mul_div_assoc]
  rw [← mass]
  apply integral_mono_ae (integrable_const _) hf.integral_prod_left
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a (a+H)) measurableSet_Ioc] with s hs
  have hfvm : Measurable (fun v => f (s,v)) := hfm.comp (measurable_const.prodMk measurable_id)
  have hfv := bounded_integrable ν _ hfvm (fun v => hbd (s,v))
  have hbase := phase_window b J l (A s).arg hl hcycle
  rw [integral_of_le (by linarith : b ≤ b+J)] at hbase
  apply hbase.trans
  have hgb (x : ℝ) : ‖arc x‖ ≤ 1 := by unfold arc; split <;> norm_num
  apply integral_mono (bounded_integrable ν _ (arc_measurable.comp (by fun_prop))
    (fun v => hgb (l*v+(A s).arg))) hfv
  intro v
  change arc (l*v+(A s).arg) ≤ f (s,v)
  by_cases hx : 7/8 ≤ Real.cos (l*v+(A s).arg)
  · have hp : (s,v) ∈ E := sensor_transfer (l*v) (A s) (B s) m e (amp s hs) (err s hs) hx
    simp [arc, hx, f, hp]
  · simp only [arc, ite_eq_right hx]
    by_cases hp : (s,v) ∈ E <;> simp [f, hp]

#print axioms sensor_projection
#print axioms sensor_transfer
#print axioms near_area
end
end M2NearArea
