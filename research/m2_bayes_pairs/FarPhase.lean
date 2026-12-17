import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Set MeasureTheory intervalIntegral
namespace M2FarPhase
noncomputable section

def arc (x : ℝ) : ℝ := if 7/8 ≤ Real.cos x then 1 else 0

theorem arc_nonneg (x : ℝ) : 0 ≤ arc x := by unfold arc; split <;> norm_num

theorem arc_measurable : Measurable arc := by
  exact Measurable.ite (measurableSet_le measurable_const Real.continuous_cos.measurable)
    measurable_const measurable_const

theorem arc_integrable (a b : ℝ) : IntervalIntegrable arc volume a b := by
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun' arc_measurable.aestronglyMeasurable
  filter_upwards with x
  unfold arc
  split <;> norm_num

theorem arc_period : Function.Periodic arc (2*Real.pi) := by
  intro x
  simp [arc, Real.cos_add_two_pi]

theorem one_period (a : ℝ) : 1/2 ≤ ∫ x in a..a+2*Real.pi, arc x := by
  rw [arc_period.intervalIntegral_add_eq a 0, zero_add]
  have hv : (∫ x in (0:ℝ)..1/2, arc x) = 1/2 := by
    have e : (∫ x in (0:ℝ)..1/2, arc x) = ∫ _x in (0:ℝ)..1/2, (1:ℝ) := by
      apply integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
      have hc := Real.one_sub_sq_div_two_le_cos (x:=x)
      have ht : x^2 ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1/2 + x by linarith [hx.1])]
      simp [arc, show (7:ℝ)/8 ≤ Real.cos x by linarith]
    rw [e]
    simp
  rw [← hv]
  exact integral_mono_interval le_rfl (by norm_num) (by linarith [Real.two_le_pi])
    (ae_of_all _ arc_nonneg) (arc_integrable _ _)

/-- Positive density in every long phase interval, including arbitrarily shifted intervals. -/
theorem phase_length (a D : ℝ) (hD : 4*Real.pi ≤ D) :
    D/(8*Real.pi) ≤ ∫ x in a..a+D, arc x := by
  let k : ℤ := ⌊D/(2*Real.pi)⌋
  have hp : 0 < 2*Real.pi := by positivity
  have hlo : (k:ℝ)*(2*Real.pi) ≤ D :=
    (le_div_iff₀ hp).mp (Int.floor_le _)
  have hhi : D < ((k:ℝ)+1)*(2*Real.pi) :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hk : 0 ≤ (k:ℝ) := by
    by_contra! h
    nlinarith [mul_neg_of_neg_of_pos h hp, Real.pi_pos]
  have m := integral_mono_interval (f:=arc) (c:=a) (a:=a) (b:=a+(k:ℝ)*(2*Real.pi))
    (d:=a+D) le_rfl (by nlinarith [mul_nonneg hk hp.le]) (by linarith)
    (ae_of_all _ arc_nonneg) (arc_integrable _ _)
  have e := arc_period.intervalIntegral_add_zsmul_eq k a arc_integrable
  simp only [zsmul_eq_mul] at e
  rw [e] at m
  have l := mul_le_mul_of_nonneg_left (one_period a) hk
  apply (div_le_iff₀ (by positivity : 0 < 8*Real.pi)).mpr
  have q := mul_le_mul_of_nonneg_right (l.trans m) (show 0 ≤ 4*Real.pi by positivity)
  nlinarith

theorem phase_window (a H k c : ℝ) (hk : 0 < k) (h : 4*Real.pi ≤ k*H) :
    H/(8*Real.pi) ≤ ∫ x in a..a+H, arc (k*x+c) := by
  rw [integral_comp_mul_add _ hk.ne']
  have z := phase_length (k*a+c) (k*H) h
  rw [show k*a+c+k*H = k*(a+H)+c by ring] at z
  rw [smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hk]
  convert z using 1; ring

theorem coincident_cos {x δ : ℝ} (hx : (7:ℝ)/8 ≤ Real.cos x)
    (hd : (7:ℝ)/8 ≤ Real.cos δ) : (1:ℝ)/2 ≤ Real.cos (x+δ) := by
  have aux {y : ℝ} (h : (7:ℝ)/8 ≤ Real.cos y) : |Real.sin y| ≤ 1/2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [Real.sin_sq_add_cos_sq y,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.cos y+7/8 by linarith)]
  have hs := mul_le_mul (aux hx) (aux hd) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hs
  have hcos := mul_le_mul hx hd (by norm_num) (by linarith)
  rw [Real.cos_add]
  linarith [le_abs_self (Real.sin x*Real.sin δ)]

theorem bounded_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f) (h : ∀ x, ‖f x‖ ≤ 1) :
    Integrable f μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ h)

def rectLaw (a H b J : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc a (a+H))).prod (volume.restrict (Ioc b (b+J)))

/-- Two simultaneous cosine thresholds under actual planar Lebesgue measure
restricted to the source rectangle. The arbitrary measurable b₁(s) drops
out of the inner shift bound, while the relative phase is affine in s. -/
theorem far_area (a H b J k l c : ℝ) (b₁ : ℝ → ℝ) (hb₁ : Measurable b₁)
    (hk : 0 < k) (hl : 0 < l) (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (h₁ : 4*Real.pi ≤ k*H) (h₂ : 4*Real.pi ≤ l*J) :
    H/(8*Real.pi) * (J/(8*Real.pi)) ≤
      (rectLaw a H b J).real {p | (1:ℝ)/2 ≤ Real.cos (l*p.2+b₁ p.1) ∧
        (1:ℝ)/2 ≤ Real.cos ((l*p.2+b₁ p.1)+(k*p.1+c))} := by
  let μ : Measure ℝ := volume.restrict (Ioc a (a+H))
  let ν : Measure ℝ := volume.restrict (Ioc b (b+J))
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioc _ _
  let _ : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  let E : Set (ℝ × ℝ) := {p | (1:ℝ)/2 ≤ Real.cos (l*p.2+b₁ p.1) ∧
        (1:ℝ)/2 ≤ Real.cos ((l*p.2+b₁ p.1)+(k*p.1+c))}
  have hE : MeasurableSet E := by
    change MeasurableSet ({p : ℝ × ℝ | (1:ℝ)/2 ≤ Real.cos (l*p.2+b₁ p.1)} ∩
      {p : ℝ × ℝ | (1:ℝ)/2 ≤ Real.cos ((l*p.2+b₁ p.1)+(k*p.1+c))})
    apply MeasurableSet.inter <;> apply measurableSet_le measurable_const <;> fun_prop
  let f : ℝ × ℝ → ℝ := E.indicator (fun _ => 1)
  have hfm : Measurable f := measurable_const.indicator hE
  have hbd (p : ℝ × ℝ) : ‖f p‖ ≤ 1 := by
    by_cases h : p ∈ E <;> simp [f, h]
  have hfn (p : ℝ × ℝ) : 0 ≤ f p := by
    by_cases h : p ∈ E <;> simp [f, h]
  have hf := bounded_integrable (μ.prod ν) f hfm hbd
  have he : ∫ p, f p ∂(μ.prod ν) = (μ.prod ν).real E := by
    simp [f, MeasureTheory.integral_indicator hE, smul_eq_mul]
  change _ ≤ (μ.prod ν).real E
  rw [← he, integral_prod f hf]
  let g : ℝ → ℝ := fun s => arc (k*s+c)
  have hgm : Measurable g := arc_measurable.comp (by fun_prop)
  have hgb (x : ℝ) : ‖arc x‖ ≤ 1 := by unfold arc; split <;> norm_num
  have hg := bounded_integrable μ g hgm (fun s => hgb (k*s+c))
  have hs : H/(8*Real.pi) ≤ ∫ s, g s ∂μ := by
    rw [← integral_of_le (a:=a) (b:=a+H) (by linarith)]
    exact phase_window a H k c hk h₁
  calc
    _ ≤ (∫ s, g s ∂μ) * (J/(8*Real.pi)) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = ∫ s, g s*(J/(8*Real.pi)) ∂μ := by rw [MeasureTheory.integral_mul_const]
    _ ≤ _ := by
      apply integral_mono (hg.mul_const _) hf.integral_prod_left
      intro s
      have hfvm : Measurable (fun v => f (s,v)) := hfm.comp (measurable_const.prodMk measurable_id)
      have hfv := bounded_integrable ν _ hfvm (fun v => hbd (s,v))
      by_cases hd : (7:ℝ)/8 ≤ Real.cos (k*s+c)
      · simp only [g, arc, ite_eq_left hd, one_mul]
        have hbase := phase_window b J l (b₁ s) hl h₂
        rw [integral_of_le (by linarith : b ≤ b+J)] at hbase
        apply hbase.trans
        apply integral_mono (bounded_integrable ν _
          (arc_measurable.comp (by fun_prop)) (fun v => hgb (l*v+b₁ s))) hfv
        intro v
        change arc (l*v+b₁ s) ≤ f (s,v)
        by_cases ht : (7:ℝ)/8 ≤ Real.cos (l*v+b₁ s)
        · have hp : (s,v) ∈ E := ⟨by linarith, coincident_cos ht hd⟩
          simp [arc, ht, f, hp]
        · simp only [arc, ite_eq_right ht]
          exact hfn _
      · simpa only [g, arc, ite_eq_right hd, zero_mul] using integral_nonneg (μ:=ν) (fun v => hfn (s,v))

#print axioms arc_nonneg
#print axioms arc_measurable
#print axioms arc_integrable
#print axioms arc_period
#print axioms one_period
#print axioms phase_length
#print axioms phase_window
#print axioms bounded_integrable
#print axioms far_area
#print axioms coincident_cos
end
end M2FarPhase
