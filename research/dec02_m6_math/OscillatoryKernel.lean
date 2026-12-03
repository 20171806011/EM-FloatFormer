module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Oscillatory integrals with a real phase and radian frequency. The
integration-by-parts identity retains its endpoint terms and uses genuine
complex-valued Lebesgue interval integrals. -/

@[expose] public section
open MeasureTheory Set
namespace M6.Oscillatory
noncomputable section

def wave (φ : ℝ → ℝ) (x : ℝ) : ℂ := Complex.exp ((φ x : ℂ) * Complex.I)
def kernel (w φ : ℝ → ℝ) (a b : ℝ) : ℂ := ∫ x in a..b, (w x : ℂ) * wave φ x

@[simp] theorem norm_wave (φ : ℝ → ℝ) (x : ℝ) : ‖wave φ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem continuous_wave {φ : ℝ → ℝ} (h : Continuous φ) : Continuous (wave φ) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h).mul continuous_const)

private theorem cast_wave_norm (c x : ℝ) (φ : ℝ → ℝ) : ‖(c : ℂ) * wave φ x‖ = |c| := by
  rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem kernel_trivial {a b W : ℝ} (hab : a ≤ b) {w φ : ℝ → ℝ}
    (hw : ∀ x ∈ Icc a b, |w x| ≤ W) : ‖kernel w φ a b‖ ≤ W*(b-a) := by
  unfold kernel
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le hab] at hx
  simpa only [cast_wave_norm] using hw x ⟨hx.1.le, hx.2⟩

/-- If w=p·d and φ'=ω·d, integration by parts transfers one frequency factor
to the amplitude; no global inverse of d is needed. -/
theorem kernel_ibp {a b ω : ℝ} (hab : a ≤ b) {φ d w p p' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (ω*d x) x) (hd : Continuous d)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x) (hp' : ContinuousOn p' (Icc a b))
    (hw : ∀ x ∈ Icc a b, w x = p x*d x) :
    kernel w φ a b * ((ω:ℂ)*Complex.I) =
      (p b : ℂ)*wave φ b - (p a : ℂ)*wave φ a - kernel p' φ a b := by
  let v' (x : ℝ) := wave φ x * (((ω*d x:ℝ):ℂ)*Complex.I)
  have hv (x : ℝ) : HasDerivAt (wave φ) (v' x) x :=
    ((hφ x).ofReal_comp.mul_const Complex.I).cexp
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr (fun x => (hφ x).continuousAt)
  have hv' : Continuous v' := (continuous_wave hcont).mul
    ((Complex.continuous_ofReal.comp (continuous_const.mul hd)).mul continuous_const)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => (p x : ℂ)) (v := wave φ) (a := a) (b := b)
    (u' := fun x => (p' x : ℂ)) (v' := v')
    (fun x hx => (hp x ((uIcc_of_le hab) ▸ hx)).ofReal_comp)
    (fun x _ => hv x) ((Complex.continuous_ofReal.comp_continuousOn hp').intervalIntegrable_of_Icc hab)
    (hv'.intervalIntegrable _ _)
  unfold kernel
  apply Eq.trans _ hi
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  change (w x : ℂ)*wave φ x * ((ω:ℂ)*Complex.I) = (p x : ℂ)*v' x
  rw [hw x hx]
  dsimp [v']
  push_cast
  ring

theorem kernel_ibp_bound {a b ω : ℝ} (hab : a ≤ b) {φ d w p p' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (ω*d x) x) (hd : Continuous d)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x) (hp' : ContinuousOn p' (Icc a b))
    (hw : ∀ x ∈ Icc a b, w x = p x*d x) :
    ‖kernel w φ a b‖*|ω| ≤ |p b|+|p a|+ ‖kernel p' φ a b‖ := by
  have hi := congrArg norm (kernel_ibp hab hφ hd hp hp' hw)
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hi
  rw [hi]
  calc
    _ ≤ ‖(p b : ℂ)*wave φ b - (p a : ℂ)*wave φ a‖ + ‖kernel p' φ a b‖ := norm_sub_le _ _
    _ ≤ _ := by
      apply add_le_add_left
      simpa only [cast_wave_norm] using norm_sub_le ((p b : ℂ)*wave φ b) ((p a : ℂ)*wave φ a)

/-- Two integrations by parts for a compactly supported window. At either
endpoint both the divided window and its divided derivative vanish. -/
theorem kernel_ibp_twice {a b ω B : ℝ} (hab : a ≤ b) {φ d w p p' q q' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (ω*d x) x) (hd : Continuous d)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x) (hp' : ContinuousOn p' (Icc a b))
    (hq : ∀ x ∈ Icc a b, HasDerivAt q (q' x) x) (hq' : ContinuousOn q' (Icc a b))
    (hw : ∀ x ∈ Icc a b, w x = p x*d x) (hw' : ∀ x ∈ Icc a b, p' x = q x*d x)
    (hpa : p a = 0) (hpb : p b = 0) (hqa : q a = 0) (hqb : q b = 0)
    (hB : ∀ x ∈ Icc a b, |q' x| ≤ B) :
    ‖kernel w φ a b‖ * |ω|^2 ≤ B*(b-a) := by
  have h1 := kernel_ibp_bound hab hφ hd hp hp' hw
  have h2 := kernel_ibp_bound hab hφ hd hq hq' hw'
  simp only [hpa,hpb,hqa,hqb,abs_zero,zero_add] at h1 h2
  rw [pow_two, ← mul_assoc]
  exact ((mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans h2).trans (kernel_trivial hab hB)

private theorem kernel_le_integral_abs {a b : ℝ} (hab : a ≤ b) (w φ : ℝ → ℝ) :
    ‖kernel w φ a b‖ ≤ ∫ x in a..b, |w x| := by
  simpa only [kernel, cast_wave_norm] using intervalIntegral.norm_integral_le_integral_norm
    (f := fun x => (w x : ℂ)*wave φ x) (μ := volume) hab

/-- On a nonstationary interval, the reciprocal derivative has bounded
variation. The factor 4 includes both endpoint terms. -/
theorem first_derivative_bound {a b ω q W U : ℝ} (hab : a ≤ b) (hq : 0 < q)
    {φ d d' w w' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (ω*d x) x)
    (hd : ∀ x, HasDerivAt d (d' x) x) (hc : Continuous d')
    (hpos : ∀ x ∈ Icc a b, 0 ≤ d' x) (hsep : ∀ x ∈ Icc a b, q ≤ |d x|)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hwd : Continuous w')
    (hW : 0 ≤ W) (hU : 0 ≤ U) (hbW : ∀ x ∈ Icc a b, |w x| ≤ W)
    (hbU : ∀ x ∈ Icc a b, |w' x| ≤ U) :
    ‖kernel w φ a b‖ * |ω| ≤ (4*W+(b-a)*U)/q := by
  let r (x : ℝ) := (d x)⁻¹
  let r' (x : ℝ) := -d' x/(d x)^2
  let p (x : ℝ) := w x*r x
  let p' (x : ℝ) := w' x*r x + w x*r' x
  have hn (x) (hx : x ∈ Icc a b) : d x ≠ 0 := abs_pos.mp (hq.trans_le (hsep x hx))
  have hdC : Continuous d := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hwC : Continuous w := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have hrC : ContinuousOn r (Icc a b) := hdC.continuousOn.inv₀ hn
  have hr'C : ContinuousOn r' (Icc a b) :=
    hc.neg.continuousOn.div (hdC.pow 2).continuousOn (fun x hx => pow_ne_zero _ (hn x hx))
  have hr (x) (hx : x ∈ Icc a b) : HasDerivAt r (r' x) x := (hd x).inv (hn x hx)
  have hp (x) (hx : x ∈ Icc a b) : HasDerivAt p (p' x) x := (hw x).mul (hr x hx)
  have hp'C : ContinuousOn p' (Icc a b) :=
    (hwd.continuousOn.mul hrC).add (hwC.continuousOn.mul hr'C)
  have hrB (x) (hx : x ∈ Icc a b) : |r x| ≤ q⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ hq (hsep x hx)
  have hpB (x) (hx : x ∈ Icc a b) : |p x| ≤ W*q⁻¹ := by
    rw [show |p x| = |w x| * |r x| from abs_mul ..]
    exact mul_le_mul (hbW x hx) (hrB x hx) (abs_nonneg _) hW
  have hrneg (x) (hx : x ∈ Icc a b) : r' x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos x hx)) (sq_nonneg _)
  have hFTC : (∫ x in a..b, r' x) = r b-r a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hr x ((uIcc_of_le hab) ▸ hx)) (hr'C.intervalIntegrable_of_Icc hab)
  have hcomp (x) (hx : x ∈ Icc a b) : |p' x| ≤ U*q⁻¹ + W*(-r' x) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonpos (hrneg x hx)]
    exact add_le_add (mul_le_mul (hbU x hx) (hrB x hx) (abs_nonneg _) hU)
      (mul_le_mul_of_nonneg_right (hbW x hx) (neg_nonneg.mpr (hrneg x hx)))
  have hmajor := intervalIntegral.integral_mono_on (μ := volume) hab
    (hp'C.abs.intervalIntegrable_of_Icc hab)
    ((continuousOn_const.add (continuousOn_const.mul hr'C.neg)).intervalIntegrable_of_Icc hab) hcomp
  change (∫ x in a..b, |p' x|) ≤ ∫ x in a..b, U*q⁻¹ + W*(-r' x) at hmajor
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => U*q⁻¹) (g := fun x => W*(-r' x)) intervalIntegrable_const
      ((hr'C.neg.const_mul W).intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_const_mul W (fun x => -r' x), intervalIntegral.integral_neg (f := r'), hFTC,
    intervalIntegral.integral_const, smul_eq_mul] at hmajor
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have habs : r a-r b ≤ 2*q⁻¹ := by
    linarith [abs_le.mp (hrB a ha), abs_le.mp (hrB b hb)]
  have hbnd := kernel_ibp_bound hab hφ hdC hp hp'C
    (w := w) (fun x hx => by dsimp [p,r]; field_simp [hn x hx])
  have hnorm := kernel_le_integral_abs hab p' φ
  rw [div_eq_mul_inv]
  linarith [hpB a ha,hpB b hb,mul_le_mul_of_nonneg_left habs hW]

private theorem cut_level {a b t : ℝ} (hab : a ≤ b) {d : ℝ → ℝ} (hc : Continuous d) :
    ∃ x ∈ Icc a b, (x = a ∨ d x ≤ t) ∧ (x = b ∨ t ≤ d x) := by
  by_cases ha : t ≤ d a
  · exact ⟨a, left_mem_Icc.mpr hab, Or.inl rfl, Or.inr ha⟩
  by_cases hb : d b ≤ t
  · exact ⟨b, right_mem_Icc.mpr hab, Or.inr hb, Or.inl rfl⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab hc.continuousOn
    (show t ∈ Icc (d a) (d b) from ⟨le_of_not_ge ha, le_of_not_ge hb⟩)
  exact ⟨x,hx,Or.inr he.le,Or.inr he.ge⟩

/-- A weighted van der Corput bound, uniform in any additional linear phase.
The curvature parameter λ is a lower bound on all secant slopes of d. -/
theorem second_derivative_bound {a b ω q curvature W U : ℝ} (hab : a ≤ b)
    (hω : ω ≠ 0) (hq : 0 < q) (hcurv : 0 < curvature)
    {φ d d' w w' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (ω*d x) x)
    (hd : ∀ x, HasDerivAt d (d' x) x) (hc : Continuous d') (hpos : ∀ x ∈ Icc a b, 0 ≤ d' x)
    (hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → curvature*(y-x) ≤ d y-d x)
    (hw : ∀ x, HasDerivAt w (w' x) x) (hwd : Continuous w')
    (hW : 0 ≤ W) (hU : 0 ≤ U) (hbW : ∀ x ∈ Icc a b, |w x| ≤ W)
    (hbU : ∀ x ∈ Icc a b, |w' x| ≤ U) :
    ‖kernel w φ a b‖ ≤ 2*((4*W+(b-a)*U)/(q*|ω|)) + W*(2*q/curvature) := by
  let outer := (4*W+(b-a)*U)/(q*|ω|)
  have houter : 0 ≤ outer :=
    div_nonneg (add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hab) hU)) (by positivity)
  have dC : Continuous d := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have mono : MonotoneOn d (Icc a b) := by
    intro x hx y hy hxy
    linarith [hslope x hx y hy hxy, mul_nonneg hcurv.le (sub_nonneg.mpr hxy)]
  have estimate {l u : ℝ} (hl : a ≤ l) (hu : u ≤ b) (hlu : l ≤ u)
      (sep : ∀ x ∈ Icc l u, q ≤ |d x|) : ‖kernel w φ l u‖ ≤ outer := by
    have incl := Icc_subset_Icc hl hu
    have h := first_derivative_bound hlu hq hφ hd hc (fun x hx => hpos x (incl hx)) sep
      hw hwd hW hU (fun x hx => hbW x (incl hx)) (fun x hx => hbU x (incl hx))
    apply (le_div_iff₀ (mul_pos hq (abs_pos.mpr hω))).mpr
    have hz := (le_div_iff₀ hq).mp h
    linarith [mul_le_mul_of_nonneg_right (show u-l ≤ b-a by linarith) hU]
  obtain ⟨l,hl,hl₁,hl₂⟩ := cut_level (t := -q) hab dC
  obtain ⟨u,hu,hu₁,hu₂⟩ := cut_level (t := q) hl.2 dC
  have huab : u ∈ Icc a b := ⟨hl.1.trans hu.1,hu.2⟩
  have hleft : ‖kernel w φ a l‖ ≤ outer := by
    rcases hl₁ with rfl | hed
    · simpa [kernel] using houter
    · apply estimate le_rfl hl.2 hl.1
      intro x hx
      have hdx := (mono ⟨hx.1,hx.2.trans hl.2⟩ hl hx.2).trans hed
      linarith [neg_le_abs (d x)]
  have hright : ‖kernel w φ u b‖ ≤ outer := by
    rcases hu₂ with rfl | hed
    · simpa [kernel] using houter
    · apply estimate huab.1 le_rfl hu.2
      intro x hx
      exact (hed.trans (mono huab ⟨huab.1.trans hx.1,hx.2⟩ hx.1)).trans (le_abs_self _)
  have width : u-l ≤ 2*q/curvature := by
    apply (le_div_iff₀ hcurv).mpr
    rcases hl₂ with he | hed
    · have eq := le_antisymm (hu.2.trans he.ge) hu.1
      linarith [show (u-l)*curvature = 0 by rw [eq,sub_self,zero_mul]]
    · rcases hu₁ with rfl | hue
      · simp [hq.le]
      · linarith [hslope l hl u huab hu.1]
  have hmid := kernel_trivial (φ := φ) hu.1 (fun x hx => hbW x
    ⟨hl.1.trans hx.1,hx.2.trans hu.2⟩)
  have hC : Continuous (fun x => (w x : ℂ)*wave φ x) :=
    (Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt))).mul
      (continuous_wave (continuous_iff_continuousAt.mpr (fun x => (hφ x).continuousAt)))
  have hsplit (x y z : ℝ) : kernel w φ x y + kernel w φ y z = kernel w φ x z :=
    intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable _ _) (hC.intervalIntegrable _ _)
  rw [← hsplit a l b, ← hsplit l u b]
  linarith [norm_add_le (kernel w φ a l) (kernel w φ l u + kernel w φ u b),
    norm_add_le (kernel w φ l u) (kernel w φ u b), mul_le_mul_of_nonneg_left width hW]

#print axioms kernel_ibp
#print axioms kernel_ibp_twice
#print axioms first_derivative_bound
#print axioms second_derivative_bound
end
end M6.Oscillatory
