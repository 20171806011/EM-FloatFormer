import GaussianProbe
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace LocalSensing
open Real

/-- A fixed smooth plateau, not a tree interpolation or a precision-dependent dictionary. -/
def profile (u : ℝ) : ℝ := smoothTransition ((4/3:ℝ)*(1-u^2))

theorem profile_smooth {n : ℕ∞} : ContDiff ℝ n profile := by
  exact smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

theorem profile_range (u : ℝ) : 0≤profile u ∧ profile u≤1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem profile_plateau {u : ℝ} (hu : |u|≤1/2) : profile u=1 := by
  apply smoothTransition.one_of_one_le
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  nlinarith [sq_nonneg u]

theorem profile_support {u : ℝ} (hu : 1≤|u|) : profile u=0 := by
  apply smoothTransition.zero_of_nonpos
  have hs : 1≤u^2 := by
    rcases le_or_gt u 0 with h | h
    · rw [abs_of_nonpos h] at hu
      nlinarith
    · rw [abs_of_pos h] at hu
      nlinarith
  linarith

def amplitude (h : ℝ) : ℝ := expNegInvGlue (h^2)

theorem amplitude_smooth {n : ℕ∞} : ContDiff ℝ n amplitude :=
  expNegInvGlue.contDiff.comp (contDiff_id.pow 2)

theorem amplitude_zero : amplitude 0=0 := by simp [amplitude]

theorem amplitude_positive {h : ℝ} (hh : 0<h) : 0<amplitude h :=
  expNegInvGlue.pos_of_pos (sq_pos_of_pos hh)

theorem amplitude_formula {h : ℝ} (hh : 0<h) : amplitude h=exp (-(h^2)⁻¹) := by
  simp [amplitude,expNegInvGlue,not_le.mpr (sq_pos_of_pos hh)]

/-- Explicit fixed point sampler for the full compact state family. Joint smoothness
at h=0 is proved by uniform derivative bounds in LOCALITY.md, not by this definition. -/
def sensor (t x b h : ℝ) : ℝ :=
  if h≤0 then x else x+b*amplitude h*profile ((t-x)/h)

/-- The locator probe is a genuinely legal fixed action, outside every bump. -/
theorem locator_zero {x h : ℝ} (hx : 1/4≤x) (hh : 0<h) (hsmall : h≤1/16) :
    profile ((0-x)/h)=0 := by
  apply profile_support
  rw [zero_sub,abs_div,abs_neg,abs_of_pos hh,abs_of_nonneg (by linarith : 0≤x)]
  exact (le_div_iff₀ hh).mpr (by linarith)

theorem guard_legal {x A h e : ℝ} (hx : 1/4≤x ∧ x≤3/4)
    (hA : A≤h) (hh : h≤1/16) (he : |e|≤A/4) :
    0≤x+e ∧ x+e≤1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> linarith [hx.1,hx.2]

theorem located_plateau {x h e : ℝ} (hh : 0<h) (he : |e|≤h/2) :
    profile (((x+e)-x)/h)=1 := by
  apply profile_plateau
  rw [add_sub_cancel_left,abs_div,abs_of_pos hh]
  exact (div_le_iff₀ hh).mpr (by linarith)

/-- Fixed-amplitude signs survive both entire Gaussian batch errors on the guard. -/
theorem positive_guard {A e0 e1 : ℝ} (hA : 0<A)
    (h0 : |e0|≤A/4) (h1 : |e1|≤A/4) : 0<A+e1-e0 := by
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  linarith

theorem negative_guard {A e0 e1 : ℝ} (hA : 0<A)
    (h0 : |e0|≤A/4) (h1 : |e1|≤A/4) : -A+e1-e0<0 := by
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  linarith

/-- Full-volume amplitude parameter b is allowed; only its sign is the task. -/
theorem continuous_positive_guard {b A a e0 e1 : ℝ}
    (hb : 1/2≤b) (ha : 0<a) (hA : a≤A)
    (h0 : |e0|≤a/8) (h1 : |e1|≤a/8) : 0<b*A+e1-e0 := by
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  nlinarith

theorem continuous_negative_guard {b A a e0 e1 : ℝ}
    (hb : b≤-(1/2)) (ha : 0<a) (hA : a≤A)
    (h0 : |e0|≤a/8) (h1 : |e1|≤a/8) : b*A+e1-e0<0 := by
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  nlinarith

/-- If all chosen point measurements miss, arbitrary real patches still cost one on average. -/
theorem unobserved_sign_loss (w : ℝ) :
    1≤((w-1)^2+(w+1)^2)/2 := by nlinarith [sq_nonneg w]

theorem finite_coverage : 1-4*(2:ℝ)*(1/64)=7/8 := by norm_num

/-- A conservative kernel-checked strict two-call risk gap; the written upper is 16 exp(-8). -/
theorem finite_risk_gap : 16*exp (-8:ℝ)≤1/16 ∧ (1/16:ℝ)<7/8 := by
  have h := ProbeGaussian.exp_neg_four_le
  have he : exp (-8:ℝ)=(exp (-4:ℝ))^2 := by rw [pow_two,←exp_add];norm_num
  rw [he]
  constructor
  · nlinarith [exp_pos (-4:ℝ)]
  · norm_num

/-- Averaging the miss bound over h is what fixes one positive-volume source. -/
theorem coverage_integral_value {K H : ℝ} (hK : 0<K) (hH : 0<H) :
    ((1/(4*K))-2*K*(1/(4*K))^2)/H=1/(8*K*H) := by field_simp;ring

/-- Small-width discarded mass plus two guarded Gaussian errors meet the stated risk. -/
theorem total_risk {risk small tail eta : ℝ}
    (hr : risk≤4*small+tail) (hs : small≤eta/8) (ht : tail≤eta/2) :
    risk≤eta := by linarith

/-- For H=1/16 the nonadaptive integrated miss lower gives K>=2/eta. -/
theorem full_source_cost {K eta risk : ℝ} (hK : 0<K) (heta : 0<eta)
    (hl : 2/K≤risk) (hu : risk≤eta) : 2/eta≤K := by
  have hh := (div_le_iff₀ hK).mp (hl.trans hu)
  exact (div_le_iff₀ heta).mpr (by nlinarith)

/-- Slightly smaller public noise allows exactly two calls at every risk scale. -/
theorem two_read_total {eta : ℝ} (he0 : 0≤eta) (he1 : eta≤1/4) :
    eta/2+eta^2/64≤eta := by nlinarith

end LocalSensing
#print axioms LocalSensing.profile_smooth
#print axioms LocalSensing.profile_range
#print axioms LocalSensing.profile_plateau
#print axioms LocalSensing.profile_support
#print axioms LocalSensing.amplitude_smooth
#print axioms LocalSensing.amplitude_zero
#print axioms LocalSensing.amplitude_positive
#print axioms LocalSensing.amplitude_formula
#print axioms LocalSensing.locator_zero
#print axioms LocalSensing.guard_legal
#print axioms LocalSensing.located_plateau
#print axioms LocalSensing.positive_guard
#print axioms LocalSensing.negative_guard
#print axioms LocalSensing.continuous_positive_guard
#print axioms LocalSensing.continuous_negative_guard
#print axioms LocalSensing.unobserved_sign_loss
#print axioms LocalSensing.finite_coverage
#print axioms LocalSensing.finite_risk_gap
#print axioms LocalSensing.coverage_integral_value
#print axioms LocalSensing.total_risk
#print axioms LocalSensing.full_source_cost

#print axioms LocalSensing.two_read_total
