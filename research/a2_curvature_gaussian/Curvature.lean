import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Continuous real-variable kernels for the uniform A2 curvature theorem.
The Fourier multiplier estimate and the all-code operational assembly are
written proofs in CURVATURE_PROOF.md, not hypotheses hidden as axioms here. -/
namespace A2Curvature
open Set MeasureTheory
noncomputable def F (δ s : ℝ) : ℝ := s + δ * Real.exp s
noncomputable def slope (δ s : ℝ) : ℝ := 1 + δ * Real.exp s
def sensor (a s v : ℝ) : ℝ := v - a*s
noncomputable def target (δ t s z : ℝ) : ℝ := z - t*F δ s
noncomputable def decode (δ t s₀ w obs : ℝ) : ℝ :=
  w + slope δ s₀ * obs + t * (slope δ s₀ * s₀ - F δ s₀)

/-- The linear term cancels exactly, including at δ = 0. -/
theorem remainder_identity (δ s s₀ : ℝ) :
    F δ s - F δ s₀ - slope δ s₀ * (s-s₀) =
      δ * (Real.exp s - Real.exp s₀ - Real.exp s₀ * (s-s₀)) := by
  unfold F slope
  ring

/-- Exact deterministic plus sensor-noise decomposition, for every real t. -/
theorem decode_error (δ t s s₀ v z w n : ℝ) :
    decode δ t s₀ w (sensor t s v + n) - target δ t s z =
      (w - (z - slope δ s₀*v)) +
      t*(F δ s - F δ s₀ - slope δ s₀*(s-s₀)) + slope δ s₀*n := by
  unfold decode target sensor
  ring

/-- Actual exponential Taylor bound, rather than a Taylor assumption. -/
theorem remainder_bound {δ s s₀ : ℝ} (hδ : 0 ≤ δ)
    (hs₀ : Real.exp s₀ ≤ 2) (hstep : |s-s₀| ≤ 1) :
    |F δ s - F δ s₀ - slope δ s₀*(s-s₀)| ≤ 2*δ*(s-s₀)^2 := by
  rw [remainder_identity]
  have hid : Real.exp s - Real.exp s₀ - Real.exp s₀*(s-s₀) =
      Real.exp s₀ * (Real.exp (s-s₀)-1-(s-s₀)) := by
    have hh : Real.exp s = Real.exp s₀ * Real.exp (s-s₀) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hh]
    ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg hδ, Real.abs_exp]
  calc
    _ ≤ δ * (Real.exp s₀ * (s-s₀)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hstep)
          (Real.exp_pos _).le) hδ
    _ ≤ δ * (2 * (s-s₀)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hs₀ (sq_nonneg (s-s₀))) hδ
    _ = _ := by ring

/-- Pointwise bound holds simultaneously for the full continuum t ∈ [0,1]. -/
theorem reconstruction_bound {δ t s s₀ v z w r : ℝ}
    (hδ : 0 ≤ δ) (ht : t ∈ Icc (0:ℝ) 1)
    (hs₀ : Real.exp s₀ ≤ 2) (hstep : |s-s₀| ≤ 1)
    (hq : |w-(z-slope δ s₀*v)| ≤ r/2)
    (hcurv : 2*δ*(s-s₀)^2 ≤ r/2) :
    |decode δ t s₀ w (sensor t s v) - target δ t s z| ≤ r := by
  have hid := decode_error δ t s s₀ v z w 0
  simp only [add_zero, mul_zero] at hid
  rw [hid]
  have hb := remainder_bound hδ hs₀ hstep
  calc
    _ ≤ |w-(z-slope δ s₀*v)| +
        |t*(F δ s-F δ s₀-slope δ s₀*(s-s₀))| := abs_add_le _ _
    _ ≤ r/2 + 2*δ*(s-s₀)^2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      have hn := abs_nonneg (F δ s-F δ s₀-slope δ s₀*(s-s₀))
      nlinarith [mul_le_mul_of_nonneg_right ht.2 hn]
    _ ≤ r := by linarith

/-- The demand remains uniformly expanding even when curvature vanishes. -/
theorem expanding {δ x y : ℝ} (hδ : 0 ≤ δ) : |x-y| ≤ |F δ x-F δ y| := by
  rcases le_total x y with h | h
  · have he := Real.exp_le_exp.mpr h
    have hm : δ*Real.exp x ≤ δ*Real.exp y := mul_le_mul_of_nonneg_left he hδ
    have hF : F δ x ≤ F δ y := by unfold F; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr hF)]
    unfold F
    linarith
  · have he := Real.exp_le_exp.mpr h
    have hm : δ*Real.exp y ≤ δ*Real.exp x := mul_le_mul_of_nonneg_left he hδ
    have hF : F δ y ≤ F δ x := by unfold F; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hF)]
    unfold F
    linarith

/-- Equal-action fibers: the decoder values are shared at a fixed observation. -/
theorem equal_action_diameter {δ x y c r : ℝ} (hδ : 0 ≤ δ)
    (hx : |c-F δ x| ≤ 2*r) (hy : |c-F δ y| ≤ 2*r) : |x-y| ≤ 4*r := by
  apply (expanding hδ).trans
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx
  obtain ⟨hyl,hyu⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor <;> linarith

/-- Baseline exponential four-corner inequality, proved again without imports
from unbuilt research modules. -/
theorem exp_mixed_lower {base u v : ℝ} (hb : 0 ≤ base) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*v ≤ Real.exp (base+u+v)-Real.exp (base+u)-Real.exp (base+v)+Real.exp base := by
  have h₀ : 1 ≤ Real.exp base := by linarith [Real.add_one_le_exp base]
  have h₁ : u ≤ Real.exp u-1 := by linarith [Real.add_one_le_exp u]
  have h₂ : v ≤ Real.exp v-1 := by linarith [Real.add_one_le_exp v]
  have hn : 0 ≤ (Real.exp u-1)*(Real.exp v-1) := mul_nonneg (hu.trans h₁) (hv.trans h₂)
  calc
    u*v ≤ (Real.exp u-1)*(Real.exp v-1) := mul_le_mul h₁ h₂ hv (hu.trans h₁)
    _ ≤ Real.exp base*((Real.exp u-1)*(Real.exp v-1)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h₀ hn
    _ = _ := by simp only [Real.exp_add]; ring

/-- Curvature is δ, not a precision-independent positive constant. -/
theorem mixed_lower {δ base u v : ℝ} (hδ : 0 ≤ δ)
    (hb : 0 ≤ base) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    δ*u*v ≤ F δ (base+u+v)-F δ (base+u)-F δ (base+v)+F δ base := by
  have h := mul_le_mul_of_nonneg_left (exp_mixed_lower hb hu hv) hδ
  unfold F
  nlinarith

/-- No lower bound on the action gap D is used. This holds for every D > 0. -/
theorem endpoint_diameter {δ base dk dl D r F₀ F₁ G₀ G₁ : ℝ}
    (hδ : 0 < δ) (hb : 0 ≤ base) (hk : 0 ≤ dk) (hl : 0 < dl) (hD : 0 < D)
    (h₀₀ : |F₀-G₀-F δ base| ≤ 2*r)
    (h₁₀ : |F₁-G₀-F δ (base+dk/D)| ≤ 2*r)
    (h₀₁ : |F₀-G₁-F δ (base+dl/D)| ≤ 2*r)
    (h₁₁ : |F₁-G₁-F δ (base+dk/D+dl/D)| ≤ 2*r) :
    dk ≤ 8*r*D^2/(δ*dl) := by
  obtain ⟨h₀₀l,h₀₀u⟩ := abs_le.mp h₀₀
  obtain ⟨h₁₀l,h₁₀u⟩ := abs_le.mp h₁₀
  obtain ⟨h₀₁l,h₀₁u⟩ := abs_le.mp h₀₁
  obtain ⟨h₁₁l,h₁₁u⟩ := abs_le.mp h₁₁
  have h := mixed_lower hδ.le hb (div_nonneg hk hD.le) (div_nonneg hl.le hD.le)
  have hp : δ*(dk/D)*(dl/D) ≤ 8*r := by linarith
  apply (le_div_iff₀ (mul_pos hδ hl)).mpr
  calc
    dk*(δ*dl) = (δ*(dk/D)*(dl/D))*D^2 := by field_simp
    _ ≤ (8*r)*D^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg D)

/-- Converts the continuous slice diameter into actual Lebesgue outer measure. -/
theorem slice_volume {S : Set ℝ} {w : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ w) : volume S ≤ ENNReal.ofReal w := by
  apply (Real.volume_le_diam S).trans
  apply EMetric.diam_le
  intro x hx y hy
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- Exact affine endpoint; no division by δ. -/
theorem affine_decoder (t s v z : ℝ) : decode 0 t 0 (z-v) (sensor t s v) = target 0 t s z := by
  unfold decode target F slope sensor
  ring

/-- Normalized powers yield the 5/8 coefficient without fitting a slope. -/
theorem five_eighths_identity {u : ℝ} (hu : 0 < u) :
    -Real.log (u^4) + (1/2:ℝ)*Real.log (1+u^2/u^4) =
      (5/8:ℝ)*(-Real.log (u^8)) + (1/2:ℝ)*Real.log (1+u^2) := by
  have hn : u ≠ 0 := ne_of_gt hu
  have hf : 1+u^2/u^4 = (1+u^2)/(u^2) := by field_simp; ring
  rw [hf, Real.log_div (by positivity) (pow_ne_zero _ hn)]
  simp only [Real.log_pow]
  ring

/-- Missing affine term is an invalid uniform approximation at δ = 0. -/
theorem affine_is_not_curved (r : ℝ) :
    (1/r) * Real.sqrt (1+(0:ℝ)/r) = 1/r := by simp
/-- The fixed nonaffine main term has a divergent logarithmic gap on δ=r. -/
theorem diagonal_gap {r : ℝ} (hr : 0 < r) :
    -(3/4:ℝ)*Real.log (r^2) -
      (-Real.log r + (1/2:ℝ)*Real.log (1+r/r)) =
      -(1/2:ℝ)*Real.log r - (1/2:ℝ)*Real.log 2 := by
  rw [div_self (ne_of_gt hr), Real.log_pow]
  norm_num
  ring
end A2Curvature

#print axioms A2Curvature.remainder_identity
#print axioms A2Curvature.decode_error
#print axioms A2Curvature.remainder_bound
#print axioms A2Curvature.reconstruction_bound
#print axioms A2Curvature.expanding
#print axioms A2Curvature.equal_action_diameter
#print axioms A2Curvature.exp_mixed_lower
#print axioms A2Curvature.mixed_lower
#print axioms A2Curvature.endpoint_diameter
#print axioms A2Curvature.slice_volume
#print axioms A2Curvature.affine_decoder
#print axioms A2Curvature.five_eighths_identity
#print axioms A2Curvature.affine_is_not_curved

#print axioms A2Curvature.diagonal_gap
