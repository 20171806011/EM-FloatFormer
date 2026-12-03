import RectangleGeometry
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real curvature and the inverse tangent estimate used by the sensor decoder. -/
namespace M3ExpGeometry

noncomputable def target (s : ℝ) : ℝ := s + Real.exp s

theorem mixed_identity (s X Y : ℝ) :
    target s - target (s + X) - target (s + Y) + target (s + X + Y) =
      Real.exp s * (Real.exp X - 1) * (Real.exp Y - 1) := by
  simp only [target, Real.exp_add]
  ring

theorem mixed_lower (s X Y : ℝ) (hs : -1 ≤ s) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Real.exp (-1) * X * Y ≤ Real.exp s * (Real.exp X - 1) * (Real.exp Y - 1) := by
  have hX : X ≤ Real.exp X - 1 := by linarith [Real.add_one_le_exp X]
  have hY : Y ≤ Real.exp Y - 1 := by linarith [Real.add_one_le_exp Y]
  have hbase : Real.exp (-1) * X ≤ Real.exp s * (Real.exp X - 1) :=
    mul_le_mul (Real.exp_le_exp.mpr hs) hX hx (Real.exp_pos s).le
  exact mul_le_mul hbase hY hy (mul_nonneg (Real.exp_pos s).le (hx.trans hX))

/-- Four possibly noisy readings at explicitly oriented corners of the exponential curve. -/
theorem noisy_rectangle (s X Y row row' col col' e : ℝ)
    (hs : -1 ≤ s) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h₀ : |target s - (row - col)| ≤ e)
    (h₁ : |target (s + X) - (row' - col)| ≤ e)
    (h₂ : |target (s + Y) - (row - col')| ≤ e)
    (h₃ : |target (s + X + Y) - (row' - col')| ≤ e) :
    Real.exp (-1) * X * Y ≤ 4 * e := by
  have h := mixed_lower s X Y hs hx hy
  rw [← mixed_identity] at h
  rcases abs_le.mp h₀ with ⟨_, _⟩
  rcases abs_le.mp h₁ with ⟨_, _⟩
  rcases abs_le.mp h₂ with ⟨_, _⟩
  rcases abs_le.mp h₃ with ⟨_, _⟩
  linarith

theorem tangent_error (a t : ℝ) (ht : |t| ≤ 1) :
    |target (a+t) - target a - (1 + Real.exp a) * t| ≤ Real.exp a * t^2 := by
  have hid : target (a+t) - target a - (1 + Real.exp a) * t =
      Real.exp a * (Real.exp t - 1 - t) := by
    simp only [target, Real.exp_add]
    ring
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos a)]
  exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le ht) (Real.exp_pos a).le

/-- At a left anchor with u-width at most h, the linearized inverse has error at most h².
The result holds on the whole real line for each 0 ≤ h ≤ 1. -/
theorem inverse_tangent_error (a s h : ℝ) (has : a ≤ s) (hwidth : target s - target a ≤ h)
    (hsmall : h ≤ 1) :
    |s - a - (target s - target a) / (1 + Real.exp a)| ≤ h^2 := by
  have hdiff : s - a ≤ h := by
    unfold target at hwidth
    linarith [Real.exp_le_exp.mpr has]
  have ht : |s - a| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr has)]; exact hdiff.trans hsmall
  have htan := tangent_error a (s-a) ht
  rw [show a+(s-a) = s by ring] at htan
  have hd : 0 < 1 + Real.exp a := by linarith [Real.exp_pos a]
  have hrewrite : s-a - (target s-target a)/(1+Real.exp a) =
      -((target s - target a - (1 + Real.exp a) * (s-a))/(1+Real.exp a)) := by
    rw [← neg_div, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  rw [hrewrite, abs_neg, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have hsquare : (s-a)^2 ≤ h^2 := by
    exact sq_le_sq' (by linarith) hdiff
  calc
    _ ≤ Real.exp a * (s-a)^2 := htan
    _ ≤ Real.exp a * h^2 := mul_le_mul_of_nonneg_left hsquare (Real.exp_pos a).le
    _ ≤ h^2 * (1 + Real.exp a) := by nlinarith [sq_nonneg h]

#print axioms mixed_identity
#print axioms mixed_lower
#print axioms noisy_rectangle
#print axioms tangent_error
#print axioms inverse_tangent_error

end M3ExpGeometry
