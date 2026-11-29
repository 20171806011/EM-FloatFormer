import Curvature
import Gaussian

/-! A uniform obstruction for affine-in-observation readers. The result does
not constrain unrestricted nonlinear readers. -/
namespace AffineReadout
open A2Curvature MeasureTheory ProbabilityTheory
open scoped NNReal

theorem conditional_risk (α β μ T σ : ℝ) :
    (∫ n : ℝ, (α+β*(μ+σ*n)-T)^2 ∂gaussianReal 0 1) =
      (α+β*μ-T)^2+σ^2*β^2 := by
  have hid : (fun n : ℝ => (α+β*(μ+σ*n)-T)^2) =
      fun n => ((α+β*μ-T)+β*σ*n)^2 := by funext n; ring
  rw [hid, A2Gaussian.conditional_mse]

theorem small_action_coefficient {a b β₀ β₁ : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h₀ : |β₀| ≤ 1/4) (h₁ : |β₁| ≤ 1/4) :
    |-β₀*a+β₁*b| ≤ 1/2 := by
  have hma : |β₀*a| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg ha.1]
    have := mul_le_mul_of_nonneg_left ha.2 (abs_nonneg β₀)
    nlinarith
  have hmb : |β₁*b| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg hb.1]
    have := mul_le_mul_of_nonneg_left hb.2 (abs_nonneg β₁)
    nlinarith
  have ht := abs_add_le (-β₀*a) (β₁*b)
  rw [neg_mul, abs_neg] at ht
  rw [neg_mul]
  linarith

/-- Subtracting a small affine term preserves expansion, uniformly in delta. -/
theorem shifted_expanding {δ k c x y : ℝ} (hδ : 0 ≤ δ) (hk : |k| ≤ 1/2) :
    |x-y| ≤ 2*|(c+k*x-F δ x)-(c+k*y-F δ y)| := by
  have hF := expanding (x := x) (y := y) hδ
  have hid : F δ x-F δ y =
      k*(x-y)-((c+k*x-F δ x)-(c+k*y-F δ y)) := by ring
  have ht : |F δ x-F δ y| ≤
      |k*(x-y)|+|(c+k*x-F δ x)-(c+k*y-F δ y)| := by
    rw [hid]
    exact abs_sub _ _
  rw [abs_mul] at ht
  have hm := mul_le_mul_of_nonneg_right hk (abs_nonneg (x-y))
  linarith

theorem successful_s_diameter {δ k c x y E : ℝ}
    (hδ : 0 ≤ δ) (hk : |k| ≤ 1/2)
    (hx : |c+k*x-F δ x| ≤ 2*E) (hy : |c+k*y-F δ y| ≤ 2*E) :
    |x-y| ≤ 8*E := by
  have h := shifted_expanding (c := c) (x := x) (y := y) hδ hk
  have ht := abs_sub (c+k*x-F δ x) (c+k*y-F δ y)
  linarith

theorem successful_z_diameter {z z' pred E : ℝ}
    (hz : |pred-z| ≤ E) (hz' : |pred-z'| ≤ E) : |z-z'| ≤ 2*E := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  obtain ⟨hl',hu'⟩ := abs_le.mp hz'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The endpoint mean-error difference gives the tilted demand strip. -/
theorem endpoint_strip {α₀ α₁ β₀ β₁ a b v s z δ E : ℝ}
    (h₀ : |α₀+β₀*(v-a*s)-z| ≤ E)
    (h₁ : |α₁+β₁*(v-b*s)-(z-F δ s)| ≤ E) :
    |(α₀-α₁+(β₀-β₁)*v)+(-β₀*a+β₁*b)*s-F δ s| ≤ 2*E := by
  have hid : (α₀-α₁+(β₀-β₁)*v)+(-β₀*a+β₁*b)*s-F δ s =
      (α₀+β₀*(v-a*s)-z)-(α₁+β₁*(v-b*s)-(z-F δ s)) := by ring
  rw [hid]
  exact (abs_sub _ _).trans (by linarith)

theorem markov_noise_budget {r σ : ℝ} (hr : 0 < r) (hσ : 16*r ≤ σ) :
    16*r^2/σ^2 ≤ (1/16:ℝ) := by
  have hp : 0 < σ := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  have hs : (16*r)^2 ≤ σ^2 := (sq_le_sq₀ (by positivity) hp.le).mpr hσ
  nlinarith

theorem four_bad_events_budget {p₀ p₁ q₀ q₁ : ℝ}
    (hp₀ : p₀ ≤ 1/16) (hp₁ : p₁ ≤ 1/16)
    (hq₀ : q₀ ≤ 1/16) (hq₁ : q₁ ≤ 1/16) :
    (3/4:ℝ) ≤ 1-(p₀+p₁+q₀+q₁) := by linarith
end AffineReadout

#print axioms AffineReadout.conditional_risk
#print axioms AffineReadout.small_action_coefficient
#print axioms AffineReadout.shifted_expanding
#print axioms AffineReadout.successful_s_diameter
#print axioms AffineReadout.successful_z_diameter
#print axioms AffineReadout.endpoint_strip
#print axioms AffineReadout.markov_noise_budget
#print axioms AffineReadout.four_bad_events_budget
