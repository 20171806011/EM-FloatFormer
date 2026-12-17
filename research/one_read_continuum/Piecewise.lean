import Affine
import Mathlib.Data.Fintype.Prod

/-! Continuous measure kernels for bounded-piece affine readouts. Measurable
gating may be arbitrary; the operational probability assembly is written. -/
namespace BoundedPieces
open MeasureTheory A2Curvature ProbabilityTheory
open scoped ENNReal NNReal

theorem line_band_diameter {α β T x y η : ℝ} (hβ : β ≠ 0)
    (hx : |α+β*x-T| ≤ η) (hy : |α+β*y-T| ≤ η) :
    |x-y| ≤ 2*η/|β| := by
  have hh : |β| *|x-y| ≤ 2*η := by
    rw [← abs_mul]
    have heq : β*(x-y)=(α+β*x-T)-(α+β*y-T) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith)
  apply (le_div_iff₀ (abs_pos.mpr hβ)).mpr
  nlinarith

theorem line_band_volume (α β T η : ℝ) (hβ : β ≠ 0) :
    volume {y : ℝ | |α+β*y-T| ≤ η} ≤ ENNReal.ofReal (2*η/|β|) := by
  apply slice_volume
  intro x hx y hy
  exact line_band_diameter hβ hx hy

/-- Direct continuous density-to-mass bound. -/
theorem bounded_density_mass (f : ℝ → ℝ≥0∞) (S : Set ℝ) (C : ℝ≥0∞)
    (h : ∀ x, f x ≤ C) : (∫⁻ x in S, f x) ≤ C*volume S := by
  calc
    _ ≤ ∫⁻ _ in S, C := lintegral_mono (fun x => h x)
    _ = _ := by simp [mul_comm]

/-- Actual Gaussian anti-concentration on a successful affine band. -/
theorem gaussian_line_band (μ α β T η : ℝ) (v : ℝ≥0)
    (hv : v ≠ 0) (hβ : β ≠ 0) :
    gaussianReal μ v {y : ℝ | |α+β*y-T| ≤ η} ≤
      ENNReal.ofReal (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ *
      ENNReal.ofReal (2*η/|β|) := by
  rw [gaussianReal_apply μ hv]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ *
        volume {y : ℝ | |α+β*y-T| ≤ η} := by
      apply bounded_density_mass
      intro x
      change ENNReal.ofReal (gaussianPDFReal μ v x) ≤ _
      exact ENNReal.ofReal_le_ofReal (A2Gaussian.gaussian_pdf_bound μ x v)
    _ ≤ _ := mul_le_mul_left' (line_band_volume α β T η hβ) _

theorem high_slope_mass {K r σ b p : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hσ : 0 < σ) (hb : 0 < b)
    (hlarge : 128*K*r/σ ≤ b) (hp : p ≤ 32*r/(b*σ)) :
    p ≤ 1/(4*K) := by
  apply hp.trans
  apply (div_le_div_iff₀ (by positivity : 0 < b*σ) (by positivity : 0 < 4*K)).mpr
  have h := (div_le_iff₀ hσ).mp hlarge
  nlinarith

theorem slope_threshold {K r σ : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hσ : 512*K*r ≤ σ) : 128*K*r/σ ≤ (1/4:ℝ) := by
  have hs : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  apply (div_le_iff₀ hs).mpr
  nlinarith

theorem transfer_to_mean {α β μ y T K r σ : ℝ}
    (hK : 1 ≤ K) (hr : 0 ≤ r) (hσ : 0 < σ)
    (hy : |y-μ| ≤ 4*σ) (hβ : |β| ≤ 128*K*r/σ)
    (he : |α+β*y-T| ≤ 16*r) : |α+β*μ-T| ≤ 528*K*r := by
  have hbσ : |β| *σ ≤ 128*K*r := (le_div_iff₀ hσ).mp hβ
  have hnoise : |β*(μ-y)| ≤ 512*K*r := by
    rw [abs_mul, abs_sub_comm μ y]
    have hm := mul_le_mul_of_nonneg_left hy (abs_nonneg β)
    nlinarith
  calc
    _ = |(α+β*y-T)+β*(μ-y)| := by ring_nf
    _ ≤ |α+β*y-T|+|β*(μ-y)| := abs_add_le _ _
    _ ≤ 528*K*r := by nlinarith [mul_le_mul_of_nonneg_right hK hr]

theorem positive_good_noise {p₁ p₂ p₃ : ℝ}
    (h₁ : p₁ ≤ 1/32) (h₂ : p₂ ≤ 1/16) (h₃ : p₃ ≤ 1/4) :
    (21/32:ℝ) ≤ 1-(p₁+p₂+p₃) := by linarith

theorem pair_count_area_identity (K r L : ℝ) :
    K^2*(64*L*(528*K*r)^2) = (64*L*528^2)*K^4*r^2 := by ring

/-- Sample-specific weights are another finite message, not free memory. -/
theorem weights_count {M W : Type*} [Fintype M] [Fintype W]
    {b w : ℕ} (hm : Fintype.card M ≤ 2^b) (hw : Fintype.card W ≤ 2^w) :
    Fintype.card (M × W) ≤ 2^(b+w) := by
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul hm hw
end BoundedPieces

#print axioms BoundedPieces.line_band_diameter
#print axioms BoundedPieces.line_band_volume
#print axioms BoundedPieces.bounded_density_mass
#print axioms BoundedPieces.high_slope_mass
#print axioms BoundedPieces.slope_threshold
#print axioms BoundedPieces.transfer_to_mean
#print axioms BoundedPieces.positive_good_noise
#print axioms BoundedPieces.pair_count_area_identity
#print axioms BoundedPieces.weights_count

#print axioms BoundedPieces.gaussian_line_band
