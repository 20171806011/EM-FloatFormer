import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace M2ScoreObstruction
open scoped InnerProductSpace BigOperators
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The oracle residual has unconditional covariance with the new noise.
Applied in conditional L² with new Gaussian noises independent of the source. -/
theorem covariance (G C E U : V) (a b : ℝ)
    (hg : ⟪G,G⟫_ℝ = 1) (hc : ⟪G,C⟫_ℝ = 0) (he : ⟪G,E⟫_ℝ = 0)
    (hU : U=C+a • G+b • E) :
    ⟪G,U⟫_ℝ = a := by
  rw [hU, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hc, hg, he]
  ring

/-- Replacing G with its posterior mean in this covariance does not
requires L to recover G pointwise. Control the omitted covariance in L². -/
theorem covariance_kept (G L U W V₀ : V) {a : ℝ} 
    (h : ⟪G,U⟫_ℝ = a) (hproj : ⟪L,U⟫_ℝ = ⟪G,U⟫_ℝ)
    (hdecomp : U=W+V₀) (hL : ‖L‖ ≤ 1) (htail : ‖V₀‖ ≤ a/2) :
    a/2 ≤ ⟪L,W⟫_ℝ := by
  have hh := real_inner_le_norm L V₀
  have hh' := hh.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg V₀)).trans
      (by simpa using htail))
  rw [h, hdecomp, inner_add_right] at hproj
  linarith

/-- Score density times its absolute value captured in a tube forces an
L² lower bound on the joint density derivative. Uses the actual tube
area-times-derivative Cauchy inequality, not a pointwise score claim. -/
theorem cell_energy {p c s vol energy : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hvol : 0 < vol) (spos : 0 < s) (he : 0 ≤ energy)
    (h : c*p ≤ s*Real.sqrt (vol*energy)) :
    (c*p)^2/(s^2*vol) ≤ energy := by
  apply (div_le_iff₀ (by positivity)).mpr
  have hs := pow_le_pow_left₀ (mul_nonneg hc hp) h 2
  rw [mul_pow s, Real.sq_sqrt (mul_nonneg hvol.le he)] at hs
  linarith only [hs, show s^2*(vol*energy) = energy*(s^2*vol) by ring]

/-- At most two proof bins intersect each original fine message, so
splitting does not erase the collision energy. -/
theorem masses {ι : Type*} (S : Finset ι) (p : ι → ℝ) (N : ℝ)
    (hn : (S.card : ℝ) ≤ 2*N) :
    (∑ i ∈ S, p i)^2 ≤ 2*N*(∑ i ∈ S, p i^2) :=
  (sq_sum_le_card_mul_sum_sq).trans
    (mul_le_mul_of_nonneg_right hn (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem exponent_link : (3:ℚ)-12/7=9/7 ∧ (1:ℚ)<9/7 := by norm_num

end M2ScoreObstruction
#print axioms M2ScoreObstruction.covariance
#print axioms M2ScoreObstruction.covariance_kept
#print axioms M2ScoreObstruction.cell_energy
#print axioms M2ScoreObstruction.masses
#print axioms M2ScoreObstruction.exponent_link
