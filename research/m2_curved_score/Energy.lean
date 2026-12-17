import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace M2CurvedEnergy
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open scoped InnerProductSpace

/-- The side-observation error A is in the oracle subspace; the additional independent
noise J is orthogonal to the physical score G. P is its projection onto that subspace.
No bound on the oracle-aided estimation risk is assumed. -/
theorem transfer (A J G P : V) (hind : ⟪J,G⟫_ℝ = 0)
    (hproj : ⟪A,G⟫_ℝ = ⟪A,P⟫_ℝ) : |⟪A+J,G⟫_ℝ| ≤ ‖A‖*‖P‖ := by
  rw [inner_add_left, hind, add_zero, hproj]
  exact abs_real_inner_le_norm _ _

/-- Exact budget left to e, in an arbitrary real Hilbert space. Applied to the
joint L² law of the *original* risk, and G weighted by the tangent gain. -/
theorem risk_budget (e G : V) {σ r gap : ℝ} (hs : 0 ≤ σ)
    (cost : ‖e+σ • G‖^2 ≤ r^2)
    (floor : r^2-σ^2*‖G‖^2 ≤ gap) :
    ‖e‖^2 ≤ gap+2*σ*|⟪e,G⟫_ℝ| := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hs, mul_pow] at cost
  have sign := mul_le_mul_of_nonneg_left (neg_abs_le ⟪e,G⟫_ℝ) hs
  nlinarith

/-- Independent fictitious noise contributes to the tube radius in quadrature. -/
theorem tube_quadrature (e J : V) (hind : ⟪e,J⟫_ℝ = 0) :
    ‖e-J‖^2 = ‖e‖^2+‖J‖^2 := by
  rw [sub_eq_add_neg, norm_add_sq_real, inner_neg_right, hind, norm_neg]
  ring

/-- Orthogonal projection onto source-and-query information cannot increase error.
This is used only for the bias of the original decoder. -/
theorem bias_projection (b u : V) (h : ⟪b,u⟫_ℝ = 0) : ‖b‖^2 ≤ ‖b+u‖^2 := by
  rw [norm_add_sq_real, h]
  nlinarith [sq_nonneg ‖u‖]

theorem quadratic_control {P a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : P^2 ≤ a^2+b*P) : P ≤ a+b := by
  by_contra! hh
  have h := mul_pos (by linarith : 0 < P-a-b) (by linarith : 0 < P+a)
  nlinarith [mul_nonneg ha hb, mul_le_mul_of_nonneg_left (by linarith : a ≤ P) hb]

/-- The large-radius branch of the fifth-power self-consistency inequality.
The final fourth root is valid for positive input; no factor of P is lost. -/
theorem bootstrap_large {P A T x : ℝ} (hP : 0 < P) 
     (hcut : 2*A*x ≤ P)
    (budget : (P-A*x)^5 ≤ T*x^4*P) : P^4 ≤ 32*T*x^4 := by
  have h : (P/2)^5 ≤ (P-A*x)^5 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 5
  apply (le_of_mul_le_mul_right _ hP)
  nlinarith only [show P^4*P = 32*(P/2)^5 by ring, h, budget,
    show (32*T*x^4)*P = 32*(T*x^4*P) by ring]

/-- The minimum count follows even from an integrated bias sandwich, without
pointwise per-state error control. -/
theorem curvature_sandwich {N B upper c : ℝ} (hB : 0 ≤ B)
    (lower : c ≤ N^4*B^3) (hbias : B ≤ upper) :
    c ≤ N^4*upper^3 :=
  lower.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hB hbias 3) (by positivity))

theorem polylog_exponents :
    (52/25 : ℚ)*(3/4) = 39/25 ∧ (5/4 : ℚ)*(3/4) = 15/16 ∧
      (39/25 : ℚ)/2 = 39/50 := by norm_num

theorem arbitrary_slope_margin :
    (3/640 : ℚ) > 1/240 ∧ (3/2+1/320 : ℚ)/2 = 481/640 := by norm_num

end M2CurvedEnergy
#print axioms M2CurvedEnergy.transfer
#print axioms M2CurvedEnergy.risk_budget
#print axioms M2CurvedEnergy.tube_quadrature
#print axioms M2CurvedEnergy.bias_projection
#print axioms M2CurvedEnergy.quadratic_control
#print axioms M2CurvedEnergy.bootstrap_large
#print axioms M2CurvedEnergy.curvature_sandwich
#print axioms M2CurvedEnergy.polylog_exponents
#print axioms M2CurvedEnergy.arbitrary_slope_margin
