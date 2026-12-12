import Regret
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset
open scoped InnerProductSpace
noncomputable section
namespace Spectral

abbrev Vec (I : Type) [Fintype I] := EuclideanSpace ℝ I

variable {I J Ω X U : Type} [Fintype I] [Fintype J] [Fintype Ω]

theorem vector_inner (b d : Vec I) : ⟪b,d⟫_ℝ = ∑ i, b i * d i := by
  simp [PiLp.inner_apply, mul_comm]

def product (a : Vec J) (b : Vec I) : Vec (J × I) :=
  WithLp.toLp 2 fun z => a z.1 * b z.2

theorem product_inner (a v : Vec J) (b d : Vec I) :
    ⟪product a b, product v d⟫_ℝ = ⟪a,v⟫_ℝ * ⟪b,d⟫_ℝ := by
  rw [vector_inner, vector_inner, vector_inner, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change a j * b i * (v j * d i) = _
  ring

def frobenius (J I : Type) [Fintype J] [Fintype I] :
    Outer (Vec J) (Vec I) (Vec (J × I)) where
  make := product
  inner := product_inner

/-- A normalized finite joint prior for hidden signs. -/
structure Truth (Ω I : Type) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ w, 0 ≤ prob w
  total : ∑ w, prob w = 1
  value : Ω → I → ℝ
  sign : ∀ w i, value w i ^ 2 = 1
  centered : ∀ i, ∑ w, prob w * value w i = 0

def bias (P : Truth Ω I) (k : I → ℝ) (w : Ω) :=
  ∑ i, k i * P.value w i

def moment (P : Truth Ω I) (i : I) (h : Ω → ℝ) :=
  ∑ w, P.prob w * h w * P.value w i

theorem bias_center (P : Truth Ω I) (k : I → ℝ) :
    ∑ w, P.prob w * bias P k w = 0 := by
  simp only [bias, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simp_rw [mul_left_comm (P.prob _) (k j)]
  rw [← mul_sum, P.centered, mul_zero]

theorem response_identity [DecidableEq I] (P : Truth Ω I)
    (hcov : ∀ j i, ∑ w, P.prob w * P.value w j * P.value w i = if j = i then 1 else 0)
    (k : I → ℝ) (i : I) : moment P i (bias P k) = k i := by
  simp only [moment, bias, mul_sum, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ j, k j * ∑ w, P.prob w * P.value w j * P.value w i := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    _ = k i := by simp [hcov]

theorem valid_receipt {h : ℝ} (hh : |h| < 1) :
    0 < (1+h)/2 ∧ 0 < (1-h)/2 ∧ (1+h)/2 + (1-h)/2 = 1 := by
  rw [abs_lt] at hh
  exact ⟨by linarith,by linarith,by ring⟩

omit [Fintype I] in
theorem fair_receipt (P : Truth Ω I) (h : Ω → ℝ)
    (hh : ∑ w, P.prob w * h w = 0) :
    ∑ w, P.prob w * ((1+h w)/2) = 1/2 := by
  simp_rw [← mul_div_assoc, mul_add, mul_one]
  rw [← sum_div, sum_add_distrib, hh, P.total, add_zero]

def physicalRisk (P : Truth Ω I) (i : I) (h : Ω → ℝ) (r s : ℝ) : ℝ :=
  ∑ w, P.prob w * (((1+h w)/2)*(r-P.value w i)^2 + ((1-h w)/2)*(s-P.value w i)^2)

omit [Fintype I] in
theorem scalar_risk (P : Truth Ω I) (i : I) (h : Ω → ℝ)
    (hh : ∑ w, P.prob w * h w = 0) (r s : ℝ) :
    physicalRisk P i h r s =
      1 + (r^2+s^2-2*(r-s)*moment P i h)/2 := by
  calc
    _ = ∑ w, ((1+(r^2+s^2)/2)*P.prob w + (r^2-s^2)/2*(P.prob w * h w) -
        (r+s)*(P.prob w * P.value w i) - (r-s)*(P.prob w * h w * P.value w i)) := by
      apply sum_congr rfl
      intro w _
      have hv := P.sign w i
      linear_combination P.prob w * hv
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, P.total, hh, P.centered, moment]
      ring

def loadWeights (a t : I → ℝ) : Vec I := WithLp.toLp 2 fun i => a i * t i

theorem weighted_risk (P : Truth Ω I) (a : I → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (h : I → Ω → ℝ) (hh : ∀ i, ∑ w, P.prob w * h i w = 0) (r s : I → ℝ) :
    let d := loadWeights a (fun i => moment P i (h i))
    let u := loadWeights a r
    let v := loadWeights a s
    ∑ i, a i^2 * physicalRisk P i (h i) (r i) (s i) =
      1 + (‖u‖^2 + ‖v‖^2 - 2*(⟪u,d⟫_ℝ - ⟪v,d⟫_ℝ))/2 := by
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    vector_inner, vector_inner, ← ha, ← sum_add_distrib, ← sum_sub_distrib,
    mul_sum, ← sum_sub_distrib, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [scalar_risk P i _ (hh i)]
  simp only [loadWeights, PiLp.toLp_apply]
  ring

variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

theorem physical_excess (P : Truth Ω I) (a : I → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (h : I → Ω → ℝ) (hh : ∀ i, ∑ w, P.prob w * h i w = 0) (r s : I → ℝ)
    (H : Channel X U (Vec I)) (x : X) (u : Probe U)
    (link : H.response x u = loadWeights a (fun i => moment P i (h i))) :
    (∑ i, a i^2 * physicalRisk P i (h i) (r i) (s i)) - (1-‖slope H x‖^2) =
      cost H x ⟨u, loadWeights a r, loadWeights a s⟩ := by
  rw [weighted_risk P a ha h hh]
  simp only [cost, lossPart, link, norm_neg, inner_neg_left]
  ring

end Spectral

#print axioms Spectral.vector_inner
#print axioms Spectral.product_inner
#print axioms Spectral.bias_center
#print axioms Spectral.response_identity
#print axioms Spectral.valid_receipt
#print axioms Spectral.fair_receipt
#print axioms Spectral.scalar_risk
#print axioms Spectral.weighted_risk
#print axioms Spectral.physical_excess
