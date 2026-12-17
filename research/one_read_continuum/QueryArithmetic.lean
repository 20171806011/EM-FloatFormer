import Grid
import Mathlib.RingTheory.Real.Irrational

/-! Three real queries share a scaled-coordinate code. A fourth irrational
query breaks a particular exact common-period decoder, not all encoders. -/
namespace QueryArithmetic

/-- T_tau is the sum of two separately scaled endpoint coordinates. -/
theorem three_query_identity (τ z u : ℝ) :
    z-τ*u=(1-τ)*z+τ*(z-u) := by ring

theorem endpoint_recovery {τ : ℝ} (hτ : τ ≠ 0) (hτ₁ : 1-τ ≠ 0) (z u : ℝ) :
    ((1-τ)*z)/(1-τ)=z ∧ (τ*(z-u))/τ=z-u := by
  constructor <;> field_simp

theorem common_period_sum (A B H n m : ℝ) :
    (A+H*n)+(B+H*m)=(A+B)+H*(n+m) := by ring

theorem scaled_period (A H n c : ℝ) :
    (A+H*n)/c=A/c+(H/c)*n := by ring

theorem three_quantization {τ r A B Aq Bq : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ < 1)
    (hA : |Aq-A| ≤ (1-τ)*r/4) (hB : |Bq-B| ≤ τ*r/4) :
    |Aq/(1-τ)-A/(1-τ)| ≤ r/4 ∧
    |Bq/τ-B/τ| ≤ r/4 ∧ |(Aq+Bq)-(A+B)| ≤ r/4 := by
  have ha : 0 < 1-τ := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [← sub_div, abs_div, abs_of_pos ha]
    apply (div_le_iff₀ ha).mpr
    nlinarith
  · rw [← sub_div, abs_div, abs_of_pos hτ]
    apply (div_le_iff₀ hτ).mpr
    nlinarith
  · have heq : (Aq+Bq)-(A+B)=(Aq-A)+(Bq-B) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by nlinarith)

/-- For 0<tau<1, the two endpoint alias spacings are no smaller than H. -/
theorem scaled_spacing {H τ : ℝ} (hH : 0 ≤ H) (hτ : 0 < τ) (hτ₁ : τ < 1) :
    H ≤ H/τ ∧ H ≤ H/(1-τ) := by
  constructor
  · apply (le_div_iff₀ hτ).mpr
    nlinarith
  · apply (le_div_iff₀ (show 0 < 1-τ by linarith)).mpr
    nlinarith

/-- At t=0,1/2,1 use A=z/2 and B=(z-u)/2. The fourth query's aliases
cannot all lie in one nonzero-spaced lattice when its coefficient is irrational. -/
theorem irrational_no_common_period {H d τ : ℝ}
    (hH : H ≠ 0) (hd : d ≠ 0) (hτ : Irrational τ) :
    ¬ ∃ m n : ℤ, 2*H*(1-τ)=d*(m:ℝ) ∧ 2*H*τ=d*(n:ℝ) := by
  rintro ⟨m,n,hm,hn⟩
  have hsum : 2*H=d*((m+n:ℤ):ℝ) := by
    push_cast
    nlinarith
  have hden : ((m+n:ℤ):ℝ) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hsum
    apply hH
    linarith
  apply hτ.ne_rational n (m+n)
  apply (eq_div_iff hden).mpr
  have ht := congrArg (fun x : ℝ => x*τ) hsum
  have he : d*(τ*((m+n:ℤ):ℝ))=d*(n:ℝ) := by nlinarith
  exact (mul_left_cancel₀ hd) he

theorem explicit_irrational_query :
    Irrational (Real.sqrt 2-1) ∧ 0 < Real.sqrt 2-1 ∧ Real.sqrt 2-1 < 1 := by
  have hi : Irrational (Real.sqrt 2-1) := by
    simpa using irrational_sqrt_two.sub_ratCast (1:ℚ)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg (2:ℝ)
  exact ⟨hi,by nlinarith,by nlinarith⟩
end QueryArithmetic

#print axioms QueryArithmetic.three_query_identity
#print axioms QueryArithmetic.endpoint_recovery
#print axioms QueryArithmetic.common_period_sum
#print axioms QueryArithmetic.scaled_period
#print axioms QueryArithmetic.three_quantization
#print axioms QueryArithmetic.scaled_spacing
#print axioms QueryArithmetic.irrational_no_common_period
#print axioms QueryArithmetic.explicit_irrational_query
