import DegreeCost
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

namespace PolynomialAddress
open MeasureTheory ProbabilityTheory Polynomial QuadraticReadout PolynomialReadout
open scoped NNReal

/-- Actual shifted Gaussian moments are finite, at every order. -/
theorem shifted_power_integrable (μ σ : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ => (μ+σ*z)^k) (gaussianReal 0 1) := by
  have h := polynomial_integrable ((C μ+C σ*X : ℝ[X])^k)
  have heq : (fun z : ℝ => (((C μ+C σ*X : ℝ[X])^k).eval z))=
      (fun z : ℝ => (μ+σ*z)^k) := by
    funext z
    simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_X]
  rw [heq] at h
  exact h

/-- Actual Gaussian moment recurrence, used by the full-distribution risk evaluator. -/
theorem shifted_moment_recurrence (μ σ : ℝ) (k : ℕ) :
    (∫ z : ℝ, (μ+σ*z)^(k+2) ∂gaussianReal 0 1)=
      μ*(∫ z : ℝ, (μ+σ*z)^(k+1) ∂gaussianReal 0 1)+
      (k+1)*σ^2*(∫ z : ℝ, (μ+σ*z)^k ∂gaussianReal 0 1) := by
  have hs := polynomial_stein ((C μ+C σ*X)^(k+1))
  simp only [eval_pow,eval_add,eval_C,eval_mul,eval_X,derivative_pow,
    derivative_add,derivative_C,derivative_mul,derivative_X,zero_add,zero_mul,
    mul_one,add_zero,eval_natCast,Nat.add_sub_cancel] at hs
  have hz : Integrable (fun z : ℝ => z*(μ+σ*z)^(k+1)) (gaussianReal 0 1) := by
    have h := polynomial_integrable (X*(C μ+C σ*X : ℝ[X])^(k+1))
    have heq : (fun z : ℝ => ((X*(C μ+C σ*X : ℝ[X])^(k+1)).eval z))=
        (fun z : ℝ => z*(μ+σ*z)^(k+1)) := by
      funext z
      simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_C,
        Polynomial.eval_mul,Polynomial.eval_X]
    rw [heq] at h
    exact h
  have hi := integral_add ((shifted_power_integrable μ σ (k+1)).const_mul μ) (hz.const_mul σ)
  simp only [Pi.add_apply] at hi
  calc
    _ = ∫ z : ℝ, μ*(μ+σ*z)^(k+1)+σ*(z*(μ+σ*z)^(k+1)) ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by change (μ+σ*z)^(k+2)=_; rw [show k+2=(k+1)+1 by omega,pow_succ]; ring)
    _ = _ := by
      rw [hi,integral_const_mul,integral_const_mul,hs]
      simp only [integral_mul_const,integral_const_mul]
      push_cast
      ring

/-- The central binomial normalization of the positive cosine kernel. -/
theorem kernel_normalization_bound (J : ℕ) :
    1/((2*J+1:ℕ):ℝ)≤((2*J).choose J:ℝ)/(4:ℝ)^J := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_central_binom J
  have hr : (4:ℝ)^J≤((2*J+1:ℕ):ℝ)*((2*J).choose J:ℝ) := by exact_mod_cast h
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<((2*J+1:ℕ):ℝ)) (by positivity)).mpr
  simpa [mul_comm] using hr

theorem kernel_fourier_coefficient (J k : ℕ) :
    0≤((2*J).choose (J+k):ℝ)/((2*J).choose J:ℝ) ∧
    ((2*J).choose (J+k):ℝ)/((2*J).choose J:ℝ)≤1 := by
  have hp : (0:ℝ)<((2*J).choose J:ℝ) := by
    exact_mod_cast Nat.centralBinom_pos J
  refine ⟨by positivity,?_⟩
  apply (div_le_one hp).mpr
  exact_mod_cast Nat.choose_le_centralBinom (J+k) J

/-- A full Gaussian L2 bound from a global pointwise Taylor remainder;
the specialized exponential remainder is a separately written FTC proof. -/
theorem gaussian_remainder_integral {R : ℝ→ℝ} {ω μ σ : ℝ} {n : ℕ}
    (hR : Integrable (fun z => (R (μ+σ*z))^2) (gaussianReal 0 1))
    (hpoint : ∀y,|R y|≤|ω*y|^n/(n.factorial:ℝ)) :
    (∫ z, (R (μ+σ*z))^2 ∂gaussianReal 0 1)≤
      ω^(2*n)/(n.factorial:ℝ)^2 *
        (∫ z, (μ+σ*z)^(2*n) ∂gaussianReal 0 1) := by
  have hc := (shifted_power_integrable μ σ (2*n)).const_mul (ω^(2*n)/(n.factorial:ℝ)^2)
  have hb (y : ℝ) : (R y)^2≤ω^(2*n)/(n.factorial:ℝ)^2*y^(2*n) := by
    have h := sq_le_sq₀ (abs_nonneg (R y)) (show 0≤|ω*y|^n/(n.factorial:ℝ) by positivity)
    have hh := h.mpr (hpoint y)
    rw [sq_abs] at hh
    have hid : (|ω*y|^n/(n.factorial:ℝ))^2=
        ω^(2*n)/(n.factorial:ℝ)^2*y^(2*n) := by
      rw [div_pow,← pow_mul,Nat.mul_comm n 2,pow_mul,sq_abs,← pow_mul,mul_pow]
      ring
    rwa [hid] at hh
  have h := integral_mono hR hc (fun z => hb (μ+σ*z))
  simpa only [integral_const_mul] using h

/-- A convenient factorial lower bound from the actual exponential series. -/
theorem factorial_lower (n : ℕ) : ((n:ℝ)/3)^n≤(n.factorial:ℝ) := by
  have hp := Real.pow_div_factorial_le_exp (n:ℝ) (show (0:ℝ)≤n by positivity) n
  have he : Real.exp (n:ℝ)≤(3:ℝ)^n := by
    calc
      _ = Real.exp ((n:ℝ)*1) := by congr 1; ring
      _ = Real.exp 1^n := Real.exp_nat_mul 1 n
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) n
  have hf : (0:ℝ)<(n.factorial:ℝ) := by positivity
  have hm := (div_le_iff₀ hf).mp (hp.trans he)
  rw [div_pow]
  exact (div_le_iff₀ (by positivity : (0:ℝ)<(3:ℝ)^n)).mpr (by nlinarith)

/-- Degree sufficient to make the global-moment Taylor ratio at most one half. -/
theorem degree_ratio {Ω σ n : ℝ} (hΩ : 0≤Ω) (hσ : 0≤σ) (hn : 0<n)
    (h1 : 24*Ω≤n) (h2 : 1152*σ^2*Ω^2≤n) :
    6*Ω/n+6*Ω*σ*Real.sqrt (2*n)/n≤1/2 := by
  have hs := Real.sq_sqrt (show 0≤2*n by positivity)
  have hA : 6*Ω/n≤1/4 := (div_le_iff₀ hn).mpr (by linarith)
  have hnn := mul_le_mul_of_nonneg_right h2 hn.le
  have hB : 6*Ω*σ*Real.sqrt (2*n)/n≤1/4 := by
    apply (div_le_iff₀ hn).mpr
    have hp : 0≤6*Ω*σ*Real.sqrt (2*n) := by positivity
    have hq : 0≤n/4 := by positivity
    have hid : (6*Ω*σ*Real.sqrt (2*n))^2=72*Ω^2*σ^2*n := by
      calc
        _ = 36*Ω^2*σ^2*(Real.sqrt (2*n))^2 := by ring
        _ = _ := by rw [hs]; ring
    have hle : 6*Ω*σ*Real.sqrt (2*n)≤n/4 := by
      apply (sq_le_sq₀ hp hq).mp
      rw [hid]
      nlinarith
    linarith
  linarith

end PolynomialAddress
#print axioms PolynomialAddress.shifted_power_integrable
#print axioms PolynomialAddress.shifted_moment_recurrence
#print axioms PolynomialAddress.kernel_normalization_bound
#print axioms PolynomialAddress.kernel_fourier_coefficient
#print axioms PolynomialAddress.gaussian_remainder_integral
#print axioms PolynomialAddress.factorial_lower
#print axioms PolynomialAddress.degree_ratio
