import UniversalDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

namespace FinitePrecision
open Polynomial MeasureTheory Set

noncomputable def cheb (n : ℕ) (x : ℝ) : ℝ := (Chebyshev.T ℝ (n:ℤ)).eval x

@[simp] theorem cheb_zero (x : ℝ) : cheb 0 x=1 := by simp [cheb]
@[simp] theorem cheb_one (x : ℝ) : cheb 1 x=x := by simp [cheb]

theorem cheb_step (n : ℕ) (x : ℝ) :
    cheb (n+2) x=2*x*cheb (n+1) x-cheb n x := by
  simp [cheb,Nat.cast_add,Chebyshev.T_add_two,Polynomial.eval_mul]

theorem cheb_interior (n : ℕ) {x : ℝ} (hx : |x|≤1) : |cheb n x|≤1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have he := Chebyshev.T_real_cos (θ:=Real.arccos x) (n:ℤ)
  rw [Real.cos_arccos hl hr] at he
  change |(Chebyshev.T ℝ (n:ℤ)).eval x|≤1
  rw [he]
  exact Real.abs_cos_le_one _

/-- Actual closed-form identity, proved by the same polynomial recurrence. -/
theorem cheb_closed (n : ℕ) (x q : ℝ) (hq : q^2=x^2-1) :
    cheb n x=((x+q)^n+(x-q)^n)/2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [cheb_step,ih0,ih1]
    simp only [pow_succ]
    nlinarith [congrArg (fun z : ℝ => ((x+q)^n)*z) hq,congrArg (fun z : ℝ => ((x-q)^n)*z) hq]

/-- Actual exterior growth, including both negative and positive observations. -/
theorem cheb_exterior (n : ℕ) {x : ℝ} (hx : 1≤|x|) :
    |cheb n x|≤(2*|x|)^n := by
  have hx2 : 1≤x^2 := by nlinarith [sq_abs x]
  let q := Real.sqrt (x^2-1)
  have hq : q^2=x^2-1 := Real.sq_sqrt (by linarith)
  have hq0 : 0≤q := Real.sqrt_nonneg _
  have hqa : q≤|x| := by nlinarith [sq_abs x,abs_nonneg x]
  have hp : |x+q|≤2*|x| := by
    calc |x+q|≤|x|+|q| := abs_add_le _ _
         _ ≤ _ := by rw [abs_of_nonneg hq0]; linarith
  have hm : |x-q|≤2*|x| := by
    calc |x-q|≤|x|+|q| := abs_sub _ _
         _ ≤ _ := by rw [abs_of_nonneg hq0]; linarith
  rw [cheb_closed n x q hq,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have h1 := pow_le_pow_left₀ (abs_nonneg (x+q)) hp n
  have h2 := pow_le_pow_left₀ (abs_nonneg (x-q)) hm n
  have ha := abs_add_le ((x+q)^n) ((x-q)^n)
  rw [abs_pow,abs_pow] at ha
  linarith

/-- Finite Chebyshev-series coefficient perturbation on the WHOLE central interval. -/
theorem series_perturbation {n : ℕ} (a c : Fin n→ℝ) {eta x : ℝ}
    (he : 0≤eta) (hc : ∀j,|c j-a j|≤eta) (hx : |x|≤1) :
    |∑j,(c j-a j)*cheb j.val x|≤n*eta := by
  calc
    _ ≤ ∑j,|(c j-a j)*cheb j.val x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_j : Fin n,eta := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      simpa using mul_le_mul (hc j) (cheb_interior j.val hx) (abs_nonneg _) he
    _ = _ := by simp

/-- Exact dyadic existence and error, without a claim that exact floor ties are decidable. -/
theorem dyadic_floor (a : ℝ) (b : ℕ) :
    let c : ℝ := (Int.floor (a*2^b):ℝ)/2^b
    0≤a-c ∧ a-c<(2:ℝ)^(-((b:ℤ))) := by
  dsimp
  have hp : (0:ℝ)<2^b := by positivity
  have hlow := Int.floor_le (a*2^b)
  have hu := Int.lt_floor_add_one (a*2^b)
  rw [zpow_neg,zpow_natCast]
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ hp).mpr hlow
  · rw [inv_eq_one_div]
    apply (lt_div_iff₀ hp).mpr
    have hid : (a-(Int.floor (a*2^b):ℝ)/2^b)*2^b=
        a*2^b-(Int.floor (a*2^b):ℝ) := by field_simp
    rw [hid]
    linarith

/-- An approximate coefficient plus rounded dyadic grid never needs exact tie resolution. -/
theorem approximate_then_round {a v c eta : ℝ} (hv : |v-a|≤eta/4)
    (hc : |c-v|≤eta/2) : |c-a|≤3*eta/4 := by
  calc
    |c-a|=|(c-v)+(v-a)| := by congr 1; ring
    _ ≤ |c-v|+|v-a| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The actual finite DCT numerator bound; finite cosine orthogonality is written. -/
theorem cosine_average_bound {n : ℕ} (hn : 0<n) (v theta : Fin n→ℝ)
    (hv : ∀k,|v k|≤32) :
    |(2/(n:ℝ))*∑k,v k*Real.cos (theta k)|≤64 := by
  have hsum : |∑k,v k*Real.cos (theta k)|≤(n:ℝ)*32 := by
    calc _ ≤ ∑k,|v k*Real.cos (theta k)| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑_k : Fin n,(32:ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          simpa using mul_le_mul (hv k) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num : (0:ℝ)≤32)
         _ = _ := by simp
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2/(n:ℝ))]
  calc
    _ ≤ (2/(n:ℝ))*((n:ℝ)*32) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 64 := by field_simp; norm_num

/-- Actual measure-space Cauchy-Schwarz for a tail, not a finite noise window. -/
theorem tail_holder {mu : Measure ℝ} [IsProbabilityMeasure mu] {S : Set ℝ}
    (hS : MeasurableSet S) (g : ℝ→ℝ) (hg : MemLp (fun x => (g x)^2) 2 mu) :
    (∫ x in S,(g x)^2 ∂mu)≤
      Real.sqrt (∫ x,(g x)^4 ∂mu)*Real.sqrt ((mu S).toReal) := by
  have hi : MemLp (S.indicator (fun _ : ℝ => (1:ℝ))) 2 mu :=
    (memLp_const (1:ℝ)).indicator hS
  have hi0 : ∀x,0≤S.indicator (fun _ : ℝ => (1:ℝ)) x := by
    intro x
    by_cases hx : x∈S <;> simp [hx]
  have hf' : MemLp (fun x => (g x)^2) (ENNReal.ofReal (2:ℝ)) mu := by simpa using hg
  have hi' : MemLp (S.indicator (fun _ : ℝ => (1:ℝ))) (ENNReal.ofReal (2:ℝ)) mu := by simpa using hi
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (ae_of_all mu (fun x => sq_nonneg (g x))) (ae_of_all mu hi0) hf' hi'
  have hid : (fun x => (g x)^2*S.indicator (fun _ : ℝ => (1:ℝ)) x)=
      S.indicator (fun x => (g x)^2) := by ext x; by_cases h : x∈S <;> simp [h]
  have he1 : (fun x => ((g x)^2)^(2:ℝ))=(fun x => (g x)^4) := by
    ext x
    rw [Real.rpow_two]
    ring
  have he2 : (fun x => (S.indicator (fun _ : ℝ => (1:ℝ)) x)^(2:ℝ))=
      S.indicator (fun _ : ℝ => (1:ℝ)) := by
    ext x
    by_cases hx : x∈S <;> simp [hx]
  rw [hid,integral_indicator hS,he1,he2,integral_indicator hS] at hh
  simpa [integral_const,smul_eq_mul,mul_one,Real.sqrt_eq_rpow,Measure.real] using hh

/-- The required L2 hypothesis holds for the SQUARE of every Gaussian polynomial. -/
theorem gaussian_polynomial_square_memLp (p : ℝ[X]) :
    MemLp (fun z : ℝ => (p.eval z)^2) 2 (ProbabilityTheory.gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (p.continuous.pow 2).aestronglyMeasurable).mpr
  have hi := PolynomialReadout.polynomial_integrable (p^4)
  simpa only [Polynomial.eval_pow,← pow_mul] using hi

/-- Actual full-measure central/tail assembly with no discarded positive-probability region. -/
theorem full_integral_from_parts {mu : Measure ℝ} {S : Set ℝ} {g : ℝ→ℝ}
    {A B : ℝ} (hS : MeasurableSet S) (hg : Integrable g mu)
    (ha : (∫x in S,g x ∂mu)≤A) (hb : (∫x in Sᶜ,g x ∂mu)≤B) :
    (∫x,g x ∂mu)≤A+B := by
  rw [← integral_add_compl hS hg]
  linarith

theorem raw_risk_budget {r : ℝ} :
    2*(41*r^2/256)+2*(r/16)^2=21*r^2/64 := by ring

theorem engineering_risk_budget {r : ℝ} (hr : 0<r) :
    2*(21*r^2/64)+2*(r/128)^2+r^2/64<r^2 := by nlinarith [sq_pos_of_pos hr]

theorem machine_error_budget {n u r : ℝ} (hn : 1≤n) (hu : 0≤u)
    (h : 128*66*n^3*u≤r) : 65*n^3*u+n*u≤r/128 := by
  have hcube : n≤n^3 := by nlinarith [sq_nonneg (n-1),mul_nonneg (show 0≤n-1 by linarith) (show 0≤n+1 by linarith)]
  have hm := mul_le_mul_of_nonneg_right hcube hu
  linarith

end FinitePrecision
#print axioms FinitePrecision.cheb_step
#print axioms FinitePrecision.cheb_interior
#print axioms FinitePrecision.cheb_closed
#print axioms FinitePrecision.cheb_exterior
#print axioms FinitePrecision.series_perturbation
#print axioms FinitePrecision.dyadic_floor
#print axioms FinitePrecision.approximate_then_round
#print axioms FinitePrecision.cosine_average_bound
#print axioms FinitePrecision.tail_holder
#print axioms FinitePrecision.full_integral_from_parts
#print axioms FinitePrecision.raw_risk_budget
#print axioms FinitePrecision.engineering_risk_budget
#print axioms FinitePrecision.machine_error_budget

#print axioms FinitePrecision.cheb_zero
#print axioms FinitePrecision.cheb_one

#print axioms FinitePrecision.gaussian_polynomial_square_memLp
