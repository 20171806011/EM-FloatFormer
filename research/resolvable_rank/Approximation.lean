import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open Real
open scoped BigOperators
namespace ResolvableApproximation

/-- Explicit coordinate set; total-degree >= s coordinates can be set to zero. -/
def Feature (p n s : ℕ) := (Fin p → Fin (n+1)) × (Fin p → Fin s)

instance (p n s : ℕ) : Fintype (Feature p n s) := inferInstanceAs
  (Fintype ((Fin p → Fin (n+1)) × (Fin p → Fin s)))

theorem feature_card (p n s : ℕ) :
    Fintype.card (Feature p n s) = (n+1)^p*s^p := by
  simp [Feature, Fintype.card_fun]

/-- At a cell boundary t=0 or t=1 the partition identity is still exact. -/
def cellWeight (t : ℝ) (b : Fin 2) : ℝ := if b=0 then 1-t else t

theorem cell_partition (t : ℝ) : (∑ b : Fin 2,cellWeight t b)=1 := by
  simp [Fin.sum_univ_two,cellWeight]

theorem cell_nonnegative {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) (b : Fin 2) :
    0≤cellWeight t b := by
  unfold cellWeight
  split_ifs <;> linarith [ht.1,ht.2]

theorem tensor_partition (p : ℕ) (t : Fin p→ℝ) :
    (∑b : Fin p→Fin 2, ∏i,cellWeight (t i) (b i))=1 := by
  rw [← Fintype.prod_sum]
  simp only [cell_partition,Finset.prod_const_one]

/-- A positive partition keeps a uniform local error without multiplying by rank. -/
theorem patched_error {ι : Type*} [Fintype ι] (w v : ι→ℝ) (f e : ℝ)
    (hw : ∀i,0≤w i) (hs : ∑i,w i=1)
    (hv : ∀i,w i≠0 → |v i-f|≤e) : |(∑i,w i*v i)-f|≤e := by
  have heq : (∑i,w i*v i)-f=∑i,w i*(v i-f) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
  rw [heq]
  calc
    _ ≤ ∑i,|w i*(v i-f)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑i,w i*e := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : w i=0
      · simp [h]
      · rw [abs_mul,abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hv i h) (hw i)
    _ = e := by rw [← Finset.sum_mul,hs,one_mul]

/-- Actual Mathlib Taylor remainder on a ray, not an assumed approximation oracle.
The conversion of the multivariable derivative bound to this ray is written separately. -/
theorem ray_taylor_error (f : ℝ→ℝ) (n : ℕ) (B : ℝ) (hB : 0≤B)
    (hf : ContDiffOn ℝ (n+1) f (Set.Icc (0:ℝ) 1))
    (hd : ∀y∈Set.Icc (0:ℝ) 1,
      ‖iteratedDerivWithin (n+1) f (Set.Icc (0:ℝ) 1) y‖≤B) :
    |f 1-taylorWithinEval f n (Set.Icc (0:ℝ) 1) 0 1|≤B := by
  have hh := taylor_mean_remainder_bound (by norm_num : (0:ℝ)≤1) hf
    (by norm_num : (1:ℝ)∈Set.Icc (0:ℝ) 1) hd
  have hfact : (1:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hdiv : B/(n.factorial:ℝ)≤B := (div_le_self hB hfact)
  simp only [sub_zero,one_pow,mul_one,Real.norm_eq_abs] at hh
  exact hh.trans hdiv

/-- Explicit rank upper: no numerical threshold or unknown approximation rank. -/
theorem coordinate_bound (p n s : ℕ) (hn : 1≤n) :
    ((n+1:ℕ)^p*s^p:ℝ) ≤ ((2*s:ℕ)^p:ℝ)*(n:ℝ)^p := by
  have h : (n:ℝ)+1≤2*n := by exact_mod_cast (by omega : n+1≤2*n)
  push_cast
  calc
    ((n:ℝ)+1)^p*s^p ≤ (2*n)^p*s^p :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h p) (by positivity)
    _ = _ := by ring

/-- A SINGLE derivative order, chosen before eta is varied. -/
def excessOrder (gamma theta : ℝ) : ℕ := 1+Nat.ceil ((gamma+1)/theta)

theorem order_choice {gamma theta : ℝ} (hg : 0≤gamma) (ht : 0<theta) :
    1≤excessOrder gamma theta ∧ gamma+1≤theta*(excessOrder gamma theta:ℝ) := by
  constructor
  · simp [excessOrder]
  · have hh := Nat.le_ceil ((gamma+1)/theta)
    have hd : gamma+1≤theta*(Nat.ceil ((gamma+1)/theta):ℝ) := by
      apply (div_le_iff₀ ht).mp at hh
      nlinarith
    simp only [excessOrder,Nat.cast_add,Nat.cast_one]
    nlinarith

/-- The logarithmic mesh represents every real precision, not a subsequence. -/
def mesh (H theta t : ℝ) : ℕ := Nat.ceil (H*exp (theta*t))

theorem mesh_bounds {H theta t : ℝ} (hH : 1≤H) (ht : 0≤t) (hth : 0≤theta) :
    H*exp (theta*t)≤(mesh H theta t:ℝ) ∧
    (mesh H theta t:ℝ)≤2*H*exp (theta*t) := by
  have he : 1≤exp (theta*t) := by simpa using exp_le_exp.mpr (mul_nonneg hth ht)
  have hp : 1≤H*exp (theta*t) := by nlinarith
  constructor
  · exact Nat.le_ceil _
  · have hh := Nat.ceil_lt_add_one (show 0≤H*exp (theta*t) by linarith)
    unfold mesh
    linarith

/-- Rank/error circularity resolved: H absorbs the rank constant, q the exponents. -/
theorem error_budget {D B H theta gamma t n : ℝ} {q : ℕ}
    (hD : 0≤D) (hB : 0≤B) (hH : 1≤H) (hscale : 2*D*B≤H)
    (ht : 0≤t) (hth : 0≤theta) (hq : 1≤q)
    (hexp : gamma+1≤theta*(q:ℝ))
    (hn : H*exp (theta*t)≤n) :
    D*B*exp (gamma*t)/n^q≤exp (-t)/2 := by
  have hHp : 0<H := by linarith
  have hnpos : 0<n := lt_of_lt_of_le (mul_pos hHp (exp_pos _)) hn
  have hHq : H≤H^q := by
    simpa using pow_le_pow_right₀ hH hq
  have hpow : H*exp ((q:ℝ)*(theta*t))≤n^q := by
    calc
      _ ≤ H^q*exp ((q:ℝ)*(theta*t)) :=
        mul_le_mul_of_nonneg_right hHq (exp_nonneg _)
      _ = (H*exp (theta*t))^q := by rw [mul_pow,exp_nat_mul]
      _ ≤ n^q := pow_le_pow_left₀ (by positivity) hn q
  have he : exp ((gamma+1)*t)≤exp ((q:ℝ)*(theta*t)) := by
    apply exp_le_exp.mpr
    nlinarith
  have hmain : 2*D*B*exp ((gamma+1)*t)≤n^q := by
    calc
      _ ≤ H*exp ((q:ℝ)*(theta*t)) := mul_le_mul hscale he (exp_nonneg _) (by linarith)
      _ ≤ _ := hpow
  have hcancel : exp (-t)*exp ((gamma+1)*t)=exp (gamma*t) := by
    rw [← exp_add]
    congr 1
    ring
  apply (div_le_iff₀ (pow_pos hnpos q)).2
  have hm := mul_le_mul_of_nonneg_left hmain (exp_nonneg (-t))
  rw [← mul_assoc] at hm
  nlinarith [hcancel]

/-- Combine the comparison's rank factor with the explicit approximation error. -/
theorem rank_error_reduction {r D B n scale e : ℝ} (p q : ℕ)
    (hr : 1≤r) (hD : 0≤D) (hB : 0≤B) (hn : 0<n)
    (hscale : 0≤scale) (he : 0≤e)
    (hrank : r≤D*n^p) (herr : e≤B/n^(p+q)) :
    (1+r)*scale*e/2≤D*B*scale/n^q := by
  have hfirst : (1+r)*scale*e/2≤r*scale*e := by
    have hh := mul_le_mul_of_nonneg_right (show 1+r≤2*r by linarith)
      (mul_nonneg hscale he)
    nlinarith
  calc
    _ ≤ r*scale*e := hfirst
    _ ≤ (D*n^p)*scale*(B/n^(p+q)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hrank hscale) herr he
      positivity
    _ = _ := by rw [pow_add]; field_simp; <;> ring

/-- Actual physical-call exponent, including rank squared. -/
theorem call_budget {D H theta rho t n r K : ℝ} {p : ℕ}
    (hD : 0≤D) (hH : 0≤H) (ht : 0≤t) (hn : 0≤n) (hr : 0≤r) (hK : 0≤K)
    (hrank : r≤D*n^p) (hmesh : n≤2*H*exp (theta*t))
    (hrho : 2*(p:ℝ)*theta=rho) :
    r^2*K≤D^2*(2*H)^(2*p)*K*exp (rho*t) := by
  have hn2 := pow_le_pow_left₀ hn hmesh p
  have hbound : r≤D*(2*H*exp (theta*t))^p := hrank.trans (mul_le_mul_of_nonneg_left hn2 hD)
  have hsq : r^2≤(D*(2*H*exp (theta*t))^p)^2 :=
    pow_le_pow_left₀ hr hbound 2
  have heq : (D*(2*H*exp (theta*t))^p)^2*K = D^2*(2*H)^(2*p)*K*exp (rho*t) := by
    simp only [mul_pow,← pow_mul]
    rw [← exp_nat_mul]
    have hh : (↑(p*2):ℝ)*(theta*t)=rho*t := by push_cast; nlinarith [hrho]
    rw [hh]
    rw [Nat.mul_comm p 2]
    ring
  exact (mul_le_mul_of_nonneg_right hsq hK).trans_eq heq

/-- No loss of real scales under t=-log eta. -/
theorem log_parameter {eta : ℝ} (hpos : 0<eta) (hsmall : eta≤1) :
    0≤-log eta ∧ exp (-(-log eta))=eta := by
  constructor
  · exact neg_nonneg.mpr (log_nonpos hpos.le hsmall)
  · simpa using exp_log hpos

end ResolvableApproximation
#print axioms ResolvableApproximation.feature_card
#print axioms ResolvableApproximation.cell_partition
#print axioms ResolvableApproximation.cell_nonnegative
#print axioms ResolvableApproximation.tensor_partition
#print axioms ResolvableApproximation.patched_error
#print axioms ResolvableApproximation.ray_taylor_error
#print axioms ResolvableApproximation.coordinate_bound
#print axioms ResolvableApproximation.order_choice
#print axioms ResolvableApproximation.mesh_bounds
#print axioms ResolvableApproximation.error_budget
#print axioms ResolvableApproximation.rank_error_reduction
#print axioms ResolvableApproximation.call_budget
#print axioms ResolvableApproximation.log_parameter
