import Mathlib.Tactic
import Mathlib.RingTheory.Algebraic.Basic

namespace RealAddresses
open Polynomial
noncomputable section

theorem transcendental_polynomial_injective (t : ℝ) (ht : Transcendental ℚ t) :
    Function.Injective (Polynomial.aeval t : ℚ[X] →ₐ[ℚ] ℝ) :=
  transcendental_iff_injective.mp ht

/-- Real-query multiplication is exactly a shift in an unbounded polynomial module. -/
theorem shift_evaluation (t : ℝ) (P Q : ℚ[X]) :
    Polynomial.aeval t (P-X*Q)=Polynomial.aeval t P-t*Polynomial.aeval t Q := by simp

theorem shift_coeff_zero (P Q : ℚ[X]) : (P-X*Q).coeff 0=P.coeff 0 := by simp

theorem shift_coeff_succ (P Q : ℚ[X]) (i : ℕ) :
    (P-X*Q).coeff (i+1)=P.coeff (i+1)-Q.coeff i := by simp

/-- Transcendental coordinates permit genuine coincident projections. -/
theorem real_address_collision (t : ℝ) : t-t*1=0-t*0 := by ring

/-- Nonnegative polynomial boxes have a literal hole at their lower endpoint. -/
theorem box_first_gap (t : ℝ) (ht : 0≤t) (ht1 : t≤1) (m : ℕ)
    (a : Fin (m+1) → ℕ) (ha : ∃ i, 0<a i) :
    t^m≤∑ i, (a i:ℝ)*t^(i:ℕ) := by
  classical
  obtain ⟨i,hi⟩:=ha
  have ha1 : (1:ℝ)≤a i := by exact_mod_cast hi
  have hp : t^m≤t^(i:ℕ) := pow_le_pow_of_le_one ht ht1 (Nat.le_of_lt_succ i.isLt)
  have hs : (a i:ℝ)*t^(i:ℕ)≤∑ j, (a j:ℝ)*t^(j:ℕ) :=
    Finset.single_le_sum (f:=fun j : Fin (m+1) => (a j:ℝ)*t^(j:ℕ)) (fun j _ => by positivity) (Finset.mem_univ i)
  have hm:=mul_le_mul_of_nonneg_right ha1 (pow_nonneg ht (i:ℕ))
  nlinarith

theorem hole_covering_cost (a d w : ℝ) (hd : 0≤d)
    (ha : a=0 ∨ d≤a) (hw : |a-d/2|≤w) : d/2≤w := by
  rcases ha with ha|ha
  · rw [ha,zero_sub,abs_neg,abs_of_nonneg (by positivity)] at hw
    exact hw
  · have h:=abs_le.mp hw
    linarith

/-- Packing is about physical spacing, not just the cardinal of a symbolic set. -/
theorem spacing_span (x : ℕ → ℝ) (g : ℝ) (n : ℕ)
    (hg : ∀ k<n, g≤x (k+1)-x k) : (n:ℝ)*g≤x n-x 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h:=ih (fun k hk => hg k (Nat.lt_succ_of_lt hk))
    have hn:=hg n (Nat.lt_succ_self n)
    push_cast
    linarith

/-- Finite reduction of a sumset growth theorem to a distortion obstruction.
The sumset growth hypothesis is explicit, NOT a new axiom or a proved theorem here. -/
theorem growth_requires_distortion (N P H c C G : ℝ)
    (hN : 0≤N) (hH : 0<H) (hG : 0≤G)
    (hcover : c≤N*H) (hgrowth : N*G≤P) (hpack : P*H≤C) : c*G≤C := by
  have h1:=mul_le_mul_of_nonneg_right hgrowth hH.le
  have h2:=mul_le_mul_of_nonneg_right hcover hG
  nlinarith

theorem polynomial_box_log_count (m : ℝ) :
    (m+1)^2-m^2=2*m+1 := by ring

/-- The raw box tradeoff: noise spacing bounds m^2, while its endpoint hole
shrinks only exponentially in m. It cannot certify a positive power gain. -/
theorem raw_box_tradeoff (m L c C logw : ℝ) (hm : 0≤m)
    (hL : 0≤L) (hc : 0≤c) (hscale : m^2≤L)
    (hwidth : -c*m-C≤logw) : -c*Real.sqrt L-C≤logw := by
  have hs:=Real.sq_sqrt hL
  have hroot:=Real.sqrt_nonneg L
  have hml : m≤Real.sqrt L := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hml hc]
theorem quadratic_budget_floor (m c : ℝ) :
    -(2/3:ℝ)*c^2≤(3/2:ℝ)*m^2-2*c*m := by
  nlinarith [sq_nonneg (m-2*c/3)]

theorem raw_separate_budget (b L m c C : ℝ)
    (hb : L+(3/2:ℝ)*m^2-2*c*m-C≤b) :
    L-(2/3:ℝ)*c^2-C≤b := by
  linarith [quadratic_budget_floor m c]
end
end RealAddresses
#print axioms RealAddresses.transcendental_polynomial_injective
#print axioms RealAddresses.shift_evaluation
#print axioms RealAddresses.shift_coeff_zero
#print axioms RealAddresses.shift_coeff_succ
#print axioms RealAddresses.real_address_collision
#print axioms RealAddresses.box_first_gap
#print axioms RealAddresses.hole_covering_cost
#print axioms RealAddresses.spacing_span
#print axioms RealAddresses.growth_requires_distortion
#print axioms RealAddresses.polynomial_box_log_count
#print axioms RealAddresses.raw_box_tradeoff

#print axioms RealAddresses.quadratic_budget_floor
#print axioms RealAddresses.raw_separate_budget
