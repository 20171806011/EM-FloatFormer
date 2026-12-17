import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace M2Merge
variable {ι : Type*}

/-- Finite local capacity inequality with true weighted pairs rather than
counting hidden old branches as messages. Input distances are squared. -/
theorem pair_cap (s : Finset ι) (w : ι → ℝ) (d : ι → ι → ℝ)
    (rad2 cap : ℝ) (hr : 0≤rad2) (hw : ∀ i ∈ s, 0≤w i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, 0≤d i j)
    (hc : ∀ i ∈ s, ∑ j ∈ s, (if d i j ≤ rad2 then w j else 0) ≤ cap) :
    rad2*(∑ i ∈ s,w i)^2 ≤ rad2*cap*(∑ i ∈ s,w i) +
      ∑ i ∈ s, ∑ j ∈ s, w i*w j*d i j := by
  let M : ℝ := ∑ i ∈ s, w i
  have row (i : ι) (hi : i ∈ s) :
      rad2*M ≤ rad2*cap+∑ j ∈ s, w j*d i j := by
    have by_pair (j : ι) (hj : j ∈ s) :
        rad2*w j ≤ rad2*(if d i j ≤ rad2 then w j else 0)+w j*d i j := by
      split_ifs with h
      · have := mul_nonneg (hw j hj) (hd i hi j hj)
        linarith
      · have := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge h)) (hw j hj)
        linarith
    have ss : ∑ j ∈ s, rad2*w j ≤
        ∑ j ∈ s, (rad2*(if d i j ≤ rad2 then w j else 0)+w j*d i j) :=
      Finset.sum_le_sum by_pair
    rw [←Finset.mul_sum, Finset.sum_add_distrib, ←Finset.mul_sum] at ss
    have hh := mul_le_mul_of_nonneg_left (hc i hi) hr
    dsimp [M]
    exact ss.trans (add_le_add_left hh _)
  have gather (i : ι) (hi : i ∈ s) :
      w i*(rad2*M) ≤ w i*(rad2*cap)+∑ j ∈ s, w i*w j*d i j := by
    have h := mul_le_mul_of_nonneg_left (row i hi) (hw i hi)
    rw [mul_add] at h
    rw [Finset.mul_sum (s:=s) (f:=fun j => w j*d i j)] at h
    simpa only [mul_assoc] using h
  have h := Finset.sum_le_sum gather
  rw [←Finset.sum_mul, Finset.sum_add_distrib, ←Finset.sum_mul] at h
  change M*(rad2*M) ≤ M*(rad2*cap)+_ at h
  calc
    rad2*M^2 = M*(rad2*M) := by ring
    _ ≤ M*(rad2*cap)+(∑ i ∈ s, ∑ j ∈ s, w i*w j*d i j) := h
    _ = rad2*cap*M+(∑ i ∈ s, ∑ j ∈ s, w i*w j*d i j) := by ring

theorem local_from_pairs (M cap D rad2 : ℝ) (hM : 0<M) (hr : 0<rad2)
    (h : rad2*M^2 ≤ rad2*cap*M+D) :
    M ≤ cap+D/(rad2*M) := by
  have k : (cap+D/(rad2*M))*(rad2*M)=rad2*cap*M+D := by
    rw [add_mul, div_mul_cancel₀ _ (mul_ne_zero hr.ne' hM.ne')]
    ring
  apply (le_of_mul_le_mul_right _ (mul_pos hr hM))
  rw [k]
  calc M*(rad2*M) = rad2*M^2 := by ring
       _ ≤ _ := h

/-- If near and far scores are separated at radius K, the tunable far
coefficient can be absorbed in the *same* global risk budget. -/
theorem risk_closure (A Q F M C : ℝ) (hC : 0≤C)
    (haf : 0≤A+F) (hq : Q≤C*(A+F)) (hp : A≤M+Q/(2*C+2)) :
    Q ≤ 2*C*(M+F) := by
  have pos : 0<2*C+2 := by linarith
  have H := (div_le_div_iff_of_pos_right pos).2 hq
  have qhalf : C*(A+F)/(2*C+2) ≤ (A+F)/2 := by
    apply (div_le_iff₀ pos).2
    nlinarith only [haf]
  have hb : A ≤ M+(A+F)/2 := hp.trans (add_le_add_right (H.trans qhalf) _)
  have hb' : A+F ≤ 2*(M+F) := by linarith only [hb]
  exact hq.trans (by have := mul_le_mul_of_nonneg_left hb' hC; linarith only [this])

/-- Finite weighted Markov estimate with units unchanged. -/
theorem weighted_bad_mass (s : Finset ι) (w c : ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ s, 0≤w i) (hc : ∀ i ∈ s, 0≤c i) :
    b*(∑ i ∈ s, if b≤c i then w i else 0) ≤ ∑ i ∈ s, w i*c i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with h
  · have hh := mul_le_mul_of_nonneg_right h (hw i hi)
    linarith only [hh]
  · rw [mul_zero]
    exact mul_nonneg (hw i hi) (hc i hi)

/-- Count based rate conclusion with arbitrary non-power-law N and Q. x is
the nonnegative boundary remainder r^(8/3), represented by x^3 = r^8. -/
theorem nonuniform_rate (N Q C r x c : ℝ) (hn : 0≤N) (hq : 0≤Q) (hC : 0≤C)
    (hpow : x^3=r^8)
    (hpack : c≤N^4*Q^3) (hcost : Q≤C*(N*r^4+x)) :
    c≤(2*C)^3*N^7*r^12 ∨ c≤(2*C)^3*N^4*r^8 := by
  by_cases h : x≤N*r^4
  · left
    have hQ : Q≤(2*C)*(N*r^4) := hcost.trans (by
      have := mul_le_mul_of_nonneg_left (show N*r^4+x≤2*(N*r^4) by linarith) hC
      linarith only [this])
    have hP := pow_le_pow_left₀ hq hQ 3
    exact hpack.trans (calc
      N^4*Q^3 ≤ N^4*((2*C)*(N*r^4))^3 := mul_le_mul_of_nonneg_left hP (pow_nonneg hn 4)
      _ = _ := by ring)
  · right
    have hQ : Q≤(2*C)*x := hcost.trans (by
      have := mul_le_mul_of_nonneg_left (show N*r^4+x≤2*x by linarith) hC
      linarith only [this])
    have hP := pow_le_pow_left₀ hq hQ 3
    exact hpack.trans (calc
      N^4*Q^3 ≤ N^4*((2*C)*x)^3 := mul_le_mul_of_nonneg_left hP (pow_nonneg hn 4)
      _ = (2*C)^3*N^4*x^3 := by ring
      _ = _ := by rw [hpow])

/-- Equal-width branch of the rate optimization, where a,b,n are the
nonnegative powers of h,Q,N in r, and a≤1. -/
theorem uniform_rate_exponents (a q n : ℝ) (hq : 3-a≤q)
    (hcurv : q≤4*a) (hpack : 2*a+q≤2*n) : 9≤5*n := by linarith

end M2Merge

#print axioms M2Merge.pair_cap
#print axioms M2Merge.local_from_pairs
#print axioms M2Merge.risk_closure
#print axioms M2Merge.weighted_bad_mass
#print axioms M2Merge.nonuniform_rate
#print axioms M2Merge.uniform_rate_exponents
