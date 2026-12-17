import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- D=d+1.  The input counts are generic, not probabilities: we require the
extension recurrence of the prefix-conditioned forbidden-word argument. -/
namespace BurstBudget
open Finset

theorem grow {a : ℕ → ℝ} {d n : ℕ} {m q : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hq : 0 < q) (hq' : q ≤ 2)
    (bound : m ≤ (2-q)*q^d)
    (step : ∀ i < n, 2*a i ≤ a (i+1) + (if d ≤ i then m*a (i-d) else 0))
    (i : ℕ) (hi : i < n) : q*a i ≤ a (i+1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hs := step i hi
    by_cases he : d ≤ i
    · rw [ite_eq_left he] at hs
      have mul : ∀ j, i-d+j ≤ i → q^j*a (i-d) ≤ a (i-d+j) := by
        intro j hj
        induction j with
        | zero => simp
        | succ j hj' =>
          have h1 := mul_le_mul_of_nonneg_left (hj' (by omega)) hq.le
          have h2 := ih (i-d+j) (by omega) (by omega)
          rw [pow_succ',mul_assoc]
          exact h1.trans h2
      have ht := mul d (by omega)
      rw [Nat.sub_add_cancel he] at ht
      have hh := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hq')
      have hb := mul_le_mul_of_nonneg_right bound (ha (i-d))
      linarith only [hs,hh,hb]
    · rw [ite_eq_right he] at hs
      linarith only [hs,mul_le_mul_of_nonneg_right hq' (ha i)]

theorem threshold (d : ℕ) :
    let D : ℝ := (d:ℝ)+1
    (2:ℝ)^(d+1)/(4*D) ≤ (2-(2-1/D))*(2-1/D)^d := by
  intro D
  have hp : 0 < D := by unfold D; positivity
  have hu : (1:ℝ) ≤ D := by unfold D; simp
  have hl : -2 ≤ -(1/(2*D)) := by
    have h : 1/(2*D) ≤ (2:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hb := one_add_mul_le_pow hl d
  have half : (1:ℝ)/2 ≤ 1+d*(-(1/(2*D))) := by
    field_simp
    unfold D
    linarith
  have hbase : 2-1/D = 2*(1+ -(1/(2*D))) := by field_simp; ring
  have hu' : (2:ℝ)^(d+1)/(4*D) = (2:ℝ)^d/D * (1/2) := by
    rw [pow_succ]
    field_simp
    norm_num
  rw [hu',show 2-(2-1/D)=1/D by ring,hbase,mul_pow,←mul_assoc]
  rw [show 1/D*2^d=2^d/D by ring]
  exact mul_le_mul_of_nonneg_left (half.trans hb) (by positivity)

theorem unavoidable {a : ℕ → ℝ} {d n : ℕ} {m : ℝ} (ha : ∀ i, 0 ≤ a i)
    (ha0 : 0 < a 0) (hn : a n = 0)
    (step : ∀ i < n, 2*a i ≤ a (i+1) + (if d ≤ i then m*a (i-d) else 0)) :
    (2:ℝ)^(d+1)/(4*((d:ℝ)+1)) < m := by
  by_contra! h
  let D := (d:ℝ)+1
  have hp : 0 < D := by unfold D; positivity
  have hu : (1:ℝ) ≤ D := by unfold D; simp
  have hq : 0 < 2-1/D := by
    have : 1/D < (2:ℝ) := by rw [div_lt_iff₀ hp]; linarith
    linarith
  have hq' : 2-1/D ≤ 2 := sub_le_self _ (by positivity)
  have hit := grow ha hq hq' (h.trans (threshold d)) step
  have hpos : ∀ i ≤ n, 0 < a i := by
    intro i hi
    induction i with
    | zero => exact ha0
    | succ i ih => exact (mul_pos hq (ih (by omega))).trans_le (hit i hi)
  exact (hpos n le_rfl).ne hn.symm

theorem clocks (s l j k r : ℕ) (h : s-1 + 2*l ≤ r) (hj : j < s) (hk : k ≤ l) :
    j+k ≤ r-l := by omega

theorem infer_trigger {r j j' k : ℕ} (ht : r+2*j+k = r+2*j'+k) : j=j' := by omega

theorem sum_expanding (l : ℕ) :
    (∑ k ∈ range l, (2:ℕ)^(k+1)) + 2 = 2*2^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,pow_succ _ l]
    omega

theorem burst_count (l q : ℕ) :
    ∑ k ∈ range l, (2:ℕ)^(q+(k+1)) ≤ 2*2^(q+l) := by
  simp_rw [pow_add (2:ℕ) q]
  rw [←mul_sum,←mul_assoc,Nat.mul_comm 2 (2^q),mul_assoc]
  exact Nat.mul_le_mul_left _ (by have := sum_expanding l; omega)

end BurstBudget
