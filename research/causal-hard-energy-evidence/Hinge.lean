import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite comparison of confidence laws. Extend the sorted support t by
    arbitrary increasing knots outside the finite range. No limits used. -/

noncomputable section
namespace Hard
open Finset

def hinge (a x : ℝ) := max 0 (x-a)
def slope (t f : ℕ → ℝ) (i : ℕ) := (f (i+1) - f i) / (t (i+1) - t i)
def prev (t f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => slope t f i

def fit (t f : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => f 0
  | i+1 => fun x =>
    fit t f i x - (prev t f i - slope t f i) * hinge (t i) x

variable (t f : ℕ → ℝ)

theorem fit_tail (inc : StrictMono t) (n : ℕ) (x : ℝ) (hx : t n ≤ x) :
    fit t f n x = f n + prev t f n * (x - t n) := by
  induction n with
  | zero => simp [fit,prev]
  | succ n ih =>
    have z := inc (Nat.lt_succ_self n)
    have hz := z.le.trans hx
    have d : slope t f n * (t (n+1)-t n) = f (n+1)-f n :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr z.ne')
    simp only [fit,ih hz,hinge,max_eq_right (sub_nonneg.mpr hz),prev]
    linarith

theorem fit_knot (inc : StrictMono t) {i n : ℕ} (hi : i ≤ n) :
    fit t f n (t i) = f i := by
  induction n, hi using Nat.le_induction with
  | base => rw [fit_tail t f inc _ _ le_rfl]; ring
  | succ n hi ih =>
    simp only [fit,ih,hinge,max_eq_left (sub_nonpos.mpr (inc.monotone hi))]
    ring

def avg (n : ℕ) (p t : ℕ → ℝ) (g : ℝ → ℝ) :=
  ∑ i ∈ range (n+1), p i * g (t i)

theorem next_fit (p : ℕ → ℝ) (n j : ℕ) :
    avg n p t (fit t f (j+1)) =
      avg n p t (fit t f j) -
        (prev t f j-slope t f j) * avg n p t (hinge (t j)) := by
  unfold avg
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [fit]
  ring

theorem finite_order (p q : ℕ → ℝ) (n : ℕ) (inc : StrictMono t)
    (mass : (∑ i ∈ range (n+1), p i) = ∑ i ∈ range (n+1), q i)
    (shape : ∀ i < n, slope t f i ≤ prev t f i)
    (calls : ∀ i < n, avg n q t (hinge (t i)) ≤ avg n p t (hinge (t i))) :
    (∑ i ∈ range (n+1), p i * f i) ≤ ∑ i ∈ range (n+1), q i * f i := by
  have z : ∀ j ≤ n, avg n p t (fit t f j) ≤ avg n q t (fit t f j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [avg,fit,← sum_mul,mass]
      exact le_rfl
    | succ j ih =>
      intro k
      rw [next_fit,next_fit]
      exact sub_le_sub (ih (by omega))
        (mul_le_mul_of_nonneg_left (calls j k) (sub_nonneg.mpr (shape j k)))
  have eq : ∀ r, avg n r t (fit t f n) = ∑ i ∈ range (n+1), r i * f i := by
    intro r
    apply sum_congr rfl
    intro i hi
    rw [fit_knot t f inc (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [← eq p,← eq q]
  exact z n le_rfl

/-- The reverse test needs only abstention losses. -/
theorem hinge_loss (z a : ℝ) :
    min (min z (1-z)) (1-a) = (1-a)-hinge a (max z (1-z)) := by
  unfold hinge
  rcases le_total z (1-z) with h | h
  · rw [min_eq_left h,max_eq_right h]
    rcases le_total z (1-a) with r | r
    · rw [min_eq_left r,max_eq_right (by linarith : 0 ≤ (1-z)-a)]; ring
    rw [min_eq_right r,max_eq_left (by linarith : (1-z)-a ≤ 0)]; ring
  rw [min_eq_right h,max_eq_left h]
  rcases le_total (1-z) (1-a) with r | r
  · rw [min_eq_left r,max_eq_right (by linarith : 0 ≤ z-a)]; ring
  rw [min_eq_right r,max_eq_left (by linarith : z-a ≤ 0)]; ring

end Hard
#print axioms Hard.fit_tail
#print axioms Hard.fit_knot
#print axioms Hard.next_fit
#print axioms Hard.finite_order
#print axioms Hard.hinge_loss
