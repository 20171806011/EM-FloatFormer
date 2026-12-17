import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Two-state stochastic rows and a binary terminal test giving a nonzero
pointwise error lower bound, even with seed and hidden fresh randomization.
All probabilities in this file are real numbers. -/
noncomputable section
namespace Pulse
open Finset

abbrev Prob (x : ℝ) := 0 ≤ x ∧ x ≤ 1

structure Row where
  a : ℝ
  b : ℝ
  lo : Prob a
  hi : Prob (a+b)

def Row.atP (f : Row) (x : ℝ) := f.a + f.b*x

theorem blend {r a b : ℝ} (hr : Prob r) (ha : Prob a) (hb : Prob b) :
    Prob ((1-r)*a+r*b) := by
  constructor
  · exact add_nonneg (mul_nonneg (by linarith [hr.2]) ha.1) (mul_nonneg hr.1 hb.1)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ha.2),
      mul_nonneg hr.1 (sub_nonneg.mpr hb.2)]

theorem valid (f : Row) {x : ℝ} (h : Prob x) : Prob (f.atP x) := by
  rw [show f.atP x = (1-x)*f.a+x*(f.a+f.b) by unfold Row.atP; ring]
  exact blend h f.lo f.hi

theorem slope (f : Row) : |f.b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [f.lo.2, f.hi.1], by linarith [f.lo.1, f.hi.2]⟩

theorem diff (f : Row) (u v : ℝ) : f.atP u - f.atP v = f.b * (u-v) := by
  unfold Row.atP
  ring

theorem shrink (f : Row) (u v : ℝ) : |f.atP u - f.atP v| ≤ |u-v| := by
  rw [diff, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (slope f)

theorem commutator (f g : Row) (x : ℝ) :
    |f.atP (f.atP (g.atP x)) - g.atP (f.atP (f.atP x))| ≤ 1-f.b^2 := by
  let A := f.a*(1+f.b)
  let B := (1-(f.a+f.b))*(1+f.b)
  have hn : 0 ≤ 1+f.b := by linarith [(abs_le.mp (slope f)).1]
  have hA : 0 ≤ A := mul_nonneg f.lo.1 hn
  have hB : 0 ≤ B := mul_nonneg (sub_nonneg.mpr f.hi.2) hn
  have decomp : f.atP (f.atP (g.atP x)) - g.atP (f.atP (f.atP x)) =
      A*(1-(g.a+g.b))-B*g.a := by unfold Row.atP A B; ring
  rw [decomp, show 1-f.b^2 = A+B by unfold A B; ring]
  refine abs_le.mpr ⟨?_,?_⟩
  · nlinarith [mul_nonneg hA (sub_nonneg.mpr g.hi.2),
      mul_nonneg hB (sub_nonneg.mpr g.lo.2)]
  · nlinarith [mul_nonneg hA g.hi.1, mul_nonneg hB g.lo.1]

/-- f=(tag 0, input 0), g=(tag 0, input 1), h=(tag 1, input 0).
    The tag string for the first six writes is 000100. -/
def first (f g h : Row) (x : ℝ) := f.atP (f.atP (h.atP (f.atP (f.atP (g.atP x)))))
def third (f g h : Row) (x : ℝ) := f.atP (f.atP (h.atP (g.atP (f.atP (f.atP x)))))

theorem at_six (f g h : Row) (x : ℝ) :
    |first f g h x - third f g h x| ≤ 1/4 := by
  unfold first third
  rw [diff, diff, ← mul_assoc, ← sq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hx := (shrink h (f.atP (f.atP (g.atP x))) (g.atP (f.atP (f.atP x)))).trans
    (commutator f g x)
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
    (by nlinarith [sq_nonneg (f.b^2-1/2)])

def tail : List Row → ℝ → ℝ
  | [], x => x
  | r::rs, x => tail rs (r.atP x)

theorem tail_shrinks (rs : List Row) (x y : ℝ) : |tail rs x - tail rs y| ≤ |x-y| := by
  induction rs generalizing x y with
  | nil => exact le_rfl
  | cons r rs ih => exact (ih (r.atP x) (r.atP y)).trans (shrink r x y)

theorem tail_valid (rs : List Row) {x : ℝ} (hx : Prob x) : Prob (tail rs x) := by
  induction rs generalizing x with
  | nil => exact hx
  | cons r rs ih => exact ih (valid r hx)

structure Decision where
  coin : ℝ
  ok : Prob coin
  yes : Bool → ℝ → ℝ
  range : ∀ i y, Prob (yes i y)

/-- `vote` is the probability of declaring the third pulse.  A skipped
    reading can be modeled by ignoring its value. -/
def vote (d : Decision) (z : Bool → ℝ) (ξ : ℝ) :=
  (1-d.coin)*d.yes false (z false + ξ) + d.coin*d.yes true (z true + ξ)

def forced (d : Decision) := (1-d.coin)*d.yes false 0 + d.coin*d.yes true 0

theorem forced_bound (d : Decision) (z : Bool → ℝ) :
    forced d ≤ vote d z (-z false) + vote d z (-z true) ∧
    1-forced d ≤ (1-vote d z (-z false))+(1-vote d z (-z true)) := by
  simp only [forced, vote, add_neg_cancel]
  have a := d.range true (z true + -z false)
  have b := d.range false (z false + -z true)
  constructor
  · linarith [mul_nonneg d.ok.1 a.1, mul_nonneg (sub_nonneg.mpr d.ok.2) b.1]
  · linarith [mul_nonneg d.ok.1 (sub_nonneg.mpr a.2),
      mul_nonneg (sub_nonneg.mpr d.ok.2) (sub_nonneg.mpr b.2)]

def answer (d : Bool → Decision) (x : ℝ) (z : Bool → ℝ) (ξ : ℝ) :=
  (1-x)*vote (d false) z ξ + x*vote (d true) z ξ

def action (d : Bool → Decision) : Row where
  a := forced (d false)
  b := forced (d true) - forced (d false)
  lo := blend (d false).ok ((d false).range _ _) ((d false).range _ _)
  hi := by
    rw [add_sub_cancel]
    exact blend (d true).ok ((d true).range _ _) ((d true).range _ _)

theorem answer_bound (d : Bool → Decision) {x : ℝ} (hx : Prob x) (z : Bool → ℝ) :
    (action d).atP x ≤ answer d x z (-z false) + answer d x z (-z true) ∧
    1-(action d).atP x ≤ (1-answer d x z (-z false))+(1-answer d x z (-z true)) := by
  have l := forced_bound (d false) z
  have r := forced_bound (d true) z
  have a := sub_nonneg.mpr hx.2
  simp only [answer, Row.atP, action]
  constructor
  · linarith [mul_le_mul_of_nonneg_left l.1 a, mul_le_mul_of_nonneg_left r.1 hx.1]
  · linarith [mul_le_mul_of_nonneg_left l.2 a, mul_le_mul_of_nonneg_left r.2 hx.1]

def risk (d : Bool → Decision) (x y : ℝ) (A B : Bool → ℝ) :=
  answer d x A (-A false) + answer d x A (-A true) +
    (1-answer d y B (-B false)) + (1-answer d y B (-B true))

theorem four_tests (d : Bool → Decision) {x y : ℝ} (hx : Prob x) (hy : Prob y)
    (A B : Bool → ℝ) : 1-|x-y| ≤ risk d x y A B := by
  have p := (answer_bound d hx A).1
  have q := (answer_bound d hy B).2
  have g := (abs_le.mp (shrink (action d) x y)).1
  unfold risk
  linarith

theorem per_seed (f g h : Row) (rs : List Row) {x : ℝ} (hx : Prob x)
    (d : Bool → Decision) (A B : Bool → ℝ) :
    3/4 ≤ risk d (tail rs (first f g h x)) (tail rs (third f g h x)) A B := by
  have a : Prob (first f g h x) :=
    valid f (valid f (valid h (valid f (valid f (valid g hx)))))
  have b : Prob (third f g h x) :=
    valid f (valid f (valid h (valid g (valid f (valid f hx)))))
  have r := four_tests d (tail_valid rs a) (tail_valid rs b) A B
  have t := (tail_shrinks rs _ _).trans (at_six f g h x)
  linarith

theorem average {S : Type} [Fintype S] (p r : S → ℝ)
    (hn : ∀ s, 0 ≤ p s) (ht : ∑ s, p s = 1) (h : ∀ s, 3/4 ≤ r s) :
    3/4 ≤ ∑ s, p s * r s := by
  calc
    3/4 = (∑ s, p s) * (3/4) := by rw [ht, one_mul]
    _ = ∑ s, p s * (3/4) := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hn i)

#print axioms blend
#print axioms valid
#print axioms slope
#print axioms diff
#print axioms shrink
#print axioms commutator
#print axioms at_six
#print axioms tail_shrinks
#print axioms tail_valid
#print axioms forced_bound
#print axioms answer_bound
#print axioms four_tests
#print axioms per_seed
#print axioms average

end Pulse
