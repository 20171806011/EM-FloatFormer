import Assembly
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Buy
open Finset

/-- The common terminal decision after both attempts. A true hit is a
    disagreement, not an erasure. -/
def both (r n h : ℝ) (a b : Bool) :=
  if b then (if a then 2*h-n else h-r*n) else 0

/-- A-first: on a hit, flip immediately with probability s. Otherwise
    buy B; also buy B if there was no A hit. First price not yet charged. -/
def startA (r c s n h : ℝ) (a b : Bool) :=
  if a then s*(2*h-n) + (1-s)*(both r n h a b - c*n)
  else both r n h a b - c*n

/-- B-first: always continue if B hits. If not, keep unless a coin of
    probability t asks for A; upon an A hit in that branch, flip. -/
def startB (r c t n h : ℝ) (a b : Bool) :=
  if b then both r n h a b - c*n
  else t*((if a then 2*h-n else 0) - c*n)

def stopA (r n h : ℝ) (a : Bool) := if a then h-(1-r)*n else 0
def stopB (r n h : ℝ) (b : Bool) := if b then h-r*n else 0
def moreA (c s n : ℝ) (a : Bool) := if a then c*(1-s)*n else c*n
def moreB (c t n : ℝ) (b : Bool) := if b then c*n else c*t*n

/-- Pointwise lower bound for any legal mixture with a mismatch flip
    probability inside the abstention interval. No cross-law assumption. -/
theorem cell_safe (a b : Bool) {r c u s t n h : ℝ} (pos : 0 ≤ h) (up : h ≤ n)
    (lo : r ≤ u*s+(1-u)*t) (hi : u*s+(1-u)*t ≤ 1-r) :
    stopA r n h a + stopB r n h b - (u*moreA c s n a + (1-u)*moreB c t n b)
      ≤ u*startA r c s n h a b + (1-u)*startB r c t n h a b := by
  cases a <;> cases b <;>
    simp only [stopA,stopB,moreA,moreB,startA,startB,both,Bool.false_eq_true,
      ite_false,ite_true] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) pos,mul_nonneg (sub_nonneg.mpr hi)
      (sub_nonneg.mpr up)]

abbrev Mat := Fin 3 → Fin 3 → ℝ
def hit (i : Fin 3) : Bool := decide (i=2)
def playA (r c s : ℝ) (w z : Mat) :=
  (∑ i, ∑ j, startA r c s (w i j) (z i j) (hit i) (hit j)) - c
def playB (r c t : ℝ) (w z : Mat) :=
  (∑ i, ∑ j, startB r c t (w i j) (z i j) (hit i) (hit j)) - c
def play (r c u s t : ℝ) (w z : Mat) :=
  u*playA r c s w z + (1-u)*playB r c t w z

def slope (u s t a b : ℝ) := 1+u*(1-s*a)+(1-u)*(b+t*(1-b))

theorem guarantee {w z : Mat} {r c u s t : ℝ}
    (nn : ∀ i j, 0 ≤ z i j ∧ z i j ≤ w i j) (unit : ∑ i, rows w i = 1)
    (lo : r ≤ u*s+(1-u)*t) (hi : u*s+(1-u)*t ≤ 1-r) :
    (rows z 2 - (1-r)*rows w 2) + (cols z 2 - r*cols w 2)
      - slope u s t (rows w 2) (cols w 2)*c ≤ play r c u s t w z := by
  have step : (∑ i, ∑ j, (stopA r (w i j) (z i j) (hit i) +
        stopB r (w i j) (z i j) (hit j) -
        (u*moreA c s (w i j) (hit i)+(1-u)*moreB c t (w i j) (hit j)))) ≤
      (∑ i, ∑ j, (u*startA r c s (w i j) (z i j) (hit i) (hit j) +
        (1-u)*startB r c t (w i j) (z i j) (hit i) (hit j))) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      cell_safe _ _ (nn i j).1 (nn i j).2 lo hi
  unfold play playA playB slope
  simp [Fin.sum_univ_three,hit,rows,cols,stopA,stopB,moreA,moreB] at step unit ⊢
  linear_combination step + (u*c+(1-u)*t*c)*unit

end Buy
end
#print axioms Buy.cell_safe
#print axioms Buy.guarantee
