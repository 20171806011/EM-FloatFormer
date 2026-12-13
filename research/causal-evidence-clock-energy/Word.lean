import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section
namespace Pace

/-- Switching coefficient a and occupied holding power h, in normalized units. -/
structure Clock where
  a : ℝ
  h : ℝ
  pos : 0 < a

def cost (c : Clock) (x : ℝ) : ℝ := c.a/x + c.h*x
def good (w : List ℝ) : Prop := ∀ x ∈ w, 0 < x
def flat (c : Clock) (w : List ℝ) : ℝ :=
  c.a * (w.length:ℝ)^2/w.sum + c.h*w.sum
def full (c : Clock) (w : List ℝ) : ℝ := (w.map (cost c)).sum
def flatten (w : List ℝ) : List ℝ := List.replicate w.length (w.sum/w.length)

theorem cost_tight {c : Clock} {D x y : ℝ} (hh : 0 ≤ c.h) (hD : c.h*D^2 ≤ c.a)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ D) : cost c y ≤ cost c x := by
  have yp := hx.trans_le hxy
  have h1 : x*y ≤ D^2 := by rw [sq]; gcongr <;> linarith
  have h2 := (mul_le_mul_of_nonneg_left h1 hh).trans hD
  unfold cost
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h2)]

theorem good_cons {x : ℝ} {w : List ℝ} : good (x::w) ↔ 0 < x ∧ good w := by
  simp [good]

theorem flat_step (c : Clock) (x : ℝ) (w : List ℝ) (hx : 0 < x) (hw : good w) :
    cost c x + flat c w - flat c (x::w) =
      c.a*(w.sum-(w.length:ℝ)*x)^2/(x*w.sum*(x+w.sum)) := by
  by_cases he : w = []
  · subst w
    simp [flat,cost]
  have hv := List.sum_pos w hw he
  unfold cost flat
  rw [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem flat_le_step (c : Clock) {x : ℝ} {w : List ℝ} (hx : 0 < x) (hw : good w) :
    flat c (x::w) ≤ cost c x + flat c w := by
  apply sub_nonneg.mp
  rw [flat_step c x w hx hw]
  have hv : 0 ≤ w.sum := by
    by_cases he : w = []
    · simp [he]
    exact (List.sum_pos w hw he).le
  have ha := c.pos
  positivity

theorem full_cons (c : Clock) (x : ℝ) (w : List ℝ) :
    full c (x::w) = cost c x + full c w := by simp [full]

theorem flat_lower (c : Clock) (w : List ℝ) (hw : good w) : flat c w ≤ full c w := by
  induction w with
  | nil => simp [flat,full]
  | cons x w ih =>
    obtain ⟨hx,ht⟩ := good_cons.mp hw
    rw [full_cons]
    exact (flat_le_step c hx ht).trans (by gcongr; exact ih ht)

theorem flatten_exact (c : Clock) (w : List ℝ) (hw : good w) :
    good (flatten w) ∧ (flatten w).length = w.length ∧ (flatten w).sum = w.sum ∧
      full c (flatten w) = flat c w := by
  by_cases he : w = []
  · simp [he,flatten,full,flat,good]
  have hv := List.sum_pos w hw he
  have hn : (0:ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr he
  refine ⟨?_, by simp [flatten], ?_, ?_⟩
  · intro x hx
    rw [(List.mem_replicate.mp hx).2]
    positivity
  · rw [flatten,List.sum_replicate,nsmul_eq_mul]
    field_simp
  · rw [full,flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul,flat,cost]
    field_simp

theorem pair_dispersion (c : Clock) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    full c [y,z] - flat c [y,z] = c.a*(y-z)^2/(y*z*(y+z)) := by
  simp [full,flat,cost]
  field_simp
  ring

theorem pair_strict (c : Clock) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hne : y ≠ z) :
    flat c [y,z] < full c [y,z] := by
  apply sub_pos.mp
  rw [pair_dispersion c hy hz]
  have ha := c.pos
  have hd := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

end Pace
#print axioms Pace.cost_tight
#print axioms Pace.good_cons
#print axioms Pace.flat_step
#print axioms Pace.flat_le_step
#print axioms Pace.full_cons
#print axioms Pace.flat_lower
#print axioms Pace.flatten_exact
#print axioms Pace.pair_dispersion
#print axioms Pace.pair_strict
