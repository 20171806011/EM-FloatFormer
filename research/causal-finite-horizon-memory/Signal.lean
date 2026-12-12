import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Marginal

def X (x : ℝ) := (4-x^2)/(4+x^2)
def Y (x : ℝ) := 4*x/(4+x^2)

theorem unitV (x : ℝ) : X x^2 + Y x^2 = 1 := by
  have h : 0 < 4+x^2 := by positivity
  unfold X Y
  field_simp
  ring

def chord (x y : ℝ) := (X x-X y)^2 + (Y x-Y y)^2

theorem chord_eq (x y : ℝ) :
    chord x y * ((4+x^2)*(4+y^2)) = 16*(x-y)^2 := by
  have a : 0 < 4+x^2 := by positivity
  have b : 0 < 4+y^2 := by positivity
  unfold chord X Y
  field_simp
  ring

theorem chord_bounds {x y : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) :
    16*(x-y)^2 ≤ 25*chord x y ∧ chord x y ≤ (x-y)^2 := by
  have z := chord_eq x y
  have e : 0 ≤ chord x y := by unfold chord; positivity
  have p : 16 ≤ (4+x^2)*(4+y^2) := by nlinarith [sq_nonneg (x*y)]
  have q : (4+x^2)*(4+y^2) ≤ 25 := by
    have u : x^2 ≤ 1 := by nlinarith
    have v : y^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul u v (sq_nonneg _) (by norm_num)]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left p e,mul_le_mul_of_nonneg_left q e]

/-- The two answer pairs are divided by γ before storage in this structure.
    There is no assumption of odd answers or a restriction on the codebook. -/
structure Plan where
  a : ℝ
  b : ℝ
  unit : a^2+b^2=1
  up : ℝ
  vp : ℝ
  um : ℝ
  vm : ℝ

def corr (u v : ℝ) := (3*u + 4*v)/5
def coeff (p : Plan) := (corr p.up p.vp - corr p.um p.vm)/2
def rate (p : Plan) := (p.up^2+p.vp^2+p.um^2+p.vm^2)/2
def excess (p : Plan) (x : ℝ) :=
  1 + rate p - 2 * coeff p * (p.a * X x + p.b * Y x)

theorem coeff_bound (p : Plan) : coeff p ^ 2 ≤ rate p := by
  unfold coeff rate corr
  nlinarith [sq_nonneg (4*p.up-3*p.vp),sq_nonneg (4*p.um-3*p.vm),
    sq_nonneg (3*p.up+4*p.vp+3*p.um+4*p.vm)]

theorem plan_bounds (p : Plan) (x : ℝ) :
    (X x - coeff p*p.a)^2 + (Y x - coeff p*p.b)^2 ≤ excess p x := by
  unfold excess
  have a := congrArg (fun z => (coeff p)^2 * z) p.unit
  nlinarith [unitV x,coeff_bound p]

theorem same_plan {p : Plan} {x y δ : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1)
    (h : 0 ≤ δ) (hx : excess p x ≤ δ^2) (hy : excess p y ≤ δ^2) :
    |x-y| ≤ 3*δ := by
  have w : chord x y ≤ 4*δ^2 := by
    unfold chord
    nlinarith [plan_bounds p x,plan_bounds p y,
      sq_nonneg (X x+X y-2*coeff p*p.a),sq_nonneg (Y x+Y y-2*coeff p*p.b)]
  have s := (chord_bounds a b c d).1
  rw [abs_le]
  constructor <;> nlinarith

def atCenter (r : ℝ) : Plan :=
  ⟨X r,Y r,unitV r,3/5,4/5,-3/5,-4/5⟩

theorem center_risk (r x : ℝ) : excess (atCenter r) x = chord r x := by
  unfold excess rate coeff corr chord atCenter
  dsimp
  nlinarith [unitV r,unitV x]

theorem single_label (p : Plan) (x : ℝ) (u : p.up = p.um) (v : p.vp = p.vm) :
    1 ≤ excess p x := by
  unfold excess rate coeff
  rw [u,v]
  nlinarith [sq_nonneg p.um,sq_nonneg p.vm]

end Marginal
#print axioms Marginal.unitV
#print axioms Marginal.chord_eq
#print axioms Marginal.chord_bounds
#print axioms Marginal.coeff_bound
#print axioms Marginal.plan_bounds
#print axioms Marginal.same_plan
#print axioms Marginal.center_risk
#print axioms Marginal.single_label
