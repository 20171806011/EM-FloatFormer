import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace RetentionAudit
noncomputable section
def aa (r : ℝ) : ℝ := (3+15*r)/2
def bb (r : ℝ) : ℝ := (5+13*r)/2
def cc (r : ℝ) : ℝ := (17+r)/2
def gap (r : ℝ) : ℝ := 4*(Real.sqrt (aa r)+Real.sqrt (bb r)-Real.sqrt (cc r))
def poly (r : ℝ) : ℝ := 7-314*r-17*r^2

theorem factor (r x y : ℝ) (hx : x^2=aa r) (hy : y^2=bb r) :
  ((9-27*r)/2)^2-(2*x*y)^2=3*poly r/4 := by
  calc
    _ = ((9-27*r)/2)^2-4*x^2*y^2 := by ring
    _ = _ := by rw [hx,hy]; unfold aa bb poly; ring

theorem strict_test (r : ℝ) (hr : 0 ≤ r) : gap r < 0 ↔ 0 < poly r := by
  let x := Real.sqrt (aa r)
  let y := Real.sqrt (bb r)
  let z := Real.sqrt (cc r)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hx : x^2=aa r := Real.sq_sqrt (by unfold aa; positivity)
  have hy : y^2=bb r := Real.sq_sqrt (by unfold bb; positivity)
  have hz : z^2=cc r := Real.sq_sqrt (by unfold cc; positivity)
  have f := factor r x y hx hy
  have g : gap r < 0 ↔ x+y<z := by change 4*(x+y-z)<0 ↔ x+y<z; constructor <;> intro h <;> linarith
  rw [g, ← sq_lt_sq₀ (add_nonneg hx0 hy0) hz0]
  have rel : z^2-(x+y)^2 = (9-27*r)/2-2*x*y := by
    calc
      _ = z^2-x^2-y^2-2*x*y := by ring
      _ = _ := by rw [hx,hy,hz]; unfold aa bb cc; ring
  have ht : 0 ≤ 2*x*y := by positivity
  constructor
  · intro h
    have u : 2*x*y < (9-27*r)/2 := by linarith
    have v := (sq_lt_sq₀ ht (le_trans ht (le_of_lt u))).2 u
    linarith
  · intro h
    have small : r < 1/3 := by unfold poly at h; nlinarith [sq_nonneg r]
    have sign : 0 ≤ (9-27*r)/2 := by linarith
    have v := (sq_lt_sq₀ ht sign).1 (show (2*x*y)^2 < ((9-27*r)/2)^2 by linarith)
    linarith

theorem tie_test (r : ℝ) (hr : 0 ≤ r) : gap r = 0 ↔ poly r = 0 := by
  let x := Real.sqrt (aa r)
  let y := Real.sqrt (bb r)
  let z := Real.sqrt (cc r)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hx : x^2=aa r := Real.sq_sqrt (by unfold aa; positivity)
  have hy : y^2=bb r := Real.sq_sqrt (by unfold bb; positivity)
  have hz : z^2=cc r := Real.sq_sqrt (by unfold cc; positivity)
  have f := factor r x y hx hy
  have rel : z^2-(x+y)^2 = (9-27*r)/2-2*x*y := by
    calc
      _ = z^2-x^2-y^2-2*x*y := by ring
      _ = _ := by rw [hx,hy,hz]; unfold aa bb cc; ring
  change 4*(x+y-z)=0 ↔ poly r=0
  constructor
  · intro h
    have u : z=x+y := by linarith
    have v : (9-27*r)/2=2*x*y := by rw [u] at rel; linarith
    rw [v] at f
    linarith
  · intro h
    have small : r < 1/3 := by unfold poly at h; nlinarith [sq_nonneg r]
    have sign : 0 ≤ (9-27*r)/2 := by linarith
    have ht : 0 ≤ 2*x*y := by positivity
    have v : (9-27*r)/2=2*x*y := by nlinarith [sq_nonneg ((9-27*r)/2 - 2*x*y)]
    have e : z=x+y := by
      have ss : z^2=(x+y)^2 := by linarith
      exact (sq_eq_sq₀ hz0 (add_nonneg hx0 hy0)).1 ss
    linarith

theorem poly_decreasing {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : poly b < poly a := by
  have h := mul_pos (show 0<b-a by linarith) (show 0<a+b by linarith)
  unfold poly; nlinarith

def root : ℝ := (-314+48*Real.sqrt 43)/34
theorem root_zero : poly root = 0 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 43 by norm_num)
  unfold root poly; nlinarith only [h]
theorem root_positive : 0 < root := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 43 by norm_num)
  have hh := Real.sqrt_nonneg (43:ℝ)
  have u : (314:ℝ)/48 < Real.sqrt 43 :=
    (sq_lt_sq₀ (by norm_num) hh).1 (by rw [h]; norm_num)
  unfold root; linarith
theorem sharp_threshold (r : ℝ) (hr : 0 ≤ r) : gap r < 0 ↔ r < root := by
  rw [strict_test r hr]
  constructor
  · intro h; by_contra hn
    rcases eq_or_lt_of_le (le_of_not_gt hn) with e|u
    · rw [← e,root_zero] at h; linarith
    · have v := poly_decreasing (le_of_lt root_positive) u; rw [root_zero] at v; linarith
  · intro h; have v := poly_decreasing hr h; rwa [root_zero] at v
theorem signs_at_test_points : 0 < poly (22/1000) ∧ poly (23/1000) < 0 := by norm_num [poly]
theorem common_horizon (running idle T D : ℝ) :
  running + idle*(D-T) = (running-idle*T)+idle*D := by ring

#print axioms factor
#print axioms strict_test
#print axioms tie_test
#print axioms poly_decreasing
#print axioms root_zero
#print axioms root_positive
#print axioms sharp_threshold
#print axioms signs_at_test_points
#print axioms common_horizon
end
end RetentionAudit
