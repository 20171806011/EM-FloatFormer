import Curvature
import Mathlib.Tactic.FinCases

/-! Finite and connected smooth counterexample kernels. The finite seed is
not used as a substitute for A2's continuous source. -/
namespace CellExperiment

def seedSensor (a i : Fin 3) : Bool := decide (i = a)
def seedCache (i : Fin 3) : Bool := decide (i = 2)
def seedRead (m y : Bool) : Fin 3 := if m then 2 else if y then 0 else 1

theorem seed_pairwise : ∀ i j : Fin 3, i ≠ j →
    ∃ a : Fin 3, seedSensor a i ≠ seedSensor a j := by decide

theorem seed_no_common : ∀ a : Fin 3, ∃ i j : Fin 3,
    i ≠ j ∧ seedSensor a i = seedSensor a j := by decide

theorem seed_one_bit : ∀ i : Fin 3,
    seedRead (seedCache i) (seedSensor 0 i) = i := by decide

/-- In the unit circle model, action equal to the first state separates
any two distinct states. This is a real polynomial proof. -/
theorem circle_pairwise {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁^2+x₂^2=1) (hy : y₁^2+y₂^2=1)
    (hne : x₁ ≠ y₁ ∨ x₂ ≠ y₂) :
    x₁*x₁+x₂*x₂ ≠ x₁*y₁+x₂*y₂ := by
  intro h
  have hs : (x₁-y₁)^2+(x₂-y₂)^2=0 := by nlinarith
  have h₁ : x₁=y₁ := by nlinarith [sq_nonneg (x₂-y₂)]
  have h₂ : x₂=y₂ := by nlinarith [sq_nonneg (x₁-y₁)]
  rcases hne with hne | hne
  · exact hne h₁
  · exact hne h₂

/-- Every action has an antipodal collision, despite pairwise separability. -/
theorem circle_common_collision {a b : ℝ} (hab : a^2+b^2=1) :
    (-b)^2+a^2=1 ∧ b^2+(-a)^2=1 ∧
    a*(-b)+b*a = a*b+b*(-a) ∧ ((-b) ≠ b ∨ a ≠ -a) := by
  refine ⟨by nlinarith, by nlinarith, by ring, ?_⟩
  by_contra h
  push_neg at h
  obtain ⟨hb,ha⟩ := h
  have : a=0 := by linarith
  have : b=0 := by linarith
  nlinarith

/-- At a collision, no vector decoder can have squared error <1 at both
antipodal states. -/
theorem circle_collision_risk {a b u v : ℝ} (hab : a^2+b^2=1) :
    2 ≤ ((u+b)^2+(v-a)^2)+((u-b)^2+(v+a)^2) := by
  nlinarith [sq_nonneg u, sq_nonneg v]

theorem circle_positive_recovery {x y : ℝ} (h : x^2+y^2=1) (hy : 0 ≤ y) :
    Real.sqrt (1-x^2) = y := by
  have heq : 1-x^2=y^2 := by linarith
  rw [heq, Real.sqrt_sq_eq_abs, abs_of_nonneg hy]

theorem circle_negative_recovery {x y : ℝ} (h : x^2+y^2=1) (hy : y < 0) :
    -Real.sqrt (1-x^2) = y := by
  have heq : 1-x^2=y^2 := by linarith
  rw [heq, Real.sqrt_sq_eq_abs, abs_of_neg hy]
  ring

/-- Elementary two-point squared-error bound when observation laws coincide. -/
theorem indistinguishable_squared {d x y : ℝ} :
    (x-y)^2/2 ≤ (d-x)^2+(d-y)^2 := by
  nlinarith [sq_nonneg (d-(x+y)/2)]
end CellExperiment

#print axioms CellExperiment.seed_pairwise
#print axioms CellExperiment.seed_no_common
#print axioms CellExperiment.seed_one_bit
#print axioms CellExperiment.circle_pairwise
#print axioms CellExperiment.circle_common_collision
#print axioms CellExperiment.circle_collision_risk
#print axioms CellExperiment.circle_positive_recovery
#print axioms CellExperiment.circle_negative_recovery
#print axioms CellExperiment.indistinguishable_squared
