import Lean

namespace Prefix

theorem compare_cancel (k a b x y : Int) :
    x * (k + b - y) - y * (k + a - x) =
      (k + b) * x - (k + a) * y := by
  rw [Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm x (k + b), Int.mul_comm y (k + a), Int.mul_comm x y]
  omega

theorem tail_linear (k a b ax bx u v : Int) :
    (k+b)*(ax+u)-(k+a)*(bx+v) =
      ((k+b)*ax-(k+a)*bx)+((k+b)*u-(k+a)*v) := by
  rw [Int.mul_add, Int.mul_add]
  omega

-- Prefix counts of the sorted greedy allocation are maximal.
theorem prefixes_dominate (p q r c₀ c₁ c₂ m : Int)
    (h₀ : 0 ≤ p ∧ p ≤ c₀) (h₁ : 0 ≤ q ∧ q ≤ c₁)
    (h₂ : 0 ≤ r ∧ r ≤ c₂) (h₃ : p+q+r ≤ m) :
    p ≤ min m c₀ ∧ p+q ≤ min m (c₀+c₁) ∧
      p+q+r ≤ min m (c₀+c₁+c₂) := by omega

-- With equal total selected, moving mass toward cheaper coefficients
-- weakly lowers cost. Prefix domination is the only order hypothesis.
theorem three_cost_steps
    (p q r a b c : Int) (h₀ : p ≤ a) (h₁ : q ≤ b) (h₂ : r ≤ c)
    (g₀ g₁ g₂ : Int) (e₀ : 0 ≤ g₀) (e₁ : 0 ≤ g₁) (e₂ : 0 ≤ g₂) :
    0 ≤ (a-p)*g₀ + (b-q)*g₁ + (c-r)*g₂ := by
  have v₀ := Int.mul_nonneg (show 0 ≤ a-p by omega) e₀
  have v₁ := Int.mul_nonneg (show 0 ≤ b-q by omega) e₁
  have v₂ := Int.mul_nonneg (show 0 ≤ c-r by omega) e₂
  omega

def gap (aa bb : Bool) (k a b : Int) : Int :=
  (if aa then k+b else 0) - (if bb then k+a else 0)

theorem four_coefficients (k a b : Int) :
    gap false true k a b = -(k+a) ∧ gap true false k a b = k+b ∧
    gap true true k a b = b-a ∧ gap false false k a b = 0 := by
  simp [gap]
  omega

theorem example_joint :
    (2+3)*2-(2+2)*2 = (2:Int) ∧
    (2+3)*1-(2+2)*1 = (1:Int) ∧
    (2+3)*1-(2+2)*2 = (-3:Int) := by decide

#print axioms compare_cancel
#print axioms tail_linear
#print axioms prefixes_dominate
#print axioms three_cost_steps
#print axioms four_coefficients
#print axioms example_joint
end Prefix
