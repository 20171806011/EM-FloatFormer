import Std

namespace GaussianMargins

def score (u v b x y : Int) := u*x + v*y + b

theorem square_identity (u v b : Int) :
    score u v b 1 1 + score u v b (-1) (-1) =
      score u v b 1 (-1) + score u v b (-1) 1 := by
  simp [score]
  omega

theorem no_positive_margin_on_four (u v b g : Int) (hg : 0 < g)
    (h1 : g ≤ score u v b 1 1) (h2 : g ≤ score u v b (-1) (-1))
    (h3 : score u v b 1 (-1) ≤ -g) (h4 : score u v b (-1) 1 ≤ -g) : False := by
  have h := square_identity u v b
  omega

theorem triangle_components (u v b g : Int)
    (h1 : g ≤ score u v b 1 1)
    (h2 : score u v b 1 (-1) ≤ -g)
    (h3 : score u v b (-1) 1 ≤ -g) : g ≤ u ∧ g ≤ v := by
  simp [score] at *
  omega

theorem triangle_margin_bound_squared (u v b g : Int) (hg : 0 ≤ g)
    (h1 : g ≤ score u v b 1 1)
    (h2 : score u v b 1 (-1) ≤ -g)
    (h3 : score u v b (-1) 1 ≤ -g) :
    2 * (g*g) ≤ u*u + v*v := by
  obtain ⟨hu,hv⟩ := triangle_components u v b g h1 h2 h3
  have hgu : 0 ≤ u := Int.le_trans hg hu
  have hgv : 0 ≤ v := Int.le_trans hg hv
  have ngu : g*g ≤ u*u := Int.le_trans
      (Int.mul_le_mul_of_nonneg_right hu hg) (Int.mul_le_mul_of_nonneg_left hu hgu)
  have ngv : g*g ≤ v*v := Int.le_trans
      (Int.mul_le_mul_of_nonneg_right hv hg) (Int.mul_le_mul_of_nonneg_left hv hgv)
  omega

theorem triangle_equal_margin_witness :
    score 1 1 (-1) 1 1 = 1 ∧
      score 1 1 (-1) 1 (-1) = -1 ∧
      score 1 1 (-1) (-1) 1 = -1 := by decide

#print axioms square_identity
#print axioms no_positive_margin_on_four
#print axioms triangle_components
#print axioms triangle_margin_bound_squared
#print axioms triangle_equal_margin_witness

end GaussianMargins
