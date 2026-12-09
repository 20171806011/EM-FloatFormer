import Std

namespace ThreeGaussian

def dist (x c : Int) : Int := max (x-c) (c-x)

theorem outer_midpoint (l c r : Int) (hr : c ≤ r)
    (hm : c+c = l+r) :
    dist l c = dist r c := by
  simp only [dist, Int.max_def]
  repeat first | split | omega

theorem outer_fails_first (l c r x y : Int)
    (hx : x ≤ l) (hl : l ≤ c) (hr : c ≤ r) (hy : r ≤ y) :
    dist l c ≤ dist x c ∧ dist r c ≤ dist y c := by
  simp only [dist, Int.max_def]
  repeat first | split | omega

theorem middle_endpoint_controls (l x r c : Int) (hl : l ≤ x) (hr : x ≤ r) :
    dist x c ≤ max (dist l c) (dist r c) := by
  simp only [dist, Int.max_def]
  repeat first | split | omega

theorem extremal_middle_strictly_inside (l a b r c : Int)
    (h₁ : l < a) (h₂ : a ≤ b) (h₃ : b < r) (hc : c+c = l+r) :
    max (dist a c) (dist b c) < r-c := by
  simp only [dist, Int.max_def]
  repeat first | split | omega

theorem midpoint_gap (l a b r c : Int)
    (h₂ : a ≤ b) (hc : c+c = l+r) :
    (r-c) - max (dist a c) (dist b c) = min (a-l) (r-b) := by
  simp only [dist, Int.max_def, Int.min_def]
  repeat first | split | omega

def det (a₁ a₂ b₁ b₂ : Int) : Int := a₁*b₂-a₂*b₁

theorem likelihood_weights_positive (a₁ a₂ b₁ b₂ : Int)
    (ha : a₂ < a₁) (hb : b₁ < b₂) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) :
    0 < det a₁ a₂ b₁ b₂ ∧ 0 < b₂-b₁ ∧ 0 < a₁-a₂ := by
  have hb₂ : 0 < b₂ := by omega
  have hpos := Int.mul_pos (show 0 < a₁-a₂ by omega) hb₂
  have hpos2 := Int.mul_pos ha₂ (show 0 < b₂-b₁ by omega)
  have he : det a₁ a₂ b₁ b₂ = (a₁-a₂)*b₂+a₂*(b₂-b₁) := by
    simp only [det, Int.sub_mul, Int.mul_sub]
    omega
  rw [he]
  omega

theorem likelihood_two_crossings (a₁ a₂ b₁ b₂ : Int) :
    (b₂-b₁)*a₁+(a₁-a₂)*b₁ = det a₁ a₂ b₁ b₂ ∧
    (b₂-b₁)*a₂+(a₁-a₂)*b₂ = det a₁ a₂ b₁ b₂ := by
  constructor <;>
    (simp only [det, Int.sub_mul, Int.mul_sub, Int.mul_comm]; omega)

theorem fractional_decision_does_not_beat_smaller_density
    (p q n k : Int) (h₀ : 0 ≤ k) (hn : k ≤ n) :
    n * min p q ≤ k*q+(n-k)*p := by
  by_cases hp : p ≤ q
  · have h := Int.mul_nonneg h₀ (show 0 ≤ q-p by omega)
    have hx : k*q+(n-k)*p - n*p = k*(q-p) := by
      simp only [Int.sub_mul, Int.mul_sub]
      omega
    simp only [Int.min_def]
    split <;> omega
  · have h := Int.mul_nonneg (show 0 ≤ n-k by omega) (show 0 ≤ p-q by omega)
    have hx : k*q+(n-k)*p - n*q = (n-k)*(p-q) := by
      simp only [Int.sub_mul, Int.mul_sub]
      omega
    simp only [Int.min_def]
    split <;> omega

theorem equal_errors_give_weighted_certificate
    (p q s m t u rho n : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (hm : m ≤ n)
    (ht : t ≤ n) (hu : u ≤ n)
    (h : (p+q+s)*rho ≤ p*m+q*t+s*u) :
    (p+q+s)*rho ≤ (p+q+s)*n := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hm hp
  have h₂ := Int.mul_le_mul_of_nonneg_left ht hq
  have h₃ := Int.mul_le_mul_of_nonneg_left hu hs
  simp only [Int.add_mul] at *
  omega

theorem choose_one_farthest_middle (a b c : Int) :
    (dist a c = max (dist a c) (dist b c)) ∨
    (dist b c = max (dist a c) (dist b c)) := by
  simp only [Int.max_def]
  split <;> simp_all

theorem off_center_endpoint_is_unique (a b c : Int)
    (h₁ : a < b) (h₂ : a+b < c+c) :
    dist b c < dist a c := by
  simp only [dist, Int.max_def]
  repeat first | split | omega

theorem duplicate_labels_sum_to_one (n k : Int) : k+(n-k) = n := by omega

#print axioms outer_midpoint
#print axioms outer_fails_first
#print axioms middle_endpoint_controls
#print axioms extremal_middle_strictly_inside
#print axioms midpoint_gap
#print axioms likelihood_weights_positive
#print axioms likelihood_two_crossings
#print axioms fractional_decision_does_not_beat_smaller_density
#print axioms equal_errors_give_weighted_certificate
#print axioms choose_one_farthest_middle
#print axioms off_center_endpoint_is_unique
#print axioms duplicate_labels_sum_to_one

end ThreeGaussian
