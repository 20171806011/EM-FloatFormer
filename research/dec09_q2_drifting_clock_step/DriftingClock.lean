import Std

namespace DriftingClock

def clock (H k x : Int) : Int := H*(x+1)+k*(1-x*x)

theorem exact_endpoints_hide_curvature (H k : Int) :
    clock H k (-1) = 0 ∧ clock H k 0 = H+k ∧ clock H k 1 = H+H := by
  simp [clock, Int.mul_add] <;> omega

def dL (F H k b c C : Int) : Int :=
  (F-k)*(H+c)+C-F*(H+b)

def dR (F H k b c C : Int) : Int :=
  (F+k)*(H-c)-C-F*(H-b)

theorem draw_difference_decomposition (F H k b c C : Int) :
    dL F H k b c C = F*(c-b) - (k*H-C) - k*c ∧
    dL F H k b c C + dR F H k b c C = -(k*c+k*c) := by
  constructor <;>
    (simp only [dL,dR,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]; omega)

def spread (a b c : Int) : Int := max a (max b c) - min a (min b c)
def absI (x : Int) : Int := max x (-x)

theorem spread_translation (a b c z : Int) :
    spread (a+z) (b+z) (c+z) = spread a b c := by
  have hm (x y : Int) : max (x+z) (y+z) = max x y+z := by
    simp only [Int.max_def]
    split <;> split <;> omega
  have hl (x y : Int) : min (x+z) (y+z) = min x y+z := by
    simp only [Int.min_def]
    split <;> split <;> omega
  unfold spread
  rw [hm b c, hm a (max b c), hl b c, hl a (min b c)]
  omega

theorem centered_spread (c v : Int) :
    spread c v (-c) = absI c + max (absI v) (absI c) := by
  simp only [spread,absI,Int.max_def,Int.min_def]
  repeat first | split | omega

theorem add_unknown_intercept (lo hi e : Int) :
    (∃ z : Int, -(e+e) ≤ lo+z ∧ hi+z ≤ e+e) ↔ hi-lo ≤ e+e+e+e := by
  constructor
  · rintro ⟨z,h₁,h₂⟩
    omega
  · intro hb
    exact ⟨-(e+e)-lo,by omega⟩

theorem clock_slot_load (H b c q : Int) :
    clock H c q-clock H b q=(1-q*q)*(c-b) := by
  simp only [clock, Int.mul_sub, Int.sub_mul, Int.mul_comm]
  omega

theorem least_step_clock_for_delta (K x b c : Int)
    (hxb : x = c-b) (hb : -K ≤ b) :
    max 0 (x-K) ≤ absI c := by
  simp only [absI,Int.max_def]
  repeat first | split | omega

theorem least_step_clock_is_attained (K x : Int)
    (hk : 0 ≤ K) (hx : 0 ≤ x) (hh : x ≤ K+K) :
    let c := max 0 (x-K)
    let b := c-x
    (-K ≤ b ∧ b ≤ K) ∧ (0 ≤ c ∧ c ≤ K) ∧ c-b=x := by
  dsimp
  simp only [Int.max_def]
  repeat first | split | omega

theorem decreasing_left_branch (x y A K F k : Int)
    (hx : x ≤ y) (hf : k ≤ F) :
    A-F*y + k*(y-K) ≤ A-F*x + k*(x-K) := by
  have h := Int.mul_nonneg (show 0 ≤ F-k by omega) (show 0 ≤ y-x by omega)
  simp only [Int.sub_mul, Int.mul_sub] at *
  omega

theorem increasing_right_branch (x y K k : Int)
    (h : x ≤ y) (hk : 0 ≤ k) : k*(x-K)+k*(x-K) ≤ k*(y-K)+k*(y-K) := by
  have hp := Int.mul_le_mul_of_nonneg_left (show x-K ≤ y-K by omega) hk
  omega

theorem alias_curve_contrast_left (H k x : Int) :
    -(k*H)*(x+1)+(k*H)*(1-x*x)=-(k*H)*x*(x+1) := by
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_neg, Int.neg_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem phase_and_time_contact_fixture :
    (1000-450 : Int)=550 ∧ 400< (550 : Int) ∧
    (1000-600 : Int)=400 ∧ (2*12*6 : Int)=16*9 ∧
    (2*7*10 : Int) <16*9 ∧ (1000 : Int)=4*250 := by decide

#print axioms exact_endpoints_hide_curvature
#print axioms draw_difference_decomposition
#print axioms spread_translation
#print axioms centered_spread
#print axioms add_unknown_intercept
#print axioms clock_slot_load
#print axioms least_step_clock_for_delta
#print axioms least_step_clock_is_attained
#print axioms decreasing_left_branch
#print axioms increasing_right_branch
#print axioms alias_curve_contrast_left
#print axioms phase_and_time_contact_fixture

end DriftingClock
