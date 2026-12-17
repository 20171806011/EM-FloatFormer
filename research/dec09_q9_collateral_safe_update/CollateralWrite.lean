import Std

namespace CollateralWrite

def delta (c b t u : Int) : Int :=
  (c-t)*(c-t) + (b+u)*(b+u) - (c*c+b*b)

def rad (d x : Int) : Prop := -d ≤ x ∧ x ≤ d

theorem power_delta (c b t u : Int) :
    delta c b t u = t*t + u*u - (c*t+c*t) + (b*u+b*u) := by
  unfold delta
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem mirrored_envelope (k d err : Int) (hd : 0 ≤ d) :
    (rad err (k+d) ∧ rad err (k-d)) ↔ rad (err-d) k := by
  unfold rad
  omega

theorem axis_guard_from_mirrored_guard (k sq cost d : Int)
    (h₀ : 0 ≤ sq) (h₁ : sq ≤ cost)
    (hpos : rad d (k+sq+cost)) (hneg : rad d (k+sq-cost)) :
    rad d k := by
  unfold rad at *
  omega

theorem transverse_square_budget (v u b : Int) (hv : 0 ≤ v) (hvu : u*u = v*v)
    (h : v ≤ b+b) : u*u ≤ b*v+b*v := by
  have hh := Int.mul_le_mul_of_nonneg_right h hv
  rw [hvu]
  simpa only [Int.add_mul] using hh

theorem exact_zero_forces_axis_and_reflection
    (c b t u : Int) (hb : 0 < b)
    (h₁ : delta c b t u = 0) (h₂ : delta c (-b) t u = 0) :
    u = 0 ∧ (t = 0 ∨ t = c+c) := by
  rw [power_delta] at h₁ h₂
  rw [Int.neg_mul] at h₂
  have hu₀ : b*u = 0 := by omega
  have hu : u = 0 := by
    rcases Int.mul_eq_zero.mp hu₀ with h | h
    · omega
    · exact h
  subst u
  simp only [Int.mul_zero, Int.add_zero] at h₁
  have ht : t*(t-(c+c)) = 0 := by
    simp only [Int.mul_sub, Int.mul_add, Int.mul_comm]
    omega
  rcases Int.mul_eq_zero.mp ht with h | h
  · exact ⟨rfl, Or.inl h⟩
  · exact ⟨rfl, Or.inr (by omega)⟩

theorem reflection_preserves_both (c b : Int) :
    delta c b (c+c) 0 = 0 ∧ delta c (-b) (c+c) 0 = 0 := by
  have hc : c-(c+c) = -c := by omega
  simp [delta, hc, Int.neg_mul_neg]

theorem gain_factor (A m t : Int) :
    (A*A-(A-t)*(A-t))-(A*A-(A-m)*(A-m)) =
      (t-m)*((A+A)-m-t) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

def below (u t : Int) : Int := t*(u+u-t)
def above (l t : Int) : Int := t*(t-l-l)

theorem both_endpoints_at_midpoint (l u : Int) :
    below u (u+l) = u*u-l*l ∧ above l (u+l) = u*u-l*l := by
  constructor <;>
    (simp only [below, above, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]; omega)

theorem lower_endpoint_chord (m p u t : Int) :
    (p-m)*below u t - ((p-t)*below u m+(t-m)*below u p) =
      (p-m)*(t-m)*(p-t) := by
  simp only [below, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem upper_piece_increases (l p t : Int) (h₁ : p ≤ t) (h₂ : l+l ≤ p)
    (hl : 0 ≤ l) :
    above l p ≤ above l t := by
  have hx : (t-p)*(t+p-l-l) = above l t-above l p := by
    simp only [above, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hh : 0 ≤ (t-p)*(t+p-l-l) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

theorem wrong_sign_guard_floor (m L t : Int) (hm : 0 ≤ m) (hL : 0 ≤ L)
    (ht : m ≤ t) : m*(m+L+L) ≤ t*(t+L+L) := by
  have hx : (t-m)*(t+m+L+L) = t*(t+L+L)-m*(m+L+L) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hh : 0 ≤ (t-m)*(t+m+L+L) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem no_early_write_rescue (m L l u d : Int)
    (hm : 0 < m) (hL : m ≤ L+L) (hl : L ≤ l) (hu : l ≤ u)
    (hd : d < m*(m+L+L)) (he : below u m ≤ d) : u*u-l*l ≤ d := by
  have h₁ : u-m < L := by
    by_cases h : u-m < L
    · exact h
    ·
      have ht : m+L ≤ u := by omega
      have hlt := Int.mul_le_mul_of_nonneg_left
        (show m+L+L ≤ u+u-m by omega) (show 0 ≤ m by omega)
      unfold below at he
      omega
  have h₂ : 0 ≤ l-(u-m) := by omega
  have h₃ : 0 ≤ l+(u-m) := by omega
  have hprod := Int.mul_nonneg h₂ h₃
  have hx : l*l-(u-m)*(u-m) = (l-(u-m))*(l+(u-m)) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hy : u*u-l*l-below u m = (u-m)*(u-m)-l*l := by
    simp only [below, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  omega

theorem report_sign_robust (a e y : Int) (ha : e < a) :
    (rad e (y-a) → 0 < y) ∧ (rad e (y+a) → y < 0) := by
  unfold rad
  omega

theorem opposite_signs_share_zero (a eta : Int) (ha : 0 ≤ a) (h : a ≤ eta) :
    rad eta (0-a) ∧ rad eta (0+a) := by
  unfold rad
  omega

theorem highest_guard_band_attained (L U e : Int) (hLU : L ≤ U) (he : 0 ≤ e) :
    rad e ((U-e)-U) ∧ rad e ((U-e)-max L (U-e-e)) := by
  unfold rad
  simp only [Int.max_def]
  split <;> omega

theorem numerical_clearance :
    (2*2-1*1 : Int) = 3 ∧
    (16*16-14*14 : Int) = 60 ∧
    (16*16-12*12 : Int) = 112 ∧
    (52*52-(52-25)*(52-25) : Int) = 1975 ∧
    delta 25 60 25 5 = 0 ∧ delta 25 (-60) 25 5 = -1200 := by decide

#print axioms power_delta
#print axioms mirrored_envelope
#print axioms axis_guard_from_mirrored_guard
#print axioms transverse_square_budget
#print axioms exact_zero_forces_axis_and_reflection
#print axioms reflection_preserves_both
#print axioms gain_factor
#print axioms both_endpoints_at_midpoint
#print axioms lower_endpoint_chord
#print axioms upper_piece_increases
#print axioms wrong_sign_guard_floor
#print axioms no_early_write_rescue
#print axioms report_sign_robust
#print axioms opposite_signs_share_zero
#print axioms highest_guard_band_attained
#print axioms numerical_clearance

end CollateralWrite
