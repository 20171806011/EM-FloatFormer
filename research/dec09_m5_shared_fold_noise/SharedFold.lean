import Std
set_option autoImplicit false
namespace SharedFold

def sign (x : Int) : Int := if 0 ≤ x then 1 else -1

theorem sign_times_sign (x : Int) : sign x * sign x = 1 := by
  by_cases h : 0 ≤ x <;> simp [sign,h]

theorem parity_decodes_first (s c : Int) :
    (sign s * sign c) * sign c = sign s := by
  rw [Int.mul_assoc,sign_times_sign,Int.mul_one]

theorem parity_decodes_second (s c : Int) :
    -(sign s * sign c * sign s) = -sign c := by
  have h : sign s * sign c * sign s = sign c * (sign s * sign s) := by ac_rfl
  rw [h, sign_times_sign,Int.mul_one]

-- Rounded magnitude control: for square-root magnitudes in nonnegative
-- units, square-root loss is no greater than square-value disturbance.
theorem magnitude_holder (a b : Int) (h0 : 0 ≤ a) (h1 : a ≤ b) :
    (b-a)*(b-a) ≤ b*b-a*a := by
  have h := Int.mul_nonneg (a := b-a) (b := a) (by omega) h0
  simp only [Int.sub_mul] at h
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm a b]
  omega

theorem discrepancy_factor (a b : Int) :
    b*b-a*a = (b-a)*(b+a) := by
  simp only [Int.sub_mul,Int.mul_add,Int.mul_comm a b]
  omega

-- Positive report slice can never be decoded close to both opposite targets.
theorem opposite_target_loss (lo hi p d : Int)
    (hl : lo ≤ -d) (hh : d ≤ hi) (hd : 0 ≤ d) :
    d*d ≤ (lo-p)*(lo-p) ∨ d*d ≤ (hi-p)*(hi-p) := by
  have sqmono (a b : Int) (h1 : 0 ≤ a) (h2 : a ≤ b) : a*a ≤ b*b := by
    calc a*a ≤ a*b := Int.mul_le_mul_of_nonneg_left h2 h1
         _ ≤ b*b := Int.mul_le_mul_of_nonneg_right h2 (by omega)
  by_cases hp : 0 ≤ p
  · left
    have h := sqmono d (p-lo) hd (by omega)
    have he : (p-lo)*(p-lo) = (lo-p)*(lo-p) := by
      simp only [Int.mul_sub,Int.sub_mul,Int.mul_comm p lo]
      omega
    rwa [he] at h
  · exact Or.inr (sqmono d (hi-p) hd (by omega))

-- Count-scale overlap through either color on an interval plus its reflection.
theorem mixed_mass_overlap (n m k : Int)
    (hl : n ≤ 4*m) (hu : 4*m ≤ 3*n) :
    (n ≤ 4*m ∧ n ≤ 4*k) ∨ (n ≤ 4*(n-m) ∧ n ≤ 4*(n-k)) := by omega

theorem dominant_mass_overlap (n m k : Int) (hn : 0 ≤ n)
    (h : (4*m < n ∧ 4*k < n) ∨ (3*n < 4*m ∧ 3*n < 4*k)) :
    (n ≤ 4*m ∧ n ≤ 4*k) ∨ (n ≤ 4*(n-m) ∧ n ≤ 4*(n-k)) := by omega

-- Of three majority labels taking values in Fin 2, two are equal.
theorem first_fixed_bank_pigeonhole (a b c : Fin 2) :
    a = b ∨ a = c ∨ b = c := by
  have ha : a.val = 0 ∨ a.val = 1 := by omega
  have hb : b.val = 0 ∨ b.val = 1 := by omega
  have hc : c.val = 0 ∨ c.val = 1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
  rcases hc with hc|hc <;>
  simp only [Fin.ext_iff] <;> omega

-- Discrete version of the report mean proximity triangle.
theorem common_report_tube (y m c r : Int)
    (h0 : c-r ≤ y ∧ y ≤ c+r) (h1 : c-r ≤ m ∧ m ≤ c+r) :
    m-2*r ≤ y ∧ y ≤ m+2*r := by omega

#print axioms sign_times_sign
#print axioms parity_decodes_first
#print axioms parity_decodes_second
#print axioms magnitude_holder
#print axioms discrepancy_factor
#print axioms opposite_target_loss
#print axioms mixed_mass_overlap
#print axioms dominant_mass_overlap
#print axioms first_fixed_bank_pigeonhole
#print axioms common_report_tube
end SharedFold
