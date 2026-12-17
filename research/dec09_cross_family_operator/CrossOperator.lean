import Std

namespace CrossOperator

def prodR (a b c d : Int) := a*c-b*d
def prodI (a b c d : Int) := a*d+b*c

def conjR (a b c d : Int) := a*c+b*d
def conjI (a b c d : Int) := b*c-a*d

theorem gauss_lower_side_assembly (a b c d : Int) :
    let ac := a*c
    let bd := b*d
    let both := (a+b)*(c+d)
    prodR a b c d = ac-bd ∧ prodI a b c d = both-ac-bd := by
  constructor
  · rfl
  · change a*d+b*c = (a+b)*(c+d)-a*c-b*d
    rw [Int.add_mul,Int.mul_add,Int.mul_add]
    omega

theorem gauss_conjugate_assembly (a b c d : Int) :
    let ac := a*c
    let negbd := b*(-d)
    let both := (a+b)*(c-d)
    conjR a b c d = ac-negbd ∧ conjI a b c d = both-ac-negbd := by
  simp only [conjR,conjI,Int.add_mul,Int.mul_sub,Int.mul_neg]
  omega

theorem joint_targets_invert_product_basis (a b c d : Int) :
    prodR a b c d + conjR a b c d = 2*(a*c) ∧
    conjR a b c d - prodR a b c d = 2*(b*d) ∧
    prodI a b c d - conjI a b c d = 2*(a*d) ∧
    prodI a b c d + conjI a b c d = 2*(b*c) := by
  simp only [prodR,prodI,conjR,conjI]
  omega

def r₀ (a c d : Int) := a*(c+d)
def r₁ (a c d : Int) := a*(c-d)
def r₂ (b c d : Int) := b*(c+d)
def r₃ (b c d : Int) := b*(c-d)

theorem rotated_bank_fully_supported_coordinate_assembly (a b c d : Int) :
    2*prodR a b c d = r₀ a c d+r₁ a c d-r₂ b c d+r₃ b c d ∧
    2*prodI a b c d = r₀ a c d-r₁ a c d+r₂ b c d+r₃ b c d ∧
    2*conjR a b c d = r₀ a c d+r₁ a c d+r₂ b c d-r₃ b c d ∧
    2*conjI a b c d = -r₀ a c d+r₁ a c d+r₂ b c d+r₃ b c d := by
  simp only [prodR,prodI,conjR,conjI,r₀,r₁,r₂,r₃,Int.mul_add,Int.mul_sub]
  omega

theorem rotated_drop_same_squared_error (a b c d : Int) :
    let approxScaledReP := r₀ a c d+r₁ a c d-r₂ b c d
    let approxScaledImP := r₀ a c d-r₁ a c d+r₂ b c d
    let approxScaledReC := r₀ a c d+r₁ a c d+r₂ b c d
    let approxScaledImC := -r₀ a c d+r₁ a c d+r₂ b c d
    (2*prodR a b c d - approxScaledReP)^2 = (r₃ b c d)^2 ∧
    (2*prodI a b c d - approxScaledImP)^2 = (r₃ b c d)^2 ∧
    (2*conjR a b c d - approxScaledReC)^2 = (r₃ b c d)^2 ∧
    (2*conjI a b c d - approxScaledImC)^2 = (r₃ b c d)^2 := by
  have hc := rotated_bank_fully_supported_coordinate_assembly a b c d
  have h₀ : 2*prodR a b c d - (r₀ a c d+r₁ a c d-r₂ b c d) = r₃ b c d := by omega
  have h₁ : 2*prodI a b c d - (r₀ a c d-r₁ a c d+r₂ b c d) = r₃ b c d := by omega
  have h₂ : 2*conjR a b c d - (r₀ a c d+r₁ a c d+r₂ b c d) = -r₃ b c d := by omega
  have h₃ : 2*conjI a b c d - (-r₀ a c d+r₁ a c d+r₂ b c d) = r₃ b c d := by omega
  simp [h₀,h₁,h₂,h₃,Int.pow_succ,Int.neg_mul,Int.mul_neg]

def sumOver {α : Type} (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x::xs => f x + sumOver xs f

theorem sum_mul_factor_left {α : Type} (xs : List α) (f : α → Int) (g : Int) :
    sumOver xs (fun x => g*f x) = g * sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons x rest ih => simp [sumOver, ih,Int.mul_add]

theorem separated_character_sum_factors {α β : Type}
    (xs : List α) (ys : List β) (f signL : α → Int) (g signR : β → Int) :
    sumOver xs (fun x => sumOver ys (fun y => (f x*g y)*(signL x*signR y))) =
      (sumOver xs (fun x => f x*signL x))*(sumOver ys (fun y => g y*signR y)) := by
  have h (x : α) : sumOver ys (fun y => (f x*g y)*(signL x*signR y)) =
      (f x*signL x)*(sumOver ys (fun y => g y*signR y)) := by
    have e : ∀ y, (f x*g y)*(signL x*signR y) = (f x*signL x)*(g y*signR y) := by
      intro y
      simp only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    simp only [e,sum_mul_factor_left]
  simp only [h]
  rw [Int.mul_comm]
  have e (x : α) : (f x*signL x)*sumOver ys (fun y => g y*signR y) =
              sumOver ys (fun y => g y*signR y)*(f x*signL x) := by rw [Int.mul_comm]
  simp only [e,sum_mul_factor_left]

theorem complex_block_determinant (a b : Int) :
    a*a-(-b)*b = a*a+b*b := by
  simp [Int.neg_mul]

theorem complex_block_determinant_nonzero (a b : Int)
    (h : a ≠ 0 ∨ b ≠ 0) : a*a-(-b)*b ≠ 0 := by
  rw [complex_block_determinant]
  have nonnegative_square (x : Int) : 0 ≤ x*x := by
    by_cases hx : 0≤x
    · exact Int.mul_nonneg hx hx
    · have hneg : 0≤ -x := by omega
      have hh := Int.mul_nonneg hneg hneg
      simpa [Int.neg_mul,Int.mul_neg] using hh
  have ha : 0 ≤ a*a := nonnegative_square a
  have hb : 0 ≤ b*b := nonnegative_square b
  intro e
  have eqA : a*a=0 := by omega
  have eqB : b*b=0 := by omega
  have az : a=0 := (Int.mul_eq_zero.mp eqA).elim id id
  have bz : b=0 := (Int.mul_eq_zero.mp eqB).elim id id
  rcases h with h0|h1
  · exact h0 az
  · exact h1 bz

theorem cross_rank_one_has_zero_minor (f₀ f₁ g₀ g₁ : Int) :
    (f₀*g₀)*(f₁*g₁)-(f₀*g₁)*(f₁*g₀) = 0 := by
  simp [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]

theorem gates_after_zeroing_m_forms (m gates active available : Nat)
    (matched : active + m = gates) (fullRank : 2*m ≤ active)
    (bank : gates ≤ available) : 3*m ≤ available := by
  omega

def signs : List Int := [-1,1]

theorem rotated_basis_norm_check :
    sumOver signs (fun b => sumOver signs (fun c => sumOver signs (fun d => (r₃ b c d)^2))) = 16 := by
  decide

#print axioms gauss_lower_side_assembly
#print axioms gauss_conjugate_assembly
#print axioms joint_targets_invert_product_basis
#print axioms rotated_bank_fully_supported_coordinate_assembly
#print axioms rotated_drop_same_squared_error
#print axioms sum_mul_factor_left
#print axioms separated_character_sum_factors
#print axioms complex_block_determinant
#print axioms complex_block_determinant_nonzero
#print axioms cross_rank_one_has_zero_minor
#print axioms gates_after_zeroing_m_forms
#print axioms rotated_basis_norm_check

end CrossOperator

