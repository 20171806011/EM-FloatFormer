import Std
set_option autoImplicit false

namespace LocalEnergy

def dot : List (Int × Int) → Int
  | [] => 0
  | (x,d)::r => x*d+dot r

def sqX : List (Int × Int) → Int
  | [] => 0
  | (x,_)::r => x*x+sqX r

def sqD : List (Int × Int) → Int
  | [] => 0
  | (_,d)::r => d*d+sqD r

def sqScaled (A B : Int) : List (Int × Int) → Int
  | [] => 0
  | (x,d)::r => (A*x-B*d)*(A*x-B*d)+sqScaled A B r

theorem scaled_norm_expansion (A B : Int) (xs : List (Int × Int)) :
    sqScaled A B xs = A*A*sqX xs - 2*(A*B*dot xs) + B*B*sqD xs := by
  induction xs with
  | nil => simp [sqScaled,dot,sqX,sqD]
  | cons line tail ih =>
      rcases line with ⟨x,d⟩
      simp only [sqScaled,dot,sqX,sqD,ih,Int.mul_add,Int.add_mul,
        Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
      rw [show A*(B*(x*(d*2)))=2*(A*(B*(x*d))) by ac_rfl]
      omega

theorem scaled_reflection_norm (xs : List (Int × Int)) :
    sqScaled (sqD xs) (2*dot xs) xs = sqD xs * sqD xs * sqX xs := by
  rw [scaled_norm_expansion]
  have h : 2*(sqD xs*(2*dot xs)*dot xs) =
      (2*dot xs)*(2*dot xs)*sqD xs := by ac_rfl
  rw [h]
  omega

theorem equal_clean_norm_reflection_factor (x y ip : Int) (h : x=y) :
    x+y-2*ip=2*(x-ip) := by omega

theorem rms_swap_cost (lA lB hi lo : Int) :
    (lA*hi+lB*lo)-(lA*lo+lB*hi)=(lA-lB)*(hi-lo) := by
  simp only [Int.mul_sub,Int.sub_mul]
  omega

theorem unequal_norm_coefficient_swap (p q a b : Int) :
    (p*a+q*b)-(p*b+q*a)=(p-q)*(a-b) := by
  exact rms_swap_cost p q a b

def energy : List (Int × Int) → Int
  | [] => 0
  | (i,q)::r => i*i+q*q+energy r

theorem energy_append (a b : List (Int × Int)) :
    energy (a++b)=energy a+energy b := by
  induction a with
  | nil => simp [energy]
  | cons x xs ih => rcases x with ⟨i,q⟩; simp [energy,ih,Int.add_assoc]

theorem protected_block_swap (before a middle b after : List (Int × Int)) :
    energy (before++a++middle++b++after)=energy (before++b++middle++a++after) := by
  simp only [energy_append]
  omega

theorem frame_overlap (start length a b : Int)
    (hl : 0<length) (hab : a<b) :
    (∃ n : Int, start≤n ∧ n<start+length ∧ a≤n ∧ n<b) ↔
      a-(length-1)≤start ∧ start≤b-1 := by
  constructor
  · rintro ⟨n,h0,h1,h2,h3⟩
    omega
  · rintro ⟨h0,h1⟩
    by_cases h : start≤a
    · exact ⟨a,by omega,by omega,by omega,by omega⟩
    · exact ⟨start,by omega,by omega,by omega,by omega⟩

theorem finite_budget :
    (2:Nat)*8192*14^2 < 2^24 ∧ (12-4:Nat)^2 > 8*2^2 ∧ (8192:Nat)=2^13 := by decide

#print axioms scaled_norm_expansion
#print axioms scaled_reflection_norm
#print axioms equal_clean_norm_reflection_factor
#print axioms rms_swap_cost
#print axioms unequal_norm_coefficient_swap
#print axioms energy_append
#print axioms protected_block_swap
#print axioms frame_overlap
#print axioms finite_budget
end LocalEnergy
