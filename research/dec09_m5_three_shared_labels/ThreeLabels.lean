import Std
set_option autoImplicit false
namespace ThreeLabels

def label (h c s : Int) : Fin 3 :=
  if 0 ≤ c then (if 0 ≤ s then 2 else 0)
  else if 0 ≤ s then 1
  else if -s ≤ h then 1
  else if -c ≤ h then 0
  else 2

def signed (x : Int) : Int := if 0 ≤ x then 1 else -1

def read0 (h y : Int) (m : Fin 3) : Int :=
  if m = 0 then -1 else if m = 1 then 1 else signed (2*y+h)

def read1 (h y : Int) (m : Fin 3) : Int :=
  if m = 0 then -1 else if m = 1 then 1 else -signed (2*y+h)

theorem guarded_positive (h x y : Int) (hh : 0 ≤ x)
    (he : -h ≤ 2*(y-x)) : signed (2*y+h) = 1 := by
  have hz : 0 ≤ 2*y+h := by omega
  simp [signed,hz]

theorem guarded_negative (h x y : Int) (hh : x < -h)
    (he : 2*(y-x) ≤ h) : signed (2*y+h) = -1 := by
  have hz : ¬ (0 ≤ 2*y+h) := by omega
  simp [signed,hz]

theorem label_two_split (h c s : Int) (hm : label h c s = 2) :
    (0 ≤ c ∧ 0 ≤ s) ∨ (c < -h ∧ s < -h) := by
  by_cases hc : 0 ≤ c <;> by_cases hs : 0 ≤ s <;>
    by_cases ha : -s ≤ h <;> by_cases hb : -c ≤ h <;>
    simp [label,hc,hs,ha,hb] at hm <;> omega

theorem first_reader_or_small (h c s y : Int)
    (hl : -h ≤ 2*(y-c)) (hu : 2*(y-c) ≤ h) :
    read0 h y (label h c s) = signed s ∨ (s < 0 ∧ -s ≤ h) := by
  by_cases hc : 0 ≤ c <;> by_cases hs : 0 ≤ s <;>
    by_cases ha : -s ≤ h <;> by_cases hb : -c ≤ h <;>
    simp [read0,label,hc,hs,ha,hb,signed] <;> omega

theorem second_reader_or_small (h c s y : Int)
    (hl : -h ≤ 2*(y-s)) (hu : 2*(y-s) ≤ h) :
    read1 h y (label h c s) = -signed c ∨ (c < 0 ∧ -c ≤ h) := by
  by_cases hc : 0 ≤ c <;> by_cases hs : 0 ≤ s <;>
    by_cases ha : -s ≤ h <;> by_cases hb : -c ≤ h <;>
    simp [read1,label,hc,hs,ha,hb,signed] <;> omega

theorem side_strips_disjoint (c s h r : Int)
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hp : c*c+s*s = r*r) (hroom : 2*(h*h) < r*r) :
    ¬(c ≤ h ∧ s ≤ h) := by
  intro ⟨hca,hsa⟩
  have hca2 : c*c ≤ h*h := by
    calc c*c ≤ c*h := Int.mul_le_mul_of_nonneg_left hca hc
         _ ≤ h*h := Int.mul_le_mul_of_nonneg_right hca hh
  have hsa2 : s*s ≤ h*h := by
    calc s*s ≤ s*h := Int.mul_le_mul_of_nonneg_left hsa hs
         _ ≤ h*h := Int.mul_le_mul_of_nonneg_right hsa hh
  omega

theorem signed_magnitude_bound (u v : Int) :
    (u+v)*(u+v) ≤ 2*(u*u)+2*(v*v) := by
  have hs : 0 ≤ (u-v)*(u-v) := by
    by_cases h : 0 ≤ u-v
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_comm u v] at hs
  simp only [Int.mul_add,Int.add_mul,Int.mul_comm u v]
  omega

#print axioms guarded_positive
#print axioms guarded_negative
#print axioms label_two_split
#print axioms first_reader_or_small
#print axioms second_reader_or_small
#print axioms side_strips_disjoint
#print axioms signed_magnitude_bound
end ThreeLabels
