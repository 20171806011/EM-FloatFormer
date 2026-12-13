import TwoBoards
import Blocking
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {H : Finset J} {n : ℕ} {x : J → K} {R : K}

def tilt (H : Finset J) (j : J) : K := if j∈H then 1 else 1/2

omit [Fintype J] in
theorem tilt_ok (H : Finset J) : box (tilt (K:=K) H) := by
  intro j
  unfold tilt
  split <;> constructor <;> norm_num

theorem tilt_cost (H : Finset J) (w : Truth J) :
    cost (tilt H) w=(charge H w : K)+((univ \ H).card : K)/2 := by
  have yes : (∑ j ∈ H, loss (tilt (K:=K) H j) (w j))=2*((negs H w).card : K) := by
    rw [negs,card_filter,Nat.cast_sum,mul_sum]
    apply sum_congr rfl
    intro j g
    cases w j <;> norm_num [loss,tilt,g,signBit]
  have no : (∑ j ∈ (univ \ H), loss (tilt (K:=K) H j) (w j))=
      ((negs (univ \ H) w).card : K) + ((univ \ H).card : K)/2 := by
    have base : ((univ \ H).card : K)/2=∑ _j ∈ (univ \ H), (1/2 : K) := by
      rw [sum_const,nsmul_eq_mul]; ring
    rw [negs,base,card_filter,Nat.cast_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j g
    cases w j <;> norm_num [loss,tilt,(mem_sdiff.mp g).2,signBit]
  unfold cost
  rw [←sum_sdiff (subset_univ H),yes,no,charge]
  push_cast
  ring

theorem soft_upper (sizes : Scales H n) :
    softFits (weighted H n) (tilt (K:=K) H) ((3*n : ℕ) : K) := by
  refine ⟨tilt_ok _,?_⟩
  intro w m
  have costle : (charge H w : K)≤((2*n : ℕ) : K) := Nat.cast_le.mpr (mem_filter.mp m).2
  rw [tilt_cost,sizes.light]
  push_cast at *
  linarith

theorem soft_lower (sizes : Scales H n) (h : softFits (weighted H n) x R) :
    ((3*n : ℕ) : K)≤R := by
  obtain ⟨k,lo,hi⟩ := hard_bound (weighted_live _ _) h
  rw [exact_physical sizes] at lo
  have dim := scale_size sizes
  exact (Nat.cast_le.mpr (show 3*n≤k by omega)).trans hi

/-- Exact physical and fractional minima. The two-domain separation applies
over every linearly ordered field, using the same finite family. -/
theorem exact_pair (sizes : Scales H n) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    radius (weighted H n)+1=4*n ∧ width (weighted H n)+1=4*n ∧
    (∀ L : F, (∃ y, softFits (weighted H n) y L) ↔ ((3*n : ℕ) : F)≤L) := by
  have sizeJ := scale_size sizes
  have rad := exact_physical sizes
  have lower := cheap (weighted H n)
  have upper : width (weighted H n)≤Fintype.card J := Nat.sub_le _ _
  refine ⟨by omega,by omega,?_⟩
  intro L
  constructor
  · rintro ⟨y,ok⟩
    exact soft_lower sizes ok
  intro high
  have fit := soft_upper (K:=F) sizes
  exact ⟨_,fit.1,fun w m => (fit.2 w m).trans high⟩

#print axioms tilt_ok
#print axioms tilt_cost
#print axioms soft_upper
#print axioms soft_lower
#print axioms exact_pair
end Reveal
