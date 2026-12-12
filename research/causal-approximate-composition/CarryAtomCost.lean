import CarryAtomic

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J] {c ρ d : ℝ} (a : Atomic c ρ) (A : Pair I)

theorem left_value : fixed A (leftProbe a) = profile A c := by
  rw [fixed_swap]
  have u : tail A (1-1) (1-c) = 0 := by
    apply tail_off
    intro i
    rw [sub_self,zero_mul]
    exact mul_nonneg (sub_nonneg.mpr a.small.le) (A.right.nn _)
  simp only [fixed,Fintype.sum_bool,leftProbe,toss_true,toss_false,u,add_zero,profile]

theorem left_price :
    fixed A (leftProbe a)-fixed (mirror a.pos) (leftProbe a) = deficit A c := by
  rw [left_value,left_value,(mirror_rows a.pos a.small.le).1,deficit_price]

theorem middle_price :
    fixed A (mirror a.pos)-fixed (mirror a.pos) (mirror a.pos) =
      (deficit A c + deficit (flipPair A) c)/(1+c) := by
  have k : premium (mirror a.pos) (mirror a.pos) = 0 := by
    rw [mirror_premium _ a.pos a.small.le,deficit_price,(mirror_rows a.pos a.small.le).1]
    change (_ + tail (mirror a.pos) c 1)/(1+c) = 0
    rw [(mirror_rows a.pos a.small.le).2];ring
  rw [sub_eq_zero.mp k]
  exact mirror_premium A a.pos a.small.le

theorem right_value : fixed A (rightProbe a) =
    (1-ρ)*tail A c 1 + ρ*tail A (farPrice c ρ) 1 := by
  have k := price_eq a
  rw [fixed_swap,fixed,Fintype.sum_bool,← tail_scale A (atom_bounds a).2.2.1.le,
     ← tail_scale A a.floor.le,k,mul_one,mul_one]
  simp only [rightProbe,toss_true,toss_false,sub_sub_cancel]

theorem right_price :
    fixed A (rightProbe a)-fixed (mirror a.pos) (rightProbe a) =
      (1-ρ)*deficit (flipPair A) c + ρ*testGap A (mirror a.pos) (farPrice c ρ) := by
  rw [right_value,right_value,← gap_at_c A a.pos a.small.le]
  unfold testGap
  ring

def ThreeBounds (a : Atomic c ρ) (A : Pair I) (d : ℝ) :=
  deficit A c ≤ d ∧ deficit A c + deficit (flipPair A) c ≤ (1+c)*d ∧
    (1-ρ)*deficit (flipPair A) c + ρ*testGap A (mirror a.pos) (farPrice c ρ) ≤ d

theorem price_three :
    (∀ C, sampleThree a C → fixed A C ≤ fixed (mirror a.pos) C+d) ↔ ThreeBounds a A d := by
  have u : 0 < 1+c := by linarith [a.pos]
  have k : ∀ s t : ℝ, s ≤ t+d ↔ s-t ≤ d := fun s t => sub_le_iff_le_add'.symm
  simp only [k]
  constructor
  · intro h
    have x := h (leftProbe a) (Or.inl rfl)
    have y := h (mirror a.pos) (Or.inr (Or.inl rfl))
    have z := h (rightProbe a) (Or.inr (Or.inr rfl))
    rw [left_price] at x
    rw [middle_price a A,div_le_iff₀ u,mul_comm d] at y
    rw [right_price] at z
    exact ⟨x,y,z⟩
  rintro ⟨x,y,z⟩ C (rfl|rfl|rfl)
  · rw [left_price]; exact x
  · rw [middle_price a A,div_le_iff₀ u,mul_comm d]; exact y
  rw [right_price];exact z

end Carry

#print axioms Carry.left_value
#print axioms Carry.left_price
#print axioms Carry.middle_price
#print axioms Carry.right_value
#print axioms Carry.right_price
#print axioms Carry.price_three
