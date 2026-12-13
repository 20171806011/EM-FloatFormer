import CarryAtomCost

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J] {c ρ d : ℝ} {a : Atomic c ρ} {A : Pair I}

theorem level_compare (g : ThreeBounds a A d) (h : d < deficit (flipPair A) c) :
    deficit A c / c ≤ deficit (flipPair A) c := by
  rw [div_le_iff₀ a.pos]
  linarith only [g.2.1,h,mul_lt_mul_of_pos_left h a.pos]

theorem three_line (g : ThreeBounds a A d) (h : d < deficit (flipPair A) c) :
    ∃ k b : ℝ, k+b = d ∧
      ∀ z, z ≤ farPrice c ρ → testGap A (mirror a.pos) z ≤ k*z+b := by
  let Y := deficit (flipPair A) c
  let k := (d-Y)/(1-c)
  let b := d-k
  have t : 0 < 1-c := sub_pos.mpr a.small
  have u : k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) t.le
  have v : k*(1-c) = d-Y := div_mul_cancel₀ _ t.ne'
  have j : k*c+b = Y := by unfold b;linarith only [v]
  refine ⟨k,b,by unfold b;ring,?_⟩
  have m : deficit A c / c ≤ k*(1/c)+b := by
    rw [div_le_iff₀ a.pos]
    have r := mul_one_div_cancel a.pos.ne'
    have gx : deficit A c + Y ≤ (1+c)*d := g.2.1
    unfold b
    linarith only [v,gx,congrArg (k*·) r]
  have p : testGap A (mirror a.pos) (farPrice c ρ) ≤ k*farPrice c ρ+b := by
    apply (mul_le_mul_iff_right₀ a.floor).mp
    have e := price_eq a
    have eq : ρ*(k*farPrice c ρ + b) = d-(1-ρ)*Y := by
      have z : k+b = d := by unfold b;ring
      linarith only [z,j,congrArg (k*·) e,congrArg (ρ*·) j]
    rw [eq]
    exact le_sub_iff_add_le'.mpr g.2.2
  exact fun _ f => bounded_gap A a.pos a.small.le (atom_bounds a).2.2.2.2 u j.ge m p f

theorem gap_scale (A : Pair I) (B : Pair J) {u v : ℝ} (s : 0 < v) :
    tail A u v - tail B u v = v*testGap A B (u/v) := by
  rw [testGap,mul_sub,← tail_scale A s.le,← tail_scale B s.le,mul_div_cancel₀ _ s.ne',mul_one]

theorem null_difference (A : Pair I) (B : Pair J) :
    tail A 0 0 - tail B 0 0 = 0 := by
  simp [tail,pp]

def localDiff (A : Pair I) (B : Pair Bool) (C : Pair J) (j : J) :=
  tail A (C.left.p j) (C.right.p j) - tail B (C.left.p j) (C.right.p j)

theorem sum_diffs (A : Pair I) (B : Pair Bool) (C : Pair J) :
    ∑ j, localDiff A B C j = fixed A C - fixed B C := by
  rw [fixed_swap A C,fixed_swap B C]
  simp only [localDiff,fixed,sum_sub_distrib]

end Carry

#print axioms Carry.level_compare
#print axioms Carry.three_line
#print axioms Carry.gap_scale
#print axioms Carry.null_difference
#print axioms Carry.sum_diffs
