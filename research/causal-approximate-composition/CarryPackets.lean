import CarrySweep
import CarryPrices

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J]

def sameMark : Pair Bool := ⟨pureLaw true,pureLaw true⟩

theorem same_shared : Shared sameMark := fun _ h => h

variable {B : Pair J} {x y d : ℝ}

theorem single_low (B : Pair J) (n : 0 ≤ d) (p : 0 ≤ x) (h : x ≤ 1) :
    ∃ C : Pair Bool, Shared C ∧
      ∀ A : Pair I, fixed C A ≤ fixed C B + d → gapAt A B x ≤ d := by
  rcases p.eq_or_lt with z|z
  · refine ⟨sameMark,same_shared,fun A _ => ?_⟩
    rw [gapAt,← z,profile_zero,profile_zero,sub_self]
    exact n
  let C : Pair Bool := ⟨toss 1 zero_le_one le_rfl,toss x p h⟩
  have s : Shared C := by
    intro i t
    cases i
    · change 0 < 1-(1:ℝ) at t
      linarith
    · exact z
  refine ⟨C,s,fun A k => ?_⟩
  have w (K : Type) [Fintype K] (T : Pair K) : tail T (1-1) (1-x) = 0 := by
    apply tail_off
    intro i
    rw [sub_self,zero_mul]
    exact mul_nonneg (sub_nonneg.mpr h) (T.right.nn i)
  simp only [fixed,Fintype.sum_bool,C,toss_true,toss_false,w,add_zero] at k
  unfold gapAt profile
  linarith

/-- At a high knot one perturbation suffices for all positive violations
on the supplied finite grid, independently of the memory width. -/
theorem single_high (B : Pair J) (D : Finset ℝ) (n : 0 ≤ d) (h : 1 < y) :
    ∃ C : Pair Bool, Shared C ∧ ∀ A : Pair I, profile A y ∈ D →
      fixed C A ≤ fixed C B + d → gapAt A B y ≤ d*y := by
  let L := D.filter fun t => profile B y+d*y < t
  by_cases r : L.Nonempty
  · let t := L.min' r
    have b : profile B y+d*y < t := (mem_filter.mp (min'_mem L r)).2
    let v := (t-profile B y-d*y)/(2*(1+d))
    have k : 0 < 2*(1+d) := by linarith
    have nv : 0 < v := div_pos (by linarith) k
    have eq : v*(2*(1+d)) = t-profile B y-d*y := div_mul_cancel₀ _ k.ne'
    let a := 1/(y+v)
    have pos : 0 < y+v := by linarith
    have na : 0 < a := div_pos zero_lt_one pos
    have ca : a < 1 := (div_lt_iff₀ pos).mpr (by linarith)
    have u : a*(y+v) = 1 := div_mul_cancel₀ _ pos.ne'
    have cb : a*y < 1 := by linarith only [u,mul_pos na nv]
    have ny : 0 < y := by linarith
    let C : Pair Bool := ⟨toss a na.le ca.le,toss (a*y) (mul_pos na ny).le cb.le⟩
    have s : Shared C := by
      intro i _
      cases i
      · exact sub_pos.mpr cb
      · exact mul_pos na ny
    refine ⟨C,s,fun A w g => ?_⟩
    unfold gapAt
    by_contra! bad
    have bound : t ≤ profile A y :=
      min'_le L _ (mem_filter.mpr ⟨w,by linarith only [bad]⟩)
    simp only [fixed,Fintype.sum_bool,C,toss_true,toss_false,tail_scaled _ na.le y] at g
    have top := tail_cap B (sub_nonneg.mpr ca.le) (sub_nonneg.mpr cb.le)
    have bot := (pp_large _).trans (tail_floor A (1-a) (1-a*y))
    linarith only [g,top,bot,u,congrArg (fun z => d*z) u,congrArg (fun z => a*z) eq,
      mul_le_mul_of_nonneg_left bound na.le,mul_pos (mul_pos na nv) k]
  refine ⟨sameMark,same_shared,fun A w _ => ?_⟩
  unfold gapAt
  by_contra! bad
  exact r ⟨_,mem_filter.mpr ⟨w,by linarith only [bad]⟩⟩

theorem single_cross (B : Pair J) (d : ℝ) (z : 0 < x) (b : x < 1) (c : 1 < y) :
    ∃ C : Pair Bool, Shared C ∧ ∀ A : Pair I, fixed C A ≤ fixed C B + d →
      (y-1)*gapAt A B x + (1-x)*gapAt A B y ≤ (y-x)*d := by
  let a := (y-1)/(y-x)
  let w := (1-x)/(y-x)
  have t := sub_pos.mpr (b.trans c)
  have na : 0 < a := div_pos (sub_pos.mpr c) t
  have nw : 0 < w := div_pos (sub_pos.mpr b) t
  have g : a*(y-x) = y-1 := div_mul_cancel₀ _ t.ne'
  have j : w*(y-x) = 1-x := div_mul_cancel₀ _ t.ne'
  have e1 : 1-a = w := by
    exact mul_right_cancel₀ t.ne' (by linarith)
  have e2 : 1-a*x = w*y := by
    exact mul_right_cancel₀ t.ne' (by
      linarith only [congrArg (fun z => x*z) g,congrArg (fun z => y*z) j])
  have l : a ≤ 1 := by linarith
  have m : a*x ≤ 1 := by linarith [mul_pos nw (lt_trans zero_lt_one c)]
  let C : Pair Bool := ⟨toss a na.le l,toss (a*x) (mul_pos na z).le m⟩
  have s : Shared C := by
    intro i _
    cases i
    · change 0 < 1-a*x
      rw [e2]
      exact mul_pos nw (lt_trans zero_lt_one c)
    · exact mul_pos na z
  refine ⟨C,s,fun A r => ?_⟩
  simp only [fixed,Fintype.sum_bool,C,toss_true,toss_false,
    e1,e2,tail_scaled _ na.le x,tail_scaled _ nw.le y] at r
  have k : a*gapAt A B x + w*gapAt A B y ≤ d := by
    unfold gapAt
    linarith
  rw [← g,← j]
  linarith only [mul_le_mul_of_nonneg_left k t.le]

end Carry

#print axioms Carry.same_shared
#print axioms Carry.single_low
#print axioms Carry.single_high
#print axioms Carry.single_cross
