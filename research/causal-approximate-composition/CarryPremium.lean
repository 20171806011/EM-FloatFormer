import CarryCollapse

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J] {x y : ℝ}

def deficit (A : Pair I) (t : ℝ) := tail (flipPair A) t 1

def tie (x y : ℝ) := if x = y then x else 0
def tieMass (B : Pair J) := ∑ i, tie (B.left.p i) (B.right.p i)

def branchFee (A : Pair I) (x y : ℝ) :=
  if y < x then x * deficit A (y/x) else 0

def sweep (A : Pair I) (B : Pair J) :=
  ∑ j, branchFee A (B.left.p j) (B.right.p j)

def premium (A : Pair I) (B : Pair J) := fixed A B - tv B

theorem deficit_nonneg (A : Pair I) (t : ℝ) : 0 ≤ deficit A t :=
  sum_nonneg fun _ _ => pp_nonneg _

theorem deficit_mono (A : Pair I) : Monotone (deficit A) := by
  intro x y h
  apply sum_le_sum
  intro i _
  exact pp_mono (sub_le_sub (mul_le_mul_of_nonneg_right h (A.right.nn _)) le_rfl)

theorem deficit_zero (A : Pair I) : deficit A 0 = 0 := by
  apply sum_eq_zero
  intro i _
  apply pp_zero
  simp [flipPair,A.left.nn i]

theorem deficit_price (A : Pair I) (t : ℝ) :
    deficit A t = profile A t - (1-t) := by
  rw [deficit,profile,tail_overlap,tail_overlap]
  simp only [flipPair,min_comm]
  ring

theorem reverse_price (A : Pair I) (h : 0 < x) :
    deficit (flipPair A) x = x * profile A (1/x) := by
  have u := tail_scale A h.le 1 (1/x)
  rw [mul_one,mul_one_div_cancel h.ne'] at u
  exact u

theorem deficit_iff (A : Pair I) (t : ℝ) :
    deficit A t = 0 ↔ ∀ i, t*A.right.p i ≤ A.left.p i := by
  constructor
  · intro w i
    have d := single_le_sum
      (f := fun i => pp (t*A.right.p i - 1*A.left.p i)) (fun _ _ => pp_nonneg _) (mem_univ i)
    linarith [(pp_large _).trans (d.trans_eq w)]
  · intro h
    apply sum_eq_zero
    intro i _
    exact pp_zero _ (sub_nonpos.mpr (by simpa [flipPair] using h i))

theorem fee_pos (A : Pair I) (a : 0 ≤ x) (y : ℝ) : 0 ≤ branchFee A x y := by
  unfold branchFee
  split
  · exact mul_nonneg a (deficit_nonneg _ _)
  · exact le_rfl

theorem root_pos (B : Pair J) : 0 ≤ tieMass B := by
  apply sum_nonneg
  intro j _
  unfold tie; split
  · exact B.left.nn j
  · exact le_rfl

theorem root_le (B : Pair J) : tieMass B ≤ 1 := by
  apply le_trans _ B.left.total.le
  apply sum_le_sum
  intro j _
  unfold tie; split
  · exact le_rfl
  · exact B.left.nn j

theorem sweep_pos (A : Pair I) (B : Pair J) : 0 ≤ sweep A B :=
  sum_nonneg fun _ _ => fee_pos _ (B.left.nn _) _

theorem row_fee (A : Pair I) (a : 0 ≤ x) (b : 0 ≤ y) :
    tail A x y = pp (x-y) + tie x y*tv A + branchFee A x y + branchFee (flipPair A) y x := by
  rcases lt_trichotomy x y with h|h|h
  · have d := tail_scale A (a.trans h.le) (x/y) 1
    rw [mul_div_cancel₀ _ (a.trans_lt h).ne',mul_one] at d
    simp [branchFee,tie,h,h.ne,h.not_gt,pp_zero _ (sub_nonpos.mpr h.le)]
    exact d
  · subst y
    simpa [branchFee,tie,tv,pp] using tail_scale A a 1 1
  · have d := tail_scale A a 1 (y/x)
    rw [mul_one,mul_div_cancel₀ _ (b.trans_lt h).ne'] at d
    simp only [branchFee,tie,h,h.ne',h.not_gt,ite_true,ite_false,
      pp_id _ (sub_nonneg.mpr h.le),deficit_price]
    have w : x*(y/x) = y := mul_div_cancel₀ _ (b.trans_lt h).ne'
    unfold profile
    linarith

theorem premium_split (A : Pair I) (B : Pair J) :
    premium A B = tieMass B * tv A + sweep A B + sweep (flipPair A) (flipPair B) := by
  rw [premium,fixed_swap,fixed]
  simp only [fun j => row_fee A (B.left.nn j) (B.right.nn j)]
  simp only [sum_add_distrib,tieMass,sum_mul,sweep,flipPair,tv,tail,one_mul]
  ring

end Carry

#print axioms Carry.deficit_nonneg
#print axioms Carry.deficit_mono
#print axioms Carry.deficit_zero
#print axioms Carry.deficit_price
#print axioms Carry.reverse_price
#print axioms Carry.deficit_iff
#print axioms Carry.fee_pos
#print axioms Carry.root_pos
#print axioms Carry.root_le
#print axioms Carry.sweep_pos
#print axioms Carry.row_fee
#print axioms Carry.premium_split
