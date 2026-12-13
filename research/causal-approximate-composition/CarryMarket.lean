import CarryVoucher
import CarryEconomy
import CarryGain

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M : Type} [Fintype I] [LinearOrder I] [Fintype M] [Fintype J]

/-- A binary upper set in the reported rank. At every rank,
a mark with left excess is scored at least as high as one with
right excess. No threshold or task label is sent to the reporter. -/
structure UpperTest (C : Pair J) (f : J → I → ℝ) : Prop where
  two : ∀ z i, f z i = 0 ∨ f z i = 1
  rank : ∀ z, Monotone (f z)
  mark : ∀ i z w, C.left.p z < C.right.p z → C.right.p w < C.left.p w → f z i ≤ f w i

omit [Fintype I] in
theorem upper_benefit {C : Pair J} {f : J → I → ℝ} (t : UpperTest C f) (i : I) :
    value C.right (fun z => f z i) ≤ value C.left (fun z => f z i) := by
  apply sub_nonpos.mp
  simp only [value,← sum_sub_distrib,← sub_mul]
  by_cases g : ∃ z, C.left.p z < C.right.p z ∧ f z i = 1
  · obtain ⟨z,a,k⟩ := g
    have v : ∑ w, (C.right.p w - C.left.p w) = 0 := by
      rw [sum_sub_distrib,C.left.total,C.right.total,sub_self]
    rw [← v]
    apply sum_le_sum
    intro w _
    rcases le_or_gt (C.left.p w) (C.right.p w) with y|y
    · apply mul_le_of_le_one_right (sub_nonneg.mpr y)
      rcases t.two w i with h|h <;> rw [h]
      norm_num
    have r := t.mark i z w a y
    rcases t.two w i with h|h
    · linarith
    rw [h,mul_one]
  apply sum_nonpos
  intro z _
  rcases t.two z i with h|h
  · rw [h,mul_zero]
  rw [h,mul_one]
  exact sub_nonpos.mpr (le_of_not_gt fun k => g ⟨z,k,h⟩)

def ticketRisk (p : Law I) (l : Law J) (f : J → I → ℝ) :=
  value p (fun j => value l (fun z => f z j))

def informedOK (c : I → ℝ) (C : Pair J) (K : Channel I I)
    (t : I → I → Bool → ℝ) :=
  ∀ i j, 0 < (K i).p j → c i ≤ c j ∧ RateOK C (t i j)

def informedRisk (q : Law I) (C : Pair J) (K : Channel I I)
    (t : I → I → Bool → ℝ) (f : J → I → ℝ) :=
  value q fun i => value (K i) fun j => offer C (fun z => f z j) (t i j)

def erasedOK (p : Law I) (C : Pair J) (w : I → ℝ) :=
  ∀ j, 0 < p.p j → RateOK C (fun _ => w j)

def erasedRisk (p : Law I) (C : Pair J) (w : I → ℝ)
    (f : J → I → ℝ) :=
  value p fun j => offer C (fun z => f z j) (fun _ => w j)

variable {q p : Law I} {c : I → ℝ} {C : Pair J} {f : J → I → ℝ}

omit [LinearOrder I] in
theorem report_charge (c : I → ℝ) (H s : ℝ) (F : Channel I M) (G : Channel M I) :
    Safe c s F G ↔
    ∀ i m j, 0 < (F i).p m → 0 < (G m).p j → c i + (H-c j) ≤ H+s := by
  constructor <;> intro h i m j a b <;> linarith only [h i m j a b]

omit [LinearOrder I] in
theorem informed_copy (q : Law I) (c : I → ℝ) (C : Pair J)
    (f : J → I → ℝ) :
    informedOK c C pureLaw (fun _ _ => buyFree) ∧
    informedRisk q C pureLaw (fun _ _ => buyFree) f = ticketRisk q C.right f := by
  constructor
  · intro i j a
    exact ⟨((pure_pos i j).mp a) ▸ le_rfl,buy_ok C⟩
  simp only [informedRisk,ticketRisk,pure_test,buy_price]

theorem informed_minimum (q : Law I) (ord : StrictMono c)
    (test : UpperTest C f) (K : Channel I I) (t : I → I → Bool → ℝ)
    (h : informedOK c C K t) :
    ticketRisk q C.right f ≤ informedRisk q C K t f := by
  apply val_mono
  intro i
  rw [← val_const (K i) (value C.right (fun z => f z i))]
  apply sum_le_sum
  intro j _
  rcases (K i).nn j |>.eq_or_lt with k|k
  · rw [← k,zero_mul,zero_mul]
  obtain ⟨a,b⟩ := h i j k
  have w := ord.le_iff_le.mp a
  exact mul_le_mul_of_nonneg_left
    ((val_mono C.right (fun z => test.rank z w)).trans (voucher_optimal b (upper_benefit test j))) k.le

omit [LinearOrder I] in
theorem skip_ready (p : Law I) (C : Pair J) :
    erasedOK p C (fun _ => 0) := fun _ _ => pass_ok C

omit [LinearOrder I] in
theorem erased_only (a : Shared C)
    {w : I → ℝ} (h : erasedOK p C w) (f : J → I → ℝ) :
    erasedRisk p C w f = ticketRisk p C.left f := by
  apply sum_congr rfl
  intro j _
  rcases (p.nn j).eq_or_lt with b|b
  · rw [← b,zero_mul,zero_mul]
  dsimp only
  rw [voucher_blind a (h j b),skip_price]

omit [LinearOrder I] in
theorem ticket_gap (A : Pair I) (C : Pair J) (f : J → I → ℝ) :
    ticketRisk A.left C.left f - ticketRisk A.right C.right f =
    ∑ z, (C.left.p z * value A.left (f z) - C.right.p z * value A.right (f z)) := by
  unfold ticketRisk
  rw [val_comm A.left C.left,val_comm A.right C.right,sum_sub_distrib]
  rfl

theorem market_upper (A : Pair I) (C : Pair J) (t : UpperTest C f) :
    ticketRisk A.left C.left f - ticketRisk A.right C.right f ≤ fixed A C := by
  rw [ticket_gap,fixed_swap]
  apply sum_le_sum
  intro z _
  apply reward_le
  intro i
  rcases t.two z i with w|w <;> rw [w] <;> norm_num

end Carry

#print axioms Carry.upper_benefit
#print axioms Carry.report_charge
#print axioms Carry.informed_copy
#print axioms Carry.informed_minimum
#print axioms Carry.skip_ready
#print axioms Carry.erased_only
#print axioms Carry.ticket_gap
#print axioms Carry.market_upper
