import CarryGrid

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J]

/-- The prepaid flag is drawn before the action. Atoms shared by the
two rows are prepaid. Residual atoms use the left or right row as a
function of the action. Each state has the same mass for both actions. -/
def baseAtom (C : Pair J) (j : J) := min (C.left.p j) (C.right.p j)
def freeAtom (C : Pair J) (buy : Bool) (j : J) :=
  (if buy then C.right.p j else C.left.p j) - baseAtom C j
def paidMass (C : Pair J) (paid : Bool) :=
  if paid then 1-tv C else tv C

def RateOK (C : Pair J) (t : Bool → ℝ) :=
  (∀ h, 0 ≤ t h ∧ t h ≤ 1) ∧
    ∀ h, 0 < paidMass C h → 0 < t h → (if h then (1:ℝ) else 0) + 1 ≤ 1

def buyFree (paid : Bool) := if paid then (0 : ℝ) else 1

def chosenAtom (C : Pair J) (t : Bool → ℝ) (j : J) :=
  baseAtom C j + (1-t false)*freeAtom C false j + t false*freeAtom C true j

def offer (C : Pair J) (f : J → ℝ) (t : Bool → ℝ) :=
  ∑ j, chosenAtom C t j * f j

variable {C : Pair J} {t : Bool → ℝ}

theorem atom_checks (C : Pair J) (a : Bool) :
    (∀ j, 0 ≤ baseAtom C j ∧ 0 ≤ freeAtom C a j) ∧
    (∑ j, baseAtom C j) = paidMass C true ∧
    (∑ j, freeAtom C a j) = paidMass C false := by
  have u : (∑ j, baseAtom C j) = 1-tv C := by
    simp only [baseAtom,tv_overlap,sub_sub_cancel]
  refine ⟨?_,u,?_⟩
  · intro j
    refine ⟨le_min (C.left.nn _) (C.right.nn _),sub_nonneg.mpr ?_⟩
    cases a
    · exact min_le_left _ _
    · exact min_le_right _ _
  cases a <;> simp [freeAtom,paidMass,sum_sub_distrib,u,Law.total]

theorem voucher_law (a : Shared C) :
    0 < paidMass C true ∧ 0 ≤ paidMass C false ∧
      paidMass C true + paidMass C false = 1 := by
  refine ⟨?_,tv_nonneg C,?_⟩
  · rw [← (atom_checks C true).2.1]
    obtain ⟨j,r⟩ := positive_member C.left
    exact sum_pos' (fun i _ => ((atom_checks C true).1 i).1)
      ⟨j,mem_univ _,lt_min r (a j r)⟩
  simp [paidMass]

theorem voucher_blind {w : ℝ} (a : Shared C) (p : RateOK C (fun _ => w)) : w = 0 := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (p.1 true).1
  have k := p.2 true (voucher_law a).1 h
  norm_num at k

theorem buy_ok (C : Pair J) : RateOK C buyFree := by
  constructor
  · intro h; cases h <;> norm_num [buyFree]
  intro h _ g
  cases h <;> norm_num [buyFree] at *

theorem pass_ok (C : Pair J) : RateOK C (fun _ => 0) := by
  simp [RateOK]

theorem chosen_eq (C : Pair J) (t : Bool → ℝ) (j : J) :
    chosenAtom C t j = (1-t false)*C.left.p j + t false*C.right.p j := by
  simp only [chosenAtom,freeAtom,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem chosen_law (h : RateOK C t) :
    (∀ j, 0 ≤ chosenAtom C t j) ∧ (∑ j, chosenAtom C t j) = 1 := by
  constructor
  · intro j
    rw [chosen_eq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (h.1 false).2) (C.left.nn _))
      (mul_nonneg (h.1 false).1 (C.right.nn _))
  simp only [chosen_eq,sum_add_distrib,← mul_sum,Law.total,mul_one,sub_add_cancel]

theorem offer_price (C : Pair J) (f : J → ℝ) (t : Bool → ℝ) :
    offer C f t = (1-t false)*value C.left f + t false*value C.right f := by
  simp only [offer,chosen_eq,add_mul,mul_assoc,sum_add_distrib,← mul_sum,value]

theorem buy_price (C : Pair J) (f : J → ℝ) :
    offer C f buyFree = value C.right f := by simp [offer_price,buyFree]

theorem skip_price (C : Pair J) (f : J → ℝ) :
    offer C f (fun _ => 0) = value C.left f := by simp [offer_price]

theorem voucher_optimal (p : RateOK C t)
    {f : J → ℝ} (m : value C.right f ≤ value C.left f) : value C.right f ≤ offer C f t := by
  rw [offer_price]
  have b := mul_nonneg (sub_nonneg.mpr (p.1 false).2) (sub_nonneg.mpr m)
  linarith only [b]

end Carry

#print axioms Carry.atom_checks
#print axioms Carry.voucher_law
#print axioms Carry.voucher_blind
#print axioms Carry.buy_ok
#print axioms Carry.pass_ok
#print axioms Carry.chosen_eq
#print axioms Carry.chosen_law
#print axioms Carry.offer_price
#print axioms Carry.buy_price
#print axioms Carry.skip_price
#print axioms Carry.voucher_optimal
