import CarryCommon

open Finset
open scoped Classical
noncomputable section
namespace Carry

def amber : Pair Bool where
  left := toss (3/11) (by norm_num) (by norm_num)
  right := toss (1/11) (by norm_num) (by norm_num)

def green : Pair Bool where
  left := toss (9/11) (by norm_num) (by norm_num)
  right := toss (6/11) (by norm_num) (by norm_num)

def twinScore (d : Law Bool) (B : Pair Bool) :=
  fixed (repaired desk dropAll (sameCoin d) ()) B

def amberBill (p : ℝ) := (bill 3 p + 10 * bill (4/5) p)/11
def greenBill (p : ℝ) := (6 * bill (3/2) p + 5 * bill (2/5) p)/11

theorem twin_shared : Shared amber ∧ Shared green := by
  constructor <;> intro i _ <;> cases i <;> norm_num [amber,green,toss]

theorem weighted_bill (d : Law Bool) {u v z : ℝ} (h : 0 ≤ v) (e : v*z = u) :
    tail (repaired desk dropAll (sameCoin d) ()) u v = v * bill z (d.p true) := by
  rw [← desk_fee,← tail_scale _ h,e,mul_one]

theorem twin_scores (d : Law Bool) :
    twinScore d amber = amberBill (d.p true) ∧ twinScore d green = greenBill (d.p true) := by
  constructor <;> rw [twinScore,fixed_swap,fixed,Fintype.sum_bool]
  · norm_num only [amber,toss,ite_true,Bool.false_eq_true,ite_false]
    rw [weighted_bill _ (z := 3) (by norm_num) (by norm_num),
        weighted_bill _ (z := 4/5) (by norm_num) (by norm_num),amberBill]
    ring
  · norm_num only [green,toss,ite_true,Bool.false_eq_true,ite_false]
    rw [weighted_bill _ (z := 3/2) (by norm_num) (by norm_num),
        weighted_bill _ (z := 2/5) (by norm_num) (by norm_num),greenBill]
    ring

theorem twin_cuts (p : ℝ) :
    23/66-8*p/33 ≤ amberBill p ∧ 13/66+8*p/33 ≤ amberBill p ∧
    9/22-3*p/11 ≤ greenBill p ∧ 6*p/11 ≤ greenBill p := by
  obtain ⟨_,a,_,_⟩ := fee_bounds 3 p (1/4)
  obtain ⟨_,b,_,_⟩ := fee_bounds 3 p (3/4)
  obtain ⟨c,_,d,_⟩ := fee_bounds (4/5) p (1/4)
  obtain ⟨_,_,_,e⟩ := fee_bounds (4/5) p (3/4)
  obtain ⟨_,f,g,_⟩ := fee_bounds (3/2) p (1/4)
  obtain ⟨_,j,_,i⟩ := fee_bounds (3/2) p (3/4)
  obtain ⟨k,_,_,_⟩ := fee_bounds (2/5) p (1/4)
  obtain ⟨m,_,_,_⟩ := fee_bounds (2/5) p (3/4)
  unfold amberBill greenBill bill
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem twin_floor (p : ℝ) :
    3/11 ≤ amberBill p ∧ 3/11 ≤ greenBill p ∧
    111/374 ≤ max (amberBill p) (greenBill p) ∧
    (amberBill p = 3/11 ↔ p = 5/16) ∧ (greenBill p = 3/11 ↔ p = 1/2) ∧
    (max (amberBill p) (greenBill p) = 111/374 ↔ p = 7/17) := by
  obtain ⟨a,b,c,d⟩ := twin_cuts p
  have u := le_max_left (amberBill p) (greenBill p)
  have v := le_max_right (amberBill p) (greenBill p)
  refine ⟨by linarith,by linarith,by linarith,?_,?_,?_⟩
  all_goals
    constructor
    · intro h
      linarith
    · rintro rfl
      norm_num [amberBill,greenBill,bill,testFee,pp,max_def]

/-- Two actual independent binary continuations have identical best joint errors.
Committing one stochastic reader for both costs an extra 9/374, exactly. -/
theorem two_suffix_gap :
    (∃ d, Hard desk dropAll (sameCoin d) desk.old ∧ twinScore d amber = 3/11) ∧
    (∃ d, Hard desk dropAll (sameCoin d) desk.old ∧ twinScore d green = 3/11) ∧
    (∃ d, Hard desk dropAll (sameCoin d) desk.old ∧
       max (twinScore d amber) (twinScore d green) = 3/11 + 9/374) ∧
    ∀ d, 3/11 ≤ twinScore d amber ∧ 3/11 ≤ twinScore d green ∧
       3/11 + 9/374 ≤ max (twinScore d amber) (twinScore d green) := by
  refine ⟨⟨toss (5/16) (by norm_num) (by norm_num), desk_legal _,?_⟩,
    ⟨toss (1/2) (by norm_num) (by norm_num), desk_legal _,?_⟩,
    ⟨toss (7/17) (by norm_num) (by norm_num), desk_legal _,?_⟩,fun d => ?_⟩
  · rw [(twin_scores _).1]
    exact (twin_floor _).2.2.2.1.mpr rfl
  · rw [(twin_scores _).2]
    exact (twin_floor _).2.2.2.2.1.mpr rfl
  · rw [(twin_scores _).1,(twin_scores _).2, show (3:ℝ)/11 + 9/374 = 111/374 by norm_num]
    exact (twin_floor _).2.2.2.2.2.mpr rfl
  · rw [(twin_scores _).1,(twin_scores _).2, show (3:ℝ)/11 + 9/374 = 111/374 by norm_num]
    exact ⟨(twin_floor _).1,(twin_floor _).2.1,(twin_floor _).2.2.1⟩

/-- Only the terminal test changes. It never sends a bit back to the reader. -/
def finalTest (which : Bool) (i : Bool × Bool) : ℝ :=
  if i = (which,!which) then (if which then 1 else 1/2) else 0

theorem final_range (which : Bool) (i : Bool × Bool) :
    0 ≤ finalTest which i ∧ finalTest which i ≤ 1 := by
  unfold finalTest
  split_ifs <;> norm_num

def newRead (d : Law Bool) (which : Bool) :=
  value (repaired desk dropAll (sameCoin d) ()).left (finalTest which)

theorem unchanged_scores (d : Law Bool) :
    (∀ i, value (joint oldCoin) (finalTest i) = 1/12) ∧
    newRead d false = d.p true/3 ∧ newRead d true = (1-d.p true)/3 := by
  have e := d.total
  rw [Fintype.sum_bool] at e
  have y : d.p false = 1-d.p true := by linarith
  refine ⟨fun i => ?_,?_,?_⟩
  · cases i <;> norm_num [value,Fintype.sum_prod_type,Fintype.sum_bool,finalTest,joint_at,
      oldCoin,priorMode,toss]
  all_goals
    rw [newRead,desk_output]
    norm_num [value,Fintype.sum_prod_type,Fintype.sum_bool,finalTest,joint_at,priorMode,toss,y]
    ring

/-- Each terminal loss by itself has best risk zero, yet common best risk
1/6 exceeds the old 1/12. Both claims allow private randomization. -/
theorem unchanged_gap :
    (∀ i, (∀ d, 0 ≤ newRead d i) ∧
      ∃ d, Hard desk dropAll (sameCoin d) desk.old ∧ newRead d i = 0) ∧
    (∀ d, 1/12 + 1/12 ≤ max (newRead d false) (newRead d true)) ∧
    ∃ d, Hard desk dropAll (sameCoin d) desk.old ∧
      max (newRead d false) (newRead d true) = 1/6 := by
  refine ⟨fun i => ⟨fun d => ?_,?_⟩,fun d => ?_,?_⟩
  · exact val_nonneg _ fun j => (final_range i j).1
  · cases i
    · exact ⟨toss 0 (by norm_num) (by norm_num),desk_legal _,by
        rw [(unchanged_scores _).2.1]; norm_num [toss]⟩
    · exact ⟨toss 1 (by norm_num) (by norm_num),desk_legal _,by
        rw [(unchanged_scores _).2.2]; norm_num [toss]⟩
  · have a := le_max_left (newRead d false) (newRead d true)
    have b := le_max_right (newRead d false) (newRead d true)
    linarith [(unchanged_scores d).2.1,(unchanged_scores d).2.2]
  · refine ⟨toss (1/2) (by norm_num) (by norm_num),desk_legal _,?_⟩
    rw [(unchanged_scores _).2.1,(unchanged_scores _).2.2]
    norm_num [toss]

end Carry

#print axioms Carry.twin_shared
#print axioms Carry.weighted_bill
#print axioms Carry.twin_scores
#print axioms Carry.twin_cuts
#print axioms Carry.twin_floor
#print axioms Carry.two_suffix_gap
#print axioms Carry.final_range
#print axioms Carry.unchanged_scores
#print axioms Carry.unchanged_gap
