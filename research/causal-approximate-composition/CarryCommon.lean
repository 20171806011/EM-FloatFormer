import CarrySingle
import CarrySharp

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- An old binary readout has biases 1/4 and 3/4 in black-box modes
of prior weights 2/3 and 1/3. The decoder gets a single fixed name. -/
def priorMode := toss (1/3) (by norm_num) (by norm_num)
def oldCoin (x : Bool) :=
  if x then toss (3/4) (by norm_num) (by norm_num) else toss (1/4) (by norm_num) (by norm_num)

def joint (k : Channel Bool Bool) : Law (Bool × Bool) :=
  mix priorMode (fun x => push (k x) fun y => (x,y))

def desk : Seam Unit Bool Bool Unit Unit Unit where
  law _ := joint oldCoin
  old _ _ _ _ := 0
  old_nn _ _ _ _ := le_rfl
  view _ := ()
  write _ _ := True
  read _ _ := True
  extra _ _ _ _ := 0
  extra_nn _ _ _ _ := le_rfl

def sameCoin (d : Law Bool) : Channel Unit Bool := fun _ => d

theorem joint_at (k : Channel Bool Bool) (x s : Bool) :
    (joint k).p (x,s) = priorMode.p x * (k x).p s := by
  cases x <;> cases s <;> simp [joint,push,mix,pureLaw]

theorem desk_legal (d : Law Bool) : Hard desk dropAll (sameCoin d) desk.old := by
  refine ⟨fun _ _ _ => trivial, fun _ s _ => ⟨trivial,fun _ x _ _ _ => ⟨?_,?_⟩⟩⟩
  · change 0 < (joint oldCoin).p (x,s)
    rw [joint_at]
    cases x <;> cases s <;> norm_num [priorMode,oldCoin,toss]
  · intro _
    norm_num [incurred,desk]

theorem desk_output (d : Law Bool) :
    repaired desk dropAll (sameCoin d) () = (⟨joint (fun _ => d),joint oldCoin⟩ : Pair _) := by
  unfold repaired
  congr 1
  apply test_ext
  intro f
  simp only [desk,joint,Expand,dropAll,sameCoin,follow,pure_mix,mix_test,push_test,val_const]

def testFee (z p q : ℝ) := pp (z*p-q) + pp (z*(1-p)-(1-q))
def bill (z p : ℝ) := (2 * testFee z p (1/4) + testFee z p (3/4))/3

theorem fee_scaled (z p q a : ℝ) (h : 0 ≤ a) :
    pp (z*(a*p)-1*(a*q)) + pp (z*(a*(1-p))-1*(a*(1-q))) =
    a * testFee z p q := by
  rw [testFee,mul_add,← pp_mul h,← pp_mul h]
  congr 2 <;> ring

theorem desk_fee (z : ℝ) (d : Law Bool) :
    tail (repaired desk dropAll (sameCoin d) ()) z 1 = bill z (d.p true) := by
  have e := d.total
  rw [Fintype.sum_bool] at e
  have y : d.p false = 1-d.p true := by linarith
  rw [desk_output,tail,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,joint_at,y,oldCoin,priorMode,toss,ite_true,Bool.false_eq_true,
    ite_false]
  rw [fee_scaled _ _ _ _ (by norm_num),fee_scaled _ _ _ _ (by norm_num),bill]
  ring

theorem fee_bounds (z p q : ℝ) :
    0 ≤ testFee z p q ∧ z-1 ≤ testFee z p q ∧ z*p-q ≤ testFee z p q ∧
      z*(1-p)-(1-q) ≤ testFee z p q := by
  unfold testFee
  have a := pp_large (z*p-q)
  have b := pp_large (z*(1-p)-(1-q))
  have c := pp_nonneg (z*p-q)
  have d := pp_nonneg (z*(1-p)-(1-q))
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def sharedBill (p : ℝ) := (bill (1/2) p + 2*bill 1 p + bill (3/2) p)/4

theorem bias_lower (p : ℝ) :
    1/6 ≤ bill 1 p ∧ (bill 1 p = 1/6 ↔ p = 1/4) ∧
    0 ≤ bill (1/2) p ∧ (bill (1/2) p = 0 ↔ p = 1/2) ∧
    1/2 ≤ bill (3/2) p ∧ (bill (3/2) p = 1/2 ↔ p = 1/2) ∧
    1/4 ≤ sharedBill p := by
  obtain ⟨l,_,j,i⟩ := fee_bounds (1/2) p (1/4)
  obtain ⟨d,_,_,k⟩ := fee_bounds (1/2) p (3/4)
  obtain ⟨_,_,a,b⟩ := fee_bounds 1 p (1/4)
  obtain ⟨_,_,_,c⟩ := fee_bounds 1 p (3/4)
  obtain ⟨_,m,g,_⟩ := fee_bounds (3/2) p (1/4)
  obtain ⟨_,n,_,f⟩ := fee_bounds (3/2) p (3/4)
  unfold sharedBill bill
  refine ⟨by linarith,?_,by linarith,?_,by linarith,?_,by linarith⟩
  all_goals
    constructor
    · intro h
      linarith
    · rintro rfl
      norm_num [testFee,pp,max_def]

/-- Three public prefix outcomes have masses (1,4,3)/8 on the repaired
side and (1,2,1)/4 on the reference side. A decoder unable to read that
prefix is strictly worse than the unattainable row-wise optimizer. -/
theorem common_gap :
    sharedBill (1/4) = 1/4 ∧ sharedBill (1/2) = 1/4 ∧
    (bill (1/2) (1/2) + 2*bill 1 (1/4) + bill (3/2) (1/2))/4 = 5/24 ∧
    ∀ p, 5/24 + 1/24 ≤ sharedBill p := by
  refine ⟨?_,?_,?_,fun p => ?_⟩
  · norm_num [sharedBill,bill,testFee,pp,max_def]
  · norm_num [sharedBill,bill,testFee,pp,max_def]
  · norm_num [bill,testFee,pp,max_def]
  · linarith [(bias_lower p).2.2.2.2.2.2]

/-- Even pointwise choice after a whole suffix test is weaker than
a single legal decoder when private randomness is unavailable. -/
theorem pure_order :
    (∀ f : Bool → ℝ, ∃ i, f i ≤ (f false + f true)/2) ∧
    (∀ i : Bool, ∃ f : Bool → ℝ, (∀ j, 0 ≤ f j ∧ f j ≤ 1) ∧
      f i - (f false + f true)/2 = 1/2) := by
  constructor
  · intro f
    rcases le_total (f false) (f true) with a|a
    · exact ⟨false,by linarith⟩
    · exact ⟨true,by linarith⟩
  · intro i
    refine ⟨fun j => if j=i then 1 else 0,?_,?_⟩
    · intro j
      by_cases e : j=i <;> norm_num [e]
    · cases i <;> norm_num

end Carry

#print axioms Carry.joint_at
#print axioms Carry.desk_legal
#print axioms Carry.desk_output
#print axioms Carry.fee_scaled
#print axioms Carry.desk_fee
#print axioms Carry.fee_bounds
#print axioms Carry.bias_lower
#print axioms Carry.common_gap
#print axioms Carry.pure_order
