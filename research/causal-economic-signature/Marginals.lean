import Regret
noncomputable section
namespace Recovery




def packetGiven (t : ℝ) (y : Bool) (i : Field) :=
  if y then 2*(joint t i*mean i) else 2*(joint t i-joint t i*mean i)

theorem physical_channel {t : ℝ} (p : -1 ≤ t ∧ t ≤ 1) (y : Bool) :
    (∀ i, 0 < packetGiven t y i) ∧ ∑ i, packetGiven t y i=1 := by
  constructor
  · intro i
    have a := joint_positive p i
    have b := mean_inside i
    cases y
    · change 0 < 2*(joint t i-joint t i*mean i)
      exact mul_pos (by norm_num) (sub_pos.mpr (mul_lt_of_lt_one_right a b.2))
    exact mul_pos (by norm_num) (mul_pos a b.1)
  cases y <;> simp [packetGiven,← Finset.mul_sum,Finset.sum_sub_distrib,joint_fair,joint_total]
  norm_num

theorem fixed_truth (t : ℝ) (i : Field) :
    (1/2)*packetGiven t true i=joint t i*mean i ∧
    (1/2)*packetGiven t false i=joint t i*(1-mean i) := by
  simp only [packetGiven,Bool.false_eq_true,ite_true,ite_false]
  constructor <;> ring

theorem fields_equal (a b : ℝ) (y : Bool) (z : Axis) :
    (∑ j, packetGiven a y (z,j))=(∑ j, packetGiven b y (z,j)) ∧
    (∑ i, packetGiven a y (i,z))=(∑ i, packetGiven b y (i,z)) := by
  cases y <;> simp only [packetGiven,Bool.false_eq_true,ite_true,ite_false,
    ← Finset.mul_sum,Finset.sum_sub_distrib,row_total,column_total,row_paired a,
    row_paired b,column_paired a,column_paired b] <;> simp

theorem two_rows {p q a b c d : ℝ} (u : p ≠ q)
    (m : a+b=c+d) (f : a*p+b*q=c*p+d*q) : a=c ∧ b=d := by
  have z : (a-c)*(p-q)=0 := by
    have e := congrArg (fun t => t*q) m
    linarith
  have g := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr u))
  exact ⟨g,by linarith⟩

theorem two_by_any {J : Type} (p A B : Bool → J → ℝ)
    (different : ∀ j, p false j≠p true j)
    (mass : ∀ j, A false j+A true j=B false j+B true j)
    (paired : ∀ j, A false j*p false j+A true j*p true j=
      B false j*p false j+B true j*p true j) : A=B := by
  funext i j
  have z := two_rows (different j) (mass j) (paired j)
  cases i
  · exact z.1
  exact z.2

end Recovery

#print axioms Recovery.physical_channel
#print axioms Recovery.fixed_truth
#print axioms Recovery.fields_equal
#print axioms Recovery.two_rows
#print axioms Recovery.two_by_any
