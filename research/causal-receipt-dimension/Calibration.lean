import Correction

noncomputable section
namespace Rare
variable {O : Type} [Fintype O] [DecidableEq O] (C : Setup O)

def adj (i : Option O) (o : O) :=
  (rootXY C i).X*(bitAt C.l o - bitAt C.z o) + (rootXY C i).Y*(bitAt C.r o - bitAt C.z o)

def row (i : Option O) (o : O) := C.u+C.t*adj C i o
def pole (o : O) := bitAt C.r o-bitAt C.l o
def posterior (i : Option O) (o : O) := (pole C o+C.t*ray i o)/4

omit [Fintype O] in
theorem delta_diff (l r o : O) : |bitAt r o-bitAt l o| ≤ 1 := by
  unfold bitAt
  split <;> split <;> norm_num

theorem deviation (i : Option O) (o : O) : |row C i o-C.u| ≤ 40*C.t := by
  rw [row,add_sub_cancel_left,abs_mul,abs_of_pos C.tp]
  have q : |adj C i o| ≤ 30 := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    have h := mul_le_mul (rootXY C i).boundX (delta_diff C.z C.l o)
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 15)
    have g := mul_le_mul (rootXY C i).boundY (delta_diff C.z C.r o)
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 15)
    linarith
  linarith [mul_le_mul_of_nonneg_left q C.tp.le,C.tp]

theorem full_row (i : Option O) (o : O) : 0 < row C i o := by
  linarith [(abs_le.mp (deviation C i o)).1,tcap C,C.up]

theorem strict_mean (i : Option O) (o : O) : |posterior C i o| < 1/2 := by
  rw [posterior,abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num),div_lt_iff₀ (by norm_num : (0:ℝ)<4)]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,(ray_unit i o).1,abs_of_pos C.tp]
  unfold pole
  linarith [tp_le C,delta_diff C.l C.r o]

theorem moment (i : Option O) (v : O → ℝ) :
    ∑ o, row C i o*v o = C.u * (∑ o, v o) +
    C.t*((rootXY C i).X*(v C.l-v C.z)+(rootXY C i).Y*(v C.r-v C.z)) := by
  have loc (o : O) : row C i o*v o = C.u*v o +
      C.t*((rootXY C i).X*(bitAt C.l o*v o-bitAt C.z o*v o) +
      (rootXY C i).Y*(bitAt C.r o*v o-bitAt C.z o*v o)) := by unfold row adj; ring
  simp only [loc,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,marked_eval_aux]

theorem row_total (i : Option O) : ∑ o, row C i o = 1 := by
  have e := moment C i (fun _ => 1)
  simpa [mul_comm C.u,C.norm] using e

theorem pole_values : pole C C.l= -1 ∧ pole C C.r=1 ∧ pole C C.z=0 := by
  simp [pole,bitAt,C.lr,C.lr.symm,C.lz,C.rz]

theorem pole_sum : ∑ o, pole C o = 0 := by
  simp only [pole,Finset.sum_sub_distrib,unit_mark,sub_self]

theorem pole_second : ∑ o, (pole C o)^2 = 2 := by
  have h (o : O) : (pole C o)^2 = bitAt C.l o+bitAt C.r o := by
    by_cases e : o=C.l
    · subst o;norm_num [pole,bitAt,C.lr.symm]
    simp only [pole,bitAt,ite_eq_right (Ne.symm e)]
    split <;> norm_num
  simp only [h,Finset.sum_add_distrib,unit_mark]
  norm_num

theorem pole_cross (i : Option O) :
    ∑ o, pole C o * ray i o = ray i C.r - ray i C.l := by
  simp only [pole,sub_mul,Finset.sum_sub_distrib,marked_eval_aux]

theorem first_moment (i : Option O) : ∑ o, row C i o*posterior C i o=0 := by
  have q : ∑ o, posterior C i o = 1/4*(C.t*∑ o,ray i o) := by
    simp only [posterior,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,
      pole_sum,← Finset.mul_sum]
    ring
  rw [moment,q]
  obtain ⟨l,r,z⟩ := pole_values C
  simp only [posterior,l,r,z]
  have e := (rootXY C i).first
  unfold linA linB linearP at e
  have p := congrArg (fun x => C.t*x) e
  linarith only [p]

theorem uniform_square (i : Option O) :
    ∑ o, (posterior C i o)^2 =
      (2 + 2*C.t*(ray i C.r-ray i C.l)+Fintype.card O*C.t^2)/16 := by
  have loc (o : O) : (posterior C i o)^2 =
      1/16*(pole C o)^2 + (2*C.t/16)*(pole C o*ray i o) + C.t^2/16 := by
    rw [posterior]
    rcases ray_sign i o with e|e <;> rw [e] <;> ring
  simp only [loc,Finset.sum_add_distrib,← Finset.mul_sum,pole_second,pole_cross,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  ring

theorem square_delta (i : Option O) (o : O) :
    (posterior C i o)^2-(posterior C i C.z)^2 =
      ((pole C o)^2 + 2*C.t*pole C o*ray i o)/16 := by
  simp only [posterior,(pole_values C).2.2]
  rcases ray_sign i o with e|e <;> rcases ray_sign i C.z with u|u <;> rw [e,u] <;> ring

theorem final_square (i : Option O) :
    ∑ o, row C i o*(posterior C i o)^2 = (2*C.u+C.t^2)/16 := by
  rw [moment,uniform_square,square_delta,square_delta,(pole_values C).1,(pole_values C).2.1]
  have e := (rootXY C i).second
  unfold linC linD linearQ at e
  have p := congrArg (fun x => C.t*x) e
  have n := congrArg (fun x => C.t^2*x) C.norm
  linarith only [p,n]

def calibrated : Read (Option O) O where
  q := row C
  prob := fun i o => (full_row C i o).le
  total := row_total C
  μ := posterior C
  bounded := fun i o => (strict_mean C i o).le
  fair := first_moment C
  U := (2*C.u+C.t^2)/16
  common := final_square C

def activeFrame : Frame O where
  R := calibrated C
  a := C.t/4
  f := fun o => pole C o/4
  u := C.u
  v := 40*C.t
  pos := div_pos C.tp (by norm_num)
  k := C.k
  up := C.up
  vp := mul_nonneg (by norm_num) C.tp.le
  tiny := C.tiny
  close := deviation C
  displace := by
    intro i o
    change posterior C i o=_
    rw [posterior];ring

theorem strict_joint (i : Option O) (o : O) (e : ℝ) (h : e=1 ∨ e= -1) :
    0 < (calibrated C).q i o*(1/2+e*(calibrated C).μ i o) := by
  apply mul_pos (full_row C i o)
  change 0 < 1/2+e*posterior C i o
  have q := abs_lt.mp (strict_mean C i o)
  rcases h with rfl|rfl <;>linarith

theorem exact_witness_size (k : ℕ) (h : 3 ≤ k) :
    ∃ (R : Read (Option (Fin k)) (Fin k)) (ε : ℝ),
      (∀ i o e, e=1 ∨ e= -1 → 0 < R.q i o*(1/2+e*R.μ i o)) ∧ 0 ≤ ε ∧
      (∀ T : Finset (Option (Fin k)), T.card ≤ k → pure R T ε) ∧
      ¬ random R Finset.univ ε := by
  let A := canonical k h
  refine ⟨calibrated A,cheaper (activeFrame A),strict_joint A,?_⟩
  have cert := strict_certificate (activeFrame A)
  rw [Fintype.card_fin] at cert
  exact cert

end Rare
end

#print axioms Rare.delta_diff
#print axioms Rare.deviation
#print axioms Rare.full_row
#print axioms Rare.strict_mean
#print axioms Rare.moment
#print axioms Rare.row_total
#print axioms Rare.pole_values
#print axioms Rare.pole_sum
#print axioms Rare.pole_second
#print axioms Rare.pole_cross
#print axioms Rare.first_moment
#print axioms Rare.uniform_square
#print axioms Rare.square_delta
#print axioms Rare.final_square
#print axioms Rare.strict_joint
#print axioms Rare.exact_witness_size
