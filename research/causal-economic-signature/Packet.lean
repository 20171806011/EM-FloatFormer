import Reference
noncomputable section
namespace Recovery




def slope (j : Axis) : ℝ := if j=1 then -2 else 1
def joint (t : ℝ) (i : Field) := (5+t*slope i.1*slope i.2)/45
def mean (i : Field) : ℝ := ((3*i.1.val+i.2.val+1 : ℕ):ℝ)/10
def variance (i : Field) := mean i*(1-mean i)

theorem mean_inside (i : Field) : 0 < mean i ∧ mean i < 1 := by
  unfold mean
  have x : 3*i.1.val+i.2.val+1 < 10 := by omega
  have w : ((3*i.1.val+i.2.val+1:ℕ):ℝ) < 10 := by exact_mod_cast x
  exact ⟨by positivity,by linarith⟩

theorem mean_distinct : Function.Injective mean := by
  rintro ⟨u,v⟩ ⟨a,b⟩ h
  have q : 3*u.val+v.val+1=3*a.val+b.val+1 := by
    unfold mean at h
    exact_mod_cast ((div_left_inj₀ (by norm_num : (10:ℝ)≠0)).mp h)
  exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext (by simp only; omega))

theorem joint_positive {t : ℝ} (p : -1 ≤ t ∧ t ≤ 1) (i : Field) :
    0 < joint t i := by
  unfold joint slope
  split_ifs <;> linarith [p.1,p.2]

theorem row_total (t : ℝ) (i : Axis) :
    ∑ j, joint t (i,j)=1/3 := by
  norm_num [joint,slope,Fin.sum_univ_succ]; split_ifs <;> ring

theorem column_total (t : ℝ) (j : Axis) :
    ∑ i, joint t (i,j)=1/3 := by
  norm_num [joint,slope,Fin.sum_univ_succ]; split_ifs <;> ring

theorem row_paired (t : ℝ) (i : Axis) :
    ∑ j, joint t (i,j)*mean (i,j)=∑ j, joint 0 (i,j)*mean (i,j) := by
  norm_num [joint,slope,mean,Fin.sum_univ_succ]; split_ifs <;> ring

theorem column_paired (t : ℝ) (j : Axis) :
    ∑ i, joint t (i,j)*mean (i,j)=∑ i, joint 0 (i,j)*mean (i,j) := by
  norm_num [joint,slope,mean,Fin.sum_univ_succ]; split_ifs <;> ring

theorem joint_total (t : ℝ) : ∑ i, joint t i=1 := by
  rw [Fintype.sum_prod_type]
  norm_num [row_total]

theorem joint_fair (t : ℝ) : ∑ i, joint t i*mean i=1/2 := by
  rw [Fintype.sum_prod_type]
  norm_num [joint,slope,mean,Fin.sum_univ_succ]; ring

theorem unread (t : ℝ) : ∑ i, joint t i*variance i=11/60 := by
  rw [Fintype.sum_prod_type]
  norm_num [joint,variance,slope,mean,Fin.sum_univ_succ]; ring

theorem one_cell (t : ℝ) : joint t center=(5+4*t)/45 := by
  simp [joint,center,slope]; ring

theorem unique_channel {a b : ℝ} (p : joint a center=joint b center) : a=b := by
  rw [one_cell,one_cell] at p
  linarith

end Recovery

#print axioms Recovery.mean_inside
#print axioms Recovery.mean_distinct
#print axioms Recovery.joint_positive
#print axioms Recovery.row_total
#print axioms Recovery.column_total
#print axioms Recovery.row_paired
#print axioms Recovery.column_paired
#print axioms Recovery.joint_total
#print axioms Recovery.joint_fair
#print axioms Recovery.unread
#print axioms Recovery.one_cell
#print axioms Recovery.unique_channel
