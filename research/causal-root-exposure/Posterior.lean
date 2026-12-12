import Root
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


def calibrated : Tree H A O W → Prop
  | .endAt _ => True
  | .ask d q m =>
      (∀ h a, (∑ o, q.q h a o*(desk (m a o)).p h)=d.p h) ∧
      ∀ a o, calibrated (m a o)

theorem split_variance (f : calibrated (.ask r l n)) (h : H) (a : A) :
    amount r l n h free a =
      ∑ o, l.q h a o * (gain h (n a o) free + ((desk (n a o)).p h - r.p h)^2) := by
  have z : (∑ o, l.q h a o * (risk (desk (n a o)) h - gain h (n a o) free)) +
      (∑ o, l.q h a o * (gain h (n a o) free + ((desk (n a o)).p h - r.p h)^2)) =
      (1-2*r.p h)*(∑ o, l.q h a o * (desk (n a o)).p h) +
      (r.p h)^2*(∑ o, l.q h a o) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    unfold risk
    ring
  rw [f.1 h a,l.total] at z
  have no (o : O) : child (free : Tariff A O) a o=free := rfl
  simp only [amount,no]
  rw [sub_eq_iff_eq_add',z]
  unfold risk
  ring

theorem child_contribution (f : calibrated (.ask r l n)) (h : H) (a : A) (o : O) :
    l.q h a o * (gain h (n a o) free + ((desk (n a o)).p h - r.p h)^2) ≤
      cap r l n h a := by
  refine le_trans ?_ (le_max_right _ _)
  rw [split_variance _ _ _ f]
  exact Finset.single_le_sum (f:=fun j => l.q h a j *
    (gain h (n a j) free + ((desk (n a j)).p h - r.p h)^2))
    (fun j _ => mul_nonneg (l.pos _ _ _).le
      (add_nonneg (gain_nonneg ..) (sq_nonneg _))) (Finset.mem_univ o)

theorem branch_bound (f : calibrated (.ask r l n)) (h : H) (a : A) (o : O) :
    l.q h a o * gain h (n a o) free ≤ cap r l n h a :=
  le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (l.pos _ _ _).le) (child_contribution r l n f h a o)

theorem at_equality (f : calibrated (.ask r l n)) (h : H) (a : A) (o : O)
    (e : cap r l n h a ≤ l.q h a o * gain h (n a o) free) :
    (desk (n a o)).p h = r.p h := by
  have v := le_of_mul_le_mul_left ((child_contribution r l n f h a o).trans e) (l.pos h a o)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem zero_cap (f : calibrated (.ask r l n)) (h : H) (a : A) (o : O)
    (e : cap r l n h a = 0) :
    (desk (n a o)).p h = r.p h ∧ gain h (n a o) free=0 := by
  have u : 0 ≤ l.q h a o * gain h (n a o) free :=
    mul_nonneg (l.pos _ _ _).le (gain_nonneg ..)
  exact ⟨at_equality r l n f h a o (e.trans_le u),
    (mul_eq_zero.mp (le_antisymm ((branch_bound r l n f h a o).trans_eq e) u)).resolve_left
      (l.pos h a o).ne'⟩

end Recovery

#print axioms Recovery.split_variance
#print axioms Recovery.child_contribution
#print axioms Recovery.branch_bound
#print axioms Recovery.at_equality
#print axioms Recovery.zero_cap
