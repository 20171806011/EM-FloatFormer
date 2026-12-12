import Market
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]


theorem gain_nonneg (h : H) (t : Tree H A O W) (P : Tariff A O) : 0 ≤ gain h t P := by
  cases t
  · exact le_rfl
  exact rest _

theorem opt_nonneg (h : H) (t : Tree H A O W) (P : Tariff A O) : 0 ≤ opt h t P := by
  induction t generalizing P with
  | endAt r => simpa [opt,desk,gain] using risk_pos r h
  | ask r l n ih =>
    unfold opt
    rw [desk,bellman,sub_nonneg]
    apply best_le (risk_pos r h)
    intro a
    have e := Finset.sum_nonneg (s:=Finset.univ) (fun o _ =>
      mul_nonneg (l.pos h a o).le (ih a o (child P a o)))
    exact (sub_le_self _ (show 0 ≤ price P a from le_max_left _ _)).trans (sub_le_self _ e)

theorem gain_max (h : H) (t : Tree H A O W) (P : Tariff A O) :
    gain h t P ≤ gain h t free := by
  induction t generalizing P with
  | endAt r => exact le_rfl
  | ask r l n ih =>
    rw [bellman,bellman]
    apply best_mono
    intro a
    unfold bid amount
    rw [price_free,sub_zero]
    apply le_trans (sub_le_self _ (show 0 ≤ price P a from le_max_left _ _))
    apply sub_le_sub_left
    exact Finset.sum_le_sum (fun o _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_left (ih a o (child P a o)) _) (l.pos _ _ _).le)

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem amount_max (h : H) (P : Tariff A O) (a : A) :
    amount r l n h P a ≤ amount r l n h free a := by
  apply sub_le_sub_left
  exact Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (gain_max h (n a o) (child P a o)) _) (l.pos _ _ _).le)

theorem amount_small (h : H) (P : Tariff A O) (a : A) :
    amount r l n h P a < 1 := by
  apply lt_of_le_of_lt _ (risk_small r h)
  apply sub_le_self
  exact Finset.sum_nonneg (fun o _ => mul_nonneg
    (l.pos _ _ _).le (opt_nonneg h (n a o) (child P a o)))

theorem shift_gain (h : H) (t : Tree H A O W) {u : ℝ} (p : 0 ≤ u) :
    gain h t (top u)=max 0 (gain h t free-u) := by
  cases t with
  | endAt s => simp [gain, max_eq_left (show -u ≤ 0 by linarith)]
  | ask s q m =>
    rw [bellman,bellman,← best_shift _ p]
    congr 1
    funext a
    rw [bid,bid,price_free,price_top p,sub_zero]; rfl

theorem costly (h : H) (a : A) : bid r l n h (top 1) a < 0 := by
  rw [bid,price_top zero_le_one,sub_neg]
  exact amount_small _ _ _ _ _ _

end Recovery

#print axioms Recovery.gain_nonneg
#print axioms Recovery.opt_nonneg
#print axioms Recovery.gain_max
#print axioms Recovery.amount_max
#print axioms Recovery.amount_small
#print axioms Recovery.shift_gain
#print axioms Recovery.costly
