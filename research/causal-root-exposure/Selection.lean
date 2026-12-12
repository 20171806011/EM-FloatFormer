import Purchase
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}


theorem actual_cost {P : Tariff A O} (e : seen b w h t P < b) :
    seen b w h t P=w h*shift h t P :=
  min_eq_right (((min_lt_iff.mp e).resolve_left (lt_irrefl _)).le)

theorem actual_stop (e : stopCost b w h t < b) :
    stopCost b w h t=w h*gain h t free :=
  min_eq_right (((min_lt_iff.mp e).resolve_left (lt_irrefl _)).le)

theorem tie_stop (p : 0 < w h) {P : Tariff A O} (e : seen b w h t P < b)
    (q : seen b w h t P=stopCost b w h t) :
    gain h t P=0 := by
  rw [actual_stop (q.symm.trans_lt e),actual_cost e] at q
  have u := mul_left_cancel₀ p.ne' q
  unfold shift at u
  linarith

variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)

theorem purchase_if (z : 0 < w h) {P : Tariff A O}
    (u : seen b w h (.ask r l n) P < stopCost b w h (.ask r l n)) :
    ∃ a, bill r l n w h P a=seen b w h (.ask r l n) P := by
  have e := actual_cost (u.trans_le (min_le_left _ _))
  rw [e] at u ⊢
  have y := lt_of_mul_lt_mul_left (u.trans_le (min_le_right _ _)) z.le
  rw [shift,bellman r l n h P] at y
  obtain ⟨a,p⟩ := maximizer (bid r l n h P)
  cases a with
  | none => rw [← p,pick,sub_zero] at y; exact False.elim (lt_irrefl _ y)
  | some a =>
    exact ⟨a,by rw [bill,shift,bellman r l n h P,← p,pick]⟩

theorem exposed_move (z : 0 < w h) {P : Tariff A O} {a : A}
    (u : bill r l n w h P a=seen b w h (.ask r l n) P)
    (e : seen b w h (.ask r l n) P < b) :
    bid r l n h P a=gain h (.ask r l n) P := by
  rw [bill,actual_cost e,shift] at u
  exact sub_right_inj.mp (mul_left_cancel₀ z.ne' u)

theorem isolation (z : 0 < w h) (b : ℝ) (P : Tariff A O) (a : A) :
    seen b w h (.ask r l n) (isolate P a 0)=
    min (stopCost b w h (.ask r l n)) (bill r l n w h (isolate P a 0) a) := by
  refine le_antisymm (le_min (seen_le b z _ _) (seen_bill _ _ _ _ z _ _)) ?_
  rcases lt_or_eq_of_le (seen_le b z (.ask r l n) (isolate P a 0)) with e|e
  · obtain ⟨c,q⟩ := purchase_if _ _ _ z e
    have f := (bill_strict _ _ _ z (q.trans_lt e)).1
    have v : c=a := by
      by_contra t
      exact (isolated_other r l n h P t 0).not_ge f.le
    rw [v] at q
    exact (min_le_right _ _).trans_eq q
  exact (min_le_left _ _).trans_eq e.symm

theorem cheap_root (w : H → ℝ) (h : H) (a : A) :
    bill r l n w h (isolate free a 0) a=bill r l n w h free a := by
  rw [bill,bill,isolated_bid _ _ _ _ _ _ le_rfl,bid,price_free]

theorem gap_test (b : ℝ) (z : 0 < w h) (a : A) :
    seen b w h (.ask r l n) (isolate free a 0)=stopCost b w h (.ask r l n)-
      gap r l n b w h a := by
  rw [isolation r l n z,cheap_root,gap]
  rcases le_total (stopCost b w h (.ask r l n)) (bill r l n w h free a) with q|q
  · rw [min_eq_left q,max_eq_left (sub_nonpos.mpr q),sub_zero]
  rw [min_eq_right q,max_eq_right (sub_nonneg.mpr q),sub_sub_cancel]

end Recovery

#print axioms Recovery.actual_cost
#print axioms Recovery.actual_stop
#print axioms Recovery.tie_stop
#print axioms Recovery.purchase_if
#print axioms Recovery.exposed_move
#print axioms Recovery.isolation
#print axioms Recovery.cheap_root
#print axioms Recovery.gap_test
