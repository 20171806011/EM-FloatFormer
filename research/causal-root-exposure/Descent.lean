import Focus
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


theorem winner_children {P : Tariff A O} {π : Policy A O W} {a : A}
    (e : wins h (.ask r l n) P π) (f : (π []).buy=some a) (o : O) :
    wins h (n a o) (child P a o) (child π a o) := by
  have u := optimal_move r l n h P π e
  rw [f,pick] at u
  obtain ⟨q,y⟩ := e
  rw [allowed,f] at q
  rw [loss,f,opt,desk,bellman,← u,bid,amount] at y
  refine ⟨q o,?_⟩
  let d (i : O) := loss h (n a i) (child P a i) (child π a i)-opt h (n a i) (child P a i)
  have m (i : O) : 0 ≤ l.q h a i * d i :=
    mul_nonneg (l.pos _ _ _).le (sub_nonneg.mpr (floor_loss _ _ _ _))
  have v : (∑ i, l.q h a i*d i)=0 := by
    dsimp only at y
    simp only [d,opt,mul_sub (l.q h a _) (loss _ _ _ _),Finset.sum_sub_distrib]
    linarith
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => m i)).mp v o (Finset.mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (l.pos _ _ _).ne')

theorem gap_common (p : 0 < b) (z : ∀ h, 0 < w h)
    (f : contract s b w (.ask r l n)) (h : H) (a : A) :
    gap r l n b w h a=gap r l n b w s a := by
  have q := f.1 h (isolate free a 0)
  rw [gap_test _ _ _ _ (z h),gap_test _ _ _ _ (z s),(visible_from p z f).1 h] at q
  exact sub_right_inj.mp q

theorem base_common (p : 0 < b) (z : ∀ h, 0 < w h)
    (f : contract s b w (.ask r l n)) (h : H) {a : A} (d : 0 < gap r l n b w s a) :
    bill r l n w h free a=bill r l n w s free a := by
  have e := gap_common r l n p z f h a
  rw [base_recover _ _ _ (d.trans_eq e.symm),base_recover _ _ _ d,
    (visible_from p z f).1 h,e]

theorem child_contract (p : 0 < b) (z : ∀ h, 0 < w h)
    (f : contract s b w (.ask r l n)) {a : A} (o : O) (d : 0 < gap r l n b w s a) :
    contract s (gap r l n b w s a) (edge l w a o) (n a o) := by
  have g (h : H) := d.trans_eq (gap_common r l n p z f h a).symm
  have same (h : H) (P : Tariff A O) :
      seen (gap r l n b w s a) (edge l w a o) h (n a o) P=
      seen (gap r l n b w s a) (edge l w a o) s (n a o) P := by
    have e := f.1 h (focus a o P)
    rw [focused_seen _ _ _ (z h) (g h),focused_seen _ _ _ (z s) d,
        gap_common _ _ _ p z f h,base_common _ _ _ p z f h d] at e
    exact add_left_cancel e
  refine ⟨same,?_⟩
  intro P u
  have c : seen b w s (.ask r l n) (focus a o P) < b := by
    rw [focused_seen _ _ _ (z s) d,base_recover _ _ _ d]
    have e : stopCost b w s (.ask r l n) ≤ b := min_le_left _ _
    linarith
  obtain ⟨π,y⟩ := f.2 _ c
  have k := focused_forces r l n (z s) d u (y s)
  refine ⟨child π a o,?_⟩
  intro h
  have v := winner_children r l n (y h) k o
  rwa [focus_hit] at v

theorem descent (p : 0 < b) (z : ∀ h, 0 < w h)
    (f : contract s b w t) : test s t b w := by
  induction t generalizing b w with
  | endAt r => exact visible_from p z f
  | ask d q m ih =>
    exact ⟨visible_from p z f,gap_common d q m p z f,
      fun a o e => ih a o e (edge_pos q z a o) (child_contract d q m p z f o e)⟩

end Recovery

#print axioms Recovery.winner_children
#print axioms Recovery.gap_common
#print axioms Recovery.base_common
#print axioms Recovery.child_contract
#print axioms Recovery.descent
