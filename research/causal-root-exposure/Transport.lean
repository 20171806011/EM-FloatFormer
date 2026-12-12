import Descent
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


def joined (s : H) (b : ℝ) (w : H → ℝ) :=
  visible s b w (.ask r l n) ∧
  (∀ h a, gap r l n b w h a=gap r l n b w s a) ∧
  (∀ a o, 0 < gap r l n b w s a →
    contract s (gap r l n b w s a) (edge l w a o) (n a o))

theorem child_strict (z : 0 < w h) {P : Tariff A O} {a : A}
    (u : bill r l n w h P a < stopCost b w h (.ask r l n)) (o : O) :
    seen (gap r l n b w h a) (edge l w a o) h (n a o) (child P a o) < gap r l n b w h a := by
  apply lt_of_le_of_lt (min_le_right _ _)
  have g := (bill_strict _ _ _ z u).2
  have y := Finset.single_le_sum (a:=o)
    (f:=fun i => edge l w a i h * shift h (n a i) (child P a i))
    (fun i _ => mul_nonneg (mul_pos z (l.pos h a i)).le (shift_pos _ _ _)) (Finset.mem_univ o)
  have p := mul_nonneg z.le (show 0 ≤ price P a from le_max_left _ _)
  rw [bill_split,base_recover r l n g] at u
  linarith

theorem activate (z : ∀ h, 0 < w h) (v : joined r l n s b w)
    {P : Tariff A O} {a : A} (u : bill r l n w h P a < stopCost b w h (.ask r l n)) :
    0 < gap r l n b w s a ∧
    ∀ i o, seen (gap r l n b w s a) (edge l w a o) i (n a o) (child P a o) < gap r l n b w s a := by
  have g := (bill_strict r l n (z h) u).2.trans_eq (v.2.1 h a)
  refine ⟨g,?_⟩
  intro i o
  have c := v.2.2 a o g
  have t := child_strict _ _ _ (z h) u o
  rw [v.2.1 h a,c.1 h] at t
  rw [c.1 i]; exact t

theorem move_transfer (z : ∀ h, 0 < w h) (v : joined r l n s b w)
    {P : Tariff A O} {a : A} (u : bill r l n w h P a < stopCost b w h (.ask r l n)) (k : H) :
    bill r l n w k P a=bill r l n w h P a := by
  obtain ⟨g,e⟩ := activate _ _ _ z v u
  have f : 0 < stopCost b w s (.ask r l n) :=
    ((bill_nonneg r l n (z h) P a).trans_lt u).trans_eq (v.1.1 h)
  have paid : w k * price P a=w h*price P a := by
    rw [v.1.2.1 f k,v.1.2.1 f h]
  have base : bill r l n w k free a=bill r l n w h free a := by
    rw [base_recover r l n (g.trans_eq (v.2.1 k a).symm),
      base_recover r l n (g.trans_eq (v.2.1 h a).symm),
      v.1.1 k,v.1.1 h,v.2.1 k a,v.2.1 h a]
  rw [bill_split,bill_split r l n w h P a,base,paid]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  have c := v.2.2 a o g
  rw [← actual_cost (e k o),← actual_cost (e h o),c.1 k,c.1 h]

theorem observed_equal (z : ∀ h, 0 < w h) (v : joined r l n s b w)
    (P : Tariff A O) (h k : H) :
    seen b w h (.ask r l n) P=seen b w k (.ask r l n) P := by
  have le (i j : H) : seen b w i (.ask r l n) P ≤ seen b w j (.ask r l n) P := by
    rcases lt_or_eq_of_le (seen_le b (z j) (.ask r l n) P) with u|u
    · obtain ⟨a,y⟩ := purchase_if r l n (z j) u
      exact (seen_bill _ _ _ _ (z i) P a).trans_eq
        ((move_transfer _ _ _ z v (y.trans_lt u) i).trans y)
    exact (seen_le b (z i) _ _).trans_eq ((v.1.1 i).trans ((v.1.1 j).symm.trans u.symm))
  exact le_antisymm (le h k) (le k h)

end Recovery

#print axioms Recovery.child_strict
#print axioms Recovery.activate
#print axioms Recovery.move_transfer
#print axioms Recovery.observed_equal
