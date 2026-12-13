import Lab

noncomputable section
namespace Hard

variable {X : Type} (p : Lab X)

/-- Horizon, remaining duration, remaining fiscal ticks. A disabled action
    falls back to stopping. The suffix minimum is taken *after* the update. -/
def value : ℕ → ℕ → ℕ → X → ℝ
  | 0,_,_ => p.R 0 0
  | h+1,t,e => fun x =>
      min (p.R 0 0 x)
        (min (if 2 ≤ t ∧ 3 ≤ e then p.S (value h (t-2) (e-3)) x else p.R 0 0 x)
             (if 3 ≤ t ∧ 4 ≤ e then p.L (value h (t-3) (e-4)) x else p.R 0 0 x))

theorem can_stop (h t e : ℕ) (x : X) : value p h t e x ≤ p.R 0 0 x := by
  cases h with
  | zero => exact le_rfl
  | succ h => rw [value]; exact min_le_left _ _

theorem can_s {h t e : ℕ} (w : 2 ≤ t ∧ 3 ≤ e) (x : X) :
    value p (h+1) t e x ≤ p.S (value p h (t-2) (e-3)) x := by
  simp only [value,ite_eq_left w]
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem can_l {h t e : ℕ} (w : 3 ≤ t ∧ 4 ≤ e) (x : X) :
    value p (h+1) t e x ≤ p.L (value p h (t-3) (e-4)) x := by
  simp only [value,ite_eq_left w]
  exact (min_le_right _ _).trans (min_le_right _ _)

theorem feedback_le_word {h t e n b : ℕ} (w : legal h t e n b) :
    ∀ x, value p h t e x ≤ p.R n b x := by
  induction h generalizing t e n b with
  | zero =>
    unfold legal at w
    obtain rfl : n = 0 := by omega
    obtain rfl : b = 0 := by omega
    exact fun _ => le_rfl
  | succ h ih =>
    unfold legal at w
    cases n with
    | zero =>
      obtain rfl : b = 0 := by omega
      exact can_stop p _ _ _
    | succ n =>
      cases b with
      | zero =>
        have z := p.sMono (ih (t:=t-2) (e:=e-3) (n:=n) (b:=0) (by unfold legal; omega))
        rw [p.rS n 0 (by omega)] at z
        exact fun x => (can_s p (by omega) x).trans (z x)
      | succ b =>
        have z := p.lMono (ih (t:=t-3) (e:=e-4) (n:=n) (b:=b) (by unfold legal; omega))
        rw [p.rL n b (by omega)] at z
        exact fun x => (can_l p (by omega) x).trans (z x)

theorem word_le_feedback (ok : blocks p) (h t e : ℕ) :
    ∀ x, canonical p h t e x ≤ value p h t e x := by
  induction h generalizing t e with
  | zero => exact fun _ => le_rfl
  | succ h ih =>
    intro x
    have z := common_word p ok (h:=h+1) (t:=t) (e:=e) (n:=0) (b:=0) (by unfold legal; omega) x
    rw [value]
    apply le_min z
    apply le_min
    · split
      next hs =>
        have w := can_legal h (t-2) (e-3)
        have m := p.sMono (ih (t-2) (e-3)) x
        unfold canonical at m
        rw [p.rS _ _ w.2.1] at m
        apply le_trans _ m
        exact common_word p ok (by unfold legal at w ⊢; omega) x
      next _ => exact z
    · split
      next hl =>
        have w := can_legal h (t-3) (e-4)
        have m := p.lMono (ih (t-3) (e-4)) x
        unfold canonical at m
        rw [p.rL _ _ w.2.1] at m
        apply le_trans _ m
        exact common_word p ok (by unfold legal at w ⊢; omega) x
      next _ => exact z

/-- Necessary and sufficient for the *specified canonical word* to be
    optimal for all resource triples and all starting mass pairs. -/
theorem longest_iff :
    (∀ h t e x, value p h t e x = canonical p h t e x) ↔ blocks p := by
  constructor
  · intro eq j hj x
    have bound : ∀ h t e n b, legal h t e n b → canonical p h t e x ≤ p.R n b x :=
      fun h t e _ _ w => (eq h t e x) ▸ feedback_le_word p w x
    match j with
    | 0 => exact bound 1 2 3 0 0 (by unfold legal; omega)
    | 1 => exact bound 2 4 6 1 1 (by unfold legal; omega)
    | 2 => exact bound 3 6 9 2 2 (by unfold legal; omega)
    | 3 => exact bound 4 9 12 3 3 (by unfold legal; omega)
    | _+4 => omega
  · intro ok h t e x
    exact le_antisymm (feedback_le_word p (can_legal h t e) x) (word_le_feedback p ok h t e x)

end Hard
#print axioms Hard.can_stop
#print axioms Hard.can_s
#print axioms Hard.can_l
#print axioms Hard.feedback_le_word
#print axioms Hard.word_le_feedback
#print axioms Hard.longest_iff
