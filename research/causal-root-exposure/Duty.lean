import Immutable
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


def certifyNow (t : Tree H A O W) := ∃ j, ∀ h, (desk t).valid h j

def required (s : H) : Tree H A O W → Prop → Prop
  | .endAt d, D => D → certifyNow (.endAt d : Tree H A O W)
  | .ask d q m, D =>
      (D → certifyNow (.ask d q m)) ∧
      ∀ a o, 0 < cap d q m s a →
        required s (m a o) (q.q s a o * gain s (m a o) free < cap d q m s a)

def coherent (s : H) (w : H → ℝ) (t : Tree H A O W) :=
  (∀ h, label h t=label s t) ∧ (0 < gain s t free → ∀ h, w h=w s)

theorem coherent_stop (j : coherent s w t) (h : H) :
    w h * gain h t free = w s * gain s t free := by
  rw [free_equal (j.1 h)]
  rcases (gain_nonneg s t free).eq_or_lt with q|q
  · rw [← q,mul_zero,mul_zero]
  rw [j.2 q h]

theorem visible_iff (z : ∀ h, 0 < w h) (j : coherent s w t) :
    visible s b w t ↔ (stopCost b w s t < b → certifyNow t) := by
  constructor
  · intro u p
    obtain ⟨_,i,f⟩ := u.2.2 p
    exact ⟨i,fun h => (f h).2⟩
  intro u
  refine ⟨fun h => ?_,fun p => j.2 (pos_of_mul_pos_right
    (p.trans_le (min_le_right _ _)) (z s).le),?_⟩
  · rw [stopCost,stopCost,coherent_stop j h]
  intro e
  obtain ⟨i,g⟩ := u e
  refine ⟨(desk t).p s,i,fun h => ⟨?_,g h⟩⟩
  rw [← right_forecast _ s,← right_forecast _ h,j.1 h]

theorem scaled_caps (v : enough b w (.ask r l n)) (z : ∀ h, 0 < w h)
    (j : coherent s w (.ask r l n)) (h : H) (a : A) :
    gap r l n b w h a=gap r l n b w s a := by
  rw [whole_gap r l n v (z h),whole_gap r l n v (z s),(Label.ask.inj (j.1 h)).2.1]
  rcases (gain_nonneg s (.ask r l n) free).eq_or_lt with q|q
  · rw [no_offer _ _ _ s q.symm,mul_zero,mul_zero]
  rw [j.2 q h]

theorem inherited_coherence (j : coherent s w (.ask r l n)) {a : A}
    (c : 0 < cap r l n s a) (o : O) : coherent s (edge l w a o) (n a o) := by
  have x (h : H) := congrFun (congrFun (Label.ask.inj (j.1 h)).2.2.2 a) o
  refine ⟨x,?_⟩
  intro p h
  have y := congrFun (congrFun (Label.ask.inj (j.1 h)).2.2.1 a) o
  have u : 0 < gain s (.ask r l n) free := by
    rw [free_cap]
    exact c.trans_le (offer _ _)
  simp only [gate,(Label.ask.inj (j.1 h)).2.1,free_equal (x h),c,p,and_self,ite_true] at y
  rw [edge,edge,j.2 u h,y]

theorem duty_below (v : enough b w (.ask r l n)) (z : 0 < w s)
    (a : A) (o : O) :
    (l.q s a o * gain s (n a o) free < cap r l n s a) ↔
      stopCost (gap r l n b w s a) (edge l w a o) s (n a o) < gap r l n b w s a := by
  rw [stopCost,whole_gap r l n v z,edge,mul_assoc,min_lt_iff,lt_self_iff_false,
    false_or,mul_lt_mul_iff_right₀ z]

end Recovery

#print axioms Recovery.coherent_stop
#print axioms Recovery.visible_iff
#print axioms Recovery.scaled_caps
#print axioms Recovery.inherited_coherence
#print axioms Recovery.duty_below
