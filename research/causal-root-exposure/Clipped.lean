import Sharing
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}


def shift (h : H) (t : Tree H A O W) (P : Tariff A O) :=
  gain h t free-gain h t P

def stopCost (b : ℝ) (w : H → ℝ) (h : H) (t : Tree H A O W) :=
  min b (w h*gain h t free)
def seen (b : ℝ) (w : H → ℝ) (h : H) (t : Tree H A O W) (P : Tariff A O) :=
  min b (w h*shift h t P)

def contract (s : H) (b : ℝ) (w : H → ℝ) (t : Tree H A O W) :=
  (∀ h P, seen b w h t P=seen b w s t P) ∧
  (∀ P, seen b w s t P < b → ∃ π, ∀ h, wins h t P π)

def visible (s : H) (b : ℝ) (w : H → ℝ) (t : Tree H A O W) :=
  (∀ h, stopCost b w h t=stopCost b w s t) ∧
  (0 < stopCost b w s t → ∀ h, w h=w s) ∧
  (stopCost b w s t < b → ∃ d z, ∀ h, d=(desk t).p h ∧ (desk t).valid h z)

theorem stop_lt (h : H) (t : Tree H A O W) :
    gain h t free < 1 :=
  (sub_nonneg.mp (opt_nonneg h t free)).trans_lt (risk_small _ _)

theorem shift_pos (h : H) (t : Tree H A O W) (P : Tariff A O) :
    0 ≤ shift h t P := sub_nonneg.mpr (gain_max h t P)

theorem shift_le (h : H) (t : Tree H A O W) (P : Tariff A O) :
    shift h t P ≤ gain h t free := sub_le_self _ (gain_nonneg _ _ _)

theorem seen_stop (b : ℝ) (w : H → ℝ) (h : H) (t : Tree H A O W) :
    seen b w h t (top 1)=stopCost b w h t := by
  rw [seen,shift,shift_gain h t zero_le_one,max_eq_left (sub_nonpos.mpr (stop_lt h t).le),
    sub_zero]; rfl

theorem seen_le (b : ℝ) (p : 0 < w h) (t : Tree H A O W) (P : Tariff A O) :
    seen b w h t P ≤ stopCost b w h t :=
  min_le_min_left _ (mul_le_mul_of_nonneg_left (shift_le _ _ _) p.le)

theorem seen_nonneg (p : 0 < b) (q : 0 < w h) (t : Tree H A O W) (P : Tariff A O) :
    0 ≤ seen b w h t P := le_min p.le (mul_nonneg q.le (shift_pos _ _ _))

theorem stopped {x : ℝ} (p : 0 ≤ x) (r : x ≤ gain h t free)
    (u : w h*x ≤ b) : seen b w h t (top x)=w h*x := by
  rw [seen,shift,shift_gain h t p,max_eq_right (sub_nonneg.mpr r),sub_sub_cancel,min_eq_right u]

theorem weight_known (p : 0 < b) (z : ∀ h, 0 < w h) (a : contract s b w t)
    (q : 0 < stopCost b w s t) (h : H) : w h=w s := by
  have pos (i : H) : 0 < gain i t free := by
    have y := a.1 i (top 1)
    rw [seen_stop,seen_stop] at y
    have e := (q.trans_eq y.symm).trans_le (min_le_right _ _)
    exact pos_of_mul_pos_right e (z i).le
  have m : 0 < min (min (gain h t free) (gain s t free)) (min (b/w h) (b/w s)) :=
    lt_min (lt_min (pos h) (pos s)) (lt_min (div_pos p (z h)) (div_pos p (z s)))
  obtain ⟨x,u,v⟩ := exists_between m
  obtain ⟨e,f⟩ := lt_min_iff.mp v
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp e
  obtain ⟨f₁,f₂⟩ := lt_min_iff.mp f
  have c := a.1 h (top x)
  rw [stopped u.le e₁.le ((le_div_iff₀' (z h)).mp f₁.le),
      stopped u.le e₂.le ((le_div_iff₀' (z s)).mp f₂.le)] at c
  exact mul_right_cancel₀ u.ne' c

theorem visible_from (p : 0 < b) (z : ∀ h, 0 < w h) (a : contract s b w t) :
    visible s b w t := by
  refine ⟨fun h => ?_,weight_known p z a,?_⟩
  · rw [← seen_stop,← seen_stop,a.1 h]
  intro e
  obtain ⟨π,u⟩ := a.2 (top 1) (by rwa [seen_stop])
  exact ⟨_,_,fun h => mandated t h π (u h)⟩

end Recovery

#print axioms Recovery.stop_lt
#print axioms Recovery.shift_pos
#print axioms Recovery.shift_le
#print axioms Recovery.seen_stop
#print axioms Recovery.seen_le
#print axioms Recovery.seen_nonneg
#print axioms Recovery.stopped
#print axioms Recovery.weight_known
#print axioms Recovery.visible_from
