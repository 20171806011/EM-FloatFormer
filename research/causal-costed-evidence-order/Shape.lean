import Gates

noncomputable section
namespace Buy

/-- Conditional posterior support is low, q, high. Peak is the expected
    positive shift away from q; the center mass may vanish. -/
structure Shape (q : ℝ) where
  low : ℝ
  high : ℝ
  peak : ℝ
  l : low < q
  h : q < high
  p : 0 < peak

variable {q : ℝ}
def factor (a : Shape q) (t : ℝ) :=
  if t ≤ q then max 0 ((t-a.low)/(q-a.low)) else max 0 ((a.high-t)/(a.high-q))
def tent (a : Shape q) (t : ℝ) := a.peak * factor a t

theorem tent_peak (a : Shape q) : tent a q = a.peak := by
  have n : q-a.low ≠ 0 := (sub_pos.mpr a.l).ne'
  simp [tent,factor,div_self n]

theorem factor_nn (a : Shape q) (t : ℝ) : 0 ≤ factor a t := by
  unfold factor
  split <;> exact le_max_left _ _

theorem shape_wider {a b : Shape q} (lo : a.low ≤ b.low)
    (hi : b.high ≤ a.high) (t : ℝ) : factor b t ≤ factor a t := by
  unfold factor
  split
  · rename_i h
    apply max_le_max le_rfl
    apply (div_le_div_iff₀ (sub_pos.mpr b.l) (sub_pos.mpr a.l)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr h)]
  · rename_i h
    apply max_le_max le_rfl
    apply (div_le_div_iff₀ (sub_pos.mpr b.h) (sub_pos.mpr a.h)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (le_of_not_ge h))]

/-- Optional net gains at all nonnegative scales of every threshold test. -/
theorem priced_tents (a b : Shape q) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ t s : ℝ, 0 ≤ s → max 0 (s*tent b t-v) ≤ max 0 (s*tent a t-u)) ↔
    a.low ≤ b.low ∧ b.high ≤ a.high ∧ b.peak ≤ a.peak ∧ u*b.peak ≤ v*a.peak := by
  constructor
  · intro paid
    have pos (t : ℝ) (bpos : 0 < tent b t) : 0 < tent a t :=
      lt_of_lt_of_le bpos ((price_test bpos
        (mul_nonneg a.p.le (factor_nn a t)) hu hv).mp (paid t)).1
    refine ⟨?_,?_,(price_test b.p a.p.le hu hv).mp ?_⟩
    · by_contra! h
      have hp : 0 < tent b a.low := by
        unfold tent factor
        rw [ite_eq_left a.l.le]
        exact mul_pos b.p ((div_pos (sub_pos.mpr h) (sub_pos.mpr b.l)).trans_le
          (le_max_right _ _))
      have z := pos a.low hp
      simp [tent,factor,a.l.le] at z
    · by_contra! h
      have hp : 0 < tent b a.high := by
        unfold tent factor
        rw [ite_eq_right (not_le.mpr a.h)]
        exact mul_pos b.p ((div_pos (sub_pos.mpr h) (sub_pos.mpr b.h)).trans_le
          (le_max_right _ _))
      have z := pos a.high hp
      simp [tent,factor,not_le.mpr a.h] at z
    · simpa only [tent_peak] using paid q
  · rintro ⟨lo,hi,pe,pr⟩ t s hs
    have z := (price_test b.p a.p.le hu hv).mpr ⟨pe,pr⟩ (s*factor b t)
      (mul_nonneg hs (factor_nn b t))
    rw [mul_right_comm s _ b.peak,mul_right_comm s _ a.peak] at z
    unfold tent
    rw [← mul_assoc,← mul_assoc]
    exact z.trans (max_le_max le_rfl (sub_le_sub
      (mul_le_mul_of_nonneg_left (shape_wider lo hi t) (mul_nonneg hs a.p.le)) le_rfl))

end Buy
end
#print axioms Buy.tent_peak
#print axioms Buy.factor_nn
#print axioms Buy.shape_wider
#print axioms Buy.priced_tents
