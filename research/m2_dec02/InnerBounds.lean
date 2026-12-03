import InnerArithmetic
import GaussianNumerics

namespace M2Inner

noncomputable def value (a : Nat) : ℝ := (a : ℝ) / scale

private theorem spos : 0 < (scale : ℝ) := by norm_num [scale]

private theorem vnonneg (a : Nat) : 0 ≤ value a := div_nonneg (Nat.cast_nonneg _) spos.le

theorem down_le {q : ℚ} {X : ℝ} (hX : 0 ≤ X) (hq : (q : ℝ) ≤ X) :
    value (scaledFloor q) ≤ X := by
  by_cases hp : 0 ≤ q
  · have h := Nat.floor_le (R := ℚ) (mul_nonneg (Nat.cast_nonneg scale) hp)
    have hr : ((scaledFloor q : Nat) : ℝ) ≤ (scale : ℝ) * (q : ℝ) := by
      unfold scaledFloor
      exact_mod_cast h
    exact ((div_le_iff₀ spos).2 (by simpa [mul_comm] using hr)).trans hq
  · simp [scaledFloor, Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg scale) (le_of_not_ge hp)), value, hX]

theorem multiply_down (a b : Nat) : value (a*b/scale) ≤ value a * value b := by
  have h : ((a*b/scale : Nat) : ℝ) * scale ≤ (a : ℝ)*b := by
    exact_mod_cast Nat.div_mul_le_self (a*b) scale
  unfold value
  rw [div_mul_div_comm]
  exact (div_le_div_iff₀ spos (mul_pos spos spos)).2 (by
    nlinarith only [mul_le_mul_of_nonneg_right h spos.le])

theorem squares_lower (n a : Nat) {t : ℝ} (ht : 0 ≤ t) (ha : value a ≤ t) :
    value (squareDown n a) ≤ t ^ (2 ^ n) := by
  induction n generalizing a t with
  | zero => simpa [squareDown] using ha
  | succ n ih =>
    have h : value (a*a/scale) ≤ t^2 := by
      calc
        _ ≤ value a * value a := multiply_down a a
        _ ≤ t*t := mul_le_mul ha ha (vnonneg a) ht
        _ = _ := (pow_two t).symm
    simpa [squareDown, ← pow_mul, Nat.pow_succ, Nat.mul_comm] using
      ih (a*a/scale) (sq_nonneg t) h

theorem lowerExp_sound {y : ℚ} (hy : 0 ≤ y) (hm : y ≤ 256) :
    value (lowerExp y) ≤ Real.exp (-(y : ℝ)) := by
  have h0 : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have h1 : (y : ℝ) ≤ 256 := by exact_mod_cast hm
  have ht := (M2Gaussian.exp_neg_taylor (z := (y:ℝ)/256) (by linarith) (by linarith)).1
  have hq : ((polynomial (y/256) : ℚ) : ℝ) ≤ Real.exp (-((y:ℝ)/256)) := by
    unfold polynomial
    push_cast
    exact ht
  have h := squares_lower 8 _ (Real.exp_pos _).le (down_le (Real.exp_pos _).le hq)
  exact h.trans (M2Gaussian.exp_rescale (y := (y:ℝ))
    (l := Real.exp (-((y:ℝ)/256))) (u := Real.exp (-((y:ℝ)/256)))
    (Real.exp_pos _).le le_rfl le_rfl).1

theorem advance {a b : Nat} {s t : ℝ} (ha : value a ≤ Real.exp (-s))
    (hb : value b ≤ Real.exp (-t)) : value (a*b/scale) ≤ Real.exp (-(s+t)) := by
  calc
    _ ≤ value a * value b := multiply_down _ _
    _ ≤ Real.exp (-s) * Real.exp (-t) := mul_le_mul ha hb (vnonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, neg_add]

theorem term_lower (g u : Nat) :
    value (2*g*u*scale/(scale^2+u^2)) ≤ value g * (2*value u/(1+(value u)^2)) := by
  have hn : ((2*g*u*scale/(scale^2+u^2) : Nat) : ℝ) *
      ((scale:ℝ)^2+(u:ℝ)^2) ≤ 2*(g:ℝ)*u*scale := by
    exact_mod_cast Nat.div_mul_le_self (2*g*u*scale) (scale^2+u^2)
  have hd : 0 < (scale:ℝ)^2+(u:ℝ)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos spos) (sq_nonneg _)
  have hi : value g * (2*value u/(1+(value u)^2)) =
      2*(g:ℝ)*u/((scale:ℝ)^2+(u:ℝ)^2) := by
    unfold value
    field_simp [ne_of_gt spos, ne_of_gt hd] <;> ring
  rw [hi]
  exact (div_le_div_iff₀ spos hd).2 (by nlinarith only [hn])

theorem sample_lower {g u : Nat} {x y : ℝ} (hxy : 0 ≤ x*(y/2))
    (hg : value g ≤ Real.exp (-(x^2/2))) (hu : value u ≤ Real.exp (-(x*(y/2)))) :
    value (2*g*u*scale/(scale^2+u^2)) ≤ Real.exp (-(x^2/2)) * M2Gaussian.sech (x*(y/2)) := by
  have hb : Real.exp (-(x*(y/2))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs := M2Gaussian.sech_rational_mono (vnonneg u) hu hb
  rw [← M2Gaussian.sech_exp_formula] at hs
  have hv := vnonneg u
  exact (term_lower g u).trans (mul_le_mul hg hs (by positivity) (Real.exp_pos _).le)

#print axioms down_le
#print axioms multiply_down
#print axioms squares_lower
#print axioms lowerExp_sound
#print axioms advance
#print axioms term_lower
#print axioms sample_lower

end M2Inner
