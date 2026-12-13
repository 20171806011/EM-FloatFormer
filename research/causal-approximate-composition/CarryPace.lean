import CarrySteps

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k h i j g : ℕ} {a : ℕ → ℕ} {l r d t : ℝ}

theorem pace_path (w : Walk n (WaitAt n l r t d) a 0 k)
    (l₀ : 0 ≤ l) (r₀ : 0 ≤ r) (l₁ : l ≤ 1) (r₁ : r < 1) (s : 0 ≤ d)
    (p : 0 ≤ t) (b : (g:ℝ) = n*t+1)
    (x : LeftBound l g (n*d) (a h) i)
    (y : RightBound r g (n*d) (n-(a h:ℝ)) j) (z : h ≤ k) :
    ((k:ℝ)-h-i-j-1)*g ≤ n-(a h:ℝ) := by
  induction e : k-h using Nat.strongRecOn generalizing i j h with
  | ind m ih =>
    by_cases u : h+1 < k
    case neg =>
      have z₁ : (k:ℝ) ≤ h+1 := by exact_mod_cast (le_of_not_gt u)
      have z₂ := Nat.cast_le (α := ℝ) |>.mpr (walk_top w z)
      exact (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j])
        (Nat.cast_nonneg _)).trans (sub_nonneg.mpr z₂)
    have v := walk_interior w u
    have c := Nat.cast_le (α := ℝ) |>.mpr (w.up h (by omega)).le
    have d₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) s
    have f : LeftBound l g (n*d) (a (h+1)) i :=
      le_trans x (mul_le_mul_of_nonneg_left (by linarith : (a h:ℝ)+n*d ≤ a (h+1)+n*d)
        (sub_nonneg.mpr l₁))
    have t₁ : RightBound r g (n*d) (n-(a (h+1):ℝ)) j :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_min
        (mul_le_mul_of_nonneg_left (sub_le_sub_left c _) (sub_nonneg.mpr r₁.le)) le_rfl)
        (pow_nonneg r₀ _)) y
    obtain ⟨z',e|e|e⟩ := split_step w u l₁ r₁.le s p b
    · have v' := ih (k-(h+1)) (by omega) f t₁ u.le rfl
      push_cast at v'
      linarith
    · obtain ⟨i',rfl,v'⟩ := left_next l₀ l₁ (Nat.cast_nonneg _) d₁ x z' e
      have a' := ih (k-(h+1)) (by omega) v' t₁ u.le rfl
      push_cast at a' ⊢
      linarith
    · have v' : (a (h+1):ℝ)+1 ≤ n := by
        exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_lt (α := ℝ) |>.mp v))
      obtain ⟨j',rfl,a'⟩ := right_next r₀ r₁ d₁ y (by linarith) e (by linarith)
      have e' := ih (k-(h+1)) (by omega) f a' u.le rfl
      push_cast at e' ⊢
      linarith

theorem pace_upper (w : Walk n (WaitAt n l r t d) a 0 k)
    (l₀ : 0 ≤ l) (r₀ : 0 ≤ r) (l₁ : l ≤ 1) (r₁ : r < 1) (s : 0 ≤ d)
    (p : 0 ≤ t) (b : (g:ℝ) = n*t+1)
    (x : 2*l^i*g ≤ (1-l)*(1+n*d)) (y : r^j*g ≤ (1-r)*(1+n*d)) :
    (k:ℝ) ≤ n/(g:ℝ) + i + j + 2 := by
  have v : (0:ℝ) < g := by rw [b];positivity
  by_cases z : k = 0
  · rw [z,Nat.cast_zero]; positivity
  have u := w.up 0 (by omega)
  rw [w.first] at u
  have q : (1:ℝ) ≤ a 1 := by exact_mod_cast u
  have e : LeftBound l g (n*d) (a 1) i := by
    unfold LeftBound
    have f := mul_le_mul_of_nonneg_left q (sub_nonneg.mpr l₁)
    linarith [mul_nonneg (pow_nonneg l₀ i) (Nat.cast_nonneg (α := ℝ) g)]
  have m : RightBound r g (n*d) (n-(a 1:ℝ)) j := by
    rw [mul_comm (r^j)] at y
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg r₀ j)).trans y
  have f := pace_path w l₀ r₀ l₁ r₁ s p b e m (by omega)
  rw [Nat.cast_one] at f
  have z' : (k:ℝ)-i-j-2 ≤ n/(g:ℝ) := (le_div_iff₀ v).mpr (by linarith)
  linarith

end Carry

#print axioms Carry.pace_path
#print axioms Carry.pace_upper
