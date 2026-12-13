import CarryHeadroom

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k h i j g : ℕ} {a : ℕ → ℕ} {l r d t : ℝ}

def LeftBound (l g D x : ℝ) (i : ℕ) := l^i*g ≤ (1-l)*(x+D)
def RightBound (r g D y : ℝ) (j : ℕ) := min ((1-r)*y) g * r^j ≤ (1-r)*(1+D)

theorem left_next {g D x x' : ℝ} (u : 0 ≤ l) (v : l ≤ 1) (p : 0 ≤ g) (s : 0 ≤ D)
    (a : LeftBound l g D x i) (b : x' ≤ x+g) (c : x+D < l*x') :
    ∃ j, i = j+1 ∧ LeftBound l g D x' j := by
  unfold LeftBound at a
  cases i with
  | zero =>
    rw [pow_zero,one_mul] at a
    have z := mul_le_mul_of_nonneg_left b u
    have e := mul_le_of_le_one_left p v
    linarith [mul_nonneg u s]
  | succ i =>
    rw [pow_succ] at a
    refine ⟨i,rfl,?_⟩
    unfold LeftBound
    by_contra! e
    have w := mul_le_mul_of_nonneg_left e.le u
    rcases eq_or_lt_of_le v with y|y
    · rw [y] at a c
      simp at a
      have z := le_antisymm a p
      linarith
    have z := mul_lt_mul_of_pos_left c (sub_pos.mpr y)
    linarith [mul_nonneg (mul_nonneg u (sub_nonneg.mpr v)) s]

theorem right_next {g D y y' : ℝ} (u : 0 ≤ r) (v : r < 1) (s : 0 ≤ D)
    (a : RightBound r g D y j) (b : y ≤ y'+g) (c : y'+D < r*y) (e : 1 ≤ y') :
    ∃ i, j = i+1 ∧ RightBound r g D y' i := by
  have m := sub_pos.mpr v
  unfold RightBound at a
  rw [min_eq_left (by linarith : (1-r)*y ≤ g)] at a
  cases j with
  | zero =>
    rw [pow_zero,mul_one] at a
    have z := le_of_mul_le_mul_left a m
    have f := mul_le_mul_of_nonneg_left z u
    linarith [mul_nonneg m.le s]
  | succ j =>
    rw [pow_succ] at a
    refine ⟨j,rfl,?_⟩
    have f := mul_le_mul_of_nonneg_left (by linarith : y' ≤ r*y) m.le
    have z := mul_le_mul_of_nonneg_right ((min_le_left ((1-r)*y') g).trans f)
      (pow_nonneg u j)
    unfold RightBound
    linarith

theorem split_step (w : Walk n (WaitAt n l r t d) a 0 k) (e : h+1 < k)
    (u : l ≤ 1) (v : r ≤ 1) (s : 0 ≤ d) (p : 0 ≤ t) (b : (g:ℝ) = n*t+1) :
    (a (h+1):ℝ) ≤ a h+g ∧
    ((a (h+1):ℝ) = a h+g ∨ (a h:ℝ)+n*d < l*a (h+1) ∨
      n-(a (h+1):ℝ)+n*d < r*(n-(a h:ℝ))) := by
  have z := walk_interior w e
  have m := (walk_last_skip (i := h) w (by omega) u v s p).1
  have l₀ : (a (h+1):ℝ) ≤ a h+g := by linarith
  refine ⟨l₀,?_⟩
  rcases eq_or_lt_of_le l₀ with f|f
  · exact Or.inl f
  have j : a (h+1) < a h+g := by exact_mod_cast f
  have y : (a (h+1):ℝ)+1 ≤ a h+g := by exact_mod_cast (Nat.succ_le_of_lt j)
  right
  by_contra! k'
  exact w.need h (by omega) ⟨fun z' => (z.ne (by rw [z'])).elim,by linarith,k'⟩

end Carry

#print axioms Carry.left_next
#print axioms Carry.right_next
#print axioms Carry.split_step
