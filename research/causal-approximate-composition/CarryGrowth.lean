import CarryCuts

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k i j : ℕ} {a : ℕ → ℕ} {l r d t : ℝ}

theorem walk_top {R : ℕ → ℕ → Prop} (w : Walk n R a 0 k) (g : i ≤ k) :
    a i ≤ n := (walk_mono w g le_rfl).trans_eq w.done

theorem walk_interior {R : ℕ → ℕ → Prop} (w : Walk n R a 0 k) (g : i < k) :
    (a i:ℝ) < n := Nat.cast_lt.mpr ((w.up _ g).trans_le (walk_top w g))

theorem walk_last_skip (w : Walk n (WaitAt n l r t d) a 0 k) (g : i < k)
    (l₁ : l ≤ 1) (r₁ : r ≤ 1) (s : 0 ≤ d) (v : 0 ≤ t) :
    (a (i+1):ℝ) ≤ a i+n*t+1 ∧
    l*(a (i+1):ℝ) ≤ a i+n*d+1 ∧
    r*(n-(a i:ℝ)) ≤ n-(a (i+1):ℝ)+n*d+1 := by
  have z := w.up i g
  have u := walk_interior w g
  rcases eq_or_lt_of_le (show a i+1 ≤ a (i+1) from z) with h|h
  · have e : (a (i+1):ℝ) = a i+1 := by exact_mod_cast h.symm
    have q := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (a (i+1))) l₁
    have x := mul_le_of_le_one_left (sub_nonneg.mpr u.le) r₁
    have m := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) s
    have b := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) v
    exact ⟨by linarith,by linarith,by linarith⟩
  have h' := w.skip i g (a (i+1)-1) (by omega) (by omega)
  have e : (↑(a (i+1)-1) : ℝ) = a (i+1)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [WaitAt,e] at h'
  exact ⟨by linarith,by linarith,by linarith⟩

theorem growth_left (w : Walk n (WaitAt n l r t d) a 0 k) (g : i ≤ k)
    (l₀ : 0 ≤ l) (l₁ : l ≤ 1) (r₁ : r ≤ 1) (s : 0 ≤ d) (v : 0 ≤ t) :
    l^i*(1-l)*(a i:ℝ) ≤ (1-l^i)*(n*d+1) := by
  induction i with
  | zero => simp [w.first]
  | succ i ih =>
    have e := (walk_last_skip w g l₁ r₁ s v).2.1
    have z := mul_le_mul_of_nonneg_left e (mul_nonneg (pow_nonneg l₀ i) (sub_nonneg.mpr l₁))
    rw [pow_succ]
    linarith [ih (by omega)]

theorem growth_right (w : Walk n (WaitAt n l r t d) a 0 k) (g : j ≤ k)
    (r₀ : 0 ≤ r) (l₁ : l ≤ 1) (r₁ : r ≤ 1) (s : 0 ≤ d) (v : 0 ≤ t) :
    r^j*(1-r)*(n-(a (k-j):ℝ)) ≤ (1-r^j)*(n*d+1) := by
  induction j with
  | zero => simp [w.done]
  | succ j ih =>
    have e := (walk_last_skip (i := k-(j+1)) w (by omega) l₁ r₁ s v).2.2
    rw [show k-(j+1)+1 = k-j by omega] at e
    have z := mul_le_mul_of_nonneg_left e (mul_nonneg (pow_nonneg r₀ j) (sub_nonneg.mpr r₁))
    rw [pow_succ]
    linarith [ih (by omega)]

theorem growth_lower (w : Walk n (WaitAt n l r t d) a 0 k)
    (l₀ : 0 ≤ l) (r₀ : 0 ≤ r) (l₁ : l ≤ 1) (r₁ : r ≤ 1) (s : 0 ≤ d) (v : 0 ≤ t)
    (x : (n:ℝ)*d+1 < l^i*(1-l)*(n/2:ℝ))
    (y : (n:ℝ)*d+1 < r^j*(1-r)*(n/2:ℝ)) :
    i+j < k := by
  have h₁ := mul_nonneg (pow_nonneg l₀ i) (sub_nonneg.mpr l₁)
  have h₂ := mul_nonneg (pow_nonneg r₀ j) (sub_nonneg.mpr r₁)
  have e : (a (min i k):ℝ) < (n/2:ℝ) := by
    have z := growth_left w (min_le_right i k) l₀ l₁ r₁ s v
    have c := mul_nonneg (pow_nonneg l₀ (min i k)) (show (0:ℝ) ≤ n*d+1 by positivity)
    have u := pow_le_pow_of_le_one l₀ l₁ (min_le_left i k)
    by_contra! g
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u
      (sub_nonneg.mpr l₁)) (Nat.cast_nonneg (α := ℝ) (a (min i k)))
    linarith [mul_le_mul_of_nonneg_left g h₁]
  have f : (n-(a (k-j):ℝ)) < n/2 := by
    have z := growth_right w (min_le_right j k) r₀ l₁ r₁ s v
    rw [show k-min j k = k-j by omega] at z
    have c := mul_nonneg (pow_nonneg r₀ (min j k)) (show (0:ℝ) ≤ n*d+1 by positivity)
    have u := pow_le_pow_of_le_one r₀ r₁ (min_le_left j k)
    by_contra! g
    have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u
      (sub_nonneg.mpr r₁)) (le_trans (by positivity : (0:ℝ) ≤ n/2) g)
    linarith [mul_le_mul_of_nonneg_left g h₂]
  by_contra! c
  have a' : a (k-j) ≤ a (min i k) := walk_mono w (by omega) (min_le_right _ _)
  linarith [Nat.cast_le (α := ℝ) |>.mpr a']

end Carry

#print axioms Carry.walk_top
#print axioms Carry.walk_interior
#print axioms Carry.walk_last_skip
#print axioms Carry.growth_left
#print axioms Carry.growth_right
#print axioms Carry.growth_lower
