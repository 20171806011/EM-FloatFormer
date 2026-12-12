import CarryGrowth

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n k i j h : ℕ} {a : ℕ → ℕ} {l r d : ℝ}

theorem growth_step (w : Walk n (WaitAt n l r 1 d) a 0 k) (g : h+1 < k) :
    (a h:ℝ)+n*d < l*a (h+1) ∨
    n-(a (h+1):ℝ)+n*d < r*(n-(a h:ℝ)) := by
  have z := walk_interior w g
  by_contra! v
  exact w.need h (by omega) ⟨fun e => (z.ne (by rw [e])).elim,
    by linarith [Nat.cast_nonneg (α := ℝ) (a h)],v⟩

theorem growth_path (w : Walk n (WaitAt n l r 1 d) a 0 k)
    (l₀ : 0 ≤ l) (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (s : 0 ≤ d)
    (x : (n:ℝ)*l^i ≤ a h)
    (y : (n-(a h:ℝ))*r^j ≤ n*d+1) :
    k ≤ h+i+j+1 := by
  induction z : i+j using Nat.strongRecOn generalizing i j h with
  | ind m ih =>
    by_cases b : h+1 < k
    case neg => omega
    have q := walk_interior w b
    have v : (a h:ℝ) ≤ a (h+1) := Nat.cast_le.mpr (w.up h (by omega)).le
    have u := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) s
    rcases growth_step w b with f|f
    · cases i with
      | zero =>
        rw [pow_zero,mul_one] at x
        linarith
      | succ i =>
        rw [pow_succ] at x
        have e : (n:ℝ)*l^i ≤ a (h+1) := by
          by_contra! t
          linarith [mul_le_mul_of_nonneg_right t.le l₀]
        have o : (n-(a (h+1):ℝ))*r^j ≤ n*d+1 :=
          (mul_le_mul_of_nonneg_right (sub_le_sub_left v _) (pow_nonneg r₀ j)).trans y
        have p := ih (i+j) (by omega) e o rfl
        omega
    · cases j with
      | zero =>
        rw [pow_zero,mul_one] at y
        have t : (a (h+1):ℝ)+1 ≤ n := by
          exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_lt (α := ℝ) |>.mp q))
        have d' := mul_le_of_le_one_left (sub_nonneg.mpr (v.trans q.le)) r₁
        linarith
      | succ j =>
        rw [pow_succ] at y
        have e := mul_le_mul_of_nonneg_right f.le (pow_nonneg r₀ j)
        have c := mul_nonneg u (pow_nonneg r₀ j)
        have o : (n-(a (h+1):ℝ))*r^j ≤ n*d+1 := by linarith
        have p := ih (i+j) (by omega) (x.trans v) o rfl
        omega

theorem growth_upper (w : Walk n (WaitAt n l r 1 d) a 0 k)
    (l₀ : 0 ≤ l) (r₀ : 0 ≤ r) (l₁ : l ≤ 1) (r₁ : r ≤ 1) (s : 0 ≤ d)
    (x : 2*n*l^i ≤ (n:ℝ)*d+1)
    (y : (n:ℝ)*r^j ≤ n*d+1) :
    k ≤ i+j+2 := by
  by_cases z : 0+1 < k
  case neg => omega
  have t := w.up 0 (by omega)
  rw [w.first] at t
  have a₀ : (1:ℝ) ≤ a (0+1) := by exact_mod_cast t
  have e : (n:ℝ)*d < a (0+1) := by
    rcases growth_step w z with q|q <;> rw [w.first,Nat.cast_zero] at q
    · linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (a (0+1))) l₁]
    · linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) r₁]
  have b : (n:ℝ)*l^i ≤ a (0+1) := by linarith
  have c : (n-(a (0+1):ℝ))*r^j ≤ n*d+1 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (a (0+1))) (pow_nonneg r₀ j)]
  have p := growth_path w l₀ r₀ r₁ s b c
  omega

end Carry

#print axioms Carry.growth_step
#print axioms Carry.growth_path
#print axioms Carry.growth_upper
