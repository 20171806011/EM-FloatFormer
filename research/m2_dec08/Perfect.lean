import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Finite prefix geometry of the fixed perfect query set in PERFECT.md. -/
namespace M2Perfect

noncomputable def digit (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (16^(n+1))

theorem digit_pos (n : ℕ) : 0 < digit n := by unfold digit; exact pow_pos (by norm_num) _

theorem digit_step (n : ℕ) : 4 * digit (n+1) ≤ digit n := by
  have hpos : 1 ≤ 16^(n+1) := Nat.pow_pos (by decide)
  have he : 16^(n+1)+2 ≤ 16^(n+1+1) := by
    rw [pow_succ (16 : ℕ) (n+1)]
    omega
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) ≤ 1) he
  have h2 : (1/2:ℝ)^(16^(n+1)+2) = (1/2:ℝ)^(16^(n+1)) * (1/4) := by
    rw [pow_add]; norm_num
  rw [h2] at h
  unfold digit
  linarith

noncomputable def block (b : ℕ → Bool) (start : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (if b start then digit start else 0) + block b (start+1) n

theorem block_bounds (b : ℕ → Bool) (m n : ℕ) :
    0 ≤ block b m n ∧ block b m n ≤ 2*digit m := by
  induction n generalizing m with
  | zero => simp only [block]; have := digit_pos m; constructor <;> linarith
  | succ n ih =>
    have hi := ih (m+1)
    have hr := digit_step m
    have hp := digit_pos m
    simp only [block]
    cases b m <;> simp <;> constructor <;> linarith

theorem block_concat (b : ℕ → Bool) (start m n : ℕ) :
    block b start (m+n) = block b start m + block b (start+m) n := by
  induction m generalizing start with
  | zero => simp [block]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [block]
    rw [ih]
    rw [show start+1+m=start+(m+1) by omega]
    linarith

/-- Error after any prefix, uniformly over all bit sequences and all
finite extensions. Passing to the real limit gives the covering radius. -/
theorem prefix_radius (b : ℕ → Bool) (m n : ℕ) :
    0 ≤ block b 0 (m+n) - block b 0 m ∧
    block b 0 (m+n) - block b 0 m ≤ 2*digit m := by
  rw [block_concat]
  simpa using block_bounds b m n

/-- Distinct bits are separated even when later tails point towards one
another; this is used for injectivity and to rule out isolated points. -/
theorem separated (m : ℕ) (u v : ℝ)
    (hu : u ≤ 2*digit (m+1)) (hv : 0 ≤ v) :
    digit m / 2 ≤ digit m + v - u := by
  have := digit_step m
  linarith

theorem prefix_count (m : ℕ) : Fintype.card (Fin m → Bool) = 2^m := by simp

theorem prefix_fourth (m : ℕ) : (2^m : ℕ)^4=16^m := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

#print axioms digit_pos
#print axioms digit_step
#print axioms block_bounds
#print axioms block_concat
#print axioms prefix_radius
#print axioms separated
#print axioms prefix_count
#print axioms prefix_fourth
end M2Perfect
