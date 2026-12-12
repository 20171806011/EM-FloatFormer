import CarryPrice

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n G : ℕ} {e κ u X Y w : ℝ} {s : ℕ}

structure Paid (n : ℕ) (κ e : ℝ) (G : ℕ) : Prop where
  pos : 0 < G
  cap : G ≤ n
  buy : κ*((G:ℝ)-1) ≤ n*e
  last : G < n → (n:ℝ)*e < κ*G

def allowance (n : ℕ) (κ e : ℝ) : ℕ :=
  if 0 < κ then min n (⌊n*e/κ⌋₊+1) else n

theorem paid_allowance (n : ℕ) [NeZero n] (a : 0 ≤ κ) (b : 0 ≤ e) :
    Paid n κ e (allowance n κ e) := by
  have p := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold allowance
  split
  · rename_i q
    refine ⟨by omega,by omega,?_,?_⟩
    · have z : (↑(min n (⌊n*e/κ⌋₊+1)):ℝ) ≤ ↑⌊n*e/κ⌋₊+1 :=
        by exact_mod_cast (min_le_right n (⌊n*e/κ⌋₊+1))
      have h := Nat.floor_le (show 0 ≤ n*e/κ by positivity)
      rw [mul_comm,← le_div_iff₀ q]
      linarith
    · intro d
      rw [min_eq_right (by omega : ⌊n*e/κ⌋₊+1 ≤ n),mul_comm κ,← div_lt_iff₀ q]
      push_cast
      exact Nat.lt_floor_add_one _
  · rename_i q
    have z : κ = 0 := le_antisymm (le_of_not_gt q) a
    refine ⟨p,le_rfl,?_,fun h => (lt_irrefl _ h).elim⟩
    rw [z,zero_mul]
    positivity

def cushion (n : ℕ) (κ e : ℝ) (G : ℕ) : ℝ :=
  1 + (n*e-κ*((G:ℝ)-1)) + κ*G*G/n

theorem paid_cushion (a : 0 ≤ κ) (p : Paid n κ e G) :
    1 ≤ cushion n κ e G := by
  have z := p.buy
  have g : (0:ℝ) ≤ κ*G*G/n := by positivity
  unfold cushion
  linarith

def shrinking (u X Y : ℝ) :=
  if h : ∃ k : ℕ, u^k*X ≤ Y then Nat.find h else 0

theorem shrink_min (a : 0 < X) (b : 0 < Y) (h : u < 1) :
    u^shrinking u X Y*X ≤ Y ∧ ∀ k : ℕ, u^k*X ≤ Y → shrinking u X Y ≤ k := by
  obtain ⟨k,z⟩ := exists_pow_lt_of_lt_one (div_pos b a) h
  have e : ∃ k : ℕ, u^k*X ≤ Y := ⟨k,((lt_div_iff₀ a).mp z).le⟩
  unfold shrinking
  split
  · rename_i k
    exact ⟨Nat.find_spec k,fun _ v => Nat.find_min' k v⟩
  · contradiction

def Offset (u w : ℝ) (s : ℕ) := 12*u^s ≤ w*(1-u)^2

theorem offset_exists (b : u < 1) (p : 0 < w) : ∃ s, Offset u w s := by
  have v : 0 < 1-u := by linarith
  obtain ⟨s,e⟩ := exists_pow_lt_of_lt_one (show 0 < w*(1-u)^2/12 by positivity) b
  exact ⟨s,by unfold Offset; linarith⟩

theorem offset_upper (a : 0 ≤ u) (b : u < 1) (h : w ≤ 1) (g : Offset u w s) :
    12*u^s ≤ 1-u := by
  unfold Offset at g
  have z := mul_le_mul_of_nonneg_right h (sq_nonneg (1-u))
  nlinarith

end Carry

#print axioms Carry.paid_allowance
#print axioms Carry.paid_cushion
#print axioms Carry.shrink_min
#print axioms Carry.offset_exists
#print axioms Carry.offset_upper
