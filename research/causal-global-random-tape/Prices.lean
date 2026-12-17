import Cube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace TapeCube.Prices

theorem growth {a : ℕ} (h : 4 ≤ a) : (a+3)^2 ≤ 4*2^a := by
  induction a,h using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ 2 a]; nlinarith

theorem binary {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2:ℝ)^a/b + b - a - 2 ≥ 0 ∧
    (3 ≤ a → (2:ℝ)^a/b + b - a - 2 ≥ 2/3) ∧
    (4 ≤ a → (2:ℝ)^a/b + b - a - 2 ≥ 1) := by
  have x : (1:ℝ) ≤ b := by exact_mod_cast hb
  have p : (0:ℝ) < b := by linarith
  have big (h : 4 ≤ a) : (2:ℝ)^a/b + b - a - 2 ≥ 1 := by
    have g : ((a:ℝ)+3)^2 ≤ 4*2^a := by exact_mod_cast growth h
    field_simp
    nlinarith [sq_nonneg ((a:ℝ)+3-2*b)]
  by_cases h : 4 ≤ a
  · exact ⟨by linarith [big h], fun _ => by linarith [big h], big⟩
  have low (h3 : a = 3) : (2:ℝ)^a/b + b - a - 2 ≥ 2/3 := by
    subst a
    norm_num
    field_simp
    rcases (show b ≤ 2 ∨ 3 ≤ b by omega) with l|l
    · nlinarith [show (b:ℝ) ≤ 2 by exact_mod_cast l]
    · nlinarith [show (3:ℝ) ≤ b by exact_mod_cast l]
  refine ⟨?_,fun h3 => low (by omega),big⟩
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 by omega) with r|r|r
  · subst a; norm_num; field_simp
    rcases (show b = 1 ∨ 2 ≤ b by omega) with u|u
    · subst b; norm_num
    · nlinarith [show (2:ℝ) ≤ b by exact_mod_cast u]
  · subst a; norm_num; field_simp; nlinarith [sq_nonneg ((b:ℝ)-2)]
  · linarith [low r]

theorem ternary_growth {a : ℕ} (h : 3 ≤ a) : (a+3)^2 ≤ 8*3^(a-1) := by
  induction a,h using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [show a+1-1 = a-1+1 by omega, pow_succ 3 (a-1)]
    nlinarith

theorem power_edge {a b m : ℕ} (hm : 3 ≤ m) (ha : 2 ≤ a) :
    b*(a+3) ≤ b*b+2*m^(a-1) := by
  have big : 3^(a-1) ≤ m^(a-1) := Nat.pow_le_pow_left hm _
  by_cases s : a=2
  · subst a
    norm_num at big ⊢
    rcases (show b ≤ 2 ∨ 3 ≤ b by omega) with l|l <;> nlinarith
  have g := ternary_growth (show 3 ≤ a by omega)
  have g1 : ((a:ℝ)+3)^2 ≤ 8*(m:ℝ)^(a-1) := by
    exact_mod_cast g.trans (Nat.mul_le_mul_left _ big)
  have r : (b:ℝ)*(a+3) ≤ b*b+2*(m:ℝ)^(a-1) := by
    nlinarith [sq_nonneg ((a:ℝ)+3-2*b)]
  exact_mod_cast r

theorem general {a b m : ℕ} (hm : 3 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (m:ℝ)^a/b + m/2*(b:ℝ) - m/2*(a:ℝ) ≥ (m:ℝ) ∧
    (2 ≤ a → (m:ℝ)^a/b + m/2*(b:ℝ) - m/2*(a:ℝ) ≥ m+m/2) := by
  have p : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have mpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have bnd (h : 2 ≤ a) : (m:ℝ)^a/b + m/2*(b:ℝ) - m/2*(a:ℝ) ≥ m+m/2 := by
    have e : (b:ℝ)*(a+3) ≤ b*b+2*(m:ℝ)^(a-1) := by exact_mod_cast power_edge (b:=b) hm h
    have r : (m:ℝ)^a = m^(a-1)*(m:ℝ) := by rw [← pow_succ,Nat.sub_add_cancel ha]
    rw [r]
    field_simp
    linarith [mul_le_mul_of_nonneg_right e mpos.le]
  refine ⟨?_, bnd⟩
  by_cases h : 2 ≤ a
  · linarith [bnd h]
  have r : a=1 := by omega
  subst a
  norm_num
  field_simp
  rcases (show b = 1 ∨ 2 ≤ b by omega) with u|u
  · subst b; norm_num
  · nlinarith [show (2:ℝ) ≤ b by exact_mod_cast u]

#print axioms growth
#print axioms binary
#print axioms ternary_growth
#print axioms power_edge
#print axioms general

end TapeCube.Prices
