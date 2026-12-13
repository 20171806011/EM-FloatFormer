import CoinHybrid
import CoinModulus

noncomputable section
namespace Needle

theorem reflected_gap {F : ℕ → ℝ} {a : ℕ} (r : unitTest F) (u : 1024 ≤ a) :
    mass true (4*a) F - mass false (4*a) (fun k => F (2*a+k)) ≤ 1/4 := by
  let m := Nat.sqrt a
  have v : m^2 ≤ a := Nat.sqrt_le' a
  have z : a < (m+1)^2 := Nat.lt_succ_sqrt' a
  have w : 32 ≤ m := by
    by_contra! e
    nlinarith
  have s : (32:ℝ) ≤ m := by exact_mod_cast w
  have t : (m:ℝ)^2 ≤ a := by exact_mod_cast v
  have q : (a:ℝ) ≤ 2*m^2 := by exact_mod_cast (show a ≤ 2*m^2 by nlinarith)
  have y : (a:ℝ) ≤ 2*((a/2:ℕ):ℝ)+1 := by exact_mod_cast (show a ≤ 2*(a/2)+1 by omega)
  have b := reflection_estimate (a := a) (n := a/2) r ((m:ℝ)/2) (by linarith) (by omega)
  have mp : (0:ℝ) < m := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < ((m:ℝ)/2)^3 by positivity)
  apply b.trans
  linarith only [q,mul_le_mul_of_nonneg_right s (sq_nonneg (m:ℝ))]

theorem shift_gap {F : ℕ → ℝ} {a d : ℕ}
    (r : unitTest F) (p : 0 < d) (b : 12*a ≤ d^2)
    (e : ∀ k : ℕ, a ≤ k+d → k ≤ a+d → F k = F (2*a+k)) :
    mass false (4*a) (fun k => F (2*a+k)) - mass false (4*a) F ≤ 1/16 := by
  have dz : (0:ℝ) < d := by exact_mod_cast p
  have q := mass_mono false (4*a) (F := fun k => F (2*a+k))
    (G := fun k => F k + (1 / (16*(d:ℝ)^2)) * dev false (4*a) k ^ 2)
  have h (k : ℕ) (_ : k ≤ 4*a) :
      F (2*a+k) ≤ F k + (1 / (16*(d:ℝ)^2)) * dev false (4*a) k ^ 2 := by
    by_cases u : a ≤ k+d ∧ k ≤ a+d
    · rw [← e k u.1 u.2]
      exact le_add_of_nonneg_right (by positivity)
    have c : ¬ Near false (4*a) (4*d) k := by norm_num [Near,center];omega
    have t := far_cost c
    push_cast at t
    have z : 1 ≤ (1 / (16*(d:ℝ)^2)) * dev false (4*a) k ^ 2 := by
      field_simp
      linarith
    linarith only [z,(r k).1,(r (2*a+k)).2]
  have z := q h
  rw [mass_linear,variance] at z
  rw [sub_le_iff_le_add]
  apply z.trans
  have f : 12*(a:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast b
  push_cast
  field_simp
  linarith only [f]

end Needle

#print axioms Needle.reflected_gap
#print axioms Needle.shift_gap
