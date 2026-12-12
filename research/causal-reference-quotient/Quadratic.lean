import Denominator
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace Reference

variable {w ε : ℝ} {M P : Type} {C : Machine M P} {K : ℕ}

def sqrtTest : ℝ := Real.sqrt 2/2

theorem irrational_witness : Cal sqrtTest ∧ 2*sqrtTest^2=1 := by
  have g : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have f := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [Cal,sqrtTest]
  exact ⟨⟨by nlinarith,by nlinarith⟩,by nlinarith⟩

theorem no_solution (h n : ℕ) (p : 0 < h) : h^2 ≠ 2*n^2 := by
  induction h using Nat.strong_induction_on generalizing n with
  | ind h ih =>
    intro e
    have even : h = 2*(h/2) := by
      by_contra t
      have v : h = 2*(h/2)+1 := by omega
      have x : h^2 = 2*(2*(h/2)^2+2*(h/2))+1 := by
        calc
          _ = (2*(h/2)+1)^2 := congrArg (·^2) v
          _ = _ := by ring
      omega
    have a : h^2 = 4*(h/2)^2 := by
      calc
        _ = (2*(h/2))^2 := congrArg (·^2) even
        _ = _ := by ring
    have b : 0 < n := by by_contra! d; nlinarith
    have u : n < h := by nlinarith
    exact ih n u (h/2) b (by omega)

theorem bad_approx (h : Cal w) (z : 2*w^2=1) {d n : ℕ}
    (a : 0 < d) (b : d ≤ K) (c : n ≤ K) : 1 ≤ 4*K*|w*d-n| := by
  have y : 1 ≤ |(d:ℝ)^2-2*(n:ℝ)^2| := by
    rcases lt_or_gt_of_ne (no_solution d n a) with x|x
    · have j : (d:ℝ)^2+1 ≤ 2*n^2 := by exact_mod_cast x
      exact le_abs.mpr (Or.inr (by linarith))
    have j : 2*(n:ℝ)^2+1 ≤ d^2 := by exact_mod_cast x
    exact le_abs.mpr (Or.inl (by linarith))
  have k : 0 ≤ w := by linarith [h.1]
  have t : w*d+n ≤ 2*K := by
    have u : (d:ℝ) ≤ K := by exact_mod_cast b
    have v : (n:ℝ) ≤ K := by exact_mod_cast c
    linarith [mul_le_of_le_one_left (show (0:ℝ) ≤ d by positivity) h.2]
  have e : (d:ℝ)^2-2*(n:ℝ)^2 = 2*(w*d-n)*(w*d+n) := by linear_combination -(d:ℝ)^2*z
  rw [e,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg (by positivity : 0 ≤ w*d+n)] at y
  linarith [mul_le_mul_of_nonneg_left t (abs_nonneg (w*d-n))]

theorem quadratic_sep (h : Cal w) (z : 2*w^2=1) {k l : Fin K} (u : k.val < l.val) :
    1/(32*K) ≤ |frac w l.val - frac w k.val| := by
  have pk : 0 < K := by omega
  obtain ⟨f,_,_⟩ := digit_bounds h k.isLt
  obtain ⟨_,g,_⟩ := digit_bounds h l.isLt
  have m : whole w k.val ≤ whole w l.val :=
    Int.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast u.le) (by linarith [h.1]))
  let n := (whole w l.val-whole w k.val).toNat
  have nt : (n:ℤ) = whole w l.val-whole w k.val := by unfold n; omega
  have y := bad_approx h z (show 0 < l.val-k.val by omega) (show l.val-k.val ≤ K by omega)
    (show n ≤ K by omega)
  have nr : (n:ℝ) = (whole w l.val:ℝ)-whole w k.val := by exact_mod_cast nt
  rw [Nat.cast_sub u.le,nr,show w*((l.val:ℝ)-k.val)-((whole w l.val:ℝ)-whole w k.val) =
    frac w l.val-frac w k.val by unfold frac; ring] at y
  rw [div_le_iff₀ (by positivity : 0 < 32*(K:ℝ))]
  linarith

theorem quadratic_bound [Fintype M] (ok : Works C sqrtTest ε) (e : 0 ≤ ε)
    (p : 0 < K) (a : 65536*(K:ℝ)^2*ε < 1) : K^2 ≤ 256*Fintype.card M := by
  obtain ⟨h,z⟩ := irrational_witness
  have low : (1:ℝ) ≤ K := by exact_mod_cast p
  refine packing_bound h ok e (by positivity : 0 < 1/(32*(K:ℝ))) ?_ ?_ ?_
  · field_simp; linarith
  · rw [lt_div_iff₀ (by positivity : 0 < 32*(K:ℝ))]
    linarith
  intro k l v
  rcases lt_or_gt_of_ne (show k.val ≠ l.val from fun x => v (Fin.ext x)) with t|t
  · rw [abs_sub_comm]; exact quadratic_sep h z t
  exact quadratic_sep h z t

end Reference

#print axioms Reference.irrational_witness
#print axioms Reference.no_solution
#print axioms Reference.bad_approx
#print axioms Reference.quadratic_sep
#print axioms Reference.quadratic_bound
