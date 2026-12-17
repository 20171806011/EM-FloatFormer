import OuterIntegration
import Mathlib.Tactic.NormNum

open MeasureTheory

namespace M2Closure

/-- The real cost of the shell test from rational endpoint bounds, positive
corrected heights, and upward-rounded reciprocals. -/
theorem shell_bound (n : ℕ) (eta delta c : ℚ) (low up : ℕ → ℚ)
    (he : 0 ≤ eta) (hd : 0 < delta) (hc : delta^2/4 ≤ c)
    (hend : eta + n*delta ≤ 550001/100000)
    (nodes : ∀ i ≤ n, (low i : ℝ) ≤
      M2Gaussian.overlap ((eta + i*delta : ℚ) : ℝ))
    (finite : ∀ i : Fin (n+1), 0 < low i - c ∧ 1/(low i-c) ≤ up i) :
    (∫ z in (0:ℝ)..((n*delta : ℚ) : ℝ), 1 / M2Gaussian.overlap (z+eta)) ≤
      ((∑ i ∈ Finset.range n, delta*(up i + up (i+1))/2 : ℚ) : ℝ) := by
  let x (i : ℕ) : ℝ := (eta : ℝ) + i*(delta : ℝ)
  let h (i : ℕ) : ℝ := (low i : ℝ) - (c : ℝ)
  have hstep (i : ℕ) : x (i+1)-x i = (delta:ℝ) := by dsimp [x]; push_cast; ring
  have hd' : (0:ℝ) < delta := by exact_mod_cast hd
  have hx (i : ℕ) (hi : i ≤ n) : (low i : ℝ) ≤ M2Gaussian.overlap (x i) := by
    simpa [x] using nodes i hi
  have hc' : (delta:ℝ)^2/4 ≤ c := by exact_mod_cast hc
  have hrange (i : ℕ) (hi : i < n) : 0 ≤ x i ∧ x i < x (i+1) ∧ x (i+1) ≤ 550001/100000 := by
    have ht : (eta:ℝ) + n*(delta:ℝ) ≤ 550001/100000 := by
      have hq := (Rat.cast_le (K := ℝ)).mpr hend
      push_cast at hq
      exact hq
    have hei : (0:ℝ) ≤ eta := by exact_mod_cast he
    have hi' : ((i+1:ℕ):ℝ) ≤ n := by exact_mod_cast hi
    exact ⟨by dsimp [x]; positivity, by linarith [hstep i],
      (add_le_add_right (mul_le_mul_of_nonneg_right hi' hd'.le) _).trans ht⟩
  have lower (i j : ℕ) (hj : j ≤ n) : h j+(x (i+1)-x i)^2/4 ≤ M2Gaussian.overlap (x j) := by
    rw [hstep]
    dsimp only [h]
    linarith only [hc', hx j hj]
  have fin (i : ℕ) (hi : i ≤ n) : 0 < h i ∧ 1/h i ≤ (up i : ℝ) := by
    have ⟨p, u⟩ := finite ⟨i, Nat.lt_succ_of_le hi⟩
    dsimp [h]
    constructor
    · exact_mod_cast p
    · exact_mod_cast u
  have assembly := M2Quadrature.reciprocal_mesh n x h hrange
    (fun j hj => lower j j hj.le) (fun j hj => lower j (j+1) hj) (fun j hj => (fin j hj).1)
  have cost : (∑ j ∈ Finset.range n, (x (j+1)-x j)*(1/h j+1/h (j+1))/2) ≤
      ∑ j ∈ Finset.range n, (delta:ℝ)*((up j:ℝ)+(up (j+1):ℝ))/2 := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hstep]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (fin j hj'.le).2 (fin (j+1) hj').2) hd'.le) (by norm_num)
  rw [intervalIntegral.integral_comp_add_right (fun z => 1/M2Gaussian.overlap z) (eta:ℝ)]
  simpa [x, add_comm] using assembly.trans cost

#print axioms shell_bound

end M2Closure
