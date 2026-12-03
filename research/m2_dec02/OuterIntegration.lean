import GaussianChord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

namespace M2Quadrature

private theorem unit_affine (l r : ℝ) :
    (∫ t in (0:ℝ)..1, (1-t)*l+t*r) = (l+r)/2 := by
  have he (t : ℝ) : (1-t)*l+t*r = l+(r-l)*t := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem overlap_cont : Continuous M2Gaussian.overlap :=
  continuous_iff_continuousAt.mpr fun x => (M2Gaussian.overlap_hasDerivAt x).continuousAt

/-- One outer cell of the inverse-overlap certificate, in physical radius units. -/
theorem reciprocal_cell {a b l u : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 550001/100000)
    (hl : l + (b-a)^2/4 ≤ M2Gaussian.overlap a)
    (hu : u + (b-a)^2/4 ≤ M2Gaussian.overlap b) (pl : 0 < l) (pu : 0 < u) :
    (∫ x in a..b, 1 / M2Gaussian.overlap x) ≤ (b-a)*(1/l+1/u)/2 := by
  let f := fun x : ℝ => 1 / M2Gaussian.overlap x
  have hf : Continuous f := continuous_const.div overlap_cont (fun x => (M2Gaussian.overlap_pos x).ne')
  have hcell (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      f ((b-a)*t+a) ≤ (1-t)*(1/l)+t*(1/u) := by
    have low := M2Gaussian.lower_chord ha hab.le hb ht.1 ht.2 hl hu
    have low' : (1-t)*l+t*u ≤ M2Gaussian.overlap ((1-t)*a+t*b) := by linarith only [low]
    have h := M2Gaussian.reciprocal_chord pl pu ht.1 ht.2 low'
    rw [show (b-a)*t+a = (1-t)*a+t*b by ring]
    simpa only [f, div_eq_mul_inv, one_mul] using h
  have cmp := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    ((hf.comp (show Continuous (fun t : ℝ => (b-a)*t+a) by fun_prop)).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => (1-t)*(1/l)+t*(1/u)) by fun_prop).intervalIntegrable _ _) hcell
  rw [unit_affine] at cmp
  have h := mul_le_mul_of_nonneg_left cmp (sub_nonneg.mpr hab.le)
  have step := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) f (b-a) a
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at step
  rw [step] at h
  simpa only [f, mul_div_assoc] using h

/-- Sum the individual corrected chords. Endpoints may be a nonuniform mesh. -/
theorem reciprocal_mesh (n : ℕ) (x h : ℕ → ℝ)
    (range : ∀ j < n, 0 ≤ x j ∧ x j < x (j+1) ∧ x (j+1) ≤ 550001/100000)
    (left : ∀ j < n, h j + (x (j+1)-x j)^2/4 ≤ M2Gaussian.overlap (x j))
    (right : ∀ j < n, h (j+1) + (x (j+1)-x j)^2/4 ≤ M2Gaussian.overlap (x (j+1)))
    (pos : ∀ j, 0 < h j) :
    (∫ t in x 0..x n, 1 / M2Gaussian.overlap t) ≤
       ∑ j ∈ Finset.range n, (x (j+1)-x j)*(1/h j+1/h (j+1))/2 := by
  have hf : Continuous (fun t : ℝ => 1 / M2Gaussian.overlap t) :=
    continuous_const.div overlap_cont (fun t => (M2Gaussian.overlap_pos t).ne')
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := n)
    (fun k _ => hf.intervalIntegrable (x k) (x (k+1)))]
  exact Finset.sum_le_sum fun j hj => by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha, hab, hb⟩ := range j hj'
    exact reciprocal_cell ha hab hb (left j hj') (right j hj') (pos j) (pos (j+1))

#print axioms reciprocal_cell
#print axioms reciprocal_mesh

end M2Quadrature
