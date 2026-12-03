import GaussianChord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

namespace M2Quadrature

private theorem unit_linear (k : ℝ) : (∫ t in (0:ℝ)..1, k*t) = k/2 := by
  rw [intervalIntegral.integral_const_mul k (fun t : ℝ => t), integral_id]
  ring

private theorem unit_affine (l r : ℝ) :
    (∫ t in (0:ℝ)..1, (1-t)*l+t*r) = (l+r)/2 := by
  have he (t : ℝ) : (1-t)*l+t*r = l+(r-l)*t := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (f := fun _ : ℝ => l) (g := fun t : ℝ => (r-l)*t)
    intervalIntegrable_const ((show Continuous (fun t : ℝ => (r-l)*t) by fun_prop).intervalIntegrable _ _),
    unit_linear, intervalIntegral.integral_const]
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
  have cmp := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t : ℝ => f ((b-a)*t+a)) (g := fun t : ℝ => (1-t)*(1/l)+t*(1/u))
    (by norm_num : (0:ℝ) ≤ 1)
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
    (pos : ∀ j ≤ n, 0 < h j) :
    (∫ t in x 0..x n, 1 / M2Gaussian.overlap t) ≤
       ∑ j ∈ Finset.range n, (x (j+1)-x j)*(1/h j+1/h (j+1))/2 := by
  have hf : Continuous (fun t : ℝ => 1 / M2Gaussian.overlap t) :=
    continuous_const.div overlap_cont (fun t => (M2Gaussian.overlap_pos t).ne')
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := n)
    (fun k _ => hf.intervalIntegrable (x k) (x (k+1)))]
  exact Finset.sum_le_sum fun j hj => by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨ha, hab, hb⟩ := range j hj'
    exact reciprocal_cell ha hab hb (left j hj') (right j hj') (pos j hj'.le) (pos (j+1) hj')

#print axioms reciprocal_cell
#print axioms reciprocal_mesh

private theorem unit_quartic (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    (∫ t in (0:ℝ)..1, c₀+c₁*t+c₂*t^2+c₃*t^3+c₄*t^4) =
      c₀+c₁/2+c₂/3+c₃/4+c₄/5 := by
  simp (disch := first | apply Continuous.intervalIntegrable; fun_prop | positivity)
    only [intervalIntegral.integral_add, intervalIntegral.integral_const,
      unit_linear, intervalIntegral.integral_const_mul, integral_pow, smul_eq_mul]
  norm_num
  ring

/-- Sixty times the moment of the corrected chord in dimensionless cell units. -/
def tentHat (n j l u : ℝ) : ℝ :=
  ((n-1-j)*(30*j^2+20*j+5)+20*j^2+10*j+2)*l +
  ((n-1-j)*(30*j^2+40*j+15)+10*j^2+10*j+3)*u

theorem tent_unit (n j l u : ℝ) :
    (∫ t in (0:ℝ)..1, (n-j-t)*(j+t)^2*((1-t)*l+t*u)) = tentHat n j l u / 60 := by
  let A := (n-j)*j^2
  let B := 2*j*(n-j)-j^2
  let C := n-3*j
  have h (t : ℝ) : (n-j-t)*(j+t)^2*((1-t)*l+t*u) =
    A*l + (B*l+A*(u-l))*t + (C*l+B*(u-l))*t^2 + (-l+C*(u-l))*t^3 + (l-u)*t^4 := by
    dsimp [A,B,C]; ring
  simp_rw [h]
  rw [unit_quartic]
  dsimp [A,B,C,tentHat]
  ring

/-- One tent quadrature cell against the actual Gaussian overlap. The
factor step⁴ converts this unit-cell integral to the radius convention. -/
theorem tent_cell {a b l u n j : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 550001/100000) (hn : j+1 ≤ n)
    (hl : l+(b-a)^2/4 ≤ M2Gaussian.overlap a) (hu : u+(b-a)^2/4 ≤ M2Gaussian.overlap b) :
    tentHat n j l u / 60 ≤
      ∫ t in (0:ℝ)..1, (n-j-t)*(j+t)^2*M2Gaussian.overlap ((1-t)*a+t*b) := by
  rw [← tent_unit]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((show Continuous (fun t : ℝ => (n-j-t)*(j+t)^2*((1-t)*l+t*u)) by fun_prop).intervalIntegrable _ _)
    (((show Continuous (fun t : ℝ => (n-j-t)*(j+t)^2) by fun_prop).mul
      (overlap_cont.comp (show Continuous (fun t : ℝ => (1-t)*a+t*b) by fun_prop))).intervalIntegrable _ _)
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [ht.2]) (sq_nonneg _))
  have h := M2Gaussian.lower_chord ha hab hb ht.1 ht.2 hl hu
  change (1-t)*l+t*u ≤ M2Gaussian.overlap ((1-t)*a+t*b)
  linarith only [h]

#print axioms tent_unit
#print axioms tent_cell

/-- Integral of the physical tent moment on a uniform mesh with a shifted
Gaussian radius. The right side is the integral used by the old tent test. -/
theorem tent_mesh (n : ℕ) (d e : ℝ) (h : ℕ → ℝ) (hd : 0 < d) (he : 0 ≤ e)
    (cap : n*d+e ≤ 550001/100000)
    (nodes : ∀ i ≤ n, h i+d^2/4 ≤ M2Gaussian.overlap (i*d+e)) :
    (∑ j ∈ Finset.range n, d^4*tentHat n j (h j) (h (j+1))/60) ≤
      ∫ z in (0:ℝ)..(n*d), (n*d-z)*z^2*M2Gaussian.overlap (z+e) := by
  let f (z : ℝ) := (n*d-z)*z^2*M2Gaussian.overlap (z+e)
  have hf : Continuous f := ((show Continuous (fun z : ℝ => (n*d-z)*z^2) by fun_prop).mul
    (overlap_cont.comp (show Continuous (fun z : ℝ => z+e) by fun_prop)))
  have cell (j : ℕ) (hj : j < n) : d^4*tentHat n j (h j) (h (j+1))/60 ≤
      ∫ z in (j*d)..((j+1 : ℕ)*d), f z := by
    let a := (j:ℝ)*d+e
    let b := ((j+1:ℕ):ℝ)*d+e
    have dif : b-a = d := by dsimp [a,b]; push_cast; ring
    have jn : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj
    have t := tent_cell (n := (n:ℝ)) (j := (j:ℝ)) (a := a) (b := b)
      (l := h j) (u := h (j+1)) (by dsimp [a]; positivity) (by linarith [dif])
      ((add_le_add_left (mul_le_mul_of_nonneg_right jn hd.le) e).trans cap)
      (by exact_mod_cast hj) (by rw [dif]; exact nodes j hj.le) (by rw [dif]; exact nodes _ hj)
    let g := fun t : ℝ => ((n:ℝ)-j-t)*(j+t)^2*M2Gaussian.overlap ((1-t)*a+t*b)
    have trans (t : ℝ) : f (d*t+j*d) = d^3*g t := by
      have arg : (1-t)*a+t*b = d*t+j*d+e := by dsimp [a,b]; push_cast; ring
      dsimp [f,g]; rw [arg]; ring
    have step := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) f d (j*d)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at step
    rw [show ((j+1:ℕ):ℝ)*d = d+j*d by push_cast; ring, ← step]
    simp_rw [trans]
    rw [intervalIntegral.integral_const_mul]
    change tentHat n j (h j) (h (j+1))/60 ≤ ∫ x in (0:ℝ)..1, g x at t
    nlinarith only [mul_le_mul_of_nonneg_left t (pow_nonneg hd.le 4)]
  have summed := Finset.sum_le_sum (s := Finset.range n) fun j hj => cell j (Finset.mem_range.mp hj)
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ)*d)
    (fun _ _ => hf.intervalIntegrable _ _)] at summed
  simpa [f] using summed

#print axioms tent_mesh

end M2Quadrature
