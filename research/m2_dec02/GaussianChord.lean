import GaussianOverlap

namespace M2Gaussian

private theorem defect_d (x : ℝ) :
    HasDerivAt (fun t => overlap t - t^2) (overlapD x - 2*x) x := by
  convert (overlap_hasDerivAt x).sub ((hasDerivAt_id x).pow 2) using 1 <;> first
    | rfl
    | simp <;> ring

private theorem defect_dd (x : ℝ) :
    HasDerivAt (fun t => overlapD t - 2*t) (overlapDD x - 2) x := by
  convert (overlapD_hasDerivAt x).sub ((hasDerivAt_id x).const_mul 2) using 1 <;> first
    | rfl
    | simp

/-- On either numerical mesh, corrected linear interpolation is a lower enclosure. -/
theorem lower_chord {a b t l u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 550001 / 100000) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hl : l ≤ overlap a) (hu : u ≤ overlap b) :
    (1-t)*l + t*u - (b-a)^2/4 ≤ overlap ((1-t)*a+t*b) := by
  have hc : ConcaveOn ℝ (Set.Icc a b) (fun x : ℝ => overlap x - x^2) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
      (fun x _ => (defect_d x).continuousAt.continuousWithinAt)
      (fun x _ => (defect_d x).hasDerivWithinAt)
      (fun x _ => (defect_dd x).hasDerivWithinAt)
    intro x hx
    have hm : x ∈ Set.Icc a b := interior_subset hx
    have h := overlap_curvature_lt_two (y := x) (by
      rw [abs_of_nonneg (ha.trans hm.1)]; exact hm.2.trans hb)
    have hd : deriv overlap = overlapD := funext fun z => (overlap_hasDerivAt z).deriv
    rw [hd, (overlapD_hasDerivAt x).deriv] at h
    linarith [le_abs_self (overlapDD x)]
  have h := hc.2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    (sub_nonneg.mpr ht') ht (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul] at h
  have hmargin := mul_nonneg (sq_nonneg (2*t-1)) (sq_nonneg (b-a))
  have hleft := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht')
  have hright := mul_le_mul_of_nonneg_left hu ht
  nlinarith only [h, hmargin, hleft, hright]

/-- The upper chord for the reciprocal allows outward-rounded endpoint values. -/
theorem reciprocal_chord {a b h t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : (1-t)*a+t*b ≤ h) :
    1/h ≤ (1-t)/a+t/b := by
  have hm : 0 < (1-t)*a+t*b := by
    have hmin : min a b ≤ (1-t)*a+t*b := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr ht')
      have h2 := mul_le_mul_of_nonneg_left (min_le_right a b) ht
      linarith
    exact (lt_min ha hb).trans_le hmin
  apply (one_div_le_one_div_of_le hm hh).trans
  apply (div_le_iff₀ hm).mpr
  field_simp [ha, hb]
  nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (a-b))]

#print axioms lower_chord
#print axioms reciprocal_chord

end M2Gaussian
