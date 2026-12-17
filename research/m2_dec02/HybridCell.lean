import Variation
import GaussianOverlap

/-! Interpret an accepted asymmetric integer row on its entire radial cell. -/
namespace M2Variation

/-- Every head processed by a successful fold passes the exact row comparison. -/
theorem hybridSum_head {n j prev cost moment : ℕ} (row : Row) (rest : List Row)
    (out : ℕ × ℕ) (ok : hybridSum n j prev cost moment (row :: rest) = some out) :
    let D := 100*n
    let tn := 524*n - 459*(j+1)
    0 < tn ∧ row.level * (row.goodWeight * D + tn * unitScale) ≤
      2 * row.goodWeight * tn * row.height := by
  dsimp only
  simp only [hybridSum] at ok
  split at ok
  · rename_i good
    exact ⟨good.2.1, good.2.2.2⟩
  · contradiction

/-- Increasing the non-flat endpoint's positive tent weight increases the
harmonic mean, for a fixed nonnegative weight at the flat endpoint. -/
theorem harmonic_mono_tent {a t T : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hT : t ≤ T) :
    2*a*t/(a+t) ≤ 2*a*T/(a+T) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hT)]

/-- Real cell endpoint and integer row use arbitrary positive units U and D.
The normalized endpoint tent equals tn/D; its value inside is d-z.
The right endpoint is included. -/
theorem hybrid_cell {U D tn : ℕ} (row : Row) (hU : 0 < U) (hD : 0 < D)
    (htn : 0 < tn) {d z right η : ℝ} (hz : 0 ≤ z) (hη : 0 ≤ η) (hzr : z ≤ right)
    (tent : (tn : ℝ) / D = d-right)
    (node : (row.height : ℝ) / U ≤ M2Gaussian.overlap (right + η))
    (accept : row.level * (row.goodWeight * D + tn * U) ≤
      2 * row.goodWeight * tn * row.height) :
    (row.level : ℝ) / U ≤ M2Gaussian.overlap (z+η) *
      (2 * ((row.goodWeight : ℝ)/U) * (d-z) / ((row.goodWeight : ℝ)/U + (d-z))) := by
  let a : ℝ := row.goodWeight / (U : ℝ)
  let t : ℝ := tn / (D : ℝ)
  let v : ℝ := row.level / (U : ℝ)
  let h : ℝ := row.height / (U : ℝ)
  have u : 0 < (U : ℝ) := Nat.cast_pos.mpr hU
  have den : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have ht : 0 < t := div_pos (Nat.cast_pos.mpr htn) den
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) u.le
  have hh : 0 ≤ h := div_nonneg (Nat.cast_nonneg _) u.le
  have T : t ≤ d-z := tent.trans_le (by linarith)
  have hT0 : 0 < d-z := ht.trans_le T
  have positive : 0 < (U : ℝ)^2 * D := mul_pos (sq_pos_of_pos u) den
  have scale : v*(a+t) ≤ h*(2*a*t) := by
    apply (mul_le_mul_iff_left₀ positive).mp
    calc
      v*(a+t) * ((U : ℝ)^2*D) = (row.level : ℝ) * (row.goodWeight * (D : ℝ) + tn * (U : ℝ)) := by
        dsimp [v, a, t]; field_simp [u.ne', den.ne']
      _ ≤ 2 * (row.goodWeight : ℝ) * tn * row.height := by exact_mod_cast accept
      _ = h*(2*a*t) * ((U : ℝ)^2*D) := by
        dsimp [h, a, t]; field_simp [u.ne', den.ne']
  have hrad : |z+η| ≤ |right+η| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ z+η), abs_of_nonneg (by linarith : 0 ≤ right+η)]
    linarith
  have hk : h ≤ M2Gaussian.overlap (z+η) := node.trans (M2Gaussian.overlap_antitone_abs hrad)
  change v ≤ M2Gaussian.overlap (z+η) * _
  calc
    v ≤ h*(2*a*t)/(a+t) := (le_div_iff₀ (by linarith)).2 scale
    _ = h*(2*a*t/(a+t)) := by ring
    _ ≤ h*(2*a*(d-z)/(a+(d-z))) := mul_le_mul_of_nonneg_left (harmonic_mono_tent ha ht T) hh
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

/-- Positive Gaussian densities f,g exchange under reflection. Their two
weighted parallel sums dominate the harmonic multiple of fg/(f+g). -/
theorem reflected_density_bound {a b f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : 0 < f) (hg : 0 < g) :
    (2*a*b/(a+b)) * (f*g/(f+g)) ≤
    (a*b*f*g/(a*f+b*g) + a*b*f*g/(a*g+b*f))/2 := by
  rcases eq_or_lt_of_le ha with ea | pa
  · simp [← ea]
  rcases eq_or_lt_of_le hb with eb | pb
  · simp [← eb]
  have hu : 0 < a*f+b*g := by positivity
  have hv : 0 < a*g+b*f := by positivity
  calc
    _ = (a*b*f*g/2) * (4 / ((a*f+b*g)+(a*g+b*f))) := by
      rw [show (a*f+b*g)+(a*g+b*f) = (a+b)*(f+g) by ring]
      field_simp [ne_of_gt (add_pos pa pb), ne_of_gt (add_pos hf hg)]; ring
    _ ≤ (a*b*f*g/2) * (1/(a*f+b*g) + 1/(a*g+b*f)) :=
      mul_le_mul_of_nonneg_left (reflection _ _ hu hv) (by positivity)
    _ = _ := by ring

#print axioms hybridSum_head
#print axioms harmonic_mono_tent
#print axioms hybrid_cell
#print axioms reflected_density_bound
end M2Variation
