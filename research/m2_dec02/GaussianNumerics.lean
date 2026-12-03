import GaussianSech
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Finset
open scoped Topology

namespace M2Gaussian

/-- Degree nine and degree ten alternating Taylor enclosures used before range doubling. -/
theorem exp_neg_taylor {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑ i ∈ range 10, (-1 : ℝ)^i * (z^i / i.factorial)) ≤ Real.exp (-z) ∧
    Real.exp (-z) ≤ ∑ i ∈ range 11, (-1 : ℝ)^i * (z^i / i.factorial) := by
  let f (i : ℕ) := z^i / (i.factorial : ℝ)
  have ha : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    dsimp [f]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hi : 0 < (i.factorial : ℝ) := by positivity
    have hj : 0 < (i : ℝ) + 1 := by positivity
    apply (div_le_div_iff₀ (mul_pos hj hi) hi).mpr
    have hzi : z ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    nlinarith [mul_le_mul_of_nonneg_left hzi (mul_nonneg (pow_nonneg hz i) hi.le)]
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ)^i * f i) atTop (𝓝 (Real.exp (-z))) := by
    rw [Real.exp_eq_exp_ℝ]
    have he := (NormedSpace.expSeries_div_hasSum_exp (-z)).tendsto_sum_nat
    convert he using 1
    ext n
    apply sum_congr rfl
    intro i _
    dsimp [f]
    rw [← mul_div_assoc, ← mul_pow, neg_one_mul]
  exact ⟨ha.alternating_series_le_tendsto ht 5, ha.tendsto_le_alternating_series ht 5⟩

/-- Propagation of positive rational bounds through all eight squarings. -/
theorem exp_rescale {y l u : ℝ} (hl : 0 ≤ l) (hlo : l ≤ Real.exp (-(y/256)))
    (hhi : Real.exp (-(y/256)) ≤ u) :
    l^256 ≤ Real.exp (-y) ∧ Real.exp (-y) ≤ u^256 := by
  have h := Real.exp_nat_mul (-(y/256)) 256
  have e : (256 : ℝ) * -(y / 256) = -y := by ring
  norm_num only [Nat.cast_ofNat] at h
  rw [e] at h
  rw [h]
  exact ⟨pow_le_pow_left₀ hl hlo _, pow_le_pow_left₀ (Real.exp_pos _).le hhi _⟩

theorem sech_exp_formula (t : ℝ) :
    sech t = 2 * Real.exp (-t) / (1+Real.exp (-t)^2) := by
  rw [sech, Real.cosh_eq, Real.exp_neg]
  have h := (Real.exp_pos t).ne'
  field_simp [h, ne_of_gt (Real.cosh_pos t)] <;> ring

theorem sech_rational_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    2*a/(1+a^2) ≤ 2*b/(1+b^2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hab' : a*b ≤ 1 := by
    have t := mul_le_mul (hab.trans hb) hb (ha.trans hab) (by norm_num : (0:ℝ) ≤ 1)
    simpa using t
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hab')]

#print axioms exp_neg_taylor
#print axioms exp_rescale
#print axioms sech_exp_formula
#print axioms sech_rational_mono

end M2Gaussian
