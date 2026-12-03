import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian boundary crossings and local quadratic-fold risks. All integrals use
Lebesgue measure. The noise scale is the standard deviation, not the variance. -/
noncomputable section
namespace M5.GaussianFold

open MeasureTheory Set Filter Real
open scoped Topology

/-- Standard normal density. -/
def phi (x : ℝ) : ℝ := (√(2 * π))⁻¹ * exp (-(1 / 2 : ℝ) * x ^ 2)

/-- Right-hand Gaussian tail. -/
def tail (x : ℝ) : ℝ := ∫ z in Ioi x, phi z

theorem phi_pos (x : ℝ) : 0 < phi x := by unfold phi; positivity

theorem phi_integrable : Integrable phi :=
  (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2 : ℝ))).const_mul _

theorem phi_mass : (∫ x, phi x) = 1 := by
  simp only [phi, integral_const_mul, integral_gaussian]
  rw [show π / (1 / 2) = 2 * π by ring]
  exact inv_mul_cancel₀ (by positivity)

theorem tail_zero : tail 0 = 1/2 := by
  simp only [tail, phi, integral_const_mul, integral_gaussian_Ioi]
  rw [show π / (1 / 2) = 2 * π by ring]
  field_simp [show √(2 * π) ≠ 0 by positivity]

theorem phi_deriv (x : ℝ) : HasDerivAt phi (-(x * phi x)) x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-(1/2 : ℝ))).exp
  convert h.const_mul (√(2 * π))⁻¹ using 1 <;> simp [phi] <;> ring

theorem phi_continuous : Continuous phi := continuous_iff_continuousAt.2
  fun x => (phi_deriv x).continuousAt

theorem tail_deriv (x : ℝ) : HasDerivAt tail (-phi x) x := by
  have h : tail = fun t => tail 0 - ∫ z in (0:ℝ)..t, phi z := by
    funext t
    have := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := t)
      phi_integrable.integrableOn phi_integrable.integrableOn
    dsimp [tail]
    linarith
  rw [h]
  simpa using ((phi_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub (tail 0))

theorem tail_continuous : Continuous tail := continuous_iff_continuousAt.2
  fun x => (tail_deriv x).continuousAt

theorem tail_nonneg (x : ℝ) : 0 ≤ tail x :=
  setIntegral_nonneg measurableSet_Ioi (fun z _ => (phi_pos z).le)

theorem tail_antitone : Antitone tail := by
  intro x y hxy
  exact setIntegral_mono_set phi_integrable.integrableOn
    (ae_of_all _ fun z => (phi_pos z).le) (Eventually.of_forall (Ioi_subset_Ioi hxy))

/-- The crossing probability of the boundary test averaged over uniform distance
from the threshold on one touching sheet. -/
def crossing (s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, tail (t / s)

theorem integrated_tail (b : ℝ) :
    (∫ x in (0:ℝ)..b, tail x) = b * tail b + phi 0 - phi b := by
  have h (x : ℝ) : HasDerivAt (fun t => t * tail t - phi t) (tail x) x := by
    convert ((hasDerivAt_id x).mul (tail_deriv x)).sub (phi_deriv x) using 1 <;> simp <;> ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (fun x _ => h x) (tail_continuous.intervalIntegrable _ _)
  linarith

theorem crossing_exact {s : ℝ} (hs : 0 < s) :
    crossing s = tail (1/s) + s * (phi 0 - phi (1/s)) := by
  rw [crossing, intervalIntegral.integral_comp_div tail hs.ne', zero_div, integrated_tail,
    smul_eq_mul]
  field_simp
  <;> ring

theorem phi_tendsto_zero : Tendsto phi atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hneg := hpow.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0)
  simpa [phi] using (Real.tendsto_exp_atBot.comp hneg).const_mul (√(2 * π))⁻¹

theorem tail_first_moment {x : ℝ} (hx : 0 ≤ x) :
    (∫ z in Ioi x, z * phi z) = phi x := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos' (a := x) (fun z _ => phi_deriv z)
    (fun z hz => neg_nonpos.mpr (mul_nonneg (hx.trans hz.le) (phi_pos z).le))
    phi_tendsto_zero
  rw [integral_neg] at h
  linarith

/-- One-sided Mills inequality, including a uniform exponential guard bound. -/
theorem mills {x : ℝ} (hx : 0 ≤ x) : x * tail x ≤ phi x := by
  have hi : Integrable (fun z : ℝ => z * phi z) := by
    convert (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).const_mul
      (√(2 * π))⁻¹ using 1
    ext z
    unfold phi
    ring
  rw [← tail_first_moment hx]
  unfold tail
  rw [← integral_const_mul]
  exact setIntegral_mono_on (phi_integrable.const_mul x).integrableOn hi.integrableOn
    measurableSet_Ioi fun z hz => mul_le_mul_of_nonneg_right hz.le (phi_pos z).le

theorem guarded_crossing {b : ℝ} (hb : 0 < b) : tail b ≤ phi b / b :=
  (le_div_iff₀ hb).2 (by simpa [mul_comm] using mills hb.le)

theorem crossing_bounds {s : ℝ} (hs : 0 < s) :
    s * (phi 0 - phi (1/s)) ≤ crossing s ∧ crossing s ≤ s * phi 0 := by
  rw [crossing_exact hs]
  have hm := mills (x := 1/s) (by positivity)
  have h := mul_le_mul_of_nonneg_left hm hs.le
  field_simp [hs.ne'] at h
  constructor <;> linarith [tail_nonneg (1/s)]

/-- Gaussian likelihood comparing two means at signed distances ±a from a
threshold, in units of the standard deviation. -/
theorem overlap_eq_min {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    phi (|z| + a) = min (phi (z + a)) (phi (z - a)) := by
  have comp (v w : ℝ) (h : w ^ 2 ≤ v ^ 2) : phi v ≤ phi w := by
    unfold phi
    gcongr
    linarith
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz, min_eq_left]
    exact comp _ _ (by nlinarith [mul_nonneg ha hz])
  · have hz' := le_of_not_ge hz
    rw [abs_of_nonpos hz', min_eq_right (comp _ _ (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hz' ha]))]
    unfold phi
    rw [show (-z + a)^2 = (z-a)^2 by ring]

theorem overlap_integral (a : ℝ) : (∫ z, phi (|z| + a)) = 2 * tail a := by
  rw [show (fun z : ℝ => phi (|z| + a)) = (fun t : ℝ => phi (t + a)) ∘ abs by rfl]
  change (∫ z : ℝ, (fun t : ℝ => phi (t + a)) |z|) = _
  rw [integral_comp_abs]
  congr 1
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
    (Homeomorph.addRight a).measurableEmbedding phi (Ioi a)
  simpa [tail, Set.preimage, Ioi] using h

theorem overlap_integrable {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun z : ℝ => phi (|z| + a)) := by
  have h := ((measurePreserving_add_right (volume : Measure ℝ) a).integrable_comp
    (Homeomorph.addRight a).measurableEmbedding).2 phi_integrable
  refine Integrable.mono' h (phi_continuous.comp
    (continuous_abs.add continuous_const)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (phi_pos _), overlap_eq_min ha]
  exact min_le_left _ _

/-- Equal prior binary testing for a fixed (or oracle-revealed) distance a.
The threshold decoder is optimal simultaneously for every nonnegative a. -/
theorem branch_optimal {a : ℝ} (ha : 0 ≤ a) (dec : ℝ → Bool)
    (hi : Integrable fun z : ℝ => if dec z then phi (z+a) else phi (z-a)) :
    2 * tail a ≤ ∫ z, if dec z then phi (z+a) else phi (z-a) := by
  rw [← overlap_integral]
  refine integral_mono (overlap_integrable ha) hi (fun z => ?_)
  rw [overlap_eq_min ha]
  split <;> simp

theorem branch_threshold {a : ℝ} (ha : 0 ≤ a) :
    (∫ z : ℝ, if 0 ≤ z then phi (z+a) else phi (z-a)) = 2 * tail a := by
  rw [← overlap_integral]
  apply integral_congr_ae
  filter_upwards with z
  split_ifs with hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos (le_of_not_ge hz)]
    unfold phi
    rw [show (-z + a)^2 = (z-a)^2 by ring]

/-- Expected squared error under the two equally likely signs, after standardizing
the observation by its noise scale. Independent sign-symmetric side information
can be fixed before applying the bound. -/
def signMSE (u a : ℝ) (dec : ℝ → ℝ) (z : ℝ) : ℝ :=
  ((dec z + u)^2 * phi (z+a) + (dec z - u)^2 * phi (z-a)) / 2

theorem paired_sign_lower (u : ℝ) {a : ℝ} (ha : 0 ≤ a) (dec : ℝ → ℝ)
    (hi : Integrable (signMSE u a dec)) :
    2 * tail a * u^2 ≤ ∫ z, signMSE u a dec z := by
  rw [← overlap_integral, ← integral_mul_const]
  refine integral_mono ((overlap_integrable ha).mul_const _) hi (fun z => ?_)
  have h₁ : phi (|z|+a) ≤ phi (z+a) := (overlap_eq_min ha z) ▸ min_le_left _ _
  have h₂ : phi (|z|+a) ≤ phi (z-a) := (overlap_eq_min ha z) ▸ min_le_right _ _
  unfold signMSE
  nlinarith [mul_nonneg (sq_nonneg (dec z + u)) (sub_nonneg.mpr h₁),
    mul_nonneg (sq_nonneg (dec z - u)) (sub_nonneg.mpr h₂),
    mul_nonneg (sq_nonneg (dec z)) (phi_pos (|z|+a)).le]

theorem tail_one_pos : 0 < tail 1 := by
  have hd := intervalIntegral.integral_Ioi_sub_Ioi (a := (1:ℝ)) (b := 2)
    phi_integrable.integrableOn (by norm_num)
  have h := intervalIntegral.integral_pos_of_continuousOn_of_forall_pos
    (a := (1:ℝ)) (b := 2) (by norm_num) phi_continuous.continuousOn
    (fun x _ => phi_pos x)
  change tail 1 - tail 2 = _ at hd
  linarith [tail_nonneg 2]

/-- Uniform positive distances up to d, paired with their negative reflections.
For a cubic read the signal-to-noise ratio stays ≤1 here when σ=d³. -/
theorem cubic_crease_floor {d : ℝ} (hd : 0 < d) (dec : ℝ → ℝ → ℝ)
    (hi : ∀ u ∈ Icc 0 d, Integrable (signMSE u (u^3/d^3) (dec u)))
    (hr : IntervalIntegrable (fun u => ∫ z, signMSE u (u^3/d^3) (dec u) z)
      volume 0 d) :
    (2 * tail 1 / 3) * d^3 ≤ ∫ u in (0:ℝ)..d, ∫ z, signMSE u (u^3/d^3) (dec u) z := by
  have hmono := intervalIntegral.integral_mono_on hd.le
    (f := fun u : ℝ => (2 * tail 1) * u^2)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _) hr
    (fun u hu => calc
      2 * tail 1 * u^2 ≤ 2 * tail (u^3/d^3) * u^2 := by
        gcongr
        apply tail_antitone
        exact (div_le_one (pow_pos hd _)).2 (pow_le_pow_left₀ hu.1 hu.2 _)
      _ ≤ _ := paired_sign_lower _ (by positivity [hu.1]) _ (hi _ hu))
  rw [intervalIntegral.integral_const_mul, integral_pow] at hmono
  norm_num at hmono
  linarith

end M5.GaussianFold
