import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Cubic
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
  unfold phi
  convert h.const_mul (√(2 * π))⁻¹ using 1
  all_goals first | rfl | (simp; ring)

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
    convert ((hasDerivAt_id x).mul (tail_deriv x)).sub (phi_deriv x) using 1
    all_goals first | rfl | (dsimp; ring)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (fun x _ => h x) (tail_continuous.intervalIntegrable _ _)
  linarith

theorem crossing_exact {s : ℝ} (hs : 0 < s) :
    crossing s = tail (1/s) + s * (phi 0 - phi (1/s)) := by
  rw [crossing, intervalIntegral.integral_comp_div tail hs.ne', zero_div, integrated_tail,
    smul_eq_mul]
  field_simp
  ring

theorem phi_tendsto_zero : Tendsto phi atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hneg := hpow.const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ) < 0)
  unfold phi
  simpa only [mul_zero, Function.comp_apply] using
    (Real.tendsto_exp_atBot.comp hneg).const_mul (√(2 * π))⁻¹

theorem tail_first_moment {x : ℝ} (hx : 0 ≤ x) :
    (∫ z in Ioi x, z * phi z) = phi x := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos' (a := x) (fun z _ => phi_deriv z)
    (fun z hz => neg_nonpos.mpr (mul_nonneg (hx.trans hz.le) (phi_pos z).le))
    phi_tendsto_zero
  rw [integral_neg] at h
  linarith

theorem moment_integrable : Integrable (fun z : ℝ => z * phi z) := by
  convert (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).const_mul
    (√(2 * π))⁻¹ using 1
  ext z
  unfold phi
  ring

/-- One-sided Mills inequality, including a uniform exponential guard bound. -/
theorem mills {x : ℝ} (hx : 0 ≤ x) : x * tail x ≤ phi x := by
  rw [← tail_first_moment hx]
  unfold tail
  rw [← integral_const_mul]
  exact setIntegral_mono_on (phi_integrable.const_mul x).integrableOn moment_integrable.integrableOn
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
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz, min_eq_left]
    exact comp _ _ (by nlinarith [mul_nonneg ha hz])
  · have hz' := le_of_not_ge hz
    rw [abs_of_nonpos hz', min_eq_right (comp _ _ (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hz' ha]))]
    unfold phi
    rw [show (-z + a)^2 = (z-a)^2 by ring]

theorem overlap_integral (a : ℝ) : (∫ z, phi (|z| + a)) = 2 * tail a := by
  rw [integral_comp_abs (f := fun t : ℝ => phi (t + a))]
  congr 1
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb
    (Homeomorph.addRight a).measurableEmbedding phi (Ioi a)
  simpa [tail, Set.preimage, Ioi] using h

theorem overlap_integrable {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun z : ℝ => phi (|z| + a)) := by
  have h := ((measurePreserving_add_right (volume : Measure ℝ) a).integrable_comp_emb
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

theorem branch_threshold (a : ℝ) :
    (∫ z : ℝ, if 0 ≤ z then phi (z+a) else phi (z-a)) = 2 * tail a := by
  rw [← overlap_integral]
  apply integral_congr_ae
  filter_upwards with z
  split_ifs with hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos (le_of_not_ge hz)]
    unfold phi
    rw [show (-z + a)^2 = (z-a)^2 by ring]

/-- Coincident sheets retain probability at least one half of a classification
error under equal priors. The binary loss here is the sum of the two risks. -/
theorem coincident_errors (dec : ℝ → Bool)
    (hi : Integrable fun z : ℝ => if dec z then phi (z+0) else phi (z-0)) :
    1 ≤ ∫ z, if dec z then phi (z+0) else phi (z-0) := by
  simpa only [tail_zero, show (2:ℝ)*(1/2) = 1 by norm_num] using branch_optimal (a := 0)
    (le_refl 0) dec hi

/-- In each equal-distance slice the two states are 1−t and 1+t. The
normalized observation is (Y−1)/s, so the two means are ±t/s. Even revealing
t to the competing decoder cannot improve the common threshold's risk. -/
theorem adjacent_bayes_lower {s : ℝ} (hs : 0 < s) (dec : ℝ → ℝ → Bool)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable fun z : ℝ =>
      if dec t z then phi (z+t/s) else phi (z-t/s))
    (hr : IntervalIntegrable (fun t => ∫ z : ℝ,
      if dec t z then phi (z+t/s) else phi (z-t/s)) volume 0 1) :
    crossing s ≤ (∫ t in (0:ℝ)..1, ∫ z : ℝ,
      if dec t z then phi (z+t/s) else phi (z-t/s))/2 := by
  have h := intervalIntegral.integral_mono_on zero_le_one
    (f := fun t : ℝ => 2 * tail (t/s))
    ((continuous_const.mul (tail_continuous.comp (continuous_id.div_const s))).intervalIntegrable _ _)
    hr (fun t ht => branch_optimal (div_nonneg ht.1 hs.le) (dec t) (hi t ht))
  rw [intervalIntegral.integral_const_mul] at h
  unfold crossing
  linarith

theorem adjacent_bayes_attained (s : ℝ) :
    (∫ t in (0:ℝ)..1, ∫ z : ℝ,
      if 0 ≤ z then phi (z+t/s) else phi (z-t/s))/2 = crossing s := by
  simp only [branch_threshold, intervalIntegral.integral_const_mul, crossing]
  ring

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

/-- Centered and standardized coordinates for two states with target values
±r. The second Gaussian mean may depend on the observed first read w. -/
def twoReadDensity (r a : ℝ) (b : ℝ → ℝ) (dec : ℝ → ℝ → ℝ) (w z : ℝ) : ℝ :=
  (phi (w+a) * ((dec w z+r)^2 * phi (z+b w)) +
   phi (w-a) * ((dec w z-r)^2 * phi (z-b w)))/2

theorem adaptive_two_read_lower (r : ℝ) {a A B : ℝ} (ha : 0 ≤ a) (hA : a ≤ A)
    (b : ℝ → ℝ) (hb : ∀ w, 0 ≤ b w ∧ b w ≤ B) (dec : ℝ → ℝ → ℝ)
    (hs : ∀ w, Integrable (signMSE r (b w) (dec w)))
    (hi : ∀ w, Integrable (twoReadDensity r a b dec w))
    (ho : Integrable (fun w => ∫ z, twoReadDensity r a b dec w z)) :
    4*tail A*tail B*r^2 ≤ ∫ w, ∫ z, twoReadDensity r a b dec w z := by
  have hinner (w : ℝ) : phi (|w|+a)*(2*tail B*r^2) ≤
      ∫ z, twoReadDensity r a b dec w z := by
    have h₁ : phi (|w|+a) ≤ phi (w+a) := (overlap_eq_min ha w) ▸ min_le_left _ _
    have h₂ : phi (|w|+a) ≤ phi (w-a) := (overlap_eq_min ha w) ▸ min_le_right _ _
    have hl := paired_sign_lower r (hb w).1 (dec w) (hs w)
    have hr : 2*tail B*r^2 ≤ ∫ z, signMSE r (b w) (dec w) z := by
      apply le_trans _ hl
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (tail_antitone (hb w).2) (by norm_num)) (sq_nonneg r)
    calc
      _ ≤ phi (|w|+a)*(∫ z, signMSE r (b w) (dec w) z) :=
        mul_le_mul_of_nonneg_left hr (phi_pos _).le
      _ = ∫ z, phi (|w|+a)*signMSE r (b w) (dec w) z := (integral_const_mul _ _).symm
      _ ≤ _ := integral_mono ((hs w).const_mul _) (hi w) fun z => by
        unfold twoReadDensity signMSE
        nlinarith only [mul_le_mul_of_nonneg_right h₁
          (mul_nonneg (sq_nonneg (dec w z+r)) (phi_pos (z+b w)).le),
          mul_le_mul_of_nonneg_right h₂
          (mul_nonneg (sq_nonneg (dec w z-r)) (phi_pos (z-b w)).le)]
  have h := integral_mono ((overlap_integrable ha).mul_const _) ho hinner
  rw [integral_mul_const, overlap_integral] at h
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr (tail_antitone hA))
    (mul_nonneg (tail_nonneg B) (sq_nonneg r))]

/-- For positive neighbors u,v in the unit interval, these are half their
quadratic, linear and cubic read separations in units of s=v−u. -/
theorem read_separations {u v s : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hs : 0 < s) (hgap : v-u=s) :
    (v^2-u^2)/(2*s) ∈ Icc (0:ℝ) 1 ∧
    (v-u)/(2*s) ∈ Icc (0:ℝ) 2 ∧ (v^3-u^3)/(2*s) ∈ Icc (0:ℝ) 2 := by
  have hv' := hu.trans huv
  have hu' := huv.trans hv
  have h₁ : v^2-u^2 = s*(v+u) := by rw [← hgap]; ring
  have h₂ : v^3-u^3 = s*(v^2+v*u+u^2) := by rw [← hgap]; ring
  have hs2 : 0 < 2*s := by positivity
  rw [h₁, h₂, hgap]
  have hv2 : v^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (by linarith : 0 ≤ 1+v)]
  have hu2 : u^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') (by linarith : 0 ≤ 1+u)]
  have hvu : v*u ≤ 1 := by nlinarith [mul_le_mul hv hu' hu zero_le_one]
  refine ⟨⟨by positivity, (div_le_iff₀ hs2).2 ?_⟩,
    ⟨by positivity, (div_le_iff₀ hs2).2 (by linarith)⟩,
    ⟨by positivity, (div_le_iff₀ hs2).2 ?_⟩⟩
  · nlinarith only [mul_nonneg hs.le (by linarith : 0 ≤ 2-(v+u))]
  · nlinarith only [mul_nonneg hs.le (by linarith : 0 ≤ 4-(v^2+v*u+u^2))]

theorem tail_one_pos : 0 < tail 1 := by
  have hd := intervalIntegral.integral_Ioi_sub_Ioi (a := (1:ℝ)) (b := 2)
    phi_integrable.integrableOn (by norm_num)
  have h := intervalIntegral.intervalIntegral_pos_of_pos
    (phi_continuous.intervalIntegrable (1:ℝ) 2) phi_pos (by norm_num)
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

/-- Sum of query risks at fixed radius and fixed first-noise realization.
The action table m is selected before the question. -/
def querySum {M Q : Type*} [Fintype Q] (good : M → Q → Bool)
    (s u : ℝ) (m : M) (dec : Q → ℝ → ℝ) : ℝ := ∑ q : Q, ∫ z : ℝ,
  signMSE u ((if good m q then u else u^3)/s) (dec q) z

/-- On an uncovered center every message leaves a cubic query. The competing
encoder and decoder can even see the radius and the first noise realization w.
They cannot see the sign. The two independent standard Gaussian coordinates
are w and z, with second-read means standardized by σ=d³. Divide the sum by
the number of queries for a uniform query prior. -/
theorem uncovered_menu_lower {M Q : Type*} [Fintype Q] (good : M → Q → Bool)
    (missing : ∀ m, ∃ q, good m q = false) {d : ℝ} (hd : 0 < d)
    (msg : ℝ → ℝ → M) (dec : ℝ → ℝ → Q → ℝ → ℝ)
    (hi : ∀ u ∈ Icc 0 d, ∀ w q, Integrable (signMSE u
      ((if good (msg u w) q then u else u^3)/d^3) (dec u w q)))
    (hw : ∀ u ∈ Icc 0 d, Integrable (fun w => phi w *
      querySum good (d^3) u (msg u w) (dec u w)))
    (hr : IntervalIntegrable (fun u => ∫ w, phi w *
      querySum good (d^3) u (msg u w) (dec u w)) volume 0 d) :
    (2 * tail 1 / 3) * d^3 ≤ ∫ u in (0:ℝ)..d, ∫ w, phi w *
      querySum good (d^3) u (msg u w) (dec u w) := by
  have hsum (u : ℝ) (hu : u ∈ Icc 0 d) (w : ℝ) :
      2*tail 1*u^2 ≤ querySum good (d^3) u (msg u w) (dec u w) := by
    obtain ⟨q, hq⟩ := missing (msg u w)
    have ha := (div_le_one (pow_pos hd 3)).2 (pow_le_pow_left₀ hu.1 hu.2 3)
    have hqint := hi u hu w q
    simp [hq] at hqint
    have hl := paired_sign_lower u (div_nonneg (pow_nonneg hu.1 3) (pow_nonneg hd.le 3))
      (dec u w q) hqint
    unfold querySum
    apply le_trans _ (Finset.single_le_sum (f := fun p : Q => ∫ z : ℝ,
      signMSE u ((if good (msg u w) p then u else u^3)/d^3) (dec u w p) z)
      (fun p _ => integral_nonneg fun z => div_nonneg (add_nonneg
        (mul_nonneg (sq_nonneg _) (phi_pos _).le)
        (mul_nonneg (sq_nonneg _) (phi_pos _).le)) (by norm_num))
      (Finset.mem_univ q))
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tail_antitone ha)
      (by norm_num : 0 ≤ (2:ℝ))) (sq_nonneg u)).trans hl
  have houter := intervalIntegral.integral_mono_on hd.le
    (f := fun u : ℝ => (2*tail 1)*u^2)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _) hr
    (fun u hu => calc
      2*tail 1*u^2 = ∫ w, phi w * (2*tail 1*u^2) := by rw [integral_mul_const, phi_mass, one_mul]
      _ ≤ _ := integral_mono (phi_integrable.mul_const _) (hw u hu) fun w =>
        mul_le_mul_of_nonneg_left (hsum u hu w) (phi_pos w).le)
  rw [intervalIntegral.integral_const_mul, integral_pow] at houter
  norm_num at houter
  linarith

/-- The signed real cube root decoder. The positive and negative parts make
the function continuous at zero as well. -/
def cubeDecode (y : ℝ) : ℝ :=
  (max y 0) ^ (1/3 : ℝ) - (max (-y) 0) ^ (1/3 : ℝ)

theorem cubeDecode_continuous : Continuous cubeDecode := by
  unfold cubeDecode
  exact ((Real.continuous_rpow_const (q := (1/3 : ℝ)) (by norm_num)).comp
    (continuous_id.max continuous_const)).sub
    ((Real.continuous_rpow_const (q := (1/3 : ℝ)) (by norm_num)).comp
      (continuous_id.neg.max continuous_const))

theorem cubeDecode_spec (y : ℝ) : (cubeDecode y)^3 = y := by
  have root (x : ℝ) (hx : 0 ≤ x) : (x ^ (1/3 : ℝ))^3 = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  by_cases h : 0 ≤ y
  · simpa [cubeDecode, max_eq_left h, max_eq_right (neg_nonpos.mpr h)] using root y h
  · have hy := le_of_not_ge h
    simp only [cubeDecode, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
    rw [Real.zero_rpow (by norm_num), zero_sub]
    nlinarith only [root (-y) (neg_nonneg.mpr hy)]

/-- Uniform bound near the crease and inverse-slope bound away from it,
combined into one integrable squared-error envelope. -/
theorem cube_envelope {u v d : ℝ} (hu : 0 ≤ u) (hd : 0 < d)
    (he : |v^3-u^3| ≤ d^3) :
    (v-u)^2 ≤ 16*d^4/(u+d)^2 := by
  let w := |v-u|
  have hw : 0 ≤ w := abs_nonneg _
  have hglobal : w ≤ 2*d := M5Cubic.cubic_modulus hd.le
    (he.trans (by linarith [pow_nonneg hd.le 3]))
  have hf : 0 ≤ v^2+v*u+u^2 := by nlinarith [sq_nonneg (v+u), sq_nonneg v, sq_nonneg u]
  have hfactor : w * (v^2+v*u+u^2) ≤ d^3 := by
    rw [show v^3-u^3 = (v-u)*(v^2+v*u+u^2) by ring, abs_mul, abs_of_nonneg hf] at he
    exact he
  have hslope : w*u^2 ≤ 2*d^3 := by
    nlinarith only [hfactor, mul_nonneg hw (sq_nonneg (v+u)), mul_nonneg hw (sq_nonneg v)]
  have hprod : w*u ≤ 2*d^2 := by
    by_cases h : u ≤ d
    · nlinarith only [mul_le_mul hglobal h hu (by linarith)]
    · apply le_of_mul_le_mul_right (a := u)
      · nlinarith only [hslope, mul_le_mul_of_nonneg_left (le_of_not_ge h)
          (by positivity : 0 ≤ 2*d^2)]
      · linarith
  have hp : w*(u+d) ≤ 4*d^2 := by
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hglobal hd.le]
  have hsq := pow_le_pow_left₀ (mul_nonneg hw (by linarith : 0 ≤ u+d)) hp 2
  rw [mul_pow] at hsq
  dsimp [w] at hsq
  rw [sq_abs] at hsq
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).2
  nlinarith only [hsq]

def halfCubicRisk (e : ℝ) : ℝ := ∫ u in (0:ℝ)..1, (cubeDecode (u^3+e)-u)^2

theorem halfCubicRisk_nonneg (e : ℝ) : 0 ≤ halfCubicRisk e :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _

/-- Every fixed noise realization, including those outside the prior support.
The right side is linear in the magnitude of the perturbation. -/
theorem halfCubicRisk_le (e : ℝ) : halfCubicRisk e ≤ 16*|e| := by
  by_cases he : e = 0
  · subst e
    have hz (u : ℝ) : cubeDecode (u^3) = u := by
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective (cubeDecode_spec (u^3))
    simp [halfCubicRisk, hz]
  let d := |e| ^ (1/3 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos (abs_pos.mpr he) _
  have hd3 : d^3 = |e| := by
    dsimp [d]
    rw [← Real.rpow_mul_natCast (abs_nonneg _)]
    norm_num
  let env := fun u : ℝ => 16*d^4/(u+d)^2
  have hden (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) : 0 < u+d := by
    rw [uIcc_of_le zero_le_one] at hu
    linarith [hu.1]
  have hc : ContinuousOn env (uIcc (0:ℝ) 1) :=
    continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn
      fun u hu => pow_ne_zero 2 (hden u hu).ne'
  have hprim (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => -(16*d^4)/(t+d)) (env u) u := by
    convert (hasDerivAt_const u (-(16*d^4))).div ((hasDerivAt_id u).add_const d)
      (hden u hu).ne' using 1
    · rfl
    · dsimp [env]
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hc.intervalIntegrable
  have hmono : halfCubicRisk e ≤ ∫ u in (0:ℝ)..1, env u := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (((cubeDecode_continuous.comp ((continuous_id.pow 3).add continuous_const)).sub
        continuous_id).pow 2 |>.intervalIntegrable _ _) hc.intervalIntegrable
    intro u hu
    apply cube_envelope hu.1 hd
    simp [cubeDecode_spec, hd3]
  rw [hi, zero_add] at hmono
  have hdiv : -(16*d^4)/d = -(16*d^3) := by field_simp
  rw [hdiv] at hmono
  rw [← hd3]
  linarith [show -(16*d^4)/(1+d) ≤ 0 from
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)]

theorem phi_abs_moment : (∫ z : ℝ, |z| * phi z) = 2*phi 0 := by
  have he (z : ℝ) : phi |z| = phi z := by simp only [phi, sq_abs]
  calc
    _ = ∫ z : ℝ, |z| * phi |z| := by simp only [he]
    _ = 2 * ∫ z in Ioi (0:ℝ), z * phi z := integral_comp_abs (f := fun z => z*phi z)
    _ = _ := by rw [tail_first_moment (le_refl (0:ℝ))]

theorem halfCubicRisk_measurable : Measurable halfCubicRisk := by
  unfold halfCubicRisk
  have h : Continuous (fun p : ℝ × ℝ => (cubeDecode (p.2^3+p.1)-p.2)^2) :=
    ((cubeDecode_continuous.comp ((continuous_snd.pow 3).add continuous_fst)).sub continuous_snd).pow 2
  simpa only [intervalIntegral.integral_of_le zero_le_one] using
    (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

/-- Risk of the cube-root estimator under independent uniform positive
magnitude, fair sign and standard Gaussian z. Oddness of the inverse gives
the reflected-sign term with noise -s*z. -/
def cubicRiskDensity (s z : ℝ) : ℝ :=
  ((halfCubicRisk (s*z) + halfCubicRisk (-(s*z)))/2) * phi z

theorem gaussian_cubic_upper {s : ℝ} (hs : 0 ≤ s) :
    Integrable (cubicRiskDensity s) ∧ (∫ z, cubicRiskDensity s z) ≤ 32*phi 0*s := by
  have hi : Integrable (fun z : ℝ => (16*s) * (|z| * phi z)) := by
    have h : Integrable (fun z : ℝ => |z| * phi z) := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (phi_pos _)] using moment_integrable.norm
    exact h.const_mul _
  have hpos (z : ℝ) : 0 ≤ cubicRiskDensity s z := by
    unfold cubicRiskDensity
    exact mul_nonneg (div_nonneg (add_nonneg (halfCubicRisk_nonneg _) (halfCubicRisk_nonneg _))
      (by norm_num)) (phi_pos z).le
  have hb (z : ℝ) : cubicRiskDensity s z ≤ (16*s) * (|z| * phi z) := by
    have hp := halfCubicRisk_le (s*z)
    have hn := halfCubicRisk_le (-(s*z))
    rw [abs_neg] at hn
    rw [abs_mul, abs_of_nonneg hs] at hp hn
    unfold cubicRiskDensity
    calc
      _ ≤ (16*(s*|z|))*phi z := mul_le_mul_of_nonneg_right (by linarith) (phi_pos z).le
      _ = _ := by ring
  have hm : Measurable (cubicRiskDensity s) := by
    unfold cubicRiskDensity
    exact (((halfCubicRisk_measurable.comp (measurable_const.mul measurable_id)).add
      (halfCubicRisk_measurable.comp (measurable_const.mul measurable_id).neg)).div_const 2).mul
        phi_continuous.measurable
  have hfi := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z =>
    (le_of_eq (Real.norm_of_nonneg (hpos z))).trans (hb z))
  refine ⟨hfi, (integral_mono hfi hi hb).trans_eq ?_⟩
  rw [integral_const_mul, phi_abs_moment]
  ring

#print axioms phi_pos
#print axioms phi_integrable
#print axioms phi_mass
#print axioms tail_zero
#print axioms phi_deriv
#print axioms phi_continuous
#print axioms tail_deriv
#print axioms tail_continuous
#print axioms tail_nonneg
#print axioms tail_antitone
#print axioms integrated_tail
#print axioms crossing_exact
#print axioms phi_tendsto_zero
#print axioms tail_first_moment
#print axioms moment_integrable
#print axioms mills
#print axioms guarded_crossing
#print axioms crossing_bounds
#print axioms overlap_eq_min
#print axioms overlap_integral
#print axioms overlap_integrable
#print axioms branch_optimal
#print axioms branch_threshold
#print axioms coincident_errors
#print axioms adjacent_bayes_lower
#print axioms adjacent_bayes_attained
#print axioms paired_sign_lower
#print axioms adaptive_two_read_lower
#print axioms read_separations
#print axioms tail_one_pos
#print axioms cubic_crease_floor
#print axioms uncovered_menu_lower
#print axioms cubeDecode_continuous
#print axioms cubeDecode_spec
#print axioms cube_envelope
#print axioms halfCubicRisk_nonneg
#print axioms halfCubicRisk_le
#print axioms phi_abs_moment
#print axioms halfCubicRisk_measurable
#print axioms gaussian_cubic_upper

end M5.GaussianFold
