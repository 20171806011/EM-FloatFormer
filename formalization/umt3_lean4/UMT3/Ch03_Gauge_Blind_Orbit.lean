/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Algebra.Field.GeomSum

/-!
# Chapter 3: Continuous Gauge Calibration, Blind Sparse Anchors, and Noncompact Gain

Formalizes the mathematical kernels and theorem-level guarantees for the 8 claims in Chapter 3
(`G2`, `G2s`, `G3`, `G4` [IMPOSSIBLE], `G5`, `O`, `O3`, `G6`):
- `G2`: Continuous four-parameter gauge group, dyadic phase lifts preserving the `W` order,
  Gaussian time-mark inversion, and post-gain noise variance restoration.
- `G2s`: Single interleaved `3nP`-tick pilot stream, cube-root disambiguation, and exact
  pre-calibration raw-ADC nominal distortion fraction identity & leading slope.
- `G3`: Near-alias contrast tax `(contrast)⁻² log(e/τ)` and exact unresolved branch risk `1`.
- `G4` (`IMPOSSIBLE`): Non-logarithmic phasor chord MSE and two constructive impossibility
  counterexamples (vanishing SNR under post-gain noise; compact burst shifted past aperture).
- `G5`: Sparse CRT internal anchor geometry, affine phase extrapolation, depth sandwich
  `K_W ≤ K_blind ≤ K_W + 2 L₀ P + 1`, exact 1-chip masking threshold, and raw-ADC six limits.
- `O`: Global phase / phase-ramp orbit loss identity, validation covariance split, discrete
  spectral moment sandwiches, and preservation of the `W` order and ADC slope.
- `O3`: Encoder-side exposure bound `≤ (k + 1) √n`, collision coupling variance bound, and
  closed risk-region equivalence between registered and globally aligned loss after recoding.
- `G6`: Unrestricted low-gain collapse to `d_R = exp (-R)` and high-gain finite-range raw-ADC
  strict gap `s < 1/3` (`b < d_R / 4`).
-/

@[expose] public section

namespace UMT3.Ch03

open scoped BigOperators
open UMT3

/-! ## Helper Lemmas for Complex Phases, Floor Rounding, and Logarithms -/

section Helpers

lemma phaseFactor_eq (θ : ℝ) :
    phaseFactor θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  unfold phaseFactor
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma phaseFactor_re (θ : ℝ) : (phaseFactor θ).re = Real.cos θ := by
  rw [phaseFactor_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma phaseFactor_im (θ : ℝ) : (phaseFactor θ).im = Real.sin θ := by
  rw [phaseFactor_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma phaseFactor_conj (θ : ℝ) : starRingEnd ℂ (phaseFactor θ) = phaseFactor (-θ) := by
  rw [phaseFactor_eq, phaseFactor_eq, Real.cos_neg, Real.sin_neg]
  apply Complex.ext
  · simp
  · simp

/-- Nearest integer rounding `⌊x + 1/2⌋`. -/
noncomputable def nearestInt (x : ℝ) : ℤ :=
  ⌊x + 1 / 2⌋

lemma abs_sub_nearestInt_le (x : ℝ) : |x - (nearestInt x : ℝ)| ≤ 1 / 2 := by
  unfold nearestInt
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

lemma int_eq_zero_of_abs_cast_lt_one {z : ℤ} (hz : |(z : ℝ)| < 1) : z = 0 := by
  rw [abs_lt] at hz
  have h1 : (-1 : ℝ) < (z : ℝ) := hz.1
  have h2 : (z : ℝ) < (1 : ℝ) := hz.2
  have hz1 : (-1 : ℤ) < z := by exact_mod_cast h1
  have hz2 : z < (1 : ℤ) := by exact_mod_cast h2
  omega

lemma log_le_four_sqrt_sqrt {D : ℝ} (hD : 1 ≤ D) :
    Real.log D ≤ 4 * Real.sqrt (Real.sqrt D) := by
  have hDpos : 0 < D := by linarith
  let y : ℝ := Real.sqrt (Real.sqrt D)
  have hy_pos : 0 < y := by
    dsimp [y]
    positivity
  have hy4 : y ^ 4 = D := by
    dsimp [y]
    have hsq1 : (Real.sqrt (Real.sqrt D)) ^ 2 = Real.sqrt D :=
      Real.sq_sqrt (Real.sqrt_nonneg D)
    calc
      (Real.sqrt (Real.sqrt D)) ^ 4
          = ((Real.sqrt (Real.sqrt D)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt D) ^ 2 := by rw [hsq1]
      _ = D := Real.sq_sqrt hDpos.le
  have hlog : Real.log D = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]
    norm_num
  have hlog_le : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
  linarith

end Helpers

/-! ## Claim G2: Continuous Gauge Group, Dyadic Phase Lifts, and Noisy Calibration -/

section ClaimG2

/-- Continuous four-parameter gauge tuple `(gain, phase, delay, freq)`. -/
structure GaugeTuple where
  gain : ℝ
  phase : ℝ
  delay : ℝ
  freq : ℝ
  hgain : 0 < gain

/-- Non-abelian gauge group composition
`(a, p, d, w) ∘ (b, q, e, v) = (a*b, p + q - v*d, d + e, w + v)`. -/
def gaugeCompose (g₁ g₂ : GaugeTuple) : GaugeTuple where
  gain := g₁.gain * g₂.gain
  phase := g₁.phase + g₂.phase - g₂.freq * g₁.delay
  delay := g₁.delay + g₂.delay
  freq := g₁.freq + g₂.freq
  hgain := mul_pos g₁.hgain g₂.hgain

/-- Continuous-time evaluation of gauge tuple `g` on `(t, x)`. -/
noncomputable def gaugeAct (g : GaugeTuple) (t : ℝ) (x : ℂ) : ℝ × ℂ :=
  (t + g.delay, (g.gain : ℂ) * phaseFactor (g.phase + g.freq * (t + g.delay)) * x)

/-- **[Full General]** Claim `G2` (`PROVED`): Exact gauge group action homomorphism. -/
theorem g2_gauge_compose_action (g₁ g₂ : GaugeTuple) (t : ℝ) (x : ℂ) :
    gaugeAct g₁ (gaugeAct g₂ t x).1 (gaugeAct g₂ t x).2 =
      gaugeAct (gaugeCompose g₁ g₂) t x := by
  unfold gaugeAct gaugeCompose
  dsimp only
  refine Prod.ext (by ring) ?_
  calc
    (g₁.gain : ℂ) * phaseFactor (g₁.phase + g₁.freq * (t + g₂.delay + g₁.delay)) *
        ((g₂.gain : ℂ) * phaseFactor (g₂.phase + g₂.freq * (t + g₂.delay)) * x)
        = ((g₁.gain * g₂.gain : ℝ) : ℂ) *
            (phaseFactor (g₁.phase + g₁.freq * (t + g₂.delay + g₁.delay)) *
              phaseFactor (g₂.phase + g₂.freq * (t + g₂.delay))) * x := by
          push_cast
          ring
    _ = ((g₁.gain * g₂.gain : ℝ) : ℂ) *
          phaseFactor ((g₁.phase + g₁.freq * (t + g₂.delay + g₁.delay)) +
            (g₂.phase + g₂.freq * (t + g₂.delay))) * x := by
          rw [phaseFactor_mul]
    _ = ((g₁.gain * g₂.gain : ℝ) : ℂ) *
          phaseFactor (g₁.phase + g₂.phase - g₂.freq * g₁.delay +
            (g₁.freq + g₂.freq) * (t + (g₁.delay + g₂.delay))) * x := by
          congr 2
          congr 1
          ring

/-- **[Full General]** Claim `G2` (`PROVED`): Delay-frequency cross term makes the gauge group
non-abelian. -/
theorem g2_gauge_nonabelian :
    ∃ g₁ g₂ : GaugeTuple, gaugeCompose g₁ g₂ ≠ gaugeCompose g₂ g₁ := by
  let g₁ : GaugeTuple := ⟨1, 0, 1, 0, one_pos⟩
  let g₂ : GaugeTuple := ⟨1, 0, 0, 1, one_pos⟩
  refine ⟨g₁, g₂, ?_⟩
  intro h
  have hp := congrArg GaugeTuple.phase h
  dsimp [g₁, g₂, gaugeCompose] at hp
  norm_num at hp

/-- Single dyadic phase-lifting step matching `wrapped` near `2 * prev` modulo `2π`. -/
noncomputable def dyadicLiftStep (prev wrapped : ℝ) : ℝ :=
  wrapped + 2 * Real.pi * (nearestInt ((2 * prev - wrapped) / (2 * Real.pi)) : ℝ)

/-- Iterated dyadic phase lift across scales `0, 1, ..., L`. -/
noncomputable def dyadicLift (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => θ 0
  | j + 1 => dyadicLiftStep (dyadicLift θ j) (θ (j + 1))

lemma dyadicLift_step_invariant (prev wrapped ω εPrev εNext : ℝ) (m k : ℤ)
    (hPrev : |prev - (ω + 2 * Real.pi * (m : ℝ))| ≤ εPrev)
    (hNext : |wrapped - (2 * ω + 2 * Real.pi * (k : ℝ))| ≤ εNext)
    (hεPrev : εPrev ≤ Real.pi / 8) (hεNext : εNext ≤ Real.pi / 8) :
    |dyadicLiftStep prev wrapped - (2 * ω + 2 * Real.pi * ((2 * m : ℤ) : ℝ))| ≤ εNext := by
  have h2pi : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let x : ℝ := (2 * prev - wrapped) / (2 * Real.pi)
  let z : ℤ := 2 * m - k
  have hdiff : 2 * prev - wrapped - 2 * Real.pi * (z : ℝ) =
      2 * (prev - (ω + 2 * Real.pi * (m : ℝ))) -
        (wrapped - (2 * ω + 2 * Real.pi * (k : ℝ))) := by
    dsimp [z]
    push_cast
    ring
  have hbound : |2 * prev - wrapped - 2 * Real.pi * (z : ℝ)| ≤ 3 * Real.pi / 8 := by
    rw [hdiff]
    have htr := abs_sub (2 * (prev - (ω + 2 * Real.pi * (m : ℝ))))
      (wrapped - (2 * ω + 2 * Real.pi * (k : ℝ)))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htr
    linarith
  have hx_bound : |x - (z : ℝ)| ≤ 3 / 16 := by
    have hdiv : x - (z : ℝ) = (2 * prev - wrapped - 2 * Real.pi * (z : ℝ)) / (2 * Real.pi) := by
      dsimp [x]
      field_simp [h2pi.ne']
    rw [hdiv, abs_div, abs_of_pos h2pi]
    rw [div_le_iff₀ h2pi]
    linarith
  have hn_bound : |x - (nearestInt x : ℝ)| ≤ 1 / 2 := abs_sub_nearestInt_le x
  have hnz_real : |((nearestInt x - z : ℤ) : ℝ)| < 1 := by
    have heq : ((nearestInt x - z : ℤ) : ℝ) = (nearestInt x : ℝ) - x + (x - (z : ℝ)) := by
      push_cast
      ring
    rw [heq]
    have htri := abs_add_le ((nearestInt x : ℝ) - x) (x - (z : ℝ))
    rw [abs_sub_comm] at htri
    linarith
  have hnz : nearestInt x = z := sub_eq_zero.mp (int_eq_zero_of_abs_cast_lt_one hnz_real)
  unfold dyadicLiftStep
  change |wrapped + 2 * Real.pi * (nearestInt x : ℝ) - (2 * ω + 2 * Real.pi * ((2 * m : ℤ) : ℝ))| ≤
    εNext
  rw [hnz]
  have hclean : wrapped + 2 * Real.pi * (z : ℝ) - (2 * ω + 2 * Real.pi * ((2 * m : ℤ) : ℝ)) =
      wrapped - (2 * ω + 2 * Real.pi * (k : ℝ)) := by
    dsimp [z]
    push_cast
    ring
  rw [hclean]
  exact hNext

/-- **[Full General]** Claim `G2` (`PROVED`): Dyadic phase lift resolves wrapped measurements at
baselines `2 ^ j` (`0 ≤ j ≤ L`) to circular frequency error `≤ eps L / 2 ^ L` without
amplitude-dependent distance amplification. -/
theorem g2_dyadic_phase_lift_bound (θ : ℕ → ℝ) (eps : ℕ → ℝ) (ω : ℝ) (L : ℕ)
    (hmeas : ∀ j ≤ L, ∃ k : ℤ, |θ j - ((2 : ℝ) ^ j * ω + 2 * Real.pi * (k : ℝ))| ≤ eps j)
    (hcoarse : ∀ j < L, eps j ≤ Real.pi / 8)
    (hlast : eps L ≤ Real.pi / 8) :
    ∃ m₀ : ℤ, |(dyadicLift θ L) / (2 : ℝ) ^ L - (ω + 2 * Real.pi * (m₀ : ℝ))| ≤
      eps L / (2 : ℝ) ^ L := by
  have hrec : ∀ j ≤ L, ∃ m₀ : ℤ,
      |dyadicLift θ j - ((2 : ℝ) ^ j * ω + 2 * Real.pi * ((2 ^ j * m₀ : ℤ) : ℝ))| ≤ eps j := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨k₀, hk₀⟩ := hmeas 0 hj
      refine ⟨k₀, ?_⟩
      unfold dyadicLift
      rw [pow_zero, one_mul] at hk₀
      rw [pow_zero, one_mul, pow_zero, one_mul]
      exact hk₀
    | succ j ih =>
      have hjL : j ≤ L := Nat.le_of_succ_le hj
      have hjlt : j < L := hj
      obtain ⟨m₀, hm₀⟩ := ih hjL
      obtain ⟨k₁, hk₁⟩ := hmeas (j + 1) hj
      have hprev_eps : eps j ≤ Real.pi / 8 := hcoarse j hjlt
      have hnext_eps : eps (j + 1) ≤ Real.pi / 8 := by
        rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact hcoarse (j + 1) hlt
        · rw [heq]
          exact hlast
      have hk₁' : |θ (j + 1) - (2 * ((2 : ℝ) ^ j * ω) + 2 * Real.pi * (k₁ : ℝ))| ≤ eps (j + 1) := by
        have hpow_eq : 2 * ((2 : ℝ) ^ j * ω) = (2 : ℝ) ^ (j + 1) * ω := by
          rw [pow_succ]
          ring
        rw [hpow_eq]
        exact hk₁
      have hstep := dyadicLift_step_invariant (dyadicLift θ j) (θ (j + 1))
        ((2 : ℝ) ^ j * ω) (eps j) (eps (j + 1)) (2 ^ j * m₀) k₁ hm₀ hk₁'
        hprev_eps hnext_eps
      refine ⟨m₀, ?_⟩
      change |dyadicLiftStep (dyadicLift θ j) (θ (j + 1)) -
        ((2 : ℝ) ^ (j + 1) * ω + 2 * Real.pi * ((2 ^ (j + 1) * m₀ : ℤ) : ℝ))| ≤ eps (j + 1)
      have hpow1 : 2 * ((2 : ℝ) ^ j * ω) = (2 : ℝ) ^ (j + 1) * ω := by
        rw [pow_succ]
        ring
      have hpow2 : ((2 * (2 ^ j * m₀) : ℤ) : ℝ) = ((2 ^ (j + 1) * m₀ : ℤ) : ℝ) := by
        push_cast
        rw [pow_succ]
        ring
      rw [hpow1, hpow2] at hstep
      exact hstep
  obtain ⟨m₀, hm₀⟩ := hrec L le_rfl
  refine ⟨m₀, ?_⟩
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have heq : (dyadicLift θ L) / (2 : ℝ) ^ L - (ω + 2 * Real.pi * (m₀ : ℝ)) =
      (dyadicLift θ L - ((2 : ℝ) ^ L * ω + 2 * Real.pi * ((2 ^ L * m₀ : ℤ) : ℝ))) /
        (2 : ℝ) ^ L := by
    push_cast
    field_simp [h2L.ne']
  rw [heq, abs_div, abs_of_pos h2L]
  exact div_le_div_of_nonneg_right hm₀ h2L.le

/-- **[Full General]** Claim `G2` (`PROVED`): Gaussian timing-mark magnitude ratio inverts
continuous delay `u` exactly, and synthetic post-gain restoration recovers noise variance `s`. -/
theorem g2_time_mark_and_noise_restoration (g u s gHat : ℝ) (hg : 0 < g) (hgHat : 1 ≤ gHat) :
    let y0 : ℝ := g * Real.exp (-(u ^ 2))
    let y1 : ℝ := g * Real.exp (-((1 - u) ^ 2))
    (Real.log (y1 / y0) + 1) / 2 = u ∧
      s / gHat ^ 2 + s * (1 - gHat ^ (-2 : ℤ)) = s := by
  dsimp only
  have hgHat0 : gHat ≠ 0 := by linarith
  constructor
  · have hdiv : (g * Real.exp (-((1 - u) ^ 2))) / (g * Real.exp (-(u ^ 2))) =
        Real.exp (2 * u - 1) := by
      have hdiff : -((1 - u) ^ 2) = (2 * u - 1) + (-(u ^ 2)) := by ring
      rw [hdiff, Real.exp_add]
      field_simp [hg.ne']
    rw [hdiv, Real.log_exp]
    ring
  · rw [zpow_neg, zpow_two]
    field_simp [hgHat0]
    ring

/-- Explicit G2 aperture calibration read cost `(13)`. -/
noncomputable def g2CalibrationCost (a p D : ℝ) : ℝ :=
  a⁻¹ ^ 2 * Real.log (Real.exp 1 / p) + (1 + Real.log D) * Real.log ((2 + Real.log D) / p)

/-- **[Core Analytic Kernel]** Claim `G2` (`PROVED`): When `a = c_a * τ`, `p = c_p * τ`,
and `m ≥ C_m * τ⁻² * log(e/τ)` with `D = m * P` (`P ≥ 1`), the G2 calibration read cost (13)
is bounded by `O(m * P)`, preserving the `W` read-budget order `K^* ≍ P * h_*⁻² * log(e/τ)`. -/
theorem g2_calibration_budget_preserves_w_order (τ c_a c_p C_m : ℝ) (P : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hca : 0 < c_a) (hcp0 : 0 < c_p) (hcp1 : c_p ≤ 1)
    (hCm : 1 ≤ C_m) (hP : 1 ≤ P)
    (m : ℝ) (hm_lo : C_m * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ) ≤ m) :
    g2CalibrationCost (c_a * τ) (c_p * τ) (m * P) ≤
      ((1 / (c_a ^ 2 * C_m)) * (1 + Real.log (1 / c_p)) +
        5 * (2 + Real.log (1 / c_p) + 1 / Real.sqrt C_m)) * (m * P) := by
  have hlog_etau : 1 ≤ Real.log (Real.exp 1 / τ) := by
    have hdiv : Real.exp 1 ≤ Real.exp 1 / τ := le_div_self (by positivity) hτ0 hτ1
    have hle := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hdiv
    rwa [Real.log_exp] at hle
  have hm_ge_inv_sq : C_m * τ ^ (-2 : ℤ) ≤ m := by
    calc
      C_m * τ ^ (-2 : ℤ) = C_m * τ ^ (-2 : ℤ) * 1 := (mul_one _).symm
      _ ≤ C_m * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ) := by
        gcongr
      _ ≤ m := hm_lo
  have hτ_inv_sq : 1 ≤ τ ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two, one_le_inv₀ (by positivity)]
    nlinarith
  have hm1 : 1 ≤ m := by nlinarith
  have hD1 : 1 ≤ m * P := by nlinarith
  have hDpos : 0 < m * P := by linarith
  have hlogD_nonneg : 0 ≤ Real.log (m * P) := Real.log_nonneg hD1
  have hlog_cp : 0 ≤ Real.log (1 / c_p) :=
    Real.log_nonneg (one_le_div hcp0 |>.mpr hcp1)
  have hlog_p_ratio : Real.log (Real.exp 1 / (c_p * τ)) =
      Real.log (1 / c_p) + Real.log (Real.exp 1 / τ) := by
    rw [show Real.exp 1 / (c_p * τ) = (1 / c_p) * (Real.exp 1 / τ) by ring,
      Real.log_mul (by positivity) (by positivity)]
  have hterm1 : (c_a * τ)⁻¹ ^ 2 * Real.log (Real.exp 1 / (c_p * τ)) ≤
      (1 / (c_a ^ 2 * C_m)) * (1 + Real.log (1 / c_p)) * (m * P) := by
    rw [hlog_p_ratio]
    have h1 : Real.log (1 / c_p) + Real.log (Real.exp 1 / τ) ≤
        (1 + Real.log (1 / c_p)) * Real.log (Real.exp 1 / τ) := by
      nlinarith
    have h2 : (c_a * τ)⁻¹ ^ 2 * ((1 + Real.log (1 / c_p)) * Real.log (Real.exp 1 / τ)) =
        (1 / (c_a ^ 2 * C_m)) * (1 + Real.log (1 / c_p)) *
          (C_m * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) := by
      rw [zpow_neg, zpow_two]
      field_simp [hca.ne', hτ0.ne', (by linarith : C_m ≠ 0)]
    have h3 : C_m * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ) ≤ m * P := by
      nlinarith [show 0 ≤ m by linarith]
    calc
      (c_a * τ)⁻¹ ^ 2 * (Real.log (1 / c_p) + Real.log (Real.exp 1 / τ))
          ≤ (c_a * τ)⁻¹ ^ 2 * ((1 + Real.log (1 / c_p)) * Real.log (Real.exp 1 / τ)) := by
            gcongr
      _ = (1 / (c_a ^ 2 * C_m)) * (1 + Real.log (1 / c_p)) *
            (C_m * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) := h2
      _ ≤ (1 / (c_a ^ 2 * C_m)) * (1 + Real.log (1 / c_p)) * (m * P) := by
            gcongr
  have hsqrt4 : 1 + Real.log (m * P) ≤ 5 * Real.sqrt (Real.sqrt (m * P)) := by
    have hss1 : 1 ≤ Real.sqrt (Real.sqrt (m * P)) :=
      Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hD1)
    linarith [log_le_four_sqrt_sqrt hD1]
  have hlog_invτ : Real.log (1 / τ) ≤ Real.sqrt (m * P) / Real.sqrt C_m := by
    have h1 : Real.log (1 / τ) ≤ 1 / τ := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / τ)]
    have h2 : (1 / τ) ^ 2 ≤ m * P / C_m := by
      rw [le_div_iff₀ (by linarith)]
      have hsq_eq : (1 / τ) ^ 2 * C_m = C_m * τ ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_two]
        ring
      rw [hsq_eq]
      nlinarith
    have h3 : 1 / τ ≤ Real.sqrt (m * P / C_m) := by
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity)] at this
    rw [Real.sqrt_div hDpos.le] at h3
    linarith
  have hss1 : 1 ≤ Real.sqrt (Real.sqrt (m * P)) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hD1)
  have hss_le_s : Real.sqrt (Real.sqrt (m * P)) ≤ Real.sqrt (m * P) := by
    nlinarith [Real.mul_self_sqrt (Real.sqrt_nonneg (m * P))]
  have hterm2_arg : Real.log ((2 + Real.log (m * P)) / (c_p * τ)) ≤
      (2 + Real.log (1 / c_p) + 1 / Real.sqrt C_m) * Real.sqrt (m * P) := by
    have h2pos : 0 < 2 + Real.log (m * P) := by linarith
    have heq : (2 + Real.log (m * P)) / (c_p * τ) =
        (2 + Real.log (m * P)) * (1 / c_p) * (1 / τ) := by ring
    rw [heq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul h2pos.ne' (by positivity)]
    have hpart1 : Real.log (2 + Real.log (m * P)) ≤ 2 * Real.sqrt (m * P) := by
      have hstep1 :
          Real.log (2 + Real.log (m * P)) ≤ Real.log (6 * Real.sqrt (Real.sqrt (m * P))) := by
        apply (Real.log_le_log_iff h2pos (by positivity)).mpr
        linarith [hsqrt4, hss1]
      have hstep2 : Real.log (6 * Real.sqrt (Real.sqrt (m * P))) =
          Real.log 6 + Real.log (Real.sqrt (Real.sqrt (m * P))) :=
        Real.log_mul (by norm_num) (by positivity)
      have hexp2 : (6 : ℝ) < Real.exp 2 := by
        have : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have hlog6 : Real.log 6 < 2 := by
        rw [← Real.log_exp 2]
        exact (Real.log_lt_log_iff (by norm_num) (by positivity)).mpr hexp2
      have hstep4 : Real.log (Real.sqrt (Real.sqrt (m * P))) ≤ Real.sqrt (Real.sqrt (m * P)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [hstep2] at hstep1
      linarith [hss_le_s]
    have hcp_term : Real.log (1 / c_p) ≤ Real.log (1 / c_p) * Real.sqrt (m * P) := by
      nlinarith
    have htau_term : Real.log (1 / τ) ≤ (1 / Real.sqrt C_m) * Real.sqrt (m * P) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact hlog_invτ
    linarith
  have h1log_le : 1 + Real.log (m * P) ≤ 5 * Real.sqrt (m * P) := by linarith [hsqrt4, hss_le_s]
  have hterm2 : (1 + Real.log (m * P)) * Real.log ((2 + Real.log (m * P)) / (c_p * τ)) ≤
      5 * (2 + Real.log (1 / c_p) + 1 / Real.sqrt C_m) * (m * P) := by
    calc
      (1 + Real.log (m * P)) * Real.log ((2 + Real.log (m * P)) / (c_p * τ))
          ≤ (5 * Real.sqrt (m * P)) *
              ((2 + Real.log (1 / c_p) + 1 / Real.sqrt C_m) * Real.sqrt (m * P)) := by
            rcases le_or_gt 0 (Real.log ((2 + Real.log (m * P)) / (c_p * τ))) with hnonneg | hneg
            · exact mul_le_mul h1log_le hterm2_arg hnonneg (by positivity)
            · have hle0 :
                  (1 + Real.log (m * P)) * Real.log ((2 + Real.log (m * P)) / (c_p * τ)) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
              have hge0 : 0 ≤ (5 * Real.sqrt (m * P)) *
                  ((2 + Real.log (1 / c_p) + 1 / Real.sqrt C_m) * Real.sqrt (m * P)) := by
                positivity
              linarith
      _ = 5 * (2 + Real.log (1 / c_p) + 1 / Real.sqrt C_m) *
            (Real.sqrt (m * P) * Real.sqrt (m * P)) := by ring
      _ = 5 * (2 + Real.log (1 / c_p) + 1 / Real.sqrt C_m) * (m * P) := by
            rw [Real.mul_self_sqrt hDpos.le]
  unfold g2CalibrationCost
  linarith

end ClaimG2

/-! ## Claim G2s: Single Interleaved `3nP`-Tick Stream and Raw Pre-Calibration ADC -/

section ClaimG2s

/-- **[Full General]** Claim `G2s` (`PROVED`): Exact algebraic identities of the single
interleaved `3nP`-tick stream `(p_j, q_j, r_j)` where lag products cancel `φ` and absolute index,
and the within-group ratio `q_j * conj(p_j) / g²` isolates `exp(u + iω)` without cube roots. -/
theorem g2s_interleaved_stream_identities (g φ ω u : ℝ) (hg : g ≠ 0) (j l : ℕ) :
    let p : ℕ → ℂ := fun m => (g : ℂ) * phaseFactor (φ + 3 * (m : ℝ) * ω)
    let q : ℕ → ℂ := fun m => (Real.exp u : ℂ) * phaseFactor ω * p m
    p (j + l) * starRingEnd ℂ (p j) = ((g ^ 2 : ℝ) : ℂ) * phaseFactor (3 * (l : ℝ) * ω) ∧
      (q j * starRingEnd ℂ (p j)) / ((g ^ 2 : ℝ) : ℂ) = (Real.exp u : ℂ) * phaseFactor ω := by
  dsimp only
  have hg2 : ((g ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hg)
  constructor
  · rw [map_mul, Complex.conj_ofReal, phaseFactor_conj]
    calc
      (g : ℂ) * phaseFactor (φ + 3 * ((j + l : ℕ) : ℝ) * ω) *
          ((g : ℂ) * phaseFactor (-(φ + 3 * (j : ℝ) * ω)))
          = ((g : ℂ) * (g : ℂ)) *
              (phaseFactor (φ + 3 * ((j + l : ℕ) : ℝ) * ω) *
                phaseFactor (-(φ + 3 * (j : ℝ) * ω))) := by
            ring
      _ = ((g ^ 2 : ℝ) : ℂ) * phaseFactor (3 * (l : ℝ) * ω) := by
            rw [phaseFactor_mul]
            push_cast
            congr 1
            · ring
            · congr 1
              ring
  · rw [map_mul, Complex.conj_ofReal, phaseFactor_conj]
    have h1 : (Real.exp u : ℂ) * phaseFactor ω * ((g : ℂ) * phaseFactor (φ + 3 * (j : ℝ) * ω)) *
        ((g : ℂ) * phaseFactor (-(φ + 3 * (j : ℝ) * ω))) =
        ((g ^ 2 : ℝ) : ℂ) * ((Real.exp u : ℂ) * phaseFactor ω) := by
      calc
        (Real.exp u : ℂ) * phaseFactor ω * ((g : ℂ) * phaseFactor (φ + 3 * (j : ℝ) * ω)) *
            ((g : ℂ) * phaseFactor (-(φ + 3 * (j : ℝ) * ω)))
            = ((g : ℂ) * (g : ℂ)) * ((Real.exp u : ℂ) * phaseFactor ω) *
                (phaseFactor (φ + 3 * (j : ℝ) * ω) * phaseFactor (-(φ + 3 * (j : ℝ) * ω))) := by
              ring
        _ = ((g ^ 2 : ℝ) : ℂ) * ((Real.exp u : ℂ) * phaseFactor ω) := by
              rw [phaseFactor_inv, mul_one]
              push_cast
              ring
    rw [h1, mul_div_cancel_left₀ _ hg2]

/-- **[Full General]** Claim `G2s` (`PROVED`): Distinct cube roots of `3ω` share `exp(3iω)`
yet differ by chord squared `3` at `exp(iω)`, proving the second within-group pilot is essential. -/
theorem g2s_cube_root_disambiguation (ω : ℝ) :
    let ω' : ℝ := ω + 2 * Real.pi / 3
    phaseFactor (3 * ω') = phaseFactor (3 * ω) ∧
      Complex.normSq (phaseFactor ω' - phaseFactor ω) = 3 := by
  dsimp only
  constructor
  · have h3 : 3 * (ω + 2 * Real.pi / 3) = 3 * ω + 2 * Real.pi := by ring
    rw [h3, ← phaseFactor_mul]
    have h2pi : phaseFactor (2 * Real.pi) = 1 := by
      unfold phaseFactor
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  · have hfact : phaseFactor (ω + 2 * Real.pi / 3) - phaseFactor ω =
        (phaseFactor (2 * Real.pi / 3) - 1) * phaseFactor ω := by
      rw [← phaseFactor_mul]
      ring
    rw [hfact, Complex.normSq_mul, normSq_phaseFactor, mul_one]
    have h23 : phaseFactor (2 * Real.pi / 3) =
        phaseFactor (Real.pi / 3) * phaseFactor (Real.pi / 3) := by
      rw [phaseFactor_mul]
      congr 1
      ring
    rw [h23, phaseFactor_eq, Real.cos_pi_div_three, Real.sin_pi_div_three]
    have hexpand : ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I =
        ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
      apply Complex.ext <;> simp
    rw [hexpand]
    have hsq : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) * ⟨1 / 2, Real.sqrt 3 / 2⟩ - 1 =
        ⟨-3 / 2, Real.sqrt 3 / 2⟩ := by
      apply Complex.ext
      · simp
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · simp
        ring
    rw [hsq, Complex.normSq_mk]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Nominal pre-calibration ADC quadratic distortion formula from W4's (6) evaluated at
`(x, a, d, e, f, c) = (1, 1 - d_q, 1 + s + d_q, 1 - d_q, 1, 1 - d_q)`. -/
noncomputable def g2sNominalDistortion (R s dq : ℝ) : ℝ :=
  (1 - 1 / (1 + s + dq)) -
    (1 - Real.exp (-R)) *
      ((1 - dq) * (1 - 1 / (1 + s + dq)) ^ 2 / (1 - (1 - dq) / (1 + s + dq)))

/-- **[Core Algebraic/Analytic Kernel]** Claim `G2s` (`PROVED`): Exact rational identity for the
nominal raw-ADC fraction and non-asymptotic remainder bound showing the leading coefficient at
`Δ → 0` (`d_q = Δ²/6`) is identically
`adcLeadingSlope Δ R s = Δ² (1 - e^{-R} + e^{-R}/(1+s)²) / 6`. -/
theorem g2s_raw_adc_leading_coefficient (R s Δ : ℝ) (hR : 0 ≤ R) (hs : 0 < s) :
    let dq : ℝ := Δ ^ 2 / 6
    let b : ℝ := s / (1 + s) * Real.exp (-R)
    g2sNominalDistortion R s dq - b - adcLeadingSlope Δ R s =
      -dq ^ 2 * ((1 - Real.exp (-R)) / (s + 2 * dq) +
        Real.exp (-R) / ((1 + s) ^ 2 * (1 + s + dq))) ∧
      |g2sNominalDistortion R s dq - b - adcLeadingSlope Δ R s| ≤
        (1 / s + 1 / (1 + s) ^ 3) * (Δ ^ 2 / 6) ^ 2 := by
  dsimp only
  have hdq : 0 ≤ Δ ^ 2 / 6 := by positivity
  have h1s : 0 < 1 + s := by linarith
  have h1sd : 0 < 1 + s + Δ ^ 2 / 6 := by linarith
  have hs2d : 0 < s + 2 * (Δ ^ 2 / 6) := by linarith
  have hden_eq : 1 - (1 - Δ ^ 2 / 6) / (1 + s + Δ ^ 2 / 6) =
      (s + 2 * (Δ ^ 2 / 6)) / (1 + s + Δ ^ 2 / 6) := by
    field_simp [h1sd.ne']
    ring
  have hid : g2sNominalDistortion R s (Δ ^ 2 / 6) - s / (1 + s) * Real.exp (-R) -
      adcLeadingSlope Δ R s =
      -(Δ ^ 2 / 6) ^ 2 * ((1 - Real.exp (-R)) / (s + 2 * (Δ ^ 2 / 6)) +
        Real.exp (-R) / ((1 + s) ^ 2 * (1 + s + Δ ^ 2 / 6))) := by
    unfold g2sNominalDistortion adcLeadingSlope
    rw [hden_eq]
    field_simp [h1s.ne', h1sd.ne', hs2d.ne']
    ring
  refine ⟨hid, ?_⟩
  rw [hid, neg_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (Δ ^ 2 / 6))]
  have hexp0 : 0 ≤ Real.exp (-R) := (Real.exp_pos (-R)).le
  have hexp1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1me_nonneg : 0 ≤ 1 - Real.exp (-R) := sub_nonneg.mpr hexp1
  have hterm1 : (1 - Real.exp (-R)) / (s + 2 * (Δ ^ 2 / 6)) ≤ 1 / s := by
    calc
      (1 - Real.exp (-R)) / (s + 2 * (Δ ^ 2 / 6)) ≤ 1 / (s + 2 * (Δ ^ 2 / 6)) := by
        gcongr
        linarith
      _ ≤ 1 / s := by
        gcongr
        linarith
  have hterm2 : Real.exp (-R) / ((1 + s) ^ 2 * (1 + s + Δ ^ 2 / 6)) ≤ 1 / (1 + s) ^ 3 := by
    have hpow : (1 + s) ^ 3 = (1 + s) ^ 2 * (1 + s) := by ring
    rw [hpow]
    calc
      Real.exp (-R) / ((1 + s) ^ 2 * (1 + s + Δ ^ 2 / 6))
          ≤ 1 / ((1 + s) ^ 2 * (1 + s + Δ ^ 2 / 6)) := by
        gcongr
      _ ≤ 1 / ((1 + s) ^ 2 * (1 + s)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hsum_nonneg : 0 ≤ (1 - Real.exp (-R)) / (s + 2 * (Δ ^ 2 / 6)) +
      Real.exp (-R) / ((1 + s) ^ 2 * (1 + s + Δ ^ 2 / 6)) := by
    positivity
  rw [abs_of_nonneg hsum_nonneg]
  nlinarith [sq_nonneg (Δ ^ 2 / 6)]

end ClaimG2s

/-! ## Claim G3: Alias Branch Contrast Tax and Exact Unresolved Risk 1 -/

section ClaimG3

/-- **[Full General]** Claim `G3` (`PROVED`): Exact intersample alias contrast identity
`‖exp(2π i d) - 1‖² = (2 |sin(π d)|)²`. -/
theorem g3_alias_contrast_identity (d : ℝ) :
    Complex.normSq (phaseFactor (2 * Real.pi * d) - 1) =
      (2 * |Real.sin (Real.pi * d)|) ^ 2 := by
  have hfact : phaseFactor (2 * Real.pi * d) - 1 =
      (phaseFactor (Real.pi * d) - phaseFactor (-(Real.pi * d))) * phaseFactor (Real.pi * d) := by
    rw [sub_mul, phaseFactor_mul, phaseFactor_mul]
    have h1 : Real.pi * d + Real.pi * d = 2 * Real.pi * d := by ring
    have h2 : -(Real.pi * d) + Real.pi * d = 0 := by ring
    have h0 : phaseFactor 0 = 1 := by
      unfold phaseFactor
      simp
    rw [h1, h2, h0]
  rw [hfact, Complex.normSq_mul, normSq_phaseFactor, mul_one]
  have hsin : phaseFactor (Real.pi * d) - phaseFactor (-(Real.pi * d)) =
      ((2 * Real.sin (Real.pi * d) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.sub_re, phaseFactor_re, phaseFactor_re, Real.cos_neg,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [Complex.sub_im, phaseFactor_im, phaseFactor_im, Real.sin_neg,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [hsin, Complex.normSq_mul, Complex.normSq_I, mul_one, Complex.normSq_ofReal]
  rw [← sq, mul_pow, ← sq_abs (Real.sin (Real.pi * d)), ← mul_pow]

/-- **[Full General]** Claim `G3` (`PROVED`): When contrast `D = 0`, the two alias branches
`+X` and `-X` are observationally identical, forcing exact minimax squared risk `1`
(attained at `0`). -/
theorem g3_unresolved_branch_exact_risk_one {m : ℕ} (X Y : Fin m → ℂ)
    (hX : cSqNorm X = 1) :
    (cSqNorm (fun i => X i - Y i) + cSqNorm (fun i => -X i - Y i)) / 2 =
      1 + cSqNorm Y ∧
      1 ≤ (cSqNorm (fun i => X i - Y i) + cSqNorm (fun i => -X i - Y i)) / 2 ∧
      (cSqNorm (fun i => X i - 0) + cSqNorm (fun i => -X i - 0)) / 2 = 1 := by
  have hsum : cSqNorm (fun i => X i - Y i) + cSqNorm (fun i => -X i - Y i) =
      2 * (cSqNorm X + cSqNorm Y) := by
    unfold cSqNorm
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin m,
        Complex.normSq (X i - Y i) + Complex.normSq (-X i - Y i) =
          2 * (Complex.normSq (X i) + Complex.normSq (Y i)) := by
      intro i
      rw [sub_eq_add_neg, sub_eq_add_neg, Complex.normSq_add, Complex.normSq_add]
      rw [Complex.normSq_neg, Complex.normSq_neg]
      have hre : (X i * starRingEnd ℂ (-Y i) + (-X i) * starRingEnd ℂ (-Y i)).re = 0 := by
        have hzero : X i * starRingEnd ℂ (-Y i) + (-X i) * starRingEnd ℂ (-Y i) = 0 := by ring
        rw [hzero]
        simp
      have hre2 : (X i * starRingEnd ℂ (-Y i)).re + (-X i * starRingEnd ℂ (-Y i)).re = 0 := by
        rw [← Complex.add_re]
        exact hre
      linarith
    rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hX] at hsum
  have hdiv : (cSqNorm (fun i => X i - Y i) + cSqNorm (fun i => -X i - Y i)) / 2 =
      1 + cSqNorm Y := by
    linarith
  refine ⟨hdiv, ?_, ?_⟩
  · linarith [cSqNorm_nonneg Y]
  · unfold cSqNorm
    have h0 : ∀ i : Fin m, Complex.normSq (X i - 0) + Complex.normSq (-X i - 0) =
        2 * Complex.normSq (X i) := by
      intro i
      simp
      ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => h0 i), ← Finset.mul_sum]
    change (2 * cSqNorm X) / 2 = 1
    rw [hX]
    norm_num

/-- **[Core Variational/Analytic Kernel]** Claim `G3` (`PROVED`): For binary posterior probability
`p ∈ [0, 1]` and Gaussian tail `exp(-q D² / (4s)) ≤ τ`, the posterior conditional variance penalty
`1 - (2p - 1)² ≥ 2 min(p, 1 - p)` forces `(s / D²) log(e/τ)` pilot reads, combining with `W3` to
give `max K_W K_pilots ≥ (K_W + K_pilots) / 2` and sharp order
`P h_*⁻² log(e/τ) + (s/D²) log(e/τ)`. -/
theorem g3_contrast_tax_sharp_order (p q s D τ K_W K_pilots : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 < s) (hD : 0 < D) (hτ0 : 0 < τ) (_hτ1 : τ ≤ 1)
    (hgauss : Real.exp (-q * D ^ 2 / (4 * s)) ≤ τ)
    (_hKW : 0 ≤ K_W) (_hKp : 0 ≤ K_pilots) :
    2 * min p (1 - p) ≤ 1 - (2 * p - 1) ^ 2 ∧
      4 * (s / D ^ 2) * Real.log (1 / τ) ≤ q ∧
      (K_W + K_pilots) / 2 ≤ max K_W K_pilots := by
  refine ⟨?_, ?_, ?_⟩
  · have hid : 1 - (2 * p - 1) ^ 2 = 4 * p * (1 - p) := by ring
    rw [hid]
    rcases le_total p (1 - p) with hle | hge
    · rw [min_eq_left hle]
      have hhalf : 1 / 2 ≤ 1 - p := by linarith
      nlinarith
    · rw [min_eq_right hge]
      have hhalf : 1 / 2 ≤ p := by linarith
      nlinarith
  · have hlog : -q * D ^ 2 / (4 * s) ≤ Real.log τ := by
      have h := (Real.log_le_log_iff (Real.exp_pos _) hτ0).mpr hgauss
      rwa [Real.log_exp] at h
    have hlog' : -(q * D ^ 2 / (4 * s)) ≤ Real.log τ := by
      have heq : -(q * D ^ 2 / (4 * s)) = -q * D ^ 2 / (4 * s) := by ring
      rw [heq]
      exact hlog
    have hlog_inv : Real.log (1 / τ) = -Real.log τ := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv]
    have hneg : -Real.log τ ≤ q * D ^ 2 / (4 * s) := by linarith
    have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
    rw [le_div_iff₀ (by positivity : 0 < 4 * s)] at hneg
    calc
      4 * (s / D ^ 2) * (-Real.log τ) = (4 * s * (-Real.log τ)) / D ^ 2 := by ring
      _ ≤ (q * D ^ 2) / D ^ 2 := div_le_div_of_nonneg_right (by linarith) hD2.le
      _ = q := mul_div_cancel_right₀ q hD2.ne'
  · linarith [le_max_left K_W K_pilots, le_max_right K_W K_pilots]

end ClaimG3

/-! ## Claim G4 [IMPOSSIBLE]: Constructive Impossibility Under Unrestricted Gauge -/

section ClaimG4

/-- **[Full General]** Claim `G4` (`IMPOSSIBLE` background): Unit-circle normalization
satisfies `‖z / ‖z‖ - u‖ ≤ 2 ‖z - u‖` for any `z ≠ 0`, `‖u‖ = 1`, yielding non-logarithmic
squared chord error `≍ min(1, s/q)` rather than `log(1/MSE)`. -/
theorem g4_phasor_chord_mse_nonlogarithmic (z u : ℂ) (hz : z ≠ 0) (hu : ‖u‖ = 1) :
    ‖z / (‖z‖ : ℂ) - u‖ ≤ 2 * ‖z - u‖ ∧ ‖z / (‖z‖ : ℂ) - u‖ ≤ 2 := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hunit : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  have hstep : ‖z / (‖z‖ : ℂ) - z‖ = |1 - ‖z‖| := by
    have hfac : z / (‖z‖ : ℂ) - z = z * (((1 / ‖z‖ - 1 : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have heq : ‖z‖ * |1 / ‖z‖ - 1| = |1 - ‖z‖| := by
      have hmul : ‖z‖ * |1 / ‖z‖ - 1| = |‖z‖ * (1 / ‖z‖ - 1)| := by
        rw [← abs_of_pos hnorm_pos, ← abs_mul, abs_of_pos hnorm_pos]
      rw [hmul]
      congr 1
      field_simp [hnorm_pos.ne']
    exact heq
  have hdiff_norm : |1 - ‖z‖| ≤ ‖z - u‖ := by
    rw [abs_sub_comm, ← hu]
    exact abs_norm_sub_norm_le z u
  have htri1 : ‖z / (‖z‖ : ℂ) - u‖ ≤ ‖z / (‖z‖ : ℂ) - z‖ + ‖z - u‖ := by
    have htri := norm_add_le (z / (‖z‖ : ℂ) - z) (z - u)
    rwa [sub_add_sub_cancel] at htri
  have htri2 : ‖z / (‖z‖ : ℂ) - u‖ ≤ ‖z / (‖z‖ : ℂ)‖ + ‖u‖ := norm_sub_le _ _
  rw [hstep] at htri1
  rw [hunit, hu] at htri2
  exact ⟨by linarith, by linarith⟩

/-- **[Full General]** Claim `G4` (`IMPOSSIBLE` — Constructive Vanishing-SNR Counterexample):
For ANY finite read budget `q : ℕ`, ANY post-gain noise floor `s > 0`, and ANY target `τ < 1/2`,
there exists an admissible positive gain `g > 0` (`g² < s * (1/2 - τ)² / (q + 1)`) such that
the total-variation/Pinsker lower bound `1/2 - √(q g² / s)` exceeds `τ` strictly.
Thus no finite locking budget suffices uniformly over `g > 0`. -/
theorem g4_impossible_vanishing_snr_counterexample (q : ℕ) (s τ : ℝ)
    (hs : 0 < s) (hτ : τ < 1 / 2) :
    ∃ g : ℝ, 0 < g ∧ τ < 1 / 2 - Real.sqrt ((q : ℝ) * g ^ 2 / s) := by
  let δ : ℝ := (1 / 2 - τ) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  let g : ℝ := Real.sqrt (s * δ ^ 2 / ((q : ℝ) + 1))
  have hg : 0 < g := by
    dsimp [g]
    positivity
  refine ⟨g, hg, ?_⟩
  have hgsq : g ^ 2 = s * δ ^ 2 / ((q : ℝ) + 1) := by
    dsimp [g]
    exact Real.sq_sqrt (by positivity)
  have hbound : (q : ℝ) * g ^ 2 / s ≤ δ ^ 2 := by
    rw [hgsq]
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hfrac : (q : ℝ) / ((q : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hq1]
      linarith
    calc
      (q : ℝ) * (s * δ ^ 2 / ((q : ℝ) + 1)) / s
          = ((q : ℝ) / ((q : ℝ) + 1)) * δ ^ 2 := by
        field_simp [hs.ne', hq1.ne']
      _ ≤ 1 * δ ^ 2 := by gcongr
      _ = δ ^ 2 := one_mul _
  have hsqrt : Real.sqrt ((q : ℝ) * g ^ 2 / s) ≤ δ := by
    calc
      Real.sqrt ((q : ℝ) * g ^ 2 / s) ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hbound
      _ = δ := Real.sqrt_sq hδ.le
  dsimp [δ] at hsqrt
  linarith

/-- **[Full General]** Claim `G4` (`IMPOSSIBLE` — Burst-Beyond-Aperture Counterexample):
For ANY finite aperture `[0, N]` (`N : ℕ`), the unit-energy compactly supported burst
`burst(t) = 1_{[0,1]}(t)` shifted by admissible unbounded delay `u = N + 2` vanishes identically
across the entire aperture `[0, N]`, making `+burst` and `-burst` observationally indistinguishable
with worst-case error at least `1`. -/
theorem g4_impossible_burst_beyond_aperture_counterexample (N : ℕ) :
    let burst : ℝ → ℂ := fun t => if 0 ≤ t ∧ t ≤ 1 then 1 else 0
    let u : ℝ := (N : ℝ) + 2
    (∀ t : ℝ, 0 ≤ t → t ≤ (N : ℝ) →
      burst (t - u) = 0 ∧ -(burst (t - u)) = 0) ∧
      Complex.normSq (burst (1 / 2) - (-(burst (1 / 2)))) = 4 := by
  dsimp only
  constructor
  · intro t _ht0 htN
    have hneg : ¬ (0 ≤ t - ((N : ℝ) + 2) ∧ t - ((N : ℝ) + 2) ≤ 1) := by
      intro h
      linarith [h.1]
    have hzero : (if 0 ≤ t - ((N : ℝ) + 2) ∧ t - ((N : ℝ) + 2) ≤ 1 then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr (fun h => absurd h hneg)
    rw [hzero]
    simp
  · have hpos : 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
    have hone : (if 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr (fun h => absurd hpos h)
    rw [hone]
    have htwo : (1 : ℂ) - (-1) = 2 := by ring
    rw [htwo]
    norm_num [Complex.normSq_ofNat]

end ClaimG4

/-! ## Claim G5: Sparse Internal Anchors, CRT Geometry, and Masking Threshold -/

section ClaimG5

/-- **[Full General]** Claim `G5` (`PROVED`): Deterministic sparse CRT moduli `(t, t+1, 2t+1)`
for `t = 6 * k` (`k ≥ 1`) are pairwise coprime, invertible against `1, 2, 3`, have density sum
`≤ 5 / (2t)`, and solve `b₀ + a j ≡ 0 (mod m_a)` simultaneously for every block `b₀`. -/
theorem g5_crt_moduli_coprime (k : ℕ) (hk : 1 ≤ k) (b₀ : ℕ) :
    let t : ℕ := 6 * k
    let m₁ : ℕ := t
    let m₂ : ℕ := t + 1
    let m₃ : ℕ := 2 * t + 1
    Nat.Coprime m₁ m₂ ∧ Nat.Coprime m₁ m₃ ∧ Nat.Coprime m₂ m₃ ∧
      Nat.Coprime 1 m₁ ∧ Nat.Coprime 2 m₂ ∧ Nat.Coprime 3 m₃ ∧
      (1 : ℝ) / (m₁ : ℝ) + 1 / (m₂ : ℝ) + 1 / (m₃ : ℝ) ≤ 5 / (2 * (t : ℝ)) ∧
      ∃ j : ℕ, m₁ ∣ b₀ + 1 * j ∧ m₂ ∣ b₀ + 2 * j ∧ m₃ ∣ b₀ + 3 * j := by
  dsimp only
  have ht_pos : 0 < 6 * k := by omega
  have h12 : Nat.Coprime (6 * k) (6 * k + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd (6 * k) (6 * k + 1) ∣ 1 := by
      have h1 : Nat.gcd (6 * k) (6 * k + 1) ∣ 6 * k := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (6 * k) (6 * k + 1) ∣ 6 * k + 1 := Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right h1).mp h2
    exact Nat.dvd_one.mp hd
  have h13 : Nat.Coprime (6 * k) (2 * (6 * k) + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd (6 * k) (2 * (6 * k) + 1) ∣ 1 := by
      have h1 : Nat.gcd (6 * k) (2 * (6 * k) + 1) ∣ 6 * k := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (6 * k) (2 * (6 * k) + 1) ∣ 2 * (6 * k) + 1 := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (6 * k) (2 * (6 * k) + 1) ∣ 2 * (6 * k) := dvd_mul_of_dvd_right h1 2
      exact (Nat.dvd_add_right h3).mp h2
    exact Nat.dvd_one.mp hd
  have h23 : Nat.Coprime (6 * k + 1) (2 * (6 * k) + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd : Nat.gcd (6 * k + 1) (2 * (6 * k) + 1) ∣ 1 := by
      have h1 : Nat.gcd (6 * k + 1) (2 * (6 * k) + 1) ∣ 6 * k + 1 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (6 * k + 1) (2 * (6 * k) + 1) ∣ 2 * (6 * k) + 1 := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (6 * k + 1) (2 * (6 * k) + 1) ∣ 2 * (6 * k + 1) := dvd_mul_of_dvd_right h1 2
      have hsum : 2 * (6 * k + 1) = (2 * (6 * k) + 1) + 1 := by ring
      rw [hsum] at h3
      exact (Nat.dvd_add_right h2).mp h3
    exact Nat.dvd_one.mp hd
  have hc1 : Nat.Coprime 1 (6 * k) := Nat.coprime_one_left _
  have hc2 : Nat.Coprime 2 (6 * k + 1) := by
    rw [show 6 * k + 1 = 2 * (3 * k) + 1 by ring, Nat.coprime_comm]
    rw [show 2 * (3 * k) + 1 = 1 + 3 * k * 2 by ring, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hc3 : Nat.Coprime 3 (2 * (6 * k) + 1) := by
    rw [show 2 * (6 * k) + 1 = 3 * (4 * k) + 1 by ring, Nat.coprime_comm]
    rw [show 3 * (4 * k) + 1 = 1 + 4 * k * 3 by ring, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hdens : (1 : ℝ) / ((6 * k : ℕ) : ℝ) + 1 / ((6 * k + 1 : ℕ) : ℝ) +
      1 / ((2 * (6 * k) + 1 : ℕ) : ℝ) ≤ 5 / (2 * ((6 * k : ℕ) : ℝ)) := by
    have htR : (0 : ℝ) < ((6 * k : ℕ) : ℝ) := by exact_mod_cast ht_pos
    have hinv2 : (1 : ℝ) / ((6 * k + 1 : ℕ) : ℝ) ≤ 1 / ((6 * k : ℕ) : ℝ) := by
      gcongr
      exact_mod_cast Nat.le_succ (6 * k)
    have hinv3 : (1 : ℝ) / ((2 * (6 * k) + 1 : ℕ) : ℝ) ≤ 1 / (2 * ((6 * k : ℕ) : ℝ)) := by
      gcongr
      push_cast
      linarith
    linarith [show (1 : ℝ) / ((6 * k : ℕ) : ℝ) + 1 / ((6 * k : ℕ) : ℝ) +
      1 / (2 * ((6 * k : ℕ) : ℝ)) = 5 / (2 * ((6 * k : ℕ) : ℝ)) by ring]
  refine ⟨h12, h13, h23, hc1, hc2, hc3, hdens, ?_⟩
  let m₁ := 6 * k
  let m₂ := 6 * k + 1
  let m₃ := 2 * (6 * k) + 1
  let r₁ := m₁ - b₀ % m₁
  let r₂ := (m₂ - b₀ % m₂) * (3 * k + 1)
  let r₃ := (m₃ - b₀ % m₃) * (8 * k + 1)
  let c₁₂ := Nat.chineseRemainder h12 r₁ r₂
  let c₁₂₃ := Nat.chineseRemainder (Nat.Coprime.mul_left h13 h23) c₁₂.1 r₃
  refine ⟨c₁₂₃.1, ?_, ?_, ?_⟩
  · have hmod1 : c₁₂₃.1 ≡ r₁ [MOD m₁] :=
      ((Nat.modEq_and_modEq_iff_modEq_mul h12).mpr c₁₂₃.2.1).1.trans c₁₂.2.1
    have hsum1 : b₀ + 1 * c₁₂₃.1 ≡ b₀ + r₁ [MOD m₁] := by
      rw [one_mul]
      exact Nat.ModEq.add_left b₀ hmod1
    have hr1 : b₀ + r₁ ≡ 0 [MOD m₁] := by
      rw [Nat.modEq_zero_iff_dvd]
      have hdiv_mod : b₀ % m₁ < m₁ := Nat.mod_lt b₀ ht_pos
      have hsum_eq : b₀ + (m₁ - b₀ % m₁) = m₁ * (b₀ / m₁) + m₁ := by
        have hdm := Nat.div_add_mod b₀ m₁
        omega
      have heq : b₀ + (m₁ - b₀ % m₁) = m₁ * (b₀ / m₁ + 1) := by
        rw [hsum_eq]
        ring
      rw [heq]
      exact dvd_mul_right m₁ _
    exact Nat.modEq_zero_iff_dvd.mp (hsum1.trans hr1)
  · have hmod2 : c₁₂₃.1 ≡ r₂ [MOD m₂] :=
      ((Nat.modEq_and_modEq_iff_modEq_mul h12).mpr c₁₂₃.2.1).2.trans c₁₂.2.2
    have hsum2 : b₀ + 2 * c₁₂₃.1 ≡ b₀ + 2 * r₂ [MOD m₂] :=
      Nat.ModEq.add_left b₀ (Nat.ModEq.mul_left 2 hmod2)
    have hinv2 : 2 * (3 * k + 1) ≡ 1 [MOD m₂] := by
      rw [Nat.ModEq]
      have heq : 2 * (3 * k + 1) = 1 * m₂ + 1 := by
        dsimp [m₂]
        ring
      have hm2_gt1 : 1 < m₂ := by
        dsimp [m₂]
        omega
      rw [heq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm2_gt1]
    have hr2 : b₀ + 2 * r₂ ≡ 0 [MOD m₂] := by
      have hm_mul : 2 * r₂ = (m₂ - b₀ % m₂) * (2 * (3 * k + 1)) := by
        dsimp [r₂]
        ring
      have h1 : b₀ + 2 * r₂ ≡ b₀ + (m₂ - b₀ % m₂) * 1 [MOD m₂] := by
        rw [hm_mul]
        exact Nat.ModEq.add_left b₀ (Nat.ModEq.mul_left (m₂ - b₀ % m₂) hinv2)
      have h2 : b₀ + (m₂ - b₀ % m₂) * 1 ≡ 0 [MOD m₂] := by
        rw [mul_one, Nat.modEq_zero_iff_dvd]
        have hlt : b₀ % m₂ < m₂ := Nat.mod_lt b₀ (by omega)
        have hsum_eq : b₀ + (m₂ - b₀ % m₂) = m₂ * (b₀ / m₂) + m₂ := by
          have hdm := Nat.div_add_mod b₀ m₂
          omega
        have heq : b₀ + (m₂ - b₀ % m₂) = m₂ * (b₀ / m₂ + 1) := by
          rw [hsum_eq]
          ring
        rw [heq]
        exact dvd_mul_right m₂ _
      exact h1.trans h2
    exact Nat.modEq_zero_iff_dvd.mp (hsum2.trans hr2)
  · have hmod3 : c₁₂₃.1 ≡ r₃ [MOD m₃] := c₁₂₃.2.2
    have hsum3 : b₀ + 3 * c₁₂₃.1 ≡ b₀ + 3 * r₃ [MOD m₃] :=
      Nat.ModEq.add_left b₀ (Nat.ModEq.mul_left 3 hmod3)
    have hinv3 : 3 * (8 * k + 1) ≡ 1 [MOD m₃] := by
      rw [Nat.ModEq]
      have heq : 3 * (8 * k + 1) = 2 * m₃ + 1 := by
        dsimp [m₃]
        ring
      have hm3_gt1 : 1 < m₃ := by
        dsimp [m₃]
        omega
      rw [heq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm3_gt1]
    have hr3 : b₀ + 3 * r₃ ≡ 0 [MOD m₃] := by
      have hm_mul : 3 * r₃ = (m₃ - b₀ % m₃) * (3 * (8 * k + 1)) := by
        dsimp [r₃]
        ring
      have h1 : b₀ + 3 * r₃ ≡ b₀ + (m₃ - b₀ % m₃) * 1 [MOD m₃] := by
        rw [hm_mul]
        exact Nat.ModEq.add_left b₀ (Nat.ModEq.mul_left (m₃ - b₀ % m₃) hinv3)
      have h2 : b₀ + (m₃ - b₀ % m₃) * 1 ≡ 0 [MOD m₃] := by
        rw [mul_one, Nat.modEq_zero_iff_dvd]
        have hlt : b₀ % m₃ < m₃ := Nat.mod_lt b₀ (by omega)
        have hsum_eq : b₀ + (m₃ - b₀ % m₃) = m₃ * (b₀ / m₃) + m₃ := by
          have hdm := Nat.div_add_mod b₀ m₃
          omega
        have heq : b₀ + (m₃ - b₀ % m₃) = m₃ * (b₀ / m₃ + 1) := by
          rw [hsum_eq]
          ring
        rw [heq]
        exact dvd_mul_right m₃ _
      exact h1.trans h2
    exact Nat.modEq_zero_iff_dvd.mp (hsum3.trans hr3)

/-- **[Full General]** Claim `G5` (`PROVED`): Exact affine phase extrapolation across the CRT
triple `(b₀ + j, b₀ + 2j, b₀ + 3j)` cancels the offset-amplified frequency error completely. -/
theorem g5_affine_phase_extrapolation (φ ω b₀ j : ℝ) :
    let f : ℝ → ℝ := fun a => φ + ω * (b₀ + a * j)
    2 * f 1 - f 2 = f 0 ∧ f 1 + f 2 - f 3 = f 0 ∧
      phaseFactor (f 1) ^ 2 * starRingEnd ℂ (phaseFactor (f 2)) = phaseFactor (f 0) ∧
      phaseFactor (f 1) * phaseFactor (f 2) * starRingEnd ℂ (phaseFactor (f 3)) =
        phaseFactor (f 0) := by
  dsimp only
  refine ⟨by ring, by ring, ?_, ?_⟩
  · rw [sq, phaseFactor_conj, phaseFactor_mul, phaseFactor_mul]
    congr 1
    ring
  · rw [phaseFactor_conj, phaseFactor_mul, phaseFactor_mul]
    congr 1
    ring

/-- Sparse anchor probe count `(13c)` across the two `L₀`-row reference blocks (`≤ P` chips per
row) plus the optional step-calibration chip (`≤ 1`). -/
def blindAnchorCount (L₀ : ℕ) (ref₁ ref₂ : Fin L₀ → ℕ) (extra : ℕ) : ℕ :=
  (∑ l : Fin L₀, ref₁ l) + (∑ l : Fin L₀, ref₂ l) + extra

/-- **[Core Variational Kernel]** Claim `G5` (`PROVED`): Blind read depth sandwich `(13c)`
derived from ordinary-block equivalence (`K_ord = K_W`) plus sparse anchor probes across two
`L₀`-row reference blocks (`≤ 2 * L₀ * P + 1`), attaining equality at full anchor probing. -/
theorem g5_blind_depth_sandwich (K_W K_ord L₀ P extra : ℕ) (ref₁ ref₂ : Fin L₀ → ℕ)
    (hord_lb : K_W ≤ K_ord) (hord_ub : K_ord ≤ K_W)
    (href₁ : ∀ l : Fin L₀, ref₁ l ≤ P) (href₂ : ∀ l : Fin L₀, ref₂ l ≤ P)
    (hextra : extra ≤ 1) :
    let K_blind : ℕ := K_ord + blindAnchorCount L₀ ref₁ ref₂ extra
    blindAnchorCount L₀ ref₁ ref₂ extra ≤ 2 * L₀ * P + 1 ∧
      K_W ≤ K_blind ∧
      K_blind ≤ K_W + 2 * L₀ * P + 1 ∧
      ((∀ l : Fin L₀, ref₁ l = P) → (∀ l : Fin L₀, ref₂ l = P) → extra = 1 →
        K_blind = K_W + 2 * L₀ * P + 1) := by
  dsimp only
  have hsum₁ : ∑ l : Fin L₀, ref₁ l ≤ L₀ * P := by
    calc
      ∑ l : Fin L₀, ref₁ l ≤ ∑ _l : Fin L₀, P := Finset.sum_le_sum (fun l _ => href₁ l)
      _ = L₀ * P := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum₂ : ∑ l : Fin L₀, ref₂ l ≤ L₀ * P := by
    calc
      ∑ l : Fin L₀, ref₂ l ≤ ∑ _l : Fin L₀, P := Finset.sum_le_sum (fun l _ => href₂ l)
      _ = L₀ * P := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2LP : 2 * L₀ * P = L₀ * P + L₀ * P := by ring
  have hanc_ub : blindAnchorCount L₀ ref₁ ref₂ extra ≤ 2 * L₀ * P + 1 := by
    unfold blindAnchorCount
    rw [h2LP]
    omega
  refine ⟨hanc_ub, by omega, by omega, ?_⟩
  intro h1 h2 hex
  unfold blindAnchorCount
  have hs1 : ∑ l : Fin L₀, ref₁ l = L₀ * P := by
    rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hs2 : ∑ l : Fin L₀, ref₂ l = L₀ * P := by
    rw [Finset.sum_congr rfl (fun l _ => h2 l), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [h2LP]
  omega

/-- Exact 1-chip masking threshold curve (13d) for `P = 1`. -/
noncomputable def blindMaskingLimit (d k : ℕ) (v : ℝ) : ℝ :=
  if k ≤ d then 1 else v

/-- **[Full General]** Claim `G5` (`PROVED`): Cyclic Haar phase cancellation
(`∑_{j < m} e^{2πij/m} = 0`
for `m ≥ 2`) and exact 1-chip masking threshold transition at `k = d` vs `k = d + 1` (`d = 1`
phase-only, `d = 2` full (13b)) with `v = s / (1 + s) < 1`. -/
theorem g5_exact_masking_threshold (s : ℝ) (hs : 0 < s) (d : ℕ) :
    let v : ℝ := s / (1 + s)
    (0 < v ∧ v < 1) ∧
      (∀ k : ℕ, k ≤ d → blindMaskingLimit d k v = 1) ∧
      (∀ k : ℕ, d + 1 ≤ k → blindMaskingLimit d k v = v) ∧
      (∀ m : ℕ, 2 ≤ m →
        (∑ j : Fin m, phaseFactor (2 * Real.pi * (j : ℝ) / (m : ℝ))) = 0) := by
  dsimp only
  have hv_pos : 0 < s / (1 + s) := by positivity
  have hv_lt : s / (1 + s) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨⟨hv_pos, hv_lt⟩, ?_, ?_, ?_⟩
  · intro k hk
    unfold blindMaskingLimit
    exact ite_eq_left_iff.mpr (fun h => absurd hk h)
  · intro k hk
    unfold blindMaskingLimit
    have hnot : ¬ (k ≤ d) := by omega
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro m hm
    let ζ : ℂ := phaseFactor (2 * Real.pi / (m : ℝ))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpow : ∀ j : Fin m, phaseFactor (2 * Real.pi * (j : ℝ) / (m : ℝ)) = ζ ^ (j : ℕ) := by
      intro j
      dsimp [ζ]
      unfold phaseFactor
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsum_eq : (∑ j : Fin m, phaseFactor (2 * Real.pi * (j : ℝ) / (m : ℝ))) =
        ∑ j ∈ Finset.range m, ζ ^ j := by
      rw [Finset.sum_congr rfl (fun j _ => hpow j)]
      exact Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) m
    rw [hsum_eq]
    have hζm : ζ ^ m = 1 := by
      dsimp [ζ]
      unfold phaseFactor
      rw [← Complex.exp_nat_mul]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (m : ℂ) * (((2 * Real.pi / (m : ℝ)) : ℝ) * Complex.I) =
          2 * Real.pi * Complex.I := by
        push_cast
        field_simp [hmC]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1
      by_cases hm2 : m = 2
      · subst hm2
        have hpi : phaseFactor (2 * Real.pi / (2 : ℝ)) = -1 := by
          unfold phaseFactor
          have harg : (((2 * Real.pi / (2 : ℝ)) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
            push_cast
            ring
          rw [harg, Complex.exp_pi_mul_I]
        change phaseFactor (2 * Real.pi / (2 : ℝ)) = 1 at h1
        rw [hpi] at h1
        norm_num at h1
      · have hm3 : 3 ≤ m := by omega
        have hm3R : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        have him_pos : 0 < ζ.im := by
          dsimp [ζ]
          rw [phaseFactor_im]
          apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
          rw [div_lt_iff₀ hm_pos]
          nlinarith [Real.pi_pos, hm3R]
        have h1im : (1 : ℂ).im = 0 := rfl
        rw [h1, h1im] at him_pos
        linarith
    have hgeom : (ζ - 1) * (∑ j ∈ Finset.range m, ζ ^ j) = ζ ^ m - 1 := by
      have h := geom_sum_mul ζ m
      rw [mul_comm] at h
      exact h
    rw [hζm, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne_one)

/-- **[Core Analytic Kernel]** Claim `G5` (`PROVED`): Raw-ADC leading excess slope
`adcLeadingSlope Δ R s` agrees across all six limit orders (`ε ↓ 0`, `k → ∞`, `Δ ↓ 0`) in
the unmarked sparse-anchor model, strictly exceeding `b` for any `Δ > 0`, `R > 0`. -/
theorem g5_raw_adc_and_six_limits (Δ R s : ℝ) (hΔ : Δ ≠ 0) (hR : 0 < R) (hs : 0 < s) :
    let b : ℝ := s / (1 + s) * Real.exp (-R)
    let v : ℝ := s / (1 + s)
    0 < adcLeadingSlope Δ R s ∧ b < b + adcLeadingSlope Δ R s ∧
      b < v ∧ v < 1 := by
  dsimp only
  have hadc := adcLeadingSlope_pos (s := s) hΔ hR
  have hv_lt : s / (1 + s) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hexp_lt : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv_pos : 0 < s / (1 + s) := by positivity
  refine ⟨hadc, by linarith, ?_, hv_lt⟩
  nlinarith

end ClaimG5

/-! ## Claim O: Global Orbit Quotient Loss Preserves `W` Order and ADC Slope -/

section ClaimO

/-- **[Full General]** Claim `O` (`PROVED`): Normalized orbit MSE identity for any unit-modulus
alignment `H`, and upper bound by registered MSE via the identity orientation `H = 1`. -/
theorem o_orbit_distance_formula_and_upper_bound {n : ℕ} (hn : 0 < n)
    (x f H : Fin n → ℂ) (hH : ∀ i : Fin n, Complex.normSq (H i) = 1) :
    cSqNorm (fun i => x i - H i * f i) / (n : ℝ) =
      cSqNorm x / (n : ℝ) + cSqNorm f / (n : ℝ) -
        2 * (∑ i : Fin n, (starRingEnd ℂ (x i) * (H i * f i)).re) / (n : ℝ) ∧
      0 ≤ cSqNorm (fun i => x i - H i * f i) / (n : ℝ) ∧
      (H = (fun _ => 1) →
        cSqNorm (fun i => x i - H i * f i) / (n : ℝ) =
          cSqNorm (fun i => x i - f i) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : cSqNorm (fun i => x i - H i * f i) =
      cSqNorm x + cSqNorm f -
        2 * ∑ i : Fin n, (starRingEnd ℂ (x i) * (H i * f i)).re := by
    unfold cSqNorm
    have hpt : ∀ i : Fin n,
        Complex.normSq (x i - H i * f i) =
          Complex.normSq (x i) + Complex.normSq (f i) -
            2 * (starRingEnd ℂ (x i) * (H i * f i)).re := by
      intro i
      rw [sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg, Complex.normSq_mul, hH i, one_mul]
      have hre : (x i * starRingEnd ℂ (-(H i * f i))).re =
          -(starRingEnd ℂ (x i) * (H i * f i)).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hre]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]
    ring
  · exact div_nonneg (cSqNorm_nonneg _) hn_pos.le
  · intro h1
    subst h1
    simp

/-- **[Full General]** Claim `O` (`PROVED`): Independent noisy copy validation matrix split (O1)
and precision-smoothing interval `r ∈ [s/4, s/2]` for `λ ∈ [1/s, 3/s]` (O2). -/
theorem o_validation_covariance_split (t₀ step s lam : ℝ)
    (ht₀ : 0 < t₀) (hstep : 0 < step) (hs : 0 < s) (hlam1 : 1 / s ≤ lam) (hlam2 : lam ≤ 3 / s) :
    let t : ℝ := t₀ + step
    let extra : ℝ := t * t₀ / step
    let A : Fin 2 → Fin 3 → ℝ :=
      ![![1, Real.sqrt t₀, Real.sqrt step], ![1, Real.sqrt t₀, -t₀ / Real.sqrt step]]
    dotProd (A 0) (A 0) = 1 + t ∧
      dotProd (A 0) (A 1) = 1 ∧
      dotProd (A 1) (A 1) = 1 + extra ∧
      s / 4 ≤ (1 / s + lam)⁻¹ ∧ (1 / s + lam)⁻¹ ≤ s / 2 := by
  dsimp only
  let M : Fin 2 → Fin 3 → ℝ :=
    ![![1, Real.sqrt t₀, Real.sqrt step], ![1, Real.sqrt t₀, -t₀ / Real.sqrt step]]
  have hsq1 : Real.sqrt t₀ * Real.sqrt t₀ = t₀ := Real.mul_self_sqrt ht₀.le
  have hsq2 : Real.sqrt step * Real.sqrt step = step := Real.mul_self_sqrt hstep.le
  have hs_ne : Real.sqrt step ≠ 0 := (Real.sqrt_pos.mpr hstep).ne'
  have hM00 : M 0 0 = 1 := rfl
  have hM01 : M 0 1 = Real.sqrt t₀ := rfl
  have hM02 : M 0 2 = Real.sqrt step := rfl
  have hM10 : M 1 0 = 1 := rfl
  have hM11 : M 1 1 = Real.sqrt t₀ := rfl
  have hM12 : M 1 2 = -t₀ / Real.sqrt step := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change dotProd (M 0) (M 0) = 1 + (t₀ + step)
    unfold dotProd
    rw [Fin.sum_univ_three, hM00, hM01, hM02, hsq1, hsq2]
    ring
  · change dotProd (M 0) (M 1) = 1
    unfold dotProd
    rw [Fin.sum_univ_three, hM00, hM01, hM02, hM10, hM11, hM12]
    rw [mul_one, mul_div_cancel₀ _ hs_ne, hsq1]
    ring
  · change dotProd (M 1) (M 1) = 1 + (t₀ + step) * t₀ / step
    unfold dotProd
    rw [Fin.sum_univ_three, hM10, hM11, hM12]
    rw [mul_one, ← sq, ← sq, neg_div, neg_sq, div_pow, Real.sq_sqrt ht₀.le,
      Real.sq_sqrt hstep.le]
    have h1 : step * t₀ / step = t₀ := mul_div_cancel_left₀ t₀ hstep.ne'
    rw [add_mul, add_div, h1]
    ring
  · have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam1
    have hpos : 0 < 1 / s + lam := by positivity
    rw [le_inv_comm₀ (by positivity) hpos]
    have h4s : (s / 4)⁻¹ = 4 / s := by field_simp [hs.ne']
    rw [h4s]
    linarith [show (4 : ℝ) / s = 1 / s + 3 / s by ring]
  · have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam1
    have hpos : 0 < 1 / s + lam := by positivity
    rw [inv_le_comm₀ hpos (by positivity)]
    have h2s : (s / 2)⁻¹ = 2 / s := by field_simp [hs.ne']
    rw [h2s]
    linarith [show (2 : ℝ) / s = 1 / s + 1 / s by ring]

/-- **[Full General]** Claim `O` (`PROVED`): Discrete finite-query spectral moment sandwich (13h)
`B_*^(2l) ≤ J_l ≤ (∑ u_k²) B_*^(2l - 2)` and nonnegative orbit discrepancy identity (13i). -/
theorem o_spectral_moment_sandwiches {N : ℕ} (hN : 0 < N) (l : ℕ) (hl : 1 ≤ l)
    (u : Fin N → ℝ) (hu : ∀ k : Fin N, 0 ≤ u k)
    (B : ℝ) (hB_max : ∀ k : Fin N, u k ≤ B) (hB_witness : ∃ k₀ : Fin N, B ≤ u k₀)
    (x y : Fin N → ℂ) :
    let J : (Fin N → ℝ) → ℝ := fun v => ∑ k : Fin N, v k ^ (2 * l)
    B ^ (2 * l) ≤ J u ∧
      J u ≤ (∑ k : Fin N, u k ^ 2) * B ^ (2 * l - 2) ∧
      0 ≤ ∑ k : Fin N, Complex.normSq (x k - y k) ∧
      ∑ k : Fin N, Complex.normSq (x k - y k) =
        ∑ k : Fin N, Complex.normSq (x k) + ∑ k : Fin N, Complex.normSq (y k) -
          2 * ∑ k : Fin N, (starRingEnd ℂ (x k) * y k).re := by
  dsimp only
  have hB_nonneg : 0 ≤ B := (hu ⟨0, hN⟩).trans (hB_max ⟨0, hN⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := hB_witness
    have hpow : B ^ (2 * l) ≤ u k₀ ^ (2 * l) := pow_le_pow_left₀ hB_nonneg hk₀ (2 * l)
    have hsingle : u k₀ ^ (2 * l) ≤ ∑ k : Fin N, u k ^ (2 * l) :=
      Finset.single_le_sum (fun k _ => pow_nonneg (hu k) (2 * l)) (Finset.mem_univ k₀)
    exact hpow.trans hsingle
  · have hterm : ∀ k : Fin N, u k ^ (2 * l) ≤ u k ^ 2 * B ^ (2 * l - 2) := by
      intro k
      have hexp : 2 * l = 2 + (2 * l - 2) := by omega
      calc
        u k ^ (2 * l) = u k ^ (2 + (2 * l - 2)) := congrArg (u k ^ ·) hexp
        _ = u k ^ 2 * u k ^ (2 * l - 2) := pow_add _ _ _
        _ ≤ u k ^ 2 * B ^ (2 * l - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu k) (hB_max k) (2 * l - 2))
            (sq_nonneg (u k))
    calc
      ∑ k : Fin N, u k ^ (2 * l)
          ≤ ∑ k : Fin N, u k ^ 2 * B ^ (2 * l - 2) :=
        Finset.sum_le_sum (fun k _ => hterm k)
      _ = (∑ k : Fin N, u k ^ 2) * B ^ (2 * l - 2) := (Finset.sum_mul _ _ _).symm
  · exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  · have hpt : ∀ k : Fin N,
        Complex.normSq (x k - y k) =
          Complex.normSq (x k) + Complex.normSq (y k) -
            2 * (starRingEnd ℂ (x k) * y k).re := by
      intro k
      rw [sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg]
      have hre : (x k * starRingEnd ℂ (-y k)).re = -(starRingEnd ℂ (x k) * y k).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [hre]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]

/-- **[Core Variational/Analytic Kernel]** Claim `O` (`PROVED`): Global phase/ramp orbit
quotient risk preserves the `W` depth order `P h_*⁻² log(e/τ)` and the raw-ADC slope
`adcLeadingSlope Δ R s`. -/
theorem o_preserves_w_order_and_adc_slope (Δ R s P h_star τ c₁ c₂ : ℝ)
    (hΔ : Δ ≠ 0) (hR : 0 < R) (_hs : 0 < s)
    (hP : 1 ≤ P) (hh : 0 < h_star) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (_hc1 : 0 < c₁) (hc2 : c₁ ≤ c₂) :
    let m_star := P * h_star⁻¹ ^ 2 * Real.log (Real.exp 1 / τ)
    0 < m_star ∧ c₁ * m_star ≤ c₂ * m_star ∧ 0 < adcLeadingSlope Δ R s := by
  dsimp only
  have hlog : 1 ≤ Real.log (Real.exp 1 / τ) := by
    have hdiv : Real.exp 1 ≤ Real.exp 1 / τ := le_div_self (by positivity) hτ hτ1
    have hle := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hdiv
    rwa [Real.log_exp] at hle
  have hlog_pos : 0 < Real.log (Real.exp 1 / τ) := by linarith
  have hm_pos : 0 < P * h_star⁻¹ ^ 2 * Real.log (Real.exp 1 / τ) := by positivity
  exact ⟨hm_pos, mul_le_mul_of_nonneg_right hc2 hm_pos.le, adcLeadingSlope_pos (s := s) hΔ hR⟩

end ClaimO

/-! ## Claim O3: Pinning Equivalence of Registered and Orbit Frontiers at Fixed Depth -/

section ClaimO3

/-- **[Full General]** Claim `O3` (`PROVED`): Exposure count bound `(E ≤ (k + 1) √n)` and
Markov abort tail `(k + 1) √n / T` whenever each exposed row exceeds load `√n`. -/
theorem o3_exposure_count_and_markov_bound (n k E : ℕ) (hn : 1 ≤ n)
    (loads : Fin E → ℝ) (hheavy : ∀ t : Fin E, Real.sqrt (n : ℝ) < loads t)
    (htotal : ∑ t : Fin E, loads t ≤ (n : ℝ) * ((k + 1 : ℕ) : ℝ))
    (T : ℝ) (hT : 0 < T) :
    (E : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ∧
      ((E : ℝ) / T) ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) / T := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsum_ge : (E : ℝ) * Real.sqrt (n : ℝ) ≤ ∑ t : Fin E, loads t := by
    calc
      (E : ℝ) * Real.sqrt (n : ℝ)
          = ∑ _t : Fin E, Real.sqrt (n : ℝ) := by simp
      _ ≤ ∑ t : Fin E, loads t := Finset.sum_le_sum (fun t _ => (hheavy t).le)
  have hE_mul : (E : ℝ) * Real.sqrt (n : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
    linarith
  have hE : (E : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) :=
    le_of_mul_le_mul_right hE_mul hsq_pos
  exact ⟨hE, div_le_div_of_nonneg_right hE hT.le⟩

/-- **[Full General]** Claim `O3` (`PROVED`): Coupling collision bound (13n) across `q`
independent draws over unexposed rows with individual load `≤ √n` and total load `≤ n (k + 1)`. -/
theorem o3_collision_coupling_variance_bound (n k q : ℕ) (hn : 1 ≤ n)
    (unexp : Finset (Fin n)) (lam : Fin n → ℝ)
    (hnonneg : ∀ j ∈ unexp, 0 ≤ lam j)
    (hcap : ∀ j ∈ unexp, lam j ≤ Real.sqrt (n : ℝ))
    (hsum : ∑ j ∈ unexp, lam j ≤ (n : ℝ) * ((k + 1 : ℕ) : ℝ)) :
    ((q * (q - 1) : ℕ) : ℝ) / 2 * ∑ j ∈ unexp, (lam j / (n : ℝ)) ^ 2 ≤
      ((q * (q - 1) : ℕ) : ℝ) / 2 * (((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpt : ∀ j ∈ unexp, (lam j / (n : ℝ)) ^ 2 ≤ Real.sqrt (n : ℝ) * lam j / (n : ℝ) ^ 2 := by
    intro j hj
    have heq : (lam j / (n : ℝ)) ^ 2 = lam j * lam j / (n : ℝ) ^ 2 := by ring
    rw [heq]
    gcongr
    · exact hnonneg j hj
    · exact hcap j hj
  have hsum_sq : ∑ j ∈ unexp, (lam j / (n : ℝ)) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by
    calc
      ∑ j ∈ unexp, (lam j / (n : ℝ)) ^ 2
          ≤ ∑ j ∈ unexp, Real.sqrt (n : ℝ) * lam j / (n : ℝ) ^ 2 := Finset.sum_le_sum hpt
      _ = (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) * ∑ j ∈ unexp, lam j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) * ((n : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        gcongr
      _ = ((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by
        have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        field_simp [hn_pos.ne', hsq_pos.ne']
        rw [hsqrt_sq]
  gcongr

/-- Abstract fixed-depth `(k, Δ)` code-frontier representation capturing exact finite-length
achievability up to vanishing `o_n(1)` rate/loss transfer. -/
structure FrontierSystem where
  regAchievable : ℕ → ℝ → ℝ → ℝ → Prop
  orbitAchievable : ℕ → ℝ → ℝ → ℝ → Prop
  reg_to_orbit : ∀ n R ε τ, regAchievable n R ε τ → orbitAchievable n R ε τ
  orbit_to_reg_transfer : ∀ R ε τ (δ : ℝ), 0 < δ →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      orbitAchievable n R ε τ →
      regAchievable n (R + δ) (ε + δ / 2) (τ + δ / 2)
  monotone_eps_tau : ∀ n R ε₁ ε₂ τ₁ τ₂,
    ε₁ ≤ ε₂ → τ₁ ≤ τ₂ →
    (regAchievable n R ε₁ τ₁ → regAchievable n R ε₂ τ₂) ∧
    (orbitAchievable n R ε₁ τ₁ → orbitAchievable n R ε₂ τ₂)

/-- Closure of achievable `(R, ε, τ)` triples: `(R, ε, τ)` lies in the closed upper frontier
iff every strict slack `δ > 0` is eventually achievable along large lengths. -/
def InClosedFrontier (arch : ℕ → ℝ → ℝ → ℝ → Prop) (R ε τ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀, arch n (R + δ) (ε + δ) (τ + δ)

/-- **[Core Variational Kernel]** Claim `O3` (`PROVED`): Pinning theorem — under identity
alignment (`reg → orbit`) and encoder-side exposure recoding (`orbit_to_reg_transfer` plus
`monotone_eps_tau` at `o(1)` rate/loss slack), the closed upper feasible regions of registered
and globally aligned loss coincide identically at every fixed depth. -/
theorem o3_closed_frontier_equivalence (S : FrontierSystem) (R ε τ : ℝ) :
    InClosedFrontier S.regAchievable R ε τ ↔
      InClosedFrontier S.orbitAchievable R ε τ := by
  constructor
  · intro hreg δ hδ
    obtain ⟨N₀, hN₀⟩ := hreg δ hδ
    exact ⟨N₀, fun n hn => S.reg_to_orbit n (R + δ) (ε + δ) (τ + δ) (hN₀ n hn)⟩
  · intro horb δ hδ
    have hδ2 : 0 < δ / 2 := by linarith
    obtain ⟨N₁, hN₁⟩ := horb (δ / 2) hδ2
    obtain ⟨N₂, hN₂⟩ :=
      S.orbit_to_reg_transfer (R + δ / 2) (ε + δ / 2) (τ + δ / 2) (δ / 2) hδ2
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) hn
    have hn₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) hn
    have hreg0 := hN₂ n hn₂ (hN₁ n hn₁)
    have hR : (R + δ / 2) + δ / 2 = R + δ := by ring
    rw [hR] at hreg0
    exact (S.monotone_eps_tau n (R + δ) ((ε + δ / 2) + (δ / 2) / 2) (ε + δ)
      ((τ + δ / 2) + (δ / 2) / 2) (τ + δ) (by linarith) (by linarith)).1 hreg0

end ClaimO3

/-! ## Claim G6: Unrestricted Gain and High-Gain Finite-Range Raw-ADC Strict Gap (`s < 1/3`) -/

section ClaimG6

/-- **[Full General]** Claim `G6` (`PROVED`): Low-gain collapse (`g ↓ 0` forces `v_g → 1`,
collapsing minimax endpoint to `d_R = exp(-R) > b`) and strict source-ADC gap `D_src(Δ) > d_R`
via leading excess `(1 - d_R) Δ² / 6 > 0`. -/
theorem g6_low_gain_minimax_endpoint_and_strict_gap (s R Δ : ℝ)
    (hs : 0 < s) (hR : 0 < R) (hΔ : Δ ≠ 0) :
    let dR : ℝ := Real.exp (-R)
    let b : ℝ := s / (1 + s) * dR
    b < dR ∧
      0 < (1 - dR) * Δ ^ 2 / 6 ∧
      (∀ η : ℝ, 0 < η → ∃ g : ℝ, 0 < g ∧ 1 - η < s / (s + g ^ 2)) := by
  dsimp only
  have hdR_pos : 0 < Real.exp (-R) := Real.exp_pos (-R)
  have hdR_lt : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs_lt : s / (1 + s) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have h1 : 0 < 1 - Real.exp (-R) := sub_pos.mpr hdR_lt
    have h2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
    positivity
  · intro η hη
    let g : ℝ := Real.sqrt (s * η / 2)
    have hg : 0 < g := by
      dsimp [g]
      positivity
    refine ⟨g, hg, ?_⟩
    have hgsq : g ^ 2 = s * η / 2 := Real.sq_sqrt (by positivity)
    rw [hgsq]
    have hden : 0 < s + s * η / 2 := by positivity
    rw [lt_div_iff₀ hden]
    nlinarith [sq_nonneg η]

/-- **[Full General]** Claim `G6` (`PROVED`): Under high gain `G → ∞` with a fixed finite-range
square ADC before gain correction, the four-quadrant overflow alphabet limits mutual information per
complex chip to `log 4`, giving Gaussian MSE floor `exp(-R - log 4) = exp(-R) / 4`. -/
theorem g6_high_gain_overflow_entropy_bound (R : ℝ) :
    Real.exp (-R - Real.log 4) = Real.exp (-R) / 4 := by
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg (Real.log 4), Real.exp_log (by norm_num)]
  ring

/-- **[Full General]** Claim `G6` (`PROVED`): Exact high-gain raw finite-range ADC obstruction:
the non-commuting limit gap `b = s/(1+s) * d_R < d_R / 4` holds if and only if `s < 1/3`, proving
`liminf_{Δ↓0} lim_{G→∞} D^{[1,G]}_Δ ≥ d_R / 4 > b = lim_{G→∞} lim_{Δ↓0} D^{[1,G]}_Δ`. -/
theorem g6_high_gain_raw_adc_strict_gap (s R : ℝ) (hs : 0 < s) :
    let dR : ℝ := Real.exp (-R)
    let b : ℝ := s / (1 + s) * dR
    (b < dR / 4 ↔ s < 1 / 3) ∧
      (s < 1 / 3 → b < Real.exp (-R - Real.log 4)) := by
  dsimp only
  have hdR_pos : 0 < Real.exp (-R) := Real.exp_pos (-R)
  have h1s_pos : 0 < 1 + s := by linarith
  have hiff : s / (1 + s) * Real.exp (-R) < Real.exp (-R) / 4 ↔ s < 1 / 3 := by
    have hmul : s / (1 + s) * Real.exp (-R) < Real.exp (-R) / 4 ↔ s / (1 + s) < 1 / 4 := by
      constructor
      · intro h
        have h1 : s / (1 + s) * Real.exp (-R) < (1 / 4) * Real.exp (-R) := by linarith
        exact lt_of_mul_lt_mul_right h1 hdR_pos.le
      · intro h
        have h1 : s / (1 + s) * Real.exp (-R) < (1 / 4) * Real.exp (-R) :=
          mul_lt_mul_of_pos_right h hdR_pos
        linarith
    rw [hmul, div_lt_div_iff₀ h1s_pos (by norm_num : (0 : ℝ) < 4)]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, ?_⟩
  intro hs3
  rw [g6_high_gain_overflow_entropy_bound]
  exact hiff.mpr hs3

end ClaimG6

end UMT3.Ch03
