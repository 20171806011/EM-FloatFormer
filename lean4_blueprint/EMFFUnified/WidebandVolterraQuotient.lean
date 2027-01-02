/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Cycle-4 Module #44: Wideband Frequency-Selective I/Q Quotients, Strictly-Monotone
Memory-Polynomial PA Invertibility, `M-069` / `M-070` Exact Obstructions & Wave-7
Jitter-PA Sample-Complexity Bridge (`EMFFUnified/WidebandVolterraQuotient.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-02 Wave 6 & 7
(`modules/GUT_02_W6_memory_pa_and_wideband_iq_quotient.md`,
`certificates/check_gut02_w6_memory_pa_wideband_iq.py`, and
`modules/GUT_02_wave7_jitter_multipath_pa_quotient.md`):

1. **Section 1 (`WidebandIQBin` — Wideband Frequency-Selective I/Q & `M-069`)**:
   - Formalizes `structure WidebandIQBin` with constructive witness `asymmetricWBWitness`
     (`κ_+ = 4/3 > 1, κ_- = 1/2 ⟹ κ_+ κ_- = 2/3 < 1`, `Thm 1`);
   - Proves exact `(P_+ + P_-)` spectral-asymmetry cancellation in even-symmetric binwise
     `S_WL^(ω)` — including pure SSB (`Thm 2`) — and exact algebraic `u`-recovery (`Thm 3`);
   - Machine-checks **`M-069`** odd-symmetric group-delay dispersion blinding (`c_mirror ≡ 0`,
     `Thm 4`) and local `2 × 2` similarity trace invariance vs. cross-frequency drift (`Thm 5`).
2. **Section 2 (`MonotoneMPPA` — Unified `W6-5`/`W6-7` Monotone MP-PA & `M-070` Volterra)**:
   - Formalizes `structure MonotoneMPPA` with unified witness `w6MonotoneMPWitness`
     (`y[n] = x[n] - (1/16) x[n]^3 + (9/16) x[n-1]^3`, `g_0' ≥ 1/4 > 0` on `[0, 2]`);
   - Proves strict monotonicity of `g_0` (`Thm 6`), exact collision at `y = 3/2` & blind
     memoryless DPD minimax floor `err ≥ 1/2, MSE ≥ 1/4` (`Thm 7`), causal `M_mem = 1`
     state-feedback uniqueness (`Thm 8`), Lipschitz error-propagation bound (`Thm 9`), and
     constant-envelope 3-tap 5th-order Diagonal MP-PA LTI collapse (`Thm 10`);
   - Machine-checks **`M-070`** cross-phase Volterra PA
     (`V_{1/2}(x)[n] = x[n] + (1/2) x[n-1]^2 x[n]*`) on `(1, 1, i, i)`: exact `9×` power swing &
     `η_env = 1/5` (`Thm 11`), plus exact Nyquist leakage `1/10` and `U(1)` equivariance (`Thm 12`).
3. **Section 3 (`PowerInnovationDetector` & Wave-7 Jitter-PA Sample-Complexity Bridge)**:
   - Proves exact `R_+ × U(1)` scale invariance of the AR-prewhitened power-innovation detector
     (`Thm 13`), strict 3-way separation margin on `w6SeparationWitness` (`Thm 14`), and exact
     monotonicity of the Bretagnolle–Huber minimax sample-complexity lower bound under coupled
     clock jitter and nonlinear PA distortion (`Thm 15`).

Strictly tagged `lean4_blueprint_decl` until compiled and `#print axioms` audited on Cloud CI.
-/

@[expose] public section

namespace EMFFUnified.WidebandVolterraQuotient

/-! ## Section 1: `WidebandIQBin` — Wideband Frequency-Selective I/Q & `M-069` -/

/-- Mirrored frequency-pair `(±ω)` wideband I/Q channel & power record (`THM-I-NC-MP-WB`). -/
structure WidebandIQBin where
  /-- Positive-frequency direct gain magnitude `|α(+ω)| > 0`. -/
  aPos : ℝ
  /-- Negative-frequency direct gain magnitude `|α(-ω)| > 0`. -/
  aNeg : ℝ
  /-- Positive-frequency image gain magnitude `|β(+ω)| ≥ 0`. -/
  bPos : ℝ
  /-- Negative-frequency image gain magnitude `|β(-ω)| ≥ 0`. -/
  bNeg : ℝ
  /-- Positive-frequency signal power `P_+ ≥ 0`. -/
  pPos : ℝ
  /-- Negative-frequency signal power `P_- ≥ 0`. -/
  pNeg : ℝ
  /-- Strict positivity `0 < aPos`. -/
  haPos : 0 < aPos
  /-- Strict positivity `0 < aNeg`. -/
  haNeg : 0 < aNeg
  /-- Nonnegativity `0 ≤ bPos`. -/
  hbPos : 0 ≤ bPos
  /-- Nonnegativity `0 ≤ bNeg`. -/
  hbNeg : 0 ≤ bNeg
  /-- Nonnegativity `0 ≤ pPos`. -/
  hpPos : 0 ≤ pPos
  /-- Nonnegativity `0 ≤ pNeg`. -/
  hpNeg : 0 ≤ pNeg
  /-- Nonzero total mirrored power `0 < P_+ + P_-`. -/
  hpSum : 0 < pPos + pNeg

/-- Determinant lower bound `|α(+ω)||α(-ω)| - |β(+ω)||β(-ω)|` of the `2 × 2` wideband matrix. -/
noncomputable def detLowerBound (w : WidebandIQBin) : ℝ :=
  w.aPos * w.aNeg - w.bPos * w.bNeg

/-- Mirror geometric image-ratio product `κ_+(ω) κ_-(-ω) = (|β_+|/|α_+|)(|β_-|/|α_-|)`. -/
noncomputable def kappaProd (w : WidebandIQBin) : ℝ :=
  (w.bPos / w.aPos) * (w.bNeg / w.aNeg)

/-- Constructive `W6-1` asymmetric wideband I/Q witness (`κ_+ = 4/3 > 1, κ_- = 1/2`), proving
invertibility holds even when one mirror side exceeds unity. -/
noncomputable def asymmetricWBWitness : WidebandIQBin where
  aPos := 3 / 4
  aNeg := 2
  bPos := 1
  bNeg := 1
  pPos := 4
  pNeg := 1
  haPos := by norm_num
  haNeg := by norm_num
  hbPos := by norm_num
  hbNeg := by norm_num
  hpPos := by norm_num
  hpNeg := by norm_num
  hpSum := by norm_num

/-- **Theorem 1 (`wideband_asymmetric_invertibility_witness`)**:
For every `w : WidebandIQBin`, `0 < detLowerBound w ↔ kappaProd w < 1`. Instantiated on
`asymmetricWBWitness`, `κ_+ = 4/3 > 1`, `κ_- = 1/2 < 1`, `κ_+ κ_- = 2/3 < 1`, and
`detLowerBound = 1/2 > 0` (`W6-1`). -/
theorem wideband_asymmetric_invertibility_witness (w : WidebandIQBin) :
    (0 < detLowerBound w ↔ kappaProd w < 1) ∧
    (1 < asymmetricWBWitness.bPos / asymmetricWBWitness.aPos) ∧
    (kappaProd asymmetricWBWitness = 2 / 3) ∧
    (detLowerBound asymmetricWBWitness = 1 / 2) := by
  have haPN : 0 < w.aPos * w.aNeg := mul_pos w.haPos w.haNeg
  have hiff : 0 < detLowerBound w ↔ kappaProd w < 1 := by
    unfold detLowerBound kappaProd
    have hprod : (w.bPos / w.aPos) * (w.bNeg / w.aNeg) =
        (w.bPos * w.bNeg) / (w.aPos * w.aNeg) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [hprod, div_lt_one haPN]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have hw1 : 1 < asymmetricWBWitness.bPos / asymmetricWBWitness.aPos := by
    dsimp only [asymmetricWBWitness]
    norm_num
  have hw2 : kappaProd asymmetricWBWitness = 2 / 3 := by
    unfold kappaProd asymmetricWBWitness
    dsimp only
    norm_num
  have hw3 : detLowerBound asymmetricWBWitness = 1 / 2 := by
    unfold detLowerBound asymmetricWBWitness
    dsimp only
    norm_num
  exact ⟨hiff, hw1, hw2, hw3⟩

/-- **Theorem 2 (`even_symmetric_wideband_ssb_cancellation`)**:
Under even-symmetric wideband I/Q (`α(+ω) = α(-ω) = α > 0`, `β(+ω) = β(-ω) = β`), the denominator
`α² + β²` is strictly positive and total mirrored power `(P_+ + P_-)` cancels **identically** from
the binwise mirror circularity quotient `ρ_ω`, including pure single-sideband (`P_- = 0`, `P_+ > 0`)
(`W6-3(a)`). -/
theorem even_symmetric_wideband_ssb_cancellation (α β pPos pNeg : ℝ)
    (hα : 0 < α) (hpSum : 0 < pPos + pNeg) (hpPos : 0 < pPos) :
    0 < α ^ 2 + β ^ 2 ∧
    (α * β * (pPos + pNeg)) / ((1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * (pPos + pNeg)) =
      2 * α * β / (α ^ 2 + β ^ 2) ∧
    (α * β * pPos) / ((1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * pPos) =
      2 * α * β / (α ^ 2 + β ^ 2) := by
  have hden : 0 < α ^ 2 + β ^ 2 := by linarith [sq_pos_of_pos hα, sq_nonneg β]
  have hhalf : (1 * (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
  have hP_ne : pPos + pNeg ≠ 0 := ne_of_gt hpSum
  have hp_ne : pPos ≠ 0 := ne_of_gt hpPos
  have hgen :
      (α * β * (pPos + pNeg)) / ((1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * (pPos + pNeg)) =
        2 * α * β / (α ^ 2 + β ^ 2) := by
    have h1 :
        (α * β * (pPos + pNeg)) / ((1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * (pPos + pNeg)) =
          (2 * α * β / (α ^ 2 + β ^ 2)) * ((pPos + pNeg) * (pPos + pNeg)⁻¹) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, hhalf]
      ring
    rw [h1, mul_inv_cancel₀ hP_ne, mul_one]
  have hssb :
      (α * β * pPos) / ((1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * pPos) =
        2 * α * β / (α ^ 2 + β ^ 2) := by
    have h2 :
        (α * β * pPos) / ((1 / 2 : ℝ) * (α ^ 2 + β ^ 2) * pPos) =
          (2 * α * β / (α ^ 2 + β ^ 2)) * (pPos * pPos⁻¹) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, hhalf]
      ring
    rw [h2, mul_inv_cancel₀ hp_ne, mul_one]
  exact ⟨hden, hgen, hssb⟩

/-- **Theorem 3 (`even_symmetric_wl_ratio_exact_recovery`)**:
For every image ratio `u ∈ (0, 1)` with binwise circularity `ρ = 2 u / (1 + u²)`,
`1 - ρ² = ((1 - u²) / (1 + u²))²`, `√(1 - ρ²) = (1 - u²) / (1 + u²)`, and the blind
Widely-Linear inversion formula `(1 - √(1 - ρ²)) / ρ` recovers `u` **identically**! -/
theorem even_symmetric_wl_ratio_exact_recovery (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    let ρ : ℝ := 2 * u / (1 + u ^ 2)
    1 - ρ ^ 2 = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 ∧
    Real.sqrt (1 - ρ ^ 2) = (1 - u ^ 2) / (1 + u ^ 2) ∧
    (1 - Real.sqrt (1 - ρ ^ 2)) / ρ = u := by
  dsimp only
  have hd : 0 < 1 + u ^ 2 := by positivity
  have hd_ne : 1 + u ^ 2 ≠ 0 := ne_of_gt hd
  have hinv : (1 + u ^ 2) * (1 + u ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hd_ne
  have h1mu : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hfrac_nn : 0 ≤ (1 - u ^ 2) / (1 + u ^ 2) := div_nonneg h1mu hd.le
  have hsq : 1 - (2 * u / (1 + u ^ 2)) ^ 2 = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 := by
    calc
      1 - (2 * u / (1 + u ^ 2)) ^ 2
          = ((1 + u ^ 2) * (1 + u ^ 2)⁻¹) ^ 2 - (2 * u * (1 + u ^ 2)⁻¹) ^ 2 := by
            rw [hinv, div_eq_mul_inv]
            ring
      _ = ((1 - u ^ 2) * (1 + u ^ 2)⁻¹) ^ 2 := by ring
      _ = ((1 - u ^ 2) / (1 + u ^ 2)) ^ 2 := by rw [div_eq_mul_inv]
  have hrt : Real.sqrt (1 - (2 * u / (1 + u ^ 2)) ^ 2) = (1 - u ^ 2) / (1 + u ^ 2) := by
    rw [hsq, Real.sqrt_sq hfrac_nn]
  have hnum : 1 - (1 - u ^ 2) / (1 + u ^ 2) = 2 * u ^ 2 * (1 + u ^ 2)⁻¹ := by
    calc
      1 - (1 - u ^ 2) / (1 + u ^ 2)
          = (1 + u ^ 2) * (1 + u ^ 2)⁻¹ - (1 - u ^ 2) * (1 + u ^ 2)⁻¹ := by
            rw [hinv, div_eq_mul_inv]
      _ = 2 * u ^ 2 * (1 + u ^ 2)⁻¹ := by ring
  have h2u_ne : 2 * u ≠ 0 := by linarith
  have hrec : (1 - Real.sqrt (1 - (2 * u / (1 + u ^ 2)) ^ 2)) / (2 * u / (1 + u ^ 2)) = u := by
    have hρ_eq : 2 * u / (1 + u ^ 2) = (2 * u) * (1 + u ^ 2)⁻¹ := div_eq_mul_inv _ _
    calc
      (1 - Real.sqrt (1 - (2 * u / (1 + u ^ 2)) ^ 2)) / (2 * u / (1 + u ^ 2))
          = (2 * u ^ 2 * (1 + u ^ 2)⁻¹) * ((2 * u) * (1 + u ^ 2)⁻¹)⁻¹ := by
            rw [hrt, hnum, div_eq_mul_inv, hρ_eq]
      _ = (2 * u ^ 2 * (1 + u ^ 2)⁻¹) * ((2 * u)⁻¹ * (1 + u ^ 2)) := by
            rw [mul_inv, inv_inv]
      _ = u * ((2 * u) * (2 * u)⁻¹) * ((1 + u ^ 2) * (1 + u ^ 2)⁻¹) := by ring
      _ = u := by rw [mul_inv_cancel₀ h2u_ne, hinv, mul_one, mul_one]
  exact ⟨hsq, hrt, hrec⟩

/-- **Theorem 4 (`m069_odd_symmetric_group_delay_blinding`)**:
Exact algebraic proof of Museum Exhibit **`M-069`**: under odd-symmetric wideband group-delay I/Q
dispersion (`α_+ = α_- = α > 0`, `β_- = -β_+ = -β ≠ 0`) on equal-power proper mirror bins
(`P_+ = P_- = P > 0`), the mirror cross-correlation `c_mirror = α(-β)P + βαP` vanishes
**identically**, blinding `S_WL^(ω)` (`u_hat = 0`) despite strictly positive mirror power
`(α² + β²) P > 0` and strictly positive image leakage `β² / (α² + β²) > 0`
(`9 / 109` at `α = 1, β = 3/10`). -/
theorem m069_odd_symmetric_group_delay_blinding (α β p : ℝ)
    (hα : 0 < α) (hβ : β ≠ 0) (hp : 0 < p) :
    α * (-β) * p + β * α * p = 0 ∧
    0 < (α ^ 2 + β ^ 2) * p ∧
    0 < β ^ 2 / (α ^ 2 + β ^ 2) ∧
    ((3 / 10 : ℚ) ^ 2 / ((1 : ℚ) ^ 2 + (3 / 10 : ℚ) ^ 2) = 9 / 109) := by
  have hb2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hden : 0 < α ^ 2 + β ^ 2 := by linarith [sq_pos_of_pos hα, sq_nonneg β]
  exact ⟨by ring, mul_pos hden hp, div_pos hb2 hden, by norm_num⟩

/-- **Theorem 5 (`local_2x2_similarity_trace_invariance_vs_cross_freq_defect`)**:
Exact contrast behind `W6-2`:
1. Any invertible `2 × 2` local transformation `M` (`det M ≠ 0`) preserves trace under similarity:
   `tr(M A M⁻¹) = a11 + a22` identically (local binwise invariance);
2. Under dispersive cross-frequency mismatch `M(ω₁) = diag(1, λ) ≠ M(ω₂) = diag(1, μ)` (`μ ≠ 0`)
   on `I_2`, the cross-frequency loop trace shifts by `(λ² - μ²) / μ²` (equaling `3 > 0` at
   `λ = 2, μ = 1`). -/
theorem local_2x2_similarity_trace_invariance_vs_cross_freq_defect
    (m11 m12 m21 m22 a11 a12 a21 a22 lam mu : ℝ)
    (hdet : m11 * m22 - m12 * m21 ≠ 0) (hmu : mu ≠ 0) :
    let detM : ℝ := m11 * m22 - m12 * m21
    let ma11 : ℝ := m11 * a11 + m12 * a21
    let ma12 : ℝ := m11 * a12 + m12 * a22
    let ma21 : ℝ := m21 * a11 + m22 * a21
    let ma22 : ℝ := m21 * a12 + m22 * a22
    (ma11 * m22 - ma12 * m21 - ma21 * m12 + ma22 * m11) / detM = a11 + a22 ∧
    (1 + lam ^ 2 / mu ^ 2) - 2 = (lam ^ 2 - mu ^ 2) / mu ^ 2 ∧
    (1 + (2 : ℚ) ^ 2 / (1 : ℚ) ^ 2) - 2 = 3 := by
  dsimp only
  have htr :
      ((m11 * a11 + m12 * a21) * m22 - (m11 * a12 + m12 * a22) * m21 -
        (m21 * a11 + m22 * a21) * m12 + (m21 * a12 + m22 * a22) * m11) /
        (m11 * m22 - m12 * m21) = a11 + a22 := by
    have hnum :
        ((m11 * a11 + m12 * a21) * m22 - (m11 * a12 + m12 * a22) * m21 -
          (m21 * a11 + m22 * a21) * m12 + (m21 * a12 + m22 * a22) * m11) /
          (m11 * m22 - m12 * m21) =
          (a11 + a22) * ((m11 * m22 - m12 * m21) * (m11 * m22 - m12 * m21)⁻¹) := by
      rw [div_eq_mul_inv]
      ring
    rw [hnum, mul_inv_cancel₀ hdet, mul_one]
  have hmu2_ne : mu ^ 2 ≠ 0 := pow_ne_zero 2 hmu
  have hinv_mu2 : mu ^ 2 * (mu ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hmu2_ne
  have hdrift : (1 + lam ^ 2 / mu ^ 2) - 2 = (lam ^ 2 - mu ^ 2) / mu ^ 2 := by
    calc
      (1 + lam ^ 2 / mu ^ 2) - 2
          = lam ^ 2 * (mu ^ 2)⁻¹ - mu ^ 2 * (mu ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, hinv_mu2]
            ring
      _ = (lam ^ 2 - mu ^ 2) / mu ^ 2 := by
            rw [div_eq_mul_inv]
            ring
  exact ⟨htr, hdrift, by norm_num⟩

/-! ## Section 2: `MonotoneMPPA` — Unified `W6-5`/`W6-7` MP-PA & `M-070` Cross-Phase Volterra -/

/-- Strictly-monotone 1-tap cubic Memory-Polynomial PA `y[n] = x[n] - a x[n]³ + b x[n-1]³`
on amplitude domain `[0, r]` satisfying `g_0'(x) ≥ 1 - 3 a r² > 0`. -/
structure MonotoneMPPA where
  /-- Zero-lag cubic compression coefficient `a ≥ 0`. -/
  a : ℝ
  /-- Lag-1 cubic memory coefficient `b`. -/
  b : ℝ
  /-- Operating amplitude ceiling `r > 0`. -/
  r : ℝ
  /-- Nonnegativity `0 ≤ a`. -/
  ha_nn : 0 ≤ a
  /-- Strict positivity `0 < r`. -/
  hr_pos : 0 < r
  /-- Global strict monotonicity condition `3 a r² < 1` on `[0, r]`. -/
  hmono : 3 * a * r ^ 2 < 1

/-- Zero-lag memoryless characteristic `g_0(x) = x - a x³`. -/
def g0 (m : MonotoneMPPA) (x : ℝ) : ℝ :=
  x - m.a * x ^ 3

/-- 1-tap Memory-Polynomial PA output `y(x_n, x_{n-1}) = g_0(x_n) + b x_{n-1}³`. -/
def mpOut (m : MonotoneMPPA) (xn xm1 : ℝ) : ℝ :=
  g0 m xn + m.b * xm1 ^ 3

/-- Unified `W6-5`/`W6-7` strictly-monotone MP-PA witness (`a = 1/16, b = 9/16, r = 2`,
so `g_0'(x) ≥ 1/4 > 0` everywhere on `[0, 2]`). -/
noncomputable def w6MonotoneMPWitness : MonotoneMPPA where
  a := 1 / 16
  b := 9 / 16
  r := 2
  ha_nn := by norm_num
  hr_pos := by norm_num
  hmono := by norm_num

/-- **Theorem 6 (`monotone_mppa_g0_strictly_increasing`)**:
For every `m : MonotoneMPPA` and `0 ≤ x₁ < x₂ ≤ m.r`, the zero-lag map `g_0` obeys the exact
secant lower bound `(1 - 3 a r²)(x₂ - x₁) ≤ g_0(x₂) - g_0(x₁)` and is therefore strictly
increasing; on `w6MonotoneMPWitness`, the uniform secant slope floor equals `1 / 4`. -/
theorem monotone_mppa_g0_strictly_increasing (m : MonotoneMPPA) (x1 x2 : ℝ)
    (hx1 : 0 ≤ x1) (hx12 : x1 < x2) (hx2 : x2 ≤ m.r) :
    (1 - 3 * m.a * m.r ^ 2) * (x2 - x1) ≤ g0 m x2 - g0 m x1 ∧
    0 < g0 m x2 - g0 m x1 ∧
    1 - 3 * w6MonotoneMPWitness.a * w6MonotoneMPWitness.r ^ 2 = 1 / 4 := by
  have hx1_sq : x1 ^ 2 ≤ m.r ^ 2 := by nlinarith
  have hx2_sq : x2 ^ 2 ≤ m.r ^ 2 := by nlinarith
  have hx21_le : x2 * x1 ≤ m.r ^ 2 := by nlinarith
  have hsum_le : x2 ^ 2 + x2 * x1 + x1 ^ 2 ≤ 3 * m.r ^ 2 := by linarith
  have ha_le : m.a * (x2 ^ 2 + x2 * x1 + x1 ^ 2) ≤ 3 * m.a * m.r ^ 2 := by
    have hmul : m.a * (x2 ^ 2 + x2 * x1 + x1 ^ 2) ≤ m.a * (3 * m.r ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_le m.ha_nn
    have hring : m.a * (3 * m.r ^ 2) = 3 * m.a * m.r ^ 2 := by ring
    linarith
  have hfac : g0 m x2 - g0 m x1 = (x2 - x1) * (1 - m.a * (x2 ^ 2 + x2 * x1 + x1 ^ 2)) := by
    unfold g0
    ring
  have hdx : 0 < x2 - x1 := sub_pos.mpr hx12
  have hc : 0 < 1 - 3 * m.a * m.r ^ 2 := sub_pos.mpr m.hmono
  have hsec : (1 - 3 * m.a * m.r ^ 2) * (x2 - x1) ≤ g0 m x2 - g0 m x1 := by
    rw [hfac]
    have hslope : 1 - 3 * m.a * m.r ^ 2 ≤ 1 - m.a * (x2 ^ 2 + x2 * x1 + x1 ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hslope hdx.le
    have hcomm : (x2 - x1) * (1 - 3 * m.a * m.r ^ 2) =
        (1 - 3 * m.a * m.r ^ 2) * (x2 - x1) := by ring
    linarith
  have hpos : 0 < g0 m x2 - g0 m x1 := lt_of_lt_of_le (mul_pos hc hdx) hsec
  exact ⟨hsec, hpos, by dsimp only [w6MonotoneMPWitness]; norm_num⟩

/-- **Theorem 7 (`w6_monotone_mppa_collision_and_blind_dpd_floor`)**:
Exact unified `W6-5` minimax impossibility theorem on `w6MonotoneMPWitness`
(`y = x_n - (1/16) x_n³ + (9/16) x_{n-1}³`): even though `g_0` is strictly monotone (`g_0' ≥ 1/4`),
states `(1, 1)` and `(2, 0)` collide identically at `y = 3 / 2`, so EVERY blind memoryless DPD
`ψ : ℝ → ℝ` suffers worst-case error `≥ 1 / 2` and MSE `≥ 1 / 4`. -/
theorem w6_monotone_mppa_collision_and_blind_dpd_floor (ψ : ℝ → ℝ) :
    mpOut w6MonotoneMPWitness 1 1 = 3 / 2 ∧
    mpOut w6MonotoneMPWitness 2 0 = 3 / 2 ∧
    (1 / 2 : ℝ) ≤ max |ψ (3 / 2) - 1| |ψ (3 / 2) - 2| ∧
    (1 / 4 : ℝ) ≤ ((ψ (3 / 2) - 1) ^ 2 + (ψ (3 / 2) - 2) ^ 2) / 2 := by
  have h1 : mpOut w6MonotoneMPWitness 1 1 = 3 / 2 := by
    unfold mpOut g0 w6MonotoneMPWitness
    dsimp only
    norm_num
  have h2 : mpOut w6MonotoneMPWitness 2 0 = 3 / 2 := by
    unfold mpOut g0 w6MonotoneMPWitness
    dsimp only
    norm_num
  have hmax : (1 / 2 : ℝ) ≤ max |ψ (3 / 2) - 1| |ψ (3 / 2) - 2| := by
    by_cases hle : ψ (3 / 2) ≤ 3 / 2
    · have hge : (1 / 2 : ℝ) ≤ |ψ (3 / 2) - 2| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact le_trans hge (le_max_right _ _)
    · have hge : (1 / 2 : ℝ) ≤ |ψ (3 / 2) - 1| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact le_trans hge (le_max_left _ _)
  have hmse : (1 / 4 : ℝ) ≤ ((ψ (3 / 2) - 1) ^ 2 + (ψ (3 / 2) - 2) ^ 2) / 2 := by
    have hid :
        ((ψ (3 / 2) - 1) ^ 2 + (ψ (3 / 2) - 2) ^ 2) / 2 =
          1 / 4 + (ψ (3 / 2) - 3 / 2) ^ 2 := by ring
    have hsq_nn : 0 ≤ (ψ (3 / 2) - 3 / 2) ^ 2 := sq_nonneg _
    linarith [hid, hsq_nn]
  exact ⟨h1, h2, hmax, hmse⟩

/-- **Theorem 8 (`w6_causal_m1_state_feedback_uniqueness`)**:
Exact `W6-7` causal `M_mem = 1` identifiability theorem: for every `m : MonotoneMPPA` and known
prior state `xm1`, `mpOut m · xm1` is **globally injective** on `[0, m.r]`; on
`w6MonotoneMPWitness`, subtracting `(9/16) x_{n-1}³` separates the colliding states `(1, 1)` and
`(2, 0)` by an exact zero-lag residual gap of `9 / 16 > 0`. -/
theorem w6_causal_m1_state_feedback_uniqueness (m : MonotoneMPPA) (xm1 x1 x2 : ℝ)
    (hx1 : 0 ≤ x1) (hx1r : x1 ≤ m.r) (hx2 : 0 ≤ x2) (hx2r : x2 ≤ m.r)
    (heq : mpOut m x1 xm1 = mpOut m x2 xm1) :
    x1 = x2 ∧
    ((3 / 2 : ℚ) - (9 / 16 : ℚ) * 0 ^ 3) - ((3 / 2 : ℚ) - (9 / 16 : ℚ) * 1 ^ 3) = 9 / 16 := by
  have hg : g0 m x1 = g0 m x2 := by
    unfold mpOut at heq
    linarith
  have hxeq : x1 = x2 := by
    by_cases hlt : x1 < x2
    · have hpos := (monotone_mppa_g0_strictly_increasing m x1 x2 hx1 hlt hx2r).2.1
      linarith
    · by_cases hgt : x2 < x1
      · have hpos := (monotone_mppa_g0_strictly_increasing m x2 x1 hx2 hgt hx1r).2.1
        linarith
      · linarith
  exact ⟨hxeq, by norm_num⟩

/-- **Theorem 9 (`causal_m1_feedback_error_amplification_bound`)**:
Exact one-step Lipschitz stability bound for causal `M_mem = 1` state-feedback inversion on any
`m : MonotoneMPPA`: if `(xn, xm1), (xhatN, xhatM1) ∈ [0, m.r]²` satisfy perturbed feedback
`mpOut m xhatN xhatM1 = mpOut m xn xm1 + dy`, then
`|xhatN - xn| ≤ (3 |b| r² |xhatM1 - xm1| + |dy|) / (1 - 3 a r²)`. -/
theorem causal_m1_feedback_error_amplification_bound (m : MonotoneMPPA)
    (xn xm1 xhatN xhatM1 dy : ℝ)
    (hxn0 : 0 ≤ xn) (hxnr : xn ≤ m.r) (hxm0 : 0 ≤ xm1) (hxmr : xm1 ≤ m.r)
    (hhn0 : 0 ≤ xhatN) (hhnr : xhatN ≤ m.r) (hhm0 : 0 ≤ xhatM1) (hhmr : xhatM1 ≤ m.r)
    (hpert : mpOut m xhatN xhatM1 = mpOut m xn xm1 + dy) :
    |xhatN - xn| ≤
      (3 * |m.b| * m.r ^ 2 * |xhatM1 - xm1| + |dy|) / (1 - 3 * m.a * m.r ^ 2) := by
  have hc : 0 < 1 - 3 * m.a * m.r ^ 2 := sub_pos.mpr m.hmono
  have hg_lo : (1 - 3 * m.a * m.r ^ 2) * |xhatN - xn| ≤ |g0 m xhatN - g0 m xn| := by
    by_cases hlt : xn < xhatN
    · have hpair := monotone_mppa_g0_strictly_increasing m xn xhatN hxn0 hlt hhnr
      rw [abs_of_nonneg (by linarith : 0 ≤ xhatN - xn),
          abs_of_nonneg (le_of_lt hpair.2.1)]
      exact hpair.1
    · by_cases hgt : xhatN < xn
      · have hpair := monotone_mppa_g0_strictly_increasing m xhatN xn hhn0 hgt hxnr
        have habs1 : |xhatN - xn| = xn - xhatN := by
          rw [abs_of_nonpos (by linarith : xhatN - xn ≤ 0)]
          ring
        have habs2 : |g0 m xhatN - g0 m xn| = g0 m xn - g0 m xhatN := by
          rw [abs_of_nonpos (by linarith [hpair.2.1] : g0 m xhatN - g0 m xn ≤ 0)]
          ring
        rw [habs1, habs2]
        exact hpair.1
      · have heq : xhatN = xn := by linarith
        rw [heq, sub_self, sub_self]
        norm_num
  have hg_eq : g0 m xhatN - g0 m xn = dy - m.b * (xhatM1 ^ 3 - xm1 ^ 3) := by
    unfold mpOut at hpert
    linarith
  have hcube_fac : xhatM1 ^ 3 - xm1 ^ 3 =
      (xhatM1 - xm1) * (xhatM1 ^ 2 + xhatM1 * xm1 + xm1 ^ 2) := by ring
  have hhm_sq : xhatM1 ^ 2 ≤ m.r ^ 2 := by nlinarith
  have hxm_sq : xm1 ^ 2 ≤ m.r ^ 2 := by nlinarith
  have hhm_xm : xhatM1 * xm1 ≤ m.r ^ 2 := by nlinarith
  have hquad_nn : 0 ≤ xhatM1 ^ 2 + xhatM1 * xm1 + xm1 ^ 2 := by
    have hp : 0 ≤ xhatM1 * xm1 := mul_nonneg hhm0 hxm0
    linarith [sq_nonneg xhatM1, sq_nonneg xm1, hp]
  have hquad_le : xhatM1 ^ 2 + xhatM1 * xm1 + xm1 ^ 2 ≤ 3 * m.r ^ 2 := by linarith
  have hcube_abs : |xhatM1 ^ 3 - xm1 ^ 3| ≤ 3 * m.r ^ 2 * |xhatM1 - xm1| := by
    rw [hcube_fac, abs_mul, abs_of_nonneg hquad_nn]
    have hmul : |xhatM1 - xm1| * (xhatM1 ^ 2 + xhatM1 * xm1 + xm1 ^ 2) ≤
        |xhatM1 - xm1| * (3 * m.r ^ 2) :=
      mul_le_mul_of_nonneg_left hquad_le (abs_nonneg (xhatM1 - xm1))
    have hcomm : |xhatM1 - xm1| * (3 * m.r ^ 2) = 3 * m.r ^ 2 * |xhatM1 - xm1| := by ring
    linarith
  have hg_hi : |g0 m xhatN - g0 m xn| ≤ 3 * |m.b| * m.r ^ 2 * |xhatM1 - xm1| + |dy| := by
    rw [hg_eq]
    have htri : |dy - m.b * (xhatM1 ^ 3 - xm1 ^ 3)| ≤
        |dy| + |m.b * (xhatM1 ^ 3 - xm1 ^ 3)| := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith [neg_le_abs dy, le_abs_self (m.b * (xhatM1 ^ 3 - xm1 ^ 3))]
      · linarith [le_abs_self dy, neg_le_abs (m.b * (xhatM1 ^ 3 - xm1 ^ 3))]
    rw [abs_mul] at htri
    have hbmul : |m.b| * |xhatM1 ^ 3 - xm1 ^ 3| ≤ |m.b| * (3 * m.r ^ 2 * |xhatM1 - xm1|) :=
      mul_le_mul_of_nonneg_left hcube_abs (abs_nonneg m.b)
    have hcomm : |m.b| * (3 * m.r ^ 2 * |xhatM1 - xm1|) =
        3 * |m.b| * m.r ^ 2 * |xhatM1 - xm1| := by ring
    linarith
  rw [le_div_iff₀ hc]
  have hcomm : |xhatN - xn| * (1 - 3 * m.a * m.r ^ 2) =
      (1 - 3 * m.a * m.r ^ 2) * |xhatN - xn| := by ring
  linarith

/-- **Theorem 10 (`diagonal_mppa_const_envelope_lti_collapse`)**:
On any constant-envelope waveform (`|x[n-m]|² = c²` for all `m`), a 3-tap 5th-order Diagonal
Memory-Polynomial PA collapses **identically** to a pure linear LTI FIR filter with effective taps
`h_eff[m] = c_{m,0} + c_{m,1} c² + c_{m,2} c⁴` (`W6-4(a)`). -/
theorem diagonal_mppa_const_envelope_lti_collapse
    (cSq x0 x1 x2 c00 c01 c02 c10 c11 c12 c20 c21 c22 : ℝ) :
    (c00 * x0 + c01 * x0 * cSq + c02 * x0 * cSq ^ 2) +
    (c10 * x1 + c11 * x1 * cSq + c12 * x1 * cSq ^ 2) +
    (c20 * x2 + c21 * x2 * cSq + c22 * x2 * cSq ^ 2) =
    (c00 + c01 * cSq + c02 * cSq ^ 2) * x0 +
    (c10 + c11 * cSq + c12 * cSq ^ 2) * x1 +
    (c20 + c21 * cSq + c22 * cSq ^ 2) * x2 := by
  ring

/-- **Theorem 11 (`m070_cross_phase_volterra_exact_power_and_eta_env`)**:
Exact pure-rational proof of Museum Exhibit **`M-070`** (`W6-4(b)`): on constant-envelope
`x = (1, 1, i, i)`, the causal cross-phase Volterra PA
`V_{1/2}(x)[n] = x[n] + (1/2) x[n-1]² conj(x[n])` outputs `y = (1/2, 3/2, (1/2)i, (3/2)i)`
with instantaneous powers `(1/4, 9/4, 1/4, 9/4)` (`9×` power swing) and exact envelope variance
`η_env = Var(|y|) / E[|y|²] = (1/4) / (5/4) = 1 / 5 > 1 / 20`. -/
theorem m070_cross_phase_volterra_exact_power_and_eta_env :
    let y0Re : ℚ := 1 + (1 / 2) * ((0 ^ 2 - 1 ^ 2) * 1 + (2 * 0 * 1) * 0)
    let y1Re : ℚ := 1 + (1 / 2) * ((1 ^ 2 - 0 ^ 2) * 1 + (2 * 1 * 0) * 0)
    let y2Im : ℚ := 1 + (1 / 2) * ((2 * 1 * 0) * 0 - (1 ^ 2 - 0 ^ 2) * 1)
    let y3Im : ℚ := 1 + (1 / 2) * ((2 * 0 * 1) * 0 - (0 ^ 2 - 1 ^ 2) * 1)
    let p0 : ℚ := y0Re ^ 2
    let p1 : ℚ := y1Re ^ 2
    let p2 : ℚ := y2Im ^ 2
    let p3 : ℚ := y3Im ^ 2
    let meanAmp : ℚ := (y0Re + y1Re + y2Im + y3Im) / 4
    let varAmp : ℚ :=
      ((y0Re - meanAmp) ^ 2 + (y1Re - meanAmp) ^ 2 +
       (y2Im - meanAmp) ^ 2 + (y3Im - meanAmp) ^ 2) / 4
    let meanPow : ℚ := (p0 + p1 + p2 + p3) / 4
    y0Re = 1 / 2 ∧ y1Re = 3 / 2 ∧ y2Im = 1 / 2 ∧ y3Im = 3 / 2 ∧
    p1 / p0 = 9 ∧
    varAmp / meanPow = 1 / 5 ∧
    (1 / 20 : ℚ) < varAmp / meanPow := by
  dsimp only
  norm_num

/-- **Theorem 12 (`m070_cross_phase_volterra_nyquist_and_u1_equivariance`)**:
Completing **`M-070`**:
1. Input `x = (1, 1, i, i)` has exact zero Nyquist DFT bin `X[2] = (0, 0)`, yet `V_{1/2}(x)` leaks
   exact fraction `|Y[2]|² / (4 ∑|y_n|²) = 2 / 20 = 1 / 10` into Nyquist (strictly impossible for
   any LTI filter or Diagonal MP-PA);
2. For every unit-circle rotation `e^{iθ} = (c, s)` (`c² + s² = 1`), the cross-phase Volterra kernel
   `(e^{iθ} z₁)² conj(e^{iθ} z₂)` equals `e^{iθ} (z₁² conj(z₂))` identically (exact `U(1)`
   equivariance!). -/
theorem m070_cross_phase_volterra_nyquist_and_u1_equivariance
    (c s a1 b1 a2 b2 : ℝ) (hunit : c ^ 2 + s ^ 2 = 1) :
    let x2Re : ℚ := 1 - 1 + 0 - 0
    let x2Im : ℚ := 0 - 0 + 1 - 1
    let y2Re : ℚ := (1 / 2) - (3 / 2) + 0 - 0
    let y2Im : ℚ := 0 - 0 + (1 / 2) - (3 / 2)
    let totDftPow : ℚ := 4 * ((1 / 2) ^ 2 + (3 / 2) ^ 2 + (1 / 2) ^ 2 + (3 / 2) ^ 2)
    let w1Re : ℝ := c * a1 - s * b1
    let w1Im : ℝ := c * b1 + s * a1
    let w2Re : ℝ := c * a2 - s * b2
    let w2Im : ℝ := c * b2 + s * a2
    let kRe : ℝ := (a1 ^ 2 - b1 ^ 2) * a2 + (2 * a1 * b1) * b2
    let kIm : ℝ := (2 * a1 * b1) * a2 - (a1 ^ 2 - b1 ^ 2) * b2
    let kwRe : ℝ := (w1Re ^ 2 - w1Im ^ 2) * w2Re + (2 * w1Re * w1Im) * w2Im
    let kwIm : ℝ := (2 * w1Re * w1Im) * w2Re - (w1Re ^ 2 - w1Im ^ 2) * w2Im
    x2Re = 0 ∧ x2Im = 0 ∧
    (y2Re ^ 2 + y2Im ^ 2) / totDftPow = 1 / 10 ∧
    kwRe = c * kRe - s * kIm ∧
    kwIm = c * kIm + s * kRe := by
  dsimp only
  have hre :
      ((c * a1 - s * b1) ^ 2 - (c * b1 + s * a1) ^ 2) * (c * a2 - s * b2) +
        (2 * (c * a1 - s * b1) * (c * b1 + s * a1)) * (c * b2 + s * a2) -
        (c * ((a1 ^ 2 - b1 ^ 2) * a2 + (2 * a1 * b1) * b2) -
          s * ((2 * a1 * b1) * a2 - (a1 ^ 2 - b1 ^ 2) * b2)) =
      (c ^ 2 + s ^ 2 - 1) *
        (c * ((a1 ^ 2 - b1 ^ 2) * a2 + (2 * a1 * b1) * b2) -
          s * ((2 * a1 * b1) * a2 - (a1 ^ 2 - b1 ^ 2) * b2)) := by ring
  have him :
      (2 * (c * a1 - s * b1) * (c * b1 + s * a1)) * (c * a2 - s * b2) -
        ((c * a1 - s * b1) ^ 2 - (c * b1 + s * a1) ^ 2) * (c * b2 + s * a2) -
        (c * ((2 * a1 * b1) * a2 - (a1 ^ 2 - b1 ^ 2) * b2) +
          s * ((a1 ^ 2 - b1 ^ 2) * a2 + (2 * a1 * b1) * b2)) =
      (c ^ 2 + s ^ 2 - 1) *
        (c * ((2 * a1 * b1) * a2 - (a1 ^ 2 - b1 ^ 2) * b2) +
          s * ((a1 ^ 2 - b1 ^ 2) * a2 + (2 * a1 * b1) * b2)) := by ring
  rw [hunit, sub_self, zero_mul] at hre him
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

/-! ## Section 3: `PowerInnovationDetector` & Wave-7 Jitter-PA Sample-Complexity Bridge -/

/-- Three-way separation record for the `U(1) × R_+`-invariant AR-prewhitened lag-1
power-innovation Memory-PA detector `ρ_MP^pow` (`W6-6`). -/
structure PowerInnovationDetector where
  /-- Upper envelope of `ρ_MP^pow` on memoryless PAs. -/
  rhoML : ℝ
  /-- Upper envelope of `ρ_MP^pow` on pure linear LTI ISI channels. -/
  rhoLTI : ℝ
  /-- Decision threshold separating memoryless/LTI from nonlinear MP-PA. -/
  thresh : ℝ
  /-- Lower envelope of `ρ_MP^pow` on nonlinear Memory-Polynomial PAs. -/
  rhoMP : ℝ
  /-- Memoryless PA stays strictly below threshold. -/
  hML : rhoML < thresh
  /-- Pure linear LTI ISI stays strictly below threshold. -/
  hLTI : rhoLTI < thresh
  /-- Nonlinear Memory-Polynomial PA stays strictly above threshold. -/
  hMP : thresh < rhoMP

/-- Constructive `W6-6` empirical separation witness (`0.042, 0.046 < 0.10 < 0.184`). -/
noncomputable def w6SeparationWitness : PowerInnovationDetector where
  rhoML := 42 / 1000
  rhoLTI := 46 / 1000
  thresh := 1 / 10
  rhoMP := 184 / 1000
  hML := by norm_num
  hLTI := by norm_num
  hMP := by norm_num

/-- **Theorem 13 (`power_innovation_correlation_scale_invariance`)**:
For any positive gain `g > 0` (modeling arbitrary `R_+ × U(1)` scaling `y ↦ g e^{iθ} y` which
scales instantaneous power by `g²` and covariance/variances by `g⁴`), the denominator `√(v₁ v₂)`
is strictly positive and the AR-prewhitened lag-1 power-innovation correlation `|cov| / √(v₁ v₂)`
is **strictly invariant**! -/
theorem power_innovation_correlation_scale_invariance (g cov v1 v2 : ℝ)
    (hg : 0 < g) (hv1 : 0 < v1) (hv2 : 0 < v2) :
    0 < Real.sqrt (v1 * v2) ∧
    |g ^ 4 * cov| / Real.sqrt ((g ^ 4 * v1) * (g ^ 4 * v2)) =
      |cov| / Real.sqrt (v1 * v2) := by
  have hg4 : 0 < g ^ 4 := by positivity
  have hg4_ne : g ^ 4 ≠ 0 := ne_of_gt hg4
  have hv12 : 0 < v1 * v2 := mul_pos hv1 hv2
  have hrt_pos : 0 < Real.sqrt (v1 * v2) := Real.sqrt_pos.mpr hv12
  have hnum : |g ^ 4 * cov| = g ^ 4 * |cov| := by
    rw [abs_mul, abs_of_pos hg4]
  have hden_eq : (g ^ 4 * v1) * (g ^ 4 * v2) = (g ^ 4) ^ 2 * (v1 * v2) := by ring
  have hden : Real.sqrt ((g ^ 4 * v1) * (g ^ 4 * v2)) = g ^ 4 * Real.sqrt (v1 * v2) := by
    rw [hden_eq, Real.sqrt_mul (sq_nonneg (g ^ 4)), Real.sqrt_sq hg4.le]
  have heq :
      |g ^ 4 * cov| / Real.sqrt ((g ^ 4 * v1) * (g ^ 4 * v2)) =
        |cov| / Real.sqrt (v1 * v2) := by
    rw [hnum, hden]
    have hcancel :
        (g ^ 4 * |cov|) / (g ^ 4 * Real.sqrt (v1 * v2)) =
          (|cov| / Real.sqrt (v1 * v2)) * (g ^ 4 * (g ^ 4)⁻¹) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [hcancel, mul_inv_cancel₀ hg4_ne, mul_one]
  exact ⟨hrt_pos, heq⟩

/-- **Theorem 14 (`mp_pa_vs_memoryless_lti_strict_margin`)**:
Every valid `d : PowerInnovationDetector` enjoys a strictly positive 3-way separation margin
`d.rhoMP - max d.rhoML d.rhoLTI > 0`, instantiated on `w6SeparationWitness` with margin
`138 / 1000 > 1 / 10` (`W6-6`). -/
theorem mp_pa_vs_memoryless_lti_strict_margin (d : PowerInnovationDetector) :
    0 < d.rhoMP - max d.rhoML d.rhoLTI ∧
    w6SeparationWitness.rhoMP -
      max w6SeparationWitness.rhoML w6SeparationWitness.rhoLTI = 138 / 1000 := by
  have hmax_lt : max d.rhoML d.rhoLTI < d.thresh := max_lt d.hML d.hLTI
  have hpos : 0 < d.rhoMP - max d.rhoML d.rhoLTI := by linarith [d.hMP, hmax_lt]
  have hwit :
      w6SeparationWitness.rhoMP -
        max w6SeparationWitness.rhoML w6SeparationWitness.rhoLTI = 138 / 1000 := by
    dsimp only [w6SeparationWitness]
    norm_num
  exact ⟨hpos, hwit⟩

/-- **Theorem 15 (`jitter_pa_minimax_sample_complexity_monotone`)**:
Wave-7 Bretagnolle–Huber minimax sample-complexity bridge (`THM-I-NC-JMP`): for target error
`ε ∈ (0, 1/4)`, protocol separation `Δ > 0`, effective jitter+PA+AWGN noise variances
`0 < v₁ ≤ v₂`, and coupled coherent attenuation factors `0 < a₂ ≤ a₁ ≤ 1`, the information
factor `L = ln(1 / (4 ε))` is strictly positive, the minimax sample floor
`v₁ * L / (a₁² Δ²)` is strictly positive, and it increases monotonically whenever effective
jitter/PA noise grows (`v₁ ≤ v₂`) or coherent attenuation deepens (`a₂ ≤ a₁`). -/
theorem jitter_pa_minimax_sample_complexity_monotone (ε v1 v2 a1 a2 Δ : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hv1 : 0 < v1) (hv12 : v1 ≤ v2)
    (ha2 : 0 < a2) (ha21 : a2 ≤ a1) (hΔ : 0 < Δ) :
    let L : ℝ := Real.log (1 / (4 * ε))
    0 < L ∧
    0 < v1 * L / (a1 ^ 2 * Δ ^ 2) ∧
    v1 * L / (a1 ^ 2 * Δ ^ 2) ≤ v2 * L / (a2 ^ 2 * Δ ^ 2) := by
  dsimp only
  have h4ε : 0 < 4 * ε := by linarith
  have hgt1 : 1 < 1 / (4 * ε) := (lt_div_iff₀ h4ε).mpr (by linarith)
  have hL : 0 < Real.log (1 / (4 * ε)) := Real.log_pos hgt1
  have ha1 : 0 < a1 := lt_of_lt_of_le ha2 ha21
  have hden1 : 0 < a1 ^ 2 * Δ ^ 2 := mul_pos (sq_pos_of_pos ha1) (sq_pos_of_pos hΔ)
  have hden2 : 0 < a2 ^ 2 * Δ ^ 2 := mul_pos (sq_pos_of_pos ha2) (sq_pos_of_pos hΔ)
  have hpos : 0 < v1 * Real.log (1 / (4 * ε)) / (a1 ^ 2 * Δ ^ 2) :=
    div_pos (mul_pos hv1 hL) hden1
  have hnum_le : v1 * Real.log (1 / (4 * ε)) ≤ v2 * Real.log (1 / (4 * ε)) :=
    mul_le_mul_of_nonneg_right hv12 hL.le
  have ha2_le : a2 ^ 2 ≤ a1 ^ 2 := by nlinarith
  have hden_le : a2 ^ 2 * Δ ^ 2 ≤ a1 ^ 2 * Δ ^ 2 :=
    mul_le_mul_of_nonneg_right ha2_le (sq_nonneg Δ)
  have hstep1 :
      v1 * Real.log (1 / (4 * ε)) / (a1 ^ 2 * Δ ^ 2) ≤
        v2 * Real.log (1 / (4 * ε)) / (a1 ^ 2 * Δ ^ 2) :=
    div_le_div_of_nonneg_right hnum_le hden1.le
  have hstep2 :
      v2 * Real.log (1 / (4 * ε)) / (a1 ^ 2 * Δ ^ 2) ≤
        v2 * Real.log (1 / (4 * ε)) / (a2 ^ 2 * Δ ^ 2) :=
    div_le_div_of_nonneg_left (mul_pos (lt_of_lt_of_le hv1 hv12) hL).le hden2 hden_le
  exact ⟨hL, hpos, le_trans hstep1 hstep2⟩

end EMFFUnified.WidebandVolterraQuotient
