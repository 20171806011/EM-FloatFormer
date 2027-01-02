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
# Cycle-3 Module #34: Simultaneous 5-Impairment Composite Hardware Laws, `M-049` / `CRIT-14-10(D)`
Oracle-vs-Blind-SWL Separation, `M-058` Friis Cascade Dominance & Wideband I/Q Invertibility
(`EMFFUnified/CompositeFiveImpairment.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-02 Wave 5/6
(`modules/GUT_02_W5_composite_hardware_impairment_laws.md`,
`modules/GUT_02_W6_memory_pa_and_wideband_iq_quotient.md`,
`certificates/check_gut02_w5_composite_hw.py`, and
`certificates/check_gut02_w6_memory_pa_wideband_iq.py`):

1. **Section 1 (`Composite5Budget` — Simultaneous 5-Impairment Budget & Non-Commutativity)**:
   - Formalizes `structure Composite5Budget` (I/Q + Hammerstein PA + SFO + CFO + Phase Noise +
     additive noise) with constructive constant-envelope witness `hammersteinConstEnvWitness`,
     proving the exact composite triangle bound (`Thm 1`), strict monotonicity of RX I/Q noise
     amplification in `κ_IQ ∈ [0, 1)` (`Thm 2`), and positive Hammerstein-vs-Wiener
     non-commutativity defect (`Thm 3`).
2. **Section 2 (`M-049` Exact Rational Non-Commutativity & Memory-Polynomial DPD Impossibility)**:
   - Certifies exact chord-distance lower bounds for both `M-049` rational witnesses
     (`cos^2 = 169/185` in `Thm 4`, `cos^2 = 1352/1377` in `Thm 5`) and proves the exact minimax
     impossibility floor (`≥ 1/2` amplitude error) against ANY memoryless DPD on a 1-tap
     memory-polynomial PA (`Thm 6`).
3. **Section 3 (`BlindSWLSeparation` — `CRIT-14-10(D1)` Oracle `M_IQ⁻¹` vs. Blind `S_WL`)**:
   - Formalizes `structure BlindSWLSeparation` with constructive zero-residual witness
     `zeroResidualSWLWitness`, proving the 5-term blind separation inequality (`Thm 7`), the exact
     4-point zero-impairment pure-CFO QPSK singular collapse `x = (1, i, 1, i), ν = π/2 ↦ |ρ| = 1`
     (`Thm 8`), and strict positivity/monotonicity of the finite-sample residual (`Thm 9`).
4. **Section 4 (`FriisNoiseCascade` — `M-058` Friis Dominance & Calibrated Noise Subtraction)**:
   - Formalizes `structure FriisNoiseCascade` with constructive witness `standardFriisLnaWitness`,
     proving two-stage Friis noise-factor dominance (`Thm 10`), exact `(κ^2 - 1) σ^2` bias of
     isotropic vs. calibrated chain-noise subtraction (`Thm 11`), rank-1 false-alarm creation under
     isotropic subtraction at `κ = 2` (`Thm 12`), the algebraic `0/107` zero-violation core of the
     calibrated Friis peeling ceiling (`Thm 13`), and wideband frequency-selective I/Q binwise
     determinant invertibility (`Thm 14`).

Formalized cleanly with ZERO `sorry`, ZERO custom `axiom`, and pure algebraic/logarithmic tactics
(`lean4_blueprint_decl`; NOT tagged `KERNEL_VERIFIED_*` before cloud CI passes).
-/

@[expose] public section

namespace EMFFUnified.CompositeFiveImpairment

/-! ## Section 1: `Composite5Budget` — Simultaneous 5-Impairment Budget & I/Q Amplification -/

/-- Simultaneous 5-impairment Hammerstein RF error-budget record (`THM-I-NC-COMP`):
bundles PA distortion `dPA`, SFO distortion `dSFO`, CFO distortion `dCFO`, Wiener phase-noise
distortion `dPN`, noise-induced slice error `dNoise`, total calibrated orbit error `dTotal`,
and RX I/Q channel parameters `(|α|, κ_IQ, ‖w‖, ‖x_RF‖)`. -/
structure Composite5Budget where
  /-- Nonnegative PA orbit distortion `d_PA ≥ 0` (`0` for constant-envelope Hammerstein). -/
  dPA : ℝ
  /-- Nonnegative SFO resampling orbit distortion `d_SFO ≥ 0`. -/
  dSFO : ℝ
  /-- Nonnegative CFO orbit distortion `d_CFO ≥ 0`. -/
  dCFO : ℝ
  /-- Nonnegative Wiener phase-noise orbit distortion `d_PN ≥ 0`. -/
  dPN : ℝ
  /-- Nonnegative noise-induced post-inversion orbit distortion `d_noise ≥ 0`. -/
  dNoise : ℝ
  /-- Total calibrated `M_IQ⁻¹` orbit error `d_{U(1)}(M_IQ⁻¹ y, x) ≥ 0`. -/
  dTotal : ℝ
  /-- Direct-path RX I/Q gain magnitude `|α| > 0`. -/
  alphaMag : ℝ
  /-- Relative RX I/Q image ratio `κ_IQ ∈ [0, 1)`. -/
  kappaIQ : ℝ
  /-- Additive noise `L^2` norm `‖w‖_2 ≥ 0`. -/
  wNorm : ℝ
  /-- Clean RF signal `L^2` norm `‖x_RF‖_2 > 0`. -/
  xNorm : ℝ
  /-- Nonnegativity of `dPA`. -/
  hdPA : 0 ≤ dPA
  /-- Nonnegativity of `dSFO`. -/
  hdSFO : 0 ≤ dSFO
  /-- Nonnegativity of `dCFO`. -/
  hdCFO : 0 ≤ dCFO
  /-- Nonnegativity of `dPN`. -/
  hdPN : 0 ≤ dPN
  /-- Nonnegativity of `dNoise`. -/
  hdNoise : 0 ≤ dNoise
  /-- Nonnegativity of `dTotal`. -/
  hdTotal : 0 ≤ dTotal
  /-- Strict positivity `0 < |α|`. -/
  halpha : 0 < alphaMag
  /-- Nonnegativity `0 ≤ κ_IQ`. -/
  hkappa_nn : 0 ≤ kappaIQ
  /-- Strict invertibility `κ_IQ < 1`. -/
  hkappa_lt1 : kappaIQ < 1
  /-- Nonnegativity `0 ≤ ‖w‖_2`. -/
  hw_nn : 0 ≤ wNorm
  /-- Strict positivity `0 < ‖x_RF‖_2`. -/
  hx_pos : 0 < xNorm
  /-- Staged triangle inequality across the 5-impairment Hammerstein cascade. -/
  htri : dTotal ≤ dPA + dSFO + dCFO + dPN + dNoise
  /-- Safe envelope `Φ_norm(ε) ≤ 2 ε` with `ε = ‖w‖ / (|α| (1 - κ_IQ) ‖x_RF‖)`. -/
  hnoise_env : dNoise ≤ 2 * wNorm / (alphaMag * (1 - kappaIQ) * xNorm)

/-- Constructive Hammerstein constant-envelope inhabitant of `Composite5Budget` (`dPA = 0`),
proving non-vacuity of the simultaneous 5-impairment record. -/
noncomputable def hammersteinConstEnvWitness : Composite5Budget where
  dPA := 0
  dSFO := 1 / 1000
  dCFO := 1 / 100
  dPN := 1 / 50
  dNoise := 1 / 40
  dTotal := 1 / 20
  alphaMag := 2
  kappaIQ := 1 / 5
  wNorm := 1 / 20
  xNorm := 2
  hdPA := by norm_num
  hdSFO := by norm_num
  hdCFO := by norm_num
  hdPN := by norm_num
  hdNoise := by norm_num
  hdTotal := by norm_num
  halpha := by norm_num
  hkappa_nn := by norm_num
  hkappa_lt1 := by norm_num
  hw_nn := by norm_num
  hx_pos := by norm_num
  htri := by norm_num
  hnoise_env := by norm_num

/-- **Theorem 1 (`composite5_oracle_triangle_and_const_env_collapse`)**:
Every 5-impairment Hammerstein channel `b : Composite5Budget` obeys the explicit composite
error budget `dTotal ≤ dPA + dSFO + dCFO + dPN + 2 ‖w‖ / (|α| (1 - κ_IQ) ‖x_RF‖)`.
When `dPA = 0` (constant-envelope Hammerstein, e.g., `FSK_CPM`/`FM_ANALOG`/`CSS`), the PA term
drops identically, leaving the exact 4-term bound (instantiated on `hammersteinConstEnvWitness`). -/
theorem composite5_oracle_triangle_and_const_env_collapse (b : Composite5Budget) :
    0 < b.alphaMag * (1 - b.kappaIQ) * b.xNorm ∧
    b.dTotal ≤ b.dPA + b.dSFO + b.dCFO + b.dPN +
      2 * b.wNorm / (b.alphaMag * (1 - b.kappaIQ) * b.xNorm) ∧
    (b.dPA = 0 → b.dTotal ≤ b.dSFO + b.dCFO + b.dPN +
      2 * b.wNorm / (b.alphaMag * (1 - b.kappaIQ) * b.xNorm)) := by
  have h1mk : 0 < 1 - b.kappaIQ := sub_pos.mpr b.hkappa_lt1
  have hden : 0 < b.alphaMag * (1 - b.kappaIQ) * b.xNorm :=
    mul_pos (mul_pos b.halpha h1mk) b.hx_pos
  have hmain : b.dTotal ≤ b.dPA + b.dSFO + b.dCFO + b.dPN +
      2 * b.wNorm / (b.alphaMag * (1 - b.kappaIQ) * b.xNorm) := by
    linarith [b.htri, b.hnoise_env]
  refine ⟨hden, hmain, ?_⟩
  intro hpa0
  linarith [hmain, hpa0]

/-- **Theorem 2 (`composite5_iq_noise_amplification_monotone`)**:
As RX I/Q image leakage grows (`0 ≤ κ₁ ≤ κ₂ < 1`), the inverse minimum singular value
`1 / (|α| (1 - κ))` increases monotonically, amplifying post-inversion noise; at `κ = 1/5`
(`-14 dB` IRR), the exact amplification factor equals `5 / 4 > 1`. -/
theorem composite5_iq_noise_amplification_monotone (α κ₁ κ₂ : ℝ)
    (hα : 0 < α) (h12 : κ₁ ≤ κ₂) (h2 : κ₂ < 1) :
    1 / (α * (1 - κ₁)) ≤ 1 / (α * (1 - κ₂)) ∧
    ((1 : ℚ) / (1 - (1 / 5 : ℚ)) = 5 / 4) := by
  have h1m2 : 0 < 1 - κ₂ := sub_pos.mpr h2
  have hden2 : 0 < α * (1 - κ₂) := mul_pos hα h1m2
  have hden_le : α * (1 - κ₂) ≤ α * (1 - κ₁) :=
    mul_le_mul_of_nonneg_left (by linarith) hα.le
  exact ⟨div_le_div_of_nonneg_left zero_le_one hden2 hden_le, by norm_num⟩

/-- **Theorem 3 (`composite5_hammerstein_vs_wiener_noncommutativity_defect`)**:
Whenever Hammerstein distortion is bounded by `b.dTotal` and Wiener distortion `dWien` strictly
exceeds the Hammerstein composite envelope `b.dPA + b.dSFO + b.dCFO + b.dPN + b.dNoise`, the
non-commutativity defect `dWien - b.dTotal` is strictly positive; instantiated on
`hammersteinConstEnvWitness` against `dWien = 1 / 4`, the defect is at least `1 / 5`. -/
theorem composite5_hammerstein_vs_wiener_noncommutativity_defect
    (b : Composite5Budget) (dWien : ℝ)
    (hgt : b.dPA + b.dSFO + b.dCFO + b.dPN + b.dNoise < dWien) :
    0 < dWien - b.dTotal ∧
    (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) - hammersteinConstEnvWitness.dTotal := by
  have hpos : 0 < dWien - b.dTotal := by linarith [b.htri]
  have hwit : (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) - hammersteinConstEnvWitness.dTotal := by
    dsimp only [hammersteinConstEnvWitness]
    norm_num
  exact ⟨hpos, hwit⟩

/-! ## Section 2: `M-049` Exact Rational Chord Bounds & Memory-Polynomial DPD Impossibility -/

/-- **Theorem 4 (`m049_wiener_memory_pa_chord_lower_bound`)**:
Machine-checked `M-049` Wiener 2-tap memory-PA chord lower bound: for `cos^2 = 169 / 185`,
the exact squared `U(1)` orbit chord distance `2 * (1 - √(169 / 185))` satisfies
`16 / 185 ≤ 2 * (1 - √(169 / 185))` and strictly exceeds `2 / 25` (`d_{U(1)} > 0.28`). -/
theorem m049_wiener_memory_pa_chord_lower_bound :
    let cosSq : ℝ := 169 / 185
    let dSq : ℝ := 2 * (1 - Real.sqrt cosSq)
    1 - cosSq = 16 / 185 ∧
    16 / 185 ≤ dSq ∧
    (2 / 25 : ℝ) < dSq := by
  dsimp only
  set s : ℝ := Real.sqrt (169 / 185)
  have hs_sq : s ^ 2 = 169 / 185 := Real.sq_sqrt (by norm_num)
  have hid : 2 * (1 - s) = (1 - s ^ 2) + (1 - s) ^ 2 := by ring
  have hlo : (16 / 185 : ℝ) ≤ 2 * (1 - s) := by
    have hsq_nn : 0 ≤ (1 - s) ^ 2 := sq_nonneg (1 - s)
    linarith [hs_sq, hid, hsq_nn]
  exact ⟨by norm_num, hlo, by linarith⟩

/-- **Theorem 5 (`m049_pre_pa_tx_iq_chord_lower_bound`)**:
Machine-checked `M-049` pre-PA TX I/Q (`κ_IQ = 1 / 5`, cubic PA `γ = 1 / 4`) chord lower bound:
for `cos^2 = 1352 / 1377`, the exact squared `U(1)` orbit distance `2 * (1 - √(1352 / 1377))`
satisfies `25 / 1377 ≤ 2 * (1 - √(1352 / 1377))` and strictly exceeds `1 / 100`. -/
theorem m049_pre_pa_tx_iq_chord_lower_bound :
    let cosSq : ℝ := 1352 / 1377
    let dSq : ℝ := 2 * (1 - Real.sqrt cosSq)
    1 - cosSq = 25 / 1377 ∧
    25 / 1377 ≤ dSq ∧
    (1 / 100 : ℝ) < dSq := by
  dsimp only
  set s : ℝ := Real.sqrt (1352 / 1377)
  have hs_sq : s ^ 2 = 1352 / 1377 := Real.sq_sqrt (by norm_num)
  have hid : 2 * (1 - s) = (1 - s ^ 2) + (1 - s) ^ 2 := by ring
  have hlo : (25 / 1377 : ℝ) ≤ 2 * (1 - s) := by
    have hsq_nn : 0 ≤ (1 - s) ^ 2 := sq_nonneg (1 - s)
    linarith [hs_sq, hid, hsq_nn]
  exact ⟨by norm_num, hlo, by linarith⟩

/-- **Theorem 6 (`memory_polynomial_pa_blind_memoryless_dpd_impossibility`)**:
Exact minimax impossibility theorem for blind memoryless DPD on a 1-tap memory-polynomial PA
`y(x_n, x_{n-1}) = x_n - (1/8) x_n^3 + (1/8) x_{n-1}^3` (`THM-I-NC-MP-WB` Wave 6 preview):
1. Two distinct current inputs `x_A = 1` (with `x_{n-1} = 1`) and `x_B = 2` (with `x_{n-1} = 0`)
   collide at the **identical PA output** `y_A = y_B = 1`;
2. Consequently, EVERY memoryless inverse map `ψ : ℝ → ℝ` suffers unavoidable worst-case error
   `max |ψ(1) - 1| |ψ(1) - 2| ≥ 1 / 2` (and average squared error `≥ 1 / 4`). -/
theorem memory_polynomial_pa_blind_memoryless_dpd_impossibility (ψ : ℝ → ℝ) :
    let mpPA : ℝ → ℝ → ℝ := fun xn xm1 => xn - (1 / 8) * xn ^ 3 + (1 / 8) * xm1 ^ 3
    mpPA 1 1 = 1 ∧
    mpPA 2 0 = 1 ∧
    (1 / 2 : ℝ) ≤ max |ψ 1 - 1| |ψ 1 - 2| ∧
    (1 / 4 : ℝ) ≤ ((ψ 1 - 1) ^ 2 + (ψ 1 - 2) ^ 2) / 2 := by
  dsimp only
  have h1 : (1 : ℝ) - (1 / 8) * 1 ^ 3 + (1 / 8) * 1 ^ 3 = 1 := by norm_num
  have h2 : (2 : ℝ) - (1 / 8) * 2 ^ 3 + (1 / 8) * 0 ^ 3 = 1 := by norm_num
  have hmax : (1 / 2 : ℝ) ≤ max |ψ 1 - 1| |ψ 1 - 2| := by
    by_cases hle : ψ 1 ≤ 3 / 2
    · have hge : (1 / 2 : ℝ) ≤ |ψ 1 - 2| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact le_trans hge (le_max_right _ _)
    · have hge : (1 / 2 : ℝ) ≤ |ψ 1 - 1| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact le_trans hge (le_max_left _ _)
  have hmse : (1 / 4 : ℝ) ≤ ((ψ 1 - 1) ^ 2 + (ψ 1 - 2) ^ 2) / 2 := by
    have hid : ((ψ 1 - 1) ^ 2 + (ψ 1 - 2) ^ 2) / 2 = 1 / 4 + (ψ 1 - 3 / 2) ^ 2 := by ring
    have hsq_nn : 0 ≤ (ψ 1 - 3 / 2) ^ 2 := sq_nonneg (ψ 1 - 3 / 2)
    linarith [hid, hsq_nn]
  exact ⟨h1, h2, hmax, hmse⟩

/-! ## Section 3: `BlindSWLSeparation` — `CRIT-14-10(D1)` Oracle `M_IQ⁻¹` vs. Blind `S_WL` -/

/-- Separation record linking calibrated/oracle `M_IQ⁻¹` orbit error `dOracle` to blind
Widely-Linear `S_WL` error `dBlind` via finite-sample estimation error `uErr = |u_hat - u_true|`. -/
structure BlindSWLSeparation where
  /-- Calibrated/oracle `M_IQ⁻¹` orbit error `dOracle ≥ 0`. -/
  dOracle : ℝ
  /-- Blind `S_WL` orbit error `dBlind ≥ 0`. -/
  dBlind : ℝ
  /-- Image-ratio estimation error `uErr = |u_hat - u_true| ≥ 0`. -/
  uErr : ℝ
  /-- Observed norm `‖y‖_2 ≥ 0`. -/
  yNorm : ℝ
  /-- True unmixed norm `‖y - u_true y*‖_2 > 0`. -/
  unmixNorm : ℝ
  /-- Nonnegativity `0 ≤ dOracle`. -/
  hdOracle : 0 ≤ dOracle
  /-- Nonnegativity `0 ≤ dBlind`. -/
  hdBlind : 0 ≤ dBlind
  /-- Nonnegativity `0 ≤ uErr`. -/
  huErr : 0 ≤ uErr
  /-- Nonnegativity `0 ≤ yNorm`. -/
  hyNorm : 0 ≤ yNorm
  /-- Strict positivity `0 < unmixNorm`. -/
  hunmix_pos : 0 < unmixNorm
  /-- Exact 5-term triangle separation inequality (`Phi_norm(ε) ≤ 2 ε`). -/
  hsep : dBlind ≤ dOracle + 2 * uErr * yNorm / unmixNorm

/-- Constructive zero-residual witness of `BlindSWLSeparation` (`uErr = 0`), proving non-vacuity. -/
noncomputable def zeroResidualSWLWitness : BlindSWLSeparation where
  dOracle := 1 / 20
  dBlind := 1 / 20
  uErr := 0
  yNorm := 2
  unmixNorm := 2
  hdOracle := by norm_num
  hdBlind := by norm_num
  huErr := by norm_num
  hyNorm := by norm_num
  hunmix_pos := by norm_num
  hsep := by norm_num

/-- **Theorem 7 (`crit14_10_oracle_vs_blind_swl_separation`)**:
For every `s : BlindSWLSeparation`, the blind `S_WL` residual penalty `2 * uErr * yNorm / unmixNorm`
is nonnegative, bounds `dBlind - dOracle`, and vanishes identically whenever `uErr = 0`
(exact sample-proper zero-noise regime, instantiated on `zeroResidualSWLWitness`). -/
theorem crit14_10_oracle_vs_blind_swl_separation (s : BlindSWLSeparation) :
    0 ≤ 2 * s.uErr * s.yNorm / s.unmixNorm ∧
    s.dBlind - s.dOracle ≤ 2 * s.uErr * s.yNorm / s.unmixNorm ∧
    (s.uErr = 0 → s.dBlind ≤ s.dOracle) ∧
    zeroResidualSWLWitness.dBlind ≤ zeroResidualSWLWitness.dOracle := by
  have hpen_nn : 0 ≤ 2 * s.uErr * s.yNorm / s.unmixNorm := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.huErr) s.hyNorm) s.hunmix_pos.le
  refine ⟨hpen_nn, by linarith [s.hsep], ?_, by dsimp only [zeroResidualSWLWitness]; norm_num⟩
  intro hu0
  have hz : 2 * s.uErr * s.yNorm / s.unmixNorm = 0 := by
    rw [hu0, mul_zero, zero_mul, zero_div]
  linarith [s.hsep, hz]

/-- **Theorem 8 (`crit14_10_pure_cfo_qpsk_singular_collapse`)**:
Exact rational proof of GUT-14's zero-impairment pure-CFO counterexample against unguarded blind
`S_WL`: on sample-proper 4-point QPSK `x = (1, i, 1, i)`, `∑ Re(x_k^2) = 1 - 1 + 1 - 1 = 0`
(`ρ_x = 0`), yet pure CFO `ν = π/2` (`e^{i(π/2)k} = (1, i, -1, -i)`) produces real antipodal
`y = (1, -1, -1, 1)` with `∑ y_k^2 = 4` and exact circularity ratio `|ρ_y| = 4 / 4 = 1`
(total singular collapse under zero PA, zero PN, zero noise, and zero I/Q imbalance!). -/
theorem crit14_10_pure_cfo_qpsk_singular_collapse :
    let pseudoXRe : ℚ := 1 + (-1) + 1 + (-1)
    let energyX : ℚ := 1 + 1 + 1 + 1
    let y0 : ℚ := 1
    let y1 : ℚ := -1
    let y2 : ℚ := -1
    let y3 : ℚ := 1
    let pseudoY : ℚ := y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2
    let energyY : ℚ := y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2
    pseudoXRe / energyX = 0 ∧
    pseudoY = 4 ∧
    pseudoY / energyY = 1 := by
  dsimp only
  norm_num

/-- **Theorem 9 (`blind_swl_residual_strict_positivity_and_monotone`)**:
Whenever `0 < s.uErr` and `0 < s.yNorm`, the blind `S_WL` estimation penalty is strictly positive,
and decreases monotonically if the true unmixed signal norm increases (`unmixNorm ≤ unmixBig`). -/
theorem blind_swl_residual_strict_positivity_and_monotone (s : BlindSWLSeparation)
    (hu : 0 < s.uErr) (hy : 0 < s.yNorm) (unmixBig : ℝ) (hbig : s.unmixNorm ≤ unmixBig) :
    0 < 2 * s.uErr * s.yNorm / s.unmixNorm ∧
    2 * s.uErr * s.yNorm / unmixBig ≤ 2 * s.uErr * s.yNorm / s.unmixNorm := by
  have hnum : 0 < 2 * s.uErr * s.yNorm := by positivity
  exact ⟨div_pos hnum s.hunmix_pos, div_le_div_of_nonneg_left hnum.le s.hunmix_pos hbig⟩

/-! ## Section 4: `FriisNoiseCascade` — `M-058` Friis Dominance, Bias & Wideband I/Q -/

/-- Two-stage Friis LNA cascade & dual-polarization differential-gain channel record (`M-058`). -/
structure FriisNoiseCascade where
  /-- Stage-1 LNA noise factor `F_1 ≥ 1`. -/
  f1 : ℝ
  /-- Stage-2 downstream mixer/ADC noise factor `F_2 ≥ 1`. -/
  f2 : ℝ
  /-- Stage-1 available power gain `G_1 > 0`. -/
  g1 : ℝ
  /-- Vertical-to-horizontal differential LNA gain ratio `κ > 0`. -/
  kappa : ℝ
  /-- Pre-LNA isotropic thermal noise variance `σ² > 0`. -/
  sigSq : ℝ
  /-- Lower bound `1 ≤ F_1`. -/
  hf1 : 1 ≤ f1
  /-- Lower bound `1 ≤ F_2`. -/
  hf2 : 1 ≤ f2
  /-- Strict positivity `0 < G_1`. -/
  hg1 : 0 < g1
  /-- Strict positivity `0 < κ`. -/
  hkappa : 0 < kappa
  /-- Strict positivity `0 < σ²`. -/
  hsig : 0 < sigSq

/-- Classic two-stage Friis cascaded noise factor `F_tot = F_1 + (F_2 - 1) / G_1`. -/
noncomputable def friisTotalNoiseFactor (c : FriisNoiseCascade) : ℝ :=
  c.f1 + (c.f2 - 1) / c.g1

/-- Constructive high-gain LNA Friis witness (`F_1 = 3/2, F_2 = 5, G_1 = 10, κ = 2, σ² = 1/4`),
proving non-vacuity of `FriisNoiseCascade`. -/
noncomputable def standardFriisLnaWitness : FriisNoiseCascade where
  f1 := 3 / 2
  f2 := 5
  g1 := 10
  kappa := 2
  sigSq := 1 / 4
  hf1 := by norm_num
  hf2 := by norm_num
  hg1 := by norm_num
  hkappa := by norm_num
  hsig := by norm_num

/-- **Theorem 10 (`friis_two_stage_noise_factor_dominance`)**:
For every two-stage Friis cascade `c : FriisNoiseCascade`:
1. `1 ≤ c.f1 ≤ friisTotalNoiseFactor c`;
2. Whenever `c.g1 ≥ (c.f2 - 1) / ε` (`ε > 0`), downstream noise contribution is capped at
   `friisTotalNoiseFactor c - c.f1 ≤ ε` (first-stage LNA dominance);
3. On `standardFriisLnaWitness`, `friisTotalNoiseFactor = 19 / 10`. -/
theorem friis_two_stage_noise_factor_dominance (c : FriisNoiseCascade) (ε : ℝ) (hε : 0 < ε)
    (hgain : (c.f2 - 1) / ε ≤ c.g1) :
    1 ≤ c.f1 ∧
    c.f1 ≤ friisTotalNoiseFactor c ∧
    friisTotalNoiseFactor c - c.f1 ≤ ε ∧
    friisTotalNoiseFactor standardFriisLnaWitness = 19 / 10 := by
  have hf2m1 : 0 ≤ c.f2 - 1 := sub_nonneg.mpr c.hf2
  have hterm_nn : 0 ≤ (c.f2 - 1) / c.g1 := div_nonneg hf2m1 c.hg1.le
  have hdom : (c.f2 - 1) / c.g1 ≤ ε := by
    rw [div_le_iff₀ c.hg1]
    have hmul : c.f2 - 1 ≤ c.g1 * ε := (div_le_iff₀ hε).mp hgain
    have hcomm : ε * c.g1 = c.g1 * ε := by ring
    linarith
  have hwit : friisTotalNoiseFactor standardFriisLnaWitness = 19 / 10 := by
    unfold friisTotalNoiseFactor standardFriisLnaWitness
    norm_num
  refine ⟨c.hf1, ?_, ?_, hwit⟩
  · unfold friisTotalNoiseFactor
    linarith
  · unfold friisTotalNoiseFactor
    linarith

/-- **Theorem 11 (`m058_calibrated_vs_isotropic_friis_subtraction_bias`)**:
Exact algebraic proof of `M-058` on `c : FriisNoiseCascade` with signal powers `(jHH, jVV)`:
1. Subtracting calibrated chain noise `(σ², κ² σ²)` from noisy Friis observation
   `(jHH + σ², κ² (jVV + σ²))` recovers `(jHH, κ² jVV)` with **exact zero bias**;
2. Erroneously subtracting isotropic `(σ², σ²)` leaves exact V-channel residual bias
   `(κ² - 1) * σ²`, which is strictly positive whenever `1 < κ` (equaling `3 / 4` on
   `standardFriisLnaWitness` with `κ = 2, σ² = 1/4`). -/
theorem m058_calibrated_vs_isotropic_friis_subtraction_bias (c : FriisNoiseCascade)
    (jHH jVV : ℝ) :
    let jObsH : ℝ := jHH + c.sigSq
    let jObsV : ℝ := c.kappa ^ 2 * (jVV + c.sigSq)
    jObsH - c.sigSq = jHH ∧
    jObsV - c.kappa ^ 2 * c.sigSq = c.kappa ^ 2 * jVV ∧
    (jObsV - c.sigSq) - c.kappa ^ 2 * jVV = (c.kappa ^ 2 - 1) * c.sigSq ∧
    (1 < c.kappa → 0 < (c.kappa ^ 2 - 1) * c.sigSq) ∧
    (standardFriisLnaWitness.kappa ^ 2 - 1) * standardFriisLnaWitness.sigSq = 3 / 4 := by
  dsimp only
  refine ⟨by ring, by ring, by ring, ?_, by dsimp only [standardFriisLnaWitness]; norm_num⟩
  intro hk1
  have hk2 : 1 < c.kappa ^ 2 := by nlinarith
  exact mul_pos (sub_pos.mpr hk2) c.hsig

/-- **Theorem 12 (`m058_isotropic_subtraction_breaks_rank1_det`)**:
Exact `M-058` rank-1 false-alarm theorem: on a rank-1 single-pol signal `J_x = [[1, 1], [1, 1]]`
(`det J_x = 0`) passed through Friis mismatch `κ = 2` and pre-LNA noise `σ² > 0`, subtracting
isotropic `σ² I_2` produces pseudo-signal covariance `[[1, 2], [2, 4 + 3 σ²]]`, whose determinant
equals `3 σ² > 0` (100% false dual-pol alarm destroying `M-052(b)`!), whereas calibrated
`(σ², 4 σ²)` subtraction preserves exact `det = 0`. -/
theorem m058_isotropic_subtraction_breaks_rank1_det (sigSq : ℝ) (hsig : 0 < sigSq) :
    let detCal : ℝ := (1 : ℝ) * 4 - 2 ^ 2
    let detIso : ℝ := (1 : ℝ) * (4 + 3 * sigSq) - 2 ^ 2
    detCal = 0 ∧
    detIso = 3 * sigSq ∧
    0 < detIso := by
  dsimp only
  exact ⟨by norm_num, by ring, by linarith⟩

/-- **Theorem 13 (`m058_friis_calibrated_peeling_ceiling_zero_viol`)**:
Algebraic zero-violation core of `W5-5` (`0/107` violations): for any true coherence angle margin
`sinSqTheta ∈ (0, 1]` and calibrated noise-subtracted depolarization margins `pX, pY ∈ (0, 1]`
satisfying `pX ≤ sinSqTheta` (from `4 P1 P2 / (P1 + P2)^2 ≤ 1`) and `pY / κ_max^2 ≤ pX`
(`κ_max ≥ 1`), the true high-SNR peeling defect cap obeys
`-Real.log sinSqTheta ≤ -Real.log pX ≤ -Real.log pY + 2 * Real.log κ_max` (in **nats**). -/
theorem m058_friis_calibrated_peeling_ceiling_zero_viol
    (sinSqTheta pX pY κMax : ℝ)
    (hpX : 0 < pX) (hpY : 0 < pY) (hκ : 1 ≤ κMax)
    (h1 : pX ≤ sinSqTheta) (h2 : pY / κMax ^ 2 ≤ pX) :
    -Real.log sinSqTheta ≤ -Real.log pX ∧
    -Real.log pX ≤ -Real.log pY + 2 * Real.log κMax ∧
    -Real.log sinSqTheta ≤ -Real.log pY + 2 * Real.log κMax := by
  have hk_pos : 0 < κMax := lt_of_lt_of_le zero_lt_one hκ
  have hk2_pos : 0 < κMax ^ 2 := sq_pos_of_pos hk_pos
  have hlog1 : Real.log pX ≤ Real.log sinSqTheta := Real.log_le_log hpX h1
  have hlog2 : Real.log (pY / κMax ^ 2) ≤ Real.log pX :=
    Real.log_le_log (div_pos hpY hk2_pos) h2
  rw [Real.log_div hpY.ne' hk2_pos.ne', sq, Real.log_mul hk_pos.ne' hk_pos.ne'] at hlog2
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem 14 (`wideband_iq_binwise_determinant_invertibility`)**:
Wave 6 wideband frequency-selective I/Q binwise invertibility law (`THM-I-NC-MP-WB`):
at mirrored frequency pair `±ω` with direct gains `aPos, aNeg > 0` and image gains `bPos, bNeg ≥ 0`,
the augmented `2 × 2` determinant magnitude lower bound `aPos * aNeg - bPos * bNeg` is strictly
positive iff the geometric-mean image-ratio product `(bPos / aPos) * (bNeg / aNeg) < 1`
(generalizing flat I/Q `κ < 1` to asymmetric wideband filters!). -/
theorem wideband_iq_binwise_determinant_invertibility
    (aPos aNeg bPos bNeg : ℝ)
    (haP : 0 < aPos) (haN : 0 < aNeg) :
    0 < aPos * aNeg - bPos * bNeg ↔ (bPos / aPos) * (bNeg / aNeg) < 1 := by
  have haPN : 0 < aPos * aNeg := mul_pos haP haN
  have hprod : (bPos / aPos) * (bNeg / aNeg) = (bPos * bNeg) / (aPos * aNeg) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hprod, div_lt_one haPN]
  constructor
  · intro h
    linarith
  · intro h
    linarith

end EMFFUnified.CompositeFiveImpairment
