/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.PeelingConservation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Wideband Multipath STF Peeling, Parseval CP-Deficit & Fail-Closed DoP Guards

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization (Module #42,
`EMFFUnified/WidebandMultipathStiefel.lean`) aligned 1:1 with GUT-12 Wave 5
(`modules/GUT_12_W5_wideband_multipath_stf_peeling.md`,
`certificates/check_gut12_w5_multipath_stf.py`,
`v60_prototype/cochannel_stiefel_separator.py`, and exhibits `M-057`, `M-058`, `M-062A`):
1. **Wideband Beam-Squint `1/8` Null & Multipath `1/(1 + ρ)` Monotonicity (`Thm W5.2`–`W5.3`)**:
   Exact beam-squint detuning, exact `M_ant = 8, f_rel = 1/8` sine null, exact NLOS-to-LOS
   coherence law `μ_MP^2 = 1/(1 + ρ)`, and uniform cap `ln(1 + 1/ρ)` strict antitonicity.
2. **`CRIT-14-10(A)` Exact 16-Bin DFT Parseval CP-Deficit Energy Conservation (`Thm W5.4`)**:
   Per-tap Parseval identity `(1 - α)^2 p + α(1 - α) p + α p = p`, strict separation
   `P_ICI,freq < P_wrap`, exact 16-bin 6-tap rational conservation
   `7983/8192 + 97/8192 + 7/512 = 1` with `SINR = 7983/209`, and multi-tap vs. single-tap sign flip.
3. **`M-057` Near-Singular Gram Floor (`1/10202`) & Conjugate-Mirror Guard Algebra**:
   Exact `2 × 2` Gram determinant `1 - (100/101)^2 = 201/10201 > 1/10202`, uncorrelated circular
   mirror MSE penalty, and scalar Hann-Wiener fallback additive conservation.
4. **`M-058` & `M-062A` Noise-Floor-Corrected DoP Fail-Closed Algebra**:
   AWGN raw DoP dilution `P_s / (P_s + 2 σ^2) < 1` (`2/3` at `SNR = 4`), exact noise-subtraction
   restoration `P_DoP = 1`, Friis `6 dB` naive bypass `5/11 < 1`, and universal conservative
   `κ_max^2 σ^2` fail-closed theorem closing `M-058` and `M-062A`.

Strict Lean v4.36.0 GREEN hygiene: zero `sorry`, zero custom axioms, zero `field_simp`,
zero `try`, zero `<;>`, zero unused variables, all logs in **nats** (`Real.log`).
-/

@[expose] public section

namespace EMFFUnified.WidebandMultipathStiefel

/-! ## Section 1: Wideband Beam-Squint `1/8` Null & Multipath `1/(1 + ρ)` Monotonicity -/

section WidebandSquintAndMultipath

/-- Exact wideband beam-squint electrical-spacing detuning identity: when center-band spacing
hits a grating-lobe resonance `κ_0 * Δu = q`, subcarrier offset `f_rel = f_n / f_c` detunes the
phase argument to `q + q * f_rel`. -/
theorem beam_squint_grating_detune_exact (kappa0 du q fRel : ℝ) (hres : kappa0 * du = q) :
    (kappa0 * (1 + fRel)) * du = q + q * fRel := by
  have hrew : (kappa0 * (1 + fRel)) * du = (kappa0 * du) * (1 + fRel) := by ring
  rw [hrew, hres]
  ring

/-- **Theorem W5.2 Exact `M_ant = 8` Beam-Squint First Null at `f_rel = 1/8`**:
On the `M-047` grating-lobe witness (`M_ant = 8, κ_0 = 1, Δu = 1`), the relative subcarrier offset
`f_rel = 1/8` drives the Dirichlet numerator `sin(π * 8 * (1/8)) = sin(π) = 0` identically. -/
theorem beam_squint_null_at_one_eighth :
    (8 : ℝ) * (1 * (1 / 8)) = 1 ∧ Real.sin (Real.pi * ((8 : ℝ) * (1 * (1 / 8)))) = 0 := by
  have hprod : (8 : ℝ) * (1 * (1 / 8)) = 1 := by norm_num
  refine ⟨hprod, ?_⟩
  rw [hprod, mul_one]
  exact Real.sin_pi

/-- Multipath NLOS-to-LOS squared spatial coherence `μ_MP^2(ρ) = 1 / (1 + ρ)` for co-directional
LOS emitters broken by an orthogonal scatterer of power ratio `ρ = |β_scat|^2 / |β_LOS|^2 ≥ 0`. -/
noncomputable def multipathCoherenceSq (rho : ℝ) : ℝ :=
  1 / (1 + rho)

/-- Multipath uniform high-SNR peeling defect cap `Ξ_MP,cap(ρ) = ln(1 + 1/ρ)` (in **nats**). -/
noncomputable def multipathDefectCap (rho : ℝ) : ℝ :=
  Real.log (1 + 1 / rho)

/-- **Theorem W5.3 Exact Scattering Bounds & Complement Identity**:
For every positive NLOS-to-LOS scattering ratio `ρ > 0`:
1. `0 < μ_MP^2(ρ) < 1`;
2. `1 - μ_MP^2(ρ) = ρ / (1 + ρ)`;
3. `(1 - μ_MP^2(ρ)) * (1 + 1 / ρ) = 1` (so `-ln(1 - μ_MP^2(ρ)) = ln(1 + 1 / ρ)`). -/
theorem multipath_coherence_sq_bounds {rho : ℝ} (hrho : 0 < rho) :
    0 < multipathCoherenceSq rho ∧
      multipathCoherenceSq rho < 1 ∧
      1 - multipathCoherenceSq rho = rho / (1 + rho) ∧
      (1 - multipathCoherenceSq rho) * (1 + 1 / rho) = 1 := by
  unfold multipathCoherenceSq
  have h1p : 0 < 1 + rho := by linarith
  have h1p_ne : 1 + rho ≠ 0 := ne_of_gt h1p
  have hrho_ne : rho ≠ 0 := ne_of_gt hrho
  have hpos : 0 < 1 / (1 + rho) := by positivity
  have hlt1 : 1 / (1 + rho) < 1 := by
    have hmul : (1 / (1 + rho)) * (1 + rho) < 1 * (1 + rho) := by
      rw [one_div_mul_cancel h1p_ne]
      linarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt h1p)
  have hcomp : 1 - 1 / (1 + rho) = rho / (1 + rho) := by
    have hmul : (1 - 1 / (1 + rho)) * (1 + rho) = (rho / (1 + rho)) * (1 + rho) := by
      rw [sub_mul, one_mul, one_div_mul_cancel h1p_ne, div_mul_cancel₀ rho h1p_ne]
      ring
    exact mul_right_cancel₀ h1p_ne hmul
  have hinv : (1 - 1 / (1 + rho)) * (1 + 1 / rho) = 1 := by
    rw [hcomp]
    have hmul : (rho / (1 + rho) * (1 + 1 / rho)) * (1 + rho) = 1 * (1 + rho) := by
      rw [mul_right_comm, div_mul_cancel₀ rho h1p_ne, mul_add, mul_one,
        mul_one_div_cancel hrho_ne]
      ring
    exact mul_right_cancel₀ h1p_ne hmul
  exact ⟨hpos, hlt1, hcomp, hinv⟩

/-- **Strict Monotonicity of Multipath Scattering Attenuation**:
Increasing the NLOS-to-LOS scattering power ratio `0 ≤ ρ_1 < ρ_2` strictly reduces co-directional
spatial coherence `μ_MP^2(ρ_2) < μ_MP^2(ρ_1)`. -/
theorem multipath_coherence_sq_strictAnti {rho1 rho2 : ℝ} (h0 : 0 ≤ rho1) (hlt : rho1 < rho2) :
    multipathCoherenceSq rho2 < multipathCoherenceSq rho1 := by
  unfold multipathCoherenceSq
  have h1 : 0 < 1 + rho1 := by linarith
  have h2 : 0 < 1 + rho2 := by linarith
  have hprod : 0 < (1 + rho1) * (1 + rho2) := mul_pos h1 h2
  have hmul :
      (1 / (1 + rho2)) * ((1 + rho1) * (1 + rho2)) <
        (1 / (1 + rho1)) * ((1 + rho1) * (1 + rho2)) := by
    rw [mul_left_comm, one_div_mul_cancel (ne_of_gt h2), mul_one]
    rw [← mul_assoc, one_div_mul_cancel (ne_of_gt h1), one_mul]
    linarith
  exact lt_of_mul_lt_mul_right hmul (le_of_lt hprod)

/-- **Strict Antitonicity & Exact Benchmarks of Multipath Defect Cap**:
For `0 < ρ_1 < ρ_2`, `0 < Ξ_MP,cap(ρ_2) < Ξ_MP,cap(ρ_1)` (in **nats**), attaining exact values
`Ξ_MP,cap(1) = ln 2` and `Ξ_MP,cap(1/10) = ln 11`. -/
theorem multipath_cap_strictAnti_and_values {rho1 rho2 : ℝ} (h1 : 0 < rho1) (hlt : rho1 < rho2) :
    0 < multipathDefectCap rho2 ∧
      multipathDefectCap rho2 < multipathDefectCap rho1 ∧
      multipathDefectCap 1 = Real.log 2 ∧
      multipathDefectCap (1 / 10) = Real.log 11 := by
  unfold multipathDefectCap
  have h2 : 0 < rho2 := lt_trans h1 hlt
  have harg2_gt1 : 1 < 1 + 1 / rho2 := by
    have hinv2 : 0 < 1 / rho2 := by positivity
    linarith
  have harg2_pos : 0 < 1 + 1 / rho2 := by linarith
  have hinv_lt : 1 / rho2 < 1 / rho1 := by
    have hprod : 0 < rho1 * rho2 := mul_pos h1 h2
    have hmul : (1 / rho2) * (rho1 * rho2) < (1 / rho1) * (rho1 * rho2) := by
      rw [mul_left_comm, one_div_mul_cancel (ne_of_gt h2), mul_one]
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt h1), one_mul]
      linarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hprod)
  have harg_lt : 1 + 1 / rho2 < 1 + 1 / rho1 := by linarith
  refine ⟨Real.log_pos harg2_gt1, Real.log_lt_log harg2_pos harg_lt, ?_, ?_⟩
  · have hv : (1 : ℝ) + 1 / 1 = 2 := by norm_num
    rw [hv]
  · have hv : (1 : ℝ) + 1 / (1 / 10) = 11 := by norm_num
    rw [hv]

end WidebandSquintAndMultipath

/-! ## Section 2: `CRIT-14-10(A)` Exact 16-Bin DFT Parseval CP-Deficit Energy Conservation -/

section ParsevalCyclicPrefix

/-- Per-tap frequency-domain signal retention power `(1 - α)^2 p`. -/
def cpTapSig (alpha p : ℝ) : ℝ := (1 - alpha) ^ 2 * p

/-- Per-tap frequency-domain off-diagonal ICI power `α (1 - α) p`. -/
def cpTapICIFreq (alpha p : ℝ) : ℝ := alpha * (1 - alpha) * p

/-- Per-tap previous-symbol ISI power (= missing time-domain wrap energy `P_wrap`) `α p`. -/
def cpTapISI (alpha p : ℝ) : ℝ := alpha * p

/-- **Theorem W5.4 Exact Per-Tap Parseval Energy Conservation (`cp_parseval_tap_conservation`)**:
For every tap excess fraction `α` and tap power `p`, frequency-domain diagonal signal power,
off-diagonal ICI power, and previous-symbol ISI power sum identically to `p`:
`P_sig + P_ICI,freq + P_ISI = p`, and total leakage
`P_ICI,freq + P_ISI = α (2 - α) p = p - P_sig`. -/
theorem cp_parseval_tap_conservation (alpha p : ℝ) :
    cpTapSig alpha p + cpTapICIFreq alpha p + cpTapISI alpha p = p ∧
      cpTapICIFreq alpha p + cpTapISI alpha p = alpha * (2 - alpha) * p ∧
      cpTapICIFreq alpha p + cpTapISI alpha p = p - cpTapSig alpha p := by
  unfold cpTapSig cpTapICIFreq cpTapISI
  exact ⟨by ring, by ring, by ring⟩

/-- **Exact Strict Separation `P_ICI,freq < P_wrap` (`cp_ici_freq_strictly_lt_wrap`)**:
For every excess tap `α > 0` with `p > 0`, frequency-domain off-diagonal ICI power is strictly
smaller than time-domain missing-wrap energy `P_wrap = P_ISI` by exact deficit `α^2 p > 0`. -/
theorem cp_ici_freq_strictly_lt_wrap {alpha p : ℝ} (ha0 : 0 < alpha) (hp : 0 < p) :
    cpTapISI alpha p - cpTapICIFreq alpha p = alpha ^ 2 * p ∧
      cpTapICIFreq alpha p < cpTapISI alpha p := by
  unfold cpTapICIFreq cpTapISI
  have hdiff : alpha * p - alpha * (1 - alpha) * p = alpha ^ 2 * p := by ring
  have hpos : 0 < alpha ^ 2 * p := mul_pos (sq_pos_of_pos ha0) hp
  exact ⟨hdiff, by linarith⟩

/-- **Exact 16-Bin 6-Tap Rational Parseval Witness (`cp_six_tap_exact_parseval`)**:
For `N_sc = 16, L_cp = 2` and normalized rational tap powers `(1/2, 1/4, 1/8, 1/16, 1/32, 1/32)`
(`α_l = 0, 0, 0, 1/16, 2/16, 3/16`), exact Parseval conservation holds:
`P_sig = 7983/8192`, `P_ICI,freq = 97/8192`, `P_ISI = 7/512`, `P_sig + P_ICI,freq + P_ISI = 1`,
`P_leak,freq = 209/8192`, and `SINR_ceil = 7983/209`. -/
theorem cp_six_tap_exact_parseval :
    let pSig : ℝ :=
      cpTapSig 0 (1 / 2) + cpTapSig 0 (1 / 4) + cpTapSig 0 (1 / 8) +
        cpTapSig (1 / 16) (1 / 16) + cpTapSig (2 / 16) (1 / 32) + cpTapSig (3 / 16) (1 / 32)
    let pICIf : ℝ :=
      cpTapICIFreq 0 (1 / 2) + cpTapICIFreq 0 (1 / 4) + cpTapICIFreq 0 (1 / 8) +
        cpTapICIFreq (1 / 16) (1 / 16) + cpTapICIFreq (2 / 16) (1 / 32) +
          cpTapICIFreq (3 / 16) (1 / 32)
    let pISI : ℝ :=
      cpTapISI 0 (1 / 2) + cpTapISI 0 (1 / 4) + cpTapISI 0 (1 / 8) +
        cpTapISI (1 / 16) (1 / 16) + cpTapISI (2 / 16) (1 / 32) + cpTapISI (3 / 16) (1 / 32)
    pSig = 7983 / 8192 ∧
      pICIf = 97 / 8192 ∧
      pISI = 7 / 512 ∧
      pSig + pICIf + pISI = 1 ∧
      pICIf + pISI = 209 / 8192 ∧
      pSig / (pICIf + pISI) = 7983 / 209 := by
  dsimp only
  unfold cpTapSig cpTapICIFreq cpTapISI
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **`CRIT-14-10(A)` Multi-Tap vs. Single-Tap Naive-Proxy Sign-Flip Theorem**:
Let `p1 = ∑ α_l |h_l|^2` and `p2 = ∑ α_l^2 |h_l|^2`, so `P_sig = 1 - 2 p1 + p2` and
`P_leak = 2 p1 - p2`. Comparing true Parseval `P_sig / P_leak` against the conflated proxy
`(1 - p1) / (2 p1)`:
1. General multi-tap cross-multiplied difference equals `p2 (1 + p1) - 2 p1^2`, which is
   strictly POSITIVE on the 6-tap witness (`505/14 < 7983/209`: naive underestimates);
2. On ANY single excess tap (`p1 = α, p2 = α^2`), it collapses to `-(α^2 (1 - α)) < 0`
   for all `0 < α < 1`, attaining `1/3 < 1/2` (`+50%` overstatement!) at `α = 1/2`. -/
theorem cp_naive_proxy_sign_flip (alpha p1 p2 : ℝ) :
    (1 - 2 * p1 + p2) * (2 * p1) - (1 - p1) * (2 * p1 - p2) = p2 * (1 + p1) - 2 * p1 ^ 2 ∧
      (1 - alpha) ^ 2 * (2 * alpha) - (1 - alpha) * (alpha * (2 - alpha)) =
        -(alpha ^ 2 * (1 - alpha)) ∧
      (505 / 14 : ℝ) < 7983 / 209 ∧
      ((1 - (1 / 2 : ℝ)) ^ 2) / ((1 / 2) * (2 - (1 / 2))) = 1 / 3 ∧
      (1 - (1 / 2 : ℝ)) / (2 * (1 / 2)) = 1 / 2 ∧
      (1 / 3 : ℝ) < 1 / 2 := by
  exact ⟨by ring, by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Sufficient Cyclic Prefix Zero-Leakage Corollary (`cp_sufficient_zero_leak`)**:
When `α = 0` (`L_max ≤ L_cp`), `P_sig = p` and both `P_ICI,freq` and `P_ISI` vanish identically. -/
theorem cp_sufficient_zero_leak (p : ℝ) :
    cpTapSig 0 p = p ∧ cpTapICIFreq 0 p = 0 ∧ cpTapISI 0 p = 0 := by
  unfold cpTapSig cpTapICIFreq cpTapISI
  exact ⟨by ring, by ring, by ring⟩

end ParsevalCyclicPrefix

/-! ## Section 3: `M-057` Near-Singular Gram Floor (`1/10202`) & Conjugate-Mirror Guard -/

section ExhibitM057Guard

/-- **`M-057` Near-Singular `2 × 2` Gram Floor (`m057_near_singular_gram_floor`)**:
For `μ = 100/101`, the unit-diagonal `2 × 2` Gram matrix `[[1, μ], [μ, 1]]` has minimum eigenvalue
`1 - μ = 1/101`, exact determinant `1 - μ^2 = 201/10201`, strictly exceeds the `1/10202` floor
(`1 / (1 + 101^2) = 1/10202 < 201/10201`), and has inverse diagonal `10201/201 > 50`. -/
theorem m057_near_singular_gram_floor :
    (1 : ℝ) - 100 / 101 = 1 / 101 ∧
      (1 : ℝ) - (100 / 101) ^ 2 = 201 / 10201 ∧
      (1 : ℝ) / (1 + 101 ^ 2) = 1 / 10202 ∧
      (1 : ℝ) / 10202 < 1 - (100 / 101) ^ 2 ∧
      (50 : ℝ) < 1 / (1 - (100 / 101) ^ 2) := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **`M-057` Uncorrelated Circular Mirror MSE Penalty (`m057_uncorrelated_mirror_mse_penalty`)**:
When an emitter is circular (`Re⟨s, s_mir⟩ = 0`, power `P_s > 0`), blindly averaging the
uncorrelated mirror branch `(s + s_mir) / 2` suffers exact mean-square error `P_s / 2 > 0` even at
zero noise, motivating the mandatory `|ρ_mir| ≥ τ_mir` conjugate-mirror coherence guard. -/
theorem m057_uncorrelated_mirror_mse_penalty {pSig : ℝ} (hp : 0 < pSig) :
    (1 / 2 : ℝ) ^ 2 * pSig + (1 / 2 : ℝ) ^ 2 * pSig = pSig / 2 ∧ 0 < pSig / 2 := by
  exact ⟨by ring, by positivity⟩

/-- **`M-057` Scalar Hann-Wiener Fallback Conservation (`m057_scalar_fallback_conservation`)**:
When the conjugate-mirror coherence guard disables the mirror branch, any scalar spectral mask
`m ∈ [0, 1]` with complement `1 - m` preserves exact additive conservation `m y + (1 - m) y = y`
and satisfies non-expansive energy partitioning `m^2 + (1 - m)^2 ≤ 1`. -/
theorem m057_scalar_fallback_conservation {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (y : ℝ) :
    m * y + (1 - m) * y = y ∧ m ^ 2 + (1 - m) ^ 2 ≤ 1 := by
  refine ⟨by ring, ?_⟩
  have hprod : 0 ≤ m * (1 - m) := mul_nonneg hm0 (by linarith)
  nlinarith

end ExhibitM057Guard

/-! ## Section 4: `M-058` & `M-062A` Noise-Floor-Corrected DoP Fail-Closed Algebra -/

section ExhibitM058AndM062AGuards

/-- Degree of polarization `P_DoP(λ_1, λ_2) = (λ_1 - λ_2) / (λ_1 + λ_2)` for ordered
coherency eigenvalues `λ_1 ≥ λ_2 ≥ 0`. -/
noncomputable def dopFromEigs (lam1 lam2 : ℝ) : ℝ :=
  (lam1 - lam2) / (lam1 + lam2)

/-- **`M-062A` AWGN Raw DoP Dilution (`m062a_awgn_raw_dop_dilution`)**:
On a strictly co-polarized (rank-1) signal of power `P_s > 0` in isotropic AWGN `σ^2 > 0`,
raw coherency eigenvalues `(P_s + σ^2, σ^2)` ALWAYS yield strictly diluted `P_DoP_raw < 1`,
attaining exact `P_DoP_raw = 2/3 < 1` at `SNR = 4` (`P_s = 1, σ^2 = 1/4`). -/
theorem m062a_awgn_raw_dop_dilution {pSig sigmaSq : ℝ} (hp : 0 < pSig) (hs : 0 < sigmaSq) :
    dopFromEigs (pSig + sigmaSq) sigmaSq = pSig / (pSig + 2 * sigmaSq) ∧
      dopFromEigs (pSig + sigmaSq) sigmaSq < 1 ∧
      dopFromEigs (1 + 1 / 4) (1 / 4) = 2 / 3 := by
  unfold dopFromEigs
  have hden : 0 < pSig + 2 * sigmaSq := by linarith
  have hden_ne : pSig + 2 * sigmaSq ≠ 0 := ne_of_gt hden
  have heq : (pSig + sigmaSq - sigmaSq) / (pSig + sigmaSq + sigmaSq) =
      pSig / (pSig + 2 * sigmaSq) := by
    have hnum : pSig + sigmaSq - sigmaSq = pSig := by ring
    have hd : pSig + sigmaSq + sigmaSq = pSig + 2 * sigmaSq := by ring
    rw [hnum, hd]
  have hlt : pSig / (pSig + 2 * sigmaSq) < 1 := by
    have hmul :
        (pSig / (pSig + 2 * sigmaSq)) * (pSig + 2 * sigmaSq) < 1 * (pSig + 2 * sigmaSq) := by
      rw [div_mul_cancel₀ pSig hden_ne]
      linarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hden)
  exact ⟨heq, by rw [heq]; exact hlt, by norm_num⟩

/-- **`M-062A` Exact Noise-Subtraction Restoration (`m062a_noise_subtraction_restores_one`)**:
Subtracting isotropic thermal noise `σ^2` from a co-polarized signal `(P_s + σ^2, σ^2)` yields
signal eigenvalues `(P_s, 0)` and restores exact `P_DoP_sig = 1`, forcing `OVERLAP_UNRESOLVED`. -/
theorem m062a_noise_subtraction_restores_one {pSig sigmaSq : ℝ} (hp : 0 < pSig) :
    dopFromEigs ((pSig + sigmaSq) - sigmaSq) (sigmaSq - sigmaSq) = 1 := by
  unfold dopFromEigs
  have h1 : (pSig + sigmaSq) - sigmaSq = pSig := by ring
  have h2 : sigmaSq - sigmaSq = 0 := by ring
  rw [h1, h2, sub_zero, add_zero]
  exact div_self (ne_of_gt hp)

/-- **`M-058` Friis `6 dB` LNA Gain-Mismatch Naive Bypass Witness**:
On strictly co-polarized `M-052(b)` (`P_s = 2`, pre-LNA `σ^2 = 1/4`) passed through `6 dB`
differential LNA mismatch `D = diag(1, 2)`, observed eigenvalues are `(9/4, 1)`. Naive isotropic
subtraction of `1/4` leaves `(2, 3/4)` and fabricates fake depolarization `P_DoP = 5/11 < 1`! -/
theorem m058_friis_gain_mismatch_naive_bypass :
    dopFromEigs ((9 / 4 : ℝ) - 1 / 4) (1 - 1 / 4) = 5 / 11 ∧ (5 / 11 : ℝ) < 1 := by
  unfold dopFromEigs
  exact ⟨by norm_num, by norm_num⟩

/-- **`M-058` Universal Conservative `κ_max^2 σ^2` Fail-Closed Theorem**:
For ANY co-polarized signal `P_s`, pre-LNA thermal noise `σ^2 ≥ 0`, and true differential LNA gain
`1 ≤ κ ≤ κ_max`, conservative subtraction of `κ_max^2 σ^2` drives the orthogonal noise-channel
residual `max(0, κ^2 σ^2 - κ_max^2 σ^2)` identically to `0`, guaranteeing exact `P_DoP_cons = 1`
whenever the signal channel survives (`κ_max^2 σ^2 < P_s + σ^2`) — closing `M-058` & `M-062A`! -/
theorem m058_conservative_kappa_sq_fail_closed {pSig sigmaSq kappa kappaMax : ℝ}
    (hs : 0 ≤ sigmaSq) (hk1 : 1 ≤ kappa) (hkle : kappa ≤ kappaMax)
    (hsurv : kappaMax ^ 2 * sigmaSq < pSig + sigmaSq) :
    max (0 : ℝ) (kappa ^ 2 * sigmaSq - kappaMax ^ 2 * sigmaSq) = 0 ∧
      dopFromEigs
        (max (0 : ℝ) ((pSig + sigmaSq) - kappaMax ^ 2 * sigmaSq))
        (max (0 : ℝ) (kappa ^ 2 * sigmaSq - kappaMax ^ 2 * sigmaSq)) = 1 := by
  have hsum : 0 ≤ kappa + kappaMax := by linarith
  have hdiff_k : 0 ≤ kappaMax - kappa := by linarith
  have hk_sq : kappa ^ 2 ≤ kappaMax ^ 2 := by
    have hprod : 0 ≤ (kappa + kappaMax) * (kappaMax - kappa) := mul_nonneg hsum hdiff_k
    nlinarith
  have hdiff_np : kappa ^ 2 * sigmaSq - kappaMax ^ 2 * sigmaSq ≤ 0 := by
    have hprod2 : 0 ≤ (kappaMax ^ 2 - kappa ^ 2) * sigmaSq := mul_nonneg (by linarith) hs
    nlinarith
  have hlam2 : max (0 : ℝ) (kappa ^ 2 * sigmaSq - kappaMax ^ 2 * sigmaSq) = 0 :=
    max_eq_left hdiff_np
  have hpos1 : 0 < (pSig + sigmaSq) - kappaMax ^ 2 * sigmaSq := by linarith
  have hlam1 : max (0 : ℝ) ((pSig + sigmaSq) - kappaMax ^ 2 * sigmaSq) =
      (pSig + sigmaSq) - kappaMax ^ 2 * sigmaSq :=
    max_eq_right (le_of_lt hpos1)
  refine ⟨hlam2, ?_⟩
  unfold dopFromEigs
  rw [hlam1, hlam2, sub_zero, add_zero]
  exact div_self (ne_of_gt hpos1)

end ExhibitM058AndM062AGuards

end EMFFUnified.WidebandMultipathStiefel
