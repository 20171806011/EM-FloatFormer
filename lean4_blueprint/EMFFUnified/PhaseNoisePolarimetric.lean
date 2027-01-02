/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Wave 4/5 Hardware Gauge Extensions: `M-049` Wiener PA Obstruction, Dual-Polarization `U(2)` /
Friis Gain-Penalized Peeling Ceilings & Wiener Phase-Noise Envelopes
(`EMFFUnified/PhaseNoisePolarimetric.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-02 Wave 4/5
(`modules/GUT_02_W4_phase_noise_and_polarimetric_gauge.md`,
`modules/GUT_02_W5_composite_hardware_impairment_laws.md`,
`certificates/check_gut02_w4_phase_polarimetric.py`, and `certificates/check_gut02_w5_composite_hw.py`):

1. **Section 1 (`M-049` Hammerstein vs. Wiener Memory-PA & Pre-PA TX-I/Q Refutations)**:
   - Machine-checks both exact zero-float rational witnesses from `CRIT-14-08` / `M-049`:
     (i) 2-tap Wiener memory filter + cubic PA (`γ = 1/4`) warps constant-envelope `(1, 1, -1, 1)`
     from `3 : 1` to `7 : 5` with exact squared cosine `169 / 185 < 1` (`1 - cos^2 = 16 / 185 > 0`);
     (ii) Pre-PA TX I/Q imbalance (`κ_IQ = 1/5`) + cubic PA (`γ = 1/4`) warps `(-i, 1, i)` from
     `3 : 2` to `8 : 7` with exact squared cosine `1352 / 1377 < 1` (`1 - cos^2 = 25 / 1377 > 0`).
2. **Section 2 (`Coherency2x2` Stokes-Poincaré Algebra & Two-Sided Differential-Gain Bounds)**:
   - Formalizes `structure Coherency2x2` (Hermitian PSD `2 × 2` polarization coherency matrix),
     proves `0 ≤ 1 - P_DoP^2 ≤ 1` and exact rank-1 characterization (`det J = 0 ↔ 1 - P_DoP^2 = 0`),
     zero false dual-pol alarms under arbitrary differential LNA gain mismatch `κ > 0`, globally
     sharp two-sided gain distortion bounds `min(κ^2, κ^{-2}) (1 - P_DoP(J)^2) ≤ 1 - P_DoP(D J D^*)^2
     ≤ max(κ^2, κ^{-2}) (1 - P_DoP(J)^2)`, and exact rational witnesses (`W4-4`, `W4-7`).
3. **Section 3 (`FriisPolChannel` & `CRIT-14-09` Noise-Floor + Gain-Penalized Peeling Ceiling)**:
   - Formalizes `structure FriisPolChannel` and proves the exact logarithmic Friis ceiling
     `-Real.log (1 - P_DoP(x)^2) ≤ -Real.log (1 - P_DoP(y)^2) + 2 * Real.log κ_max` (in **nats**),
     plus both `CRIT-14-09` obstructions (100% white-noise false alarm on unsubtracted `J_obs` and
     the exact Friis `κ = 2` witness `0 < -Real.log (16 / 25) ≤ 2 * Real.log 2`).
4. **Section 4 (Wiener Phase-Noise Envelopes, `O(N)` S6 Suppression & OFDM ICI Budget)**:
   - Proves exact small-linewidth squeeze ordering `Λ / 3 < Λ / 2`, exact `O(N)` S6 local-vs-global
     variance suppression `(4 Λ / N) / (2 Λ) = 2 / N < 1` for `N ≥ 3`, and exact OFDM Parseval
     CPE/ICI SIR threshold equivalence (`100 / 101` for 20 dB, `10 / 11` for 10 dB).

Formalized cleanly with ZERO `sorry`, ZERO custom `axiom`, and pure algebraic/logarithmic lemmas only
(`lean4_blueprint_decl`; NOT tagged `KERNEL_VERIFIED_*` before cloud CI passes).
-/

@[expose] public section

namespace EMFFUnified.PhaseNoisePolarimetric

/-! ## Section 1: Exact Rational `M-049` Wiener Memory-PA & Pre-PA TX-I/Q Refutations -/

/-- **Theorem 1 (`m049_wiener_memory_pa_rational_collapse`)**:
Exact zero-float witness of Museum Exhibit `M-049` (Wiener memory-PA constant-envelope collapse):
passing constant-envelope `x = (1, 1, -1, 1)` through 2-tap memory `z[n] = x[n] + (1/2) x[n-1]`
yields `z = (3/2, 3/2, -1/2, 1/2)`, which cubic PA `P_{1/4}(z) = z (1 - |z|^2 / 4)` warps to
`y = (21/32, 21/32, -15/32, 15/32)` (`3 : 1 → 7 : 5`), inducing exact squared normalized alignment
`cos^2 = 169 / 185 < 1` (`1 - cos^2 = 16 / 185 > 0`). -/
theorem m049_wiener_memory_pa_rational_collapse :
    let z0 : ℚ := 3 / 2
    let z1 : ℚ := 3 / 2
    let z2 : ℚ := -(1 / 2)
    let z3 : ℚ := 1 / 2
    let g : ℚ → ℚ := fun v => v * (1 - (1 / 4) * v ^ 2)
    let y0 : ℚ := g z0
    let y1 : ℚ := g z1
    let y2 : ℚ := g z2
    let y3 : ℚ := g z3
    let nzSq : ℚ := z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2
    let nySq : ℚ := y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2
    let dotZY : ℚ := z0 * y0 + z1 * y1 + z2 * y2 + z3 * y3
    let cosSq : ℚ := dotZY ^ 2 / (nzSq * nySq)
    y0 = 21 / 32 ∧
    y2 = -(15 / 32) ∧
    nzSq = 5 ∧
    nySq = 333 / 256 ∧
    dotZY = 39 / 16 ∧
    cosSq = 169 / 185 ∧
    1 - cosSq = 16 / 185 ∧
    cosSq < 1 := by
  dsimp only
  norm_num

/-- **Theorem 2 (`m049_pre_pa_tx_iq_rational_collapse`)**:
Exact zero-float witness of `M-049` under pre-PA TX I/Q imbalance (`κ_IQ = 1 / 5`, zero memory):
constant-envelope `x = (-i, 1, i)` becomes amplitude profile `(4/5, 6/5, 4/5)` (`3 : 2`), which
cubic PA `P_{1/4}` warps to `(84/125, 96/125, 84/125)` (`8 : 7`), giving exact squared normalized
alignment `cos^2 = 1352 / 1377 < 1` (`1 - cos^2 = 25 / 1377 > 0`). -/
theorem m049_pre_pa_tx_iq_rational_collapse :
    let z0 : ℚ := 4 / 5
    let z1 : ℚ := 6 / 5
    let z2 : ℚ := 4 / 5
    let g : ℚ → ℚ := fun v => v * (1 - (1 / 4) * v ^ 2)
    let y0 : ℚ := g z0
    let y1 : ℚ := g z1
    let y2 : ℚ := g z2
    let nzSq : ℚ := z0 ^ 2 + z1 ^ 2 + z2 ^ 2
    let nySq : ℚ := y0 ^ 2 + y1 ^ 2 + y2 ^ 2
    let dotZY : ℚ := z0 * y0 + z1 * y1 + z2 * y2
    let cosSq : ℚ := dotZY ^ 2 / (nzSq * nySq)
    y0 = 84 / 125 ∧
    y1 = 96 / 125 ∧
    nzSq = 68 / 25 ∧
    nySq = 23328 / 15625 ∧
    dotZY = 1248 / 625 ∧
    cosSq = 1352 / 1377 ∧
    1 - cosSq = 25 / 1377 ∧
    cosSq < 1 := by
  dsimp only
  norm_num

/-! ## Section 2: `Coherency2x2` Stokes-Poincaré Algebra & Differential-Gain Bounds -/

/-- Hermitian positive-semidefinite `2 × 2` dual-polarization coherency matrix `J = E[X X^*]`
with strictly positive total power `S_0 = J_HH + J_VV > 0`. -/
structure Coherency2x2 where
  /-- Horizontal channel power `J_HH ≥ 0`. -/
  jHH : ℝ
  /-- Vertical channel power `J_VV ≥ 0`. -/
  jVV : ℝ
  /-- Real part of cross-correlation `Re(J_HV)`. -/
  jHVRe : ℝ
  /-- Imaginary part of cross-correlation `Im(J_HV)`. -/
  jHVIm : ℝ
  /-- Nonnegativity of `J_HH`. -/
  hHH_nn : 0 ≤ jHH
  /-- Nonnegativity of `J_VV`. -/
  hVV_nn : 0 ≤ jVV
  /-- Positive-semidefinite determinant condition `|J_HV|^2 ≤ J_HH * J_VV`. -/
  hPSD : jHVRe ^ 2 + jHVIm ^ 2 ≤ jHH * jVV
  /-- Strict positivity of total Stokes power `S_0 = J_HH + J_VV > 0`. -/
  htr_pos : 0 < jHH + jVV

/-- Total Stokes power `S_0(J) = tr(J) = J_HH + J_VV`. -/
def coherencyTrace (J : Coherency2x2) : ℝ := J.jHH + J.jVV

/-- Hermitian determinant `det(J) = J_HH J_VV - |J_HV|^2 ≥ 0`. -/
def coherencyDet (J : Coherency2x2) : ℝ := J.jHH * J.jVV - (J.jHVRe ^ 2 + J.jHVIm ^ 2)

/-- Exact Stokes depolarization margin `1 - P_DoP(J)^2 = 4 det(J) / (tr J)^2 ∈ [0, 1]`. -/
noncomputable def oneMinusDoPSq (J : Coherency2x2) : ℝ :=
  4 * coherencyDet J / coherencyTrace J ^ 2

/-- Action of non-unitary differential LNA gain mismatch `D = diag(1, κ)` (`κ > 0`)
sending `J ↦ D J D^*`. -/
def gainScaleJ (J : Coherency2x2) (κ : ℝ) (hκ : 0 < κ) : Coherency2x2 where
  jHH := J.jHH
  jVV := κ ^ 2 * J.jVV
  jHVRe := κ * J.jHVRe
  jHVIm := κ * J.jHVIm
  hHH_nn := J.hHH_nn
  hVV_nn := mul_nonneg (sq_nonneg κ) J.hVV_nn
  hPSD := by
    have hL : (κ * J.jHVRe) ^ 2 + (κ * J.jHVIm) ^ 2 = κ ^ 2 * (J.jHVRe ^ 2 + J.jHVIm ^ 2) := by
      ring
    have hR : J.jHH * (κ ^ 2 * J.jVV) = κ ^ 2 * (J.jHH * J.jVV) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left J.hPSD (sq_nonneg κ)
  htr_pos := by
    by_cases hH : 0 < J.jHH
    · have hVnn : 0 ≤ κ ^ 2 * J.jVV := mul_nonneg (sq_nonneg κ) J.hVV_nn
      linarith
    · have hVpos : 0 < J.jVV := by linarith [J.htr_pos]
      have hkV : 0 < κ ^ 2 * J.jVV := mul_pos (sq_pos_of_pos hκ) hVpos
      linarith [J.hHH_nn]

/-- **Theorem 3 (`stokes_dop_unit_bounds_and_rank1_char`)**:
For every dual-polarization coherency matrix `J : Coherency2x2`, the depolarization margin satisfies
`0 ≤ 1 - P_DoP(J)^2 ≤ 1`, and vanishes identically iff `J` has rank 1 (`det(J) = 0`, i.e., `P_DoP = 1`). -/
theorem stokes_dop_unit_bounds_and_rank1_char (J : Coherency2x2) :
    0 ≤ coherencyDet J ∧
    0 ≤ oneMinusDoPSq J ∧
    oneMinusDoPSq J ≤ 1 ∧
    (coherencyDet J = 0 ↔ oneMinusDoPSq J = 0) := by
  have hdet_nn : 0 ≤ coherencyDet J := sub_nonneg.mpr J.hPSD
  have htr_pos : 0 < coherencyTrace J := J.htr_pos
  have htr2_pos : 0 < coherencyTrace J ^ 2 := sq_pos_of_pos htr_pos
  have h0 : 0 ≤ oneMinusDoPSq J := by
    unfold oneMinusDoPSq
    exact div_nonneg (by linarith) htr2_pos.le
  have h1 : oneMinusDoPSq J ≤ 1 := by
    unfold oneMinusDoPSq
    rw [div_le_one htr2_pos]
    unfold coherencyDet coherencyTrace
    nlinarith [sq_nonneg (J.jHH - J.jVV), sq_nonneg J.jHVRe, sq_nonneg J.jHVIm]
  have hiff : coherencyDet J = 0 ↔ oneMinusDoPSq J = 0 := by
    constructor
    · intro hd
      unfold oneMinusDoPSq
      rw [hd, mul_zero, zero_div]
    · intro h0eq
      unfold oneMinusDoPSq at h0eq
      rcases div_eq_zero_iff.mp h0eq with hnum | hden
      · linarith
      · exact absurd hden htr2_pos.ne'
  exact ⟨hdet_nn, h0, h1, hiff⟩

/-- **Theorem 4 (`stokes_rank1_gain_mismatch_zero_false_alarm`)**:
Under arbitrary differential antenna/LNA gain mismatch `κ > 0`, `det(D J D^*) = κ^2 det(J)`.
Consequently, any rotated single-polarization replica (`det(J) = 0`) preserves `1 - P_DoP^2 = 0`
(`P_DoP = 1`) identically — guaranteeing zero false dual-pol alarms from gain mismatch alone. -/
theorem stokes_rank1_gain_mismatch_zero_false_alarm (J : Coherency2x2) (κ : ℝ) (hκ : 0 < κ) :
    coherencyDet (gainScaleJ J κ hκ) = κ ^ 2 * coherencyDet J ∧
    (coherencyDet J = 0 → oneMinusDoPSq (gainScaleJ J κ hκ) = 0) := by
  have hdet : coherencyDet (gainScaleJ J κ hκ) = κ ^ 2 * coherencyDet J := by
    unfold coherencyDet gainScaleJ
    ring
  refine ⟨hdet, ?_⟩
  intro h0
  rw [← (stokes_dop_unit_bounds_and_rank1_char (gainScaleJ J κ hκ)).2.2.2, hdet, h0, mul_zero]

/-- **Theorem 5 (`stokes_two_sided_differential_gain_bounds`)**:
Globally sharp two-sided differential-gain distortion law (`Theorem W4.2(b)(3)`): for every
coherency matrix `J : Coherency2x2` and every differential LNA gain ratio `κ > 0`,
`min (κ^2) (κ^2)⁻¹ * (1 - P_DoP(J)^2) ≤ 1 - P_DoP(D J D^*)^2 ≤ max (κ^2) (κ^2)⁻¹ * (1 - P_DoP(J)^2)`. -/
theorem stokes_two_sided_differential_gain_bounds (J : Coherency2x2) (κ : ℝ) (hκ : 0 < κ) :
    min (κ ^ 2) (κ ^ 2)⁻¹ * oneMinusDoPSq J ≤ oneMinusDoPSq (gainScaleJ J κ hκ) ∧
    oneMinusDoPSq (gainScaleJ J κ hκ) ≤ max (κ ^ 2) (κ ^ 2)⁻¹ * oneMinusDoPSq J := by
  set c : ℝ := κ ^ 2
  set t : ℝ := coherencyTrace J
  set t' : ℝ := coherencyTrace (gainScaleJ J κ hκ)
  set d : ℝ := coherencyDet J
  have hc : 0 < c := sq_pos_of_pos hκ
  have ht : 0 < t := J.htr_pos
  have ht' : 0 < t' := (gainScaleJ J κ hκ).htr_pos
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have ht'2 : 0 < t' ^ 2 := sq_pos_of_pos ht'
  have hd : 0 ≤ d := sub_nonneg.mpr J.hPSD
  have h4cd : 0 ≤ 4 * (c * d) := by positivity
  have hdet' : coherencyDet (gainScaleJ J κ hκ) = c * d :=
    (stokes_rank1_gain_mismatch_zero_false_alarm J κ hκ).1
  have hJ'_eq : oneMinusDoPSq (gainScaleJ J κ hκ) = 4 * (c * d) / t' ^ 2 := by
    unfold oneMinusDoPSq
    rw [hdet']
  have hJ_mul_c : c * oneMinusDoPSq J = 4 * (c * d) / t ^ 2 := by
    unfold oneMinusDoPSq
    rw [mul_div_assoc']
    have hnum : c * (4 * d) = 4 * (c * d) := by ring
    rw [hnum]
  have hJ_mul_cinv : c⁻¹ * oneMinusDoPSq J = 4 * (c * d) / (c ^ 2 * t ^ 2) := by
    unfold oneMinusDoPSq
    have hden_pos : 0 < c ^ 2 * t ^ 2 := mul_pos (sq_pos_of_pos hc) ht2
    have hprod : c⁻¹ * (4 * d / t ^ 2) * (c ^ 2 * t ^ 2) = 4 * (c * d) := by
      have hdt : (4 * d / t ^ 2) * t ^ 2 = 4 * d := div_mul_cancel₀ (4 * d) ht2.ne'
      calc
        c⁻¹ * (4 * d / t ^ 2) * (c ^ 2 * t ^ 2)
            = (c⁻¹ * c) * c * ((4 * d / t ^ 2) * t ^ 2) := by ring
        _ = 1 * c * (4 * d) := by rw [inv_mul_cancel₀ hc.ne', hdt]
        _ = 4 * (c * d) := by ring
    exact ((div_eq_iff hden_pos.ne').mpr hprod.symm).symm
  by_cases hc1 : c ≤ 1
  · have hc_le_inv : c ≤ c⁻¹ := by
      rw [← one_div, le_div_iff₀ hc]
      nlinarith
    have hmin : min c c⁻¹ = c := min_eq_left hc_le_inv
    have hmax : max c c⁻¹ = c⁻¹ := max_eq_right hc_le_inv
    have hct_le_t' : c * t ≤ t' := by
      have hdiff : t' - c * t = (1 - c) * J.jHH := by
        dsimp only [t', t, coherencyTrace, gainScaleJ]
        ring
      have hnn : 0 ≤ (1 - c) * J.jHH := mul_nonneg (by linarith) J.hHH_nn
      linarith
    have ht'_le_t : t' ≤ t := by
      have hdiff : t - t' = (1 - c) * J.jVV := by
        dsimp only [t', t, coherencyTrace, gainScaleJ]
        ring
      have hnn : 0 ≤ (1 - c) * J.jVV := mul_nonneg (by linarith) J.hVV_nn
      linarith
    have hsq_lo : c ^ 2 * t ^ 2 ≤ t' ^ 2 := by
      have h1 : (c * t) ^ 2 ≤ t' ^ 2 := by nlinarith [mul_pos hc ht, hct_le_t']
      have h2 : (c * t) ^ 2 = c ^ 2 * t ^ 2 := by ring
      linarith
    have hsq_hi : t' ^ 2 ≤ t ^ 2 := by nlinarith [ht', ht'_le_t]
    rw [hmin, hmax, hJ'_eq, hJ_mul_c, hJ_mul_cinv]
    exact ⟨div_le_div_of_nonneg_left h4cd ht'2 hsq_hi,
      div_le_div_of_nonneg_left h4cd (mul_pos (sq_pos_of_pos hc) ht2) hsq_lo⟩
  · have h1_lt_c : 1 < c := lt_of_not_ge hc1
    have hinv_le_c : c⁻¹ ≤ c := by
      rw [← one_div, div_le_iff₀ hc]
      nlinarith
    have hmin : min c c⁻¹ = c⁻¹ := min_eq_right hinv_le_c
    have hmax : max c c⁻¹ = c := max_eq_left hinv_le_c
    have ht_le_t' : t ≤ t' := by
      have hdiff : t' - t = (c - 1) * J.jVV := by
        dsimp only [t', t, coherencyTrace, gainScaleJ]
        ring
      have hnn : 0 ≤ (c - 1) * J.jVV := mul_nonneg (by linarith) J.hVV_nn
      linarith
    have ht'_le_ct : t' ≤ c * t := by
      have hdiff : c * t - t' = (c - 1) * J.jHH := by
        dsimp only [t', t, coherencyTrace, gainScaleJ]
        ring
      have hnn : 0 ≤ (c - 1) * J.jHH := mul_nonneg (by linarith) J.hHH_nn
      linarith
    have hsq_lo : t ^ 2 ≤ t' ^ 2 := by nlinarith [ht, ht_le_t']
    have hsq_hi : t' ^ 2 ≤ c ^ 2 * t ^ 2 := by
      have h1 : t' ^ 2 ≤ (c * t) ^ 2 := by nlinarith [ht', ht'_le_ct]
      have h2 : (c * t) ^ 2 = c ^ 2 * t ^ 2 := by ring
      linarith
    rw [hmin, hmax, hJ'_eq, hJ_mul_c, hJ_mul_cinv]
    exact ⟨div_le_div_of_nonneg_left h4cd ht'2 hsq_hi,
      div_le_div_of_nonneg_left h4cd ht2 hsq_lo⟩

/-- **Theorem 6 (`stokes_rational_witnesses_and_6dB_drift`)**:
Pure-rational verification of Wave 4 Checks `W4-4` and `W4-7`:
1. Rank-1 rotated replica `u = (3/5, -4/5)` has `det = 0`, `P_DoP^2 = 1`, preserved under 6 dB
   differential gain mismatch (`κ = 1/2`);
2. Orthogonal dual-pol with power ratio `r = 1/3` has exact `P_DoP = 1/2`;
3. Balanced dual-pol (`P_DoP = 0`) under 6 dB gain mismatch (`κ = 1/2`) drifts to exact `P_DoP = 3/5`;
4. Two-source `GUT-12` array peeling (`P_1 = 3, P_2 = 1, sin^2(θ_12) = 4/5`) satisfies exact
   `1 - P_DoP^2 = 3/5` (`P_DoP^2 = 2/5`). -/
theorem stokes_rational_witnesses_and_6dB_drift :
    let jHH : ℚ := 9 / 25
    let jVV : ℚ := 16 / 25
    let jHV : ℚ := -(12 / 25)
    let k : ℚ := 1 / 2
    let detR1 : ℚ := jHH * jVV - jHV ^ 2
    let detR1M : ℚ := jHH * (k ^ 2 * jVV) - (k * jHV) ^ 2
    let dopDual : ℚ := (1 - (1 / 3 : ℚ)) / (1 + (1 / 3 : ℚ))
    let dopBal6dB : ℚ := (1 - k ^ 2) / (1 + k ^ 2)
    let peelMargin : ℚ := 4 * 3 * 1 * (4 / 5 : ℚ) / (3 + 1 : ℚ) ^ 2
    detR1 = 0 ∧
    detR1M = 0 ∧
    dopDual = 1 / 2 ∧
    dopBal6dB = 3 / 5 ∧
    peelMargin = 3 / 5 ∧
    1 - peelMargin = 2 / 5 := by
  dsimp only
  norm_num

/-! ## Section 3: `FriisPolChannel` & `CRIT-14-09` Noise-Floor + Gain-Penalized Peeling Ceiling -/

/-- Noise-subtracted dual-polarization Friis channel linking true depolarization margin
`1 - P_DoP(x)^2` to gain-mismatched observable margin `1 - P_DoP(y)^2` with worst-case gain bound
`κ_max ≥ max(κ_pol, κ_pol⁻¹) ≥ 1` (all peeling defect bounds in **nats**, `Real.log`). -/
structure FriisPolChannel where
  /-- True noise-subtracted depolarization margin `1 - P_DoP(x)^2 ∈ (0, 1]`. -/
  oneMinusDoPX : ℝ
  /-- Gain-mismatched observable margin `1 - P_DoP(y)^2 ∈ (0, 1]`. -/
  oneMinusDoPY : ℝ
  /-- Worst-case differential LNA gain mismatch bound `κ_max ≥ 1`. -/
  kappaMax : ℝ
  /-- Strict positivity of `1 - P_DoP(x)^2`. -/
  hX_pos : 0 < oneMinusDoPX
  /-- Strict positivity of `1 - P_DoP(y)^2`. -/
  hY_pos : 0 < oneMinusDoPY
  /-- Upper bound `1 - P_DoP(x)^2 ≤ 1`. -/
  hX_le1 : oneMinusDoPX ≤ 1
  /-- Upper bound `1 - P_DoP(y)^2 ≤ 1`. -/
  hY_le1 : oneMinusDoPY ≤ 1
  /-- Gain bound `κ_max ≥ 1`. -/
  hkappa_ge1 : 1 ≤ kappaMax
  /-- Two-sided differential gain lower inequality `oneMinusDoPY / κ_max^2 ≤ oneMinusDoPX`
      (instantiated directly from Theorem 5 `stokes_two_sided_differential_gain_bounds`). -/
  hbound : oneMinusDoPY / kappaMax ^ 2 ≤ oneMinusDoPX

/-- **Theorem 7 (`friis_gain_penalized_peeling_defect_ceiling`)**:
For every `c : FriisPolChannel`, the true high-SNR peeling defect cap `-Real.log (1 - P_DoP(x)^2)`
(in **nats**) is unconditionally bounded above by the observable gain-penalized ceiling
`-Real.log (1 - P_DoP(y)^2) + 2 * Real.log κ_max` (closing `CRIT-14-09`). -/
theorem friis_gain_penalized_peeling_defect_ceiling (c : FriisPolChannel) :
    0 ≤ -Real.log c.oneMinusDoPX ∧
    -Real.log c.oneMinusDoPX ≤ -Real.log c.oneMinusDoPY + 2 * Real.log c.kappaMax := by
  have hk_pos : 0 < c.kappaMax := lt_of_lt_of_le zero_lt_one c.hkappa_ge1
  have hk2_pos : 0 < c.kappaMax ^ 2 := sq_pos_of_pos hk_pos
  have harg_pos : 0 < c.oneMinusDoPY / c.kappaMax ^ 2 := div_pos c.hY_pos hk2_pos
  have hX_nonpos : Real.log c.oneMinusDoPX ≤ 0 := Real.log_nonpos c.hX_pos.le c.hX_le1
  have hlog : Real.log (c.oneMinusDoPY / c.kappaMax ^ 2) ≤ Real.log c.oneMinusDoPX :=
    Real.log_le_log harg_pos c.hbound
  rw [Real.log_div c.hY_pos.ne' hk2_pos.ne', sq, Real.log_mul hk_pos.ne' hk_pos.ne'] at hlog
  exact ⟨by linarith, by linarith⟩

/-- Constructive `CRIT-14-09` Friis pre-LNA witness (`1 - μ_pol^2 = 16 / 25`, `P_DoP(y) = 0`, `κ = 2`),
proving non-vacuity of `FriisPolChannel`. -/
noncomputable def crit1409FriisWitness : FriisPolChannel where
  oneMinusDoPX := 16 / 25
  oneMinusDoPY := 1
  kappaMax := 2
  hX_pos := by norm_num
  hY_pos := by norm_num
  hX_le1 := by norm_num
  hY_le1 := by norm_num
  hkappa_ge1 := by norm_num
  hbound := by norm_num

/-- **Theorem 8 (`crit14_09_white_noise_rank1_false_alarm_and_friis_refutation`)**:
Machine-checked proof of both `CRIT-14-09` obstructions and the exact Friis penalty recovery:
1. *(Additive-noise 100% false alarm on raw `J_obs`):* For any rank-1 co-polarized signal power
   `P > 0` and additive white noise variance `σ² > 0`, raw `J_obs = diag(P + σ², σ²)` has strictly
   positive depolarization margin `0 < 4 * ((P + σ²) * σ²) / (P + 2 σ²)^2`;
2. *(Friis `κ = 2` witness via `crit1409FriisWitness`):* With `1 - μ_pol^2 = 16 / 25` (`μ_pol = 3 / 5`),
   uncalibrated `-Real.log 1 = 0` strictly underestimates the true cap `-Real.log (16 / 25) > 0`,
   whereas instantiating Theorem 7 on `crit1409FriisWitness` recovers `-Real.log (16 / 25) ≤ 2 * Real.log 2`. -/
theorem crit14_09_white_noise_rank1_false_alarm_and_friis_refutation
    (P sigSq : ℝ) (hP : 0 < P) (hsig : 0 < sigSq) :
    0 < 4 * ((P + sigSq) * sigSq) / (P + 2 * sigSq) ^ 2 ∧
    0 < -Real.log crit1409FriisWitness.oneMinusDoPX ∧
    -Real.log crit1409FriisWitness.oneMinusDoPX ≤ 2 * Real.log crit1409FriisWitness.kappaMax := by
  have hfa : 0 < 4 * ((P + sigSq) * sigSq) / (P + 2 * sigSq) ^ 2 := by positivity
  have hneg : Real.log (16 / 25 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hceil := (friis_gain_penalized_peeling_defect_ceiling crit1409FriisWitness).2
  dsimp only [crit1409FriisWitness] at hceil ⊢
  rw [Real.log_one] at hceil
  exact ⟨hfa, by linarith, by linarith⟩

/-! ## Section 4: Wiener Phase-Noise Envelopes, `O(N)` S6 Suppression & OFDM ICI Budget -/

/-- **Theorem 9 (`wiener_phase_noise_squeeze_and_s6_suppression`)**:
For every positive linewidth-window product `Λ > 0` and capture length `N ≥ 3`:
1. The small-linewidth passive `U(1)` orbit squeeze constants satisfy `0 < Λ / 3 < Λ / 2`;
2. Causal S6 second-difference phase variance `4 Λ / N` suppresses global Wiener diffusion
   variance `2 Λ` by the exact factor `2 / N < 1` (`O(N)` suppression, `Theorem W4.1(c)`). -/
theorem wiener_phase_noise_squeeze_and_s6_suppression (Λ : ℝ) (N : ℕ)
    (hΛ : 0 < Λ) (hN : 3 ≤ N) :
    0 < Λ / 3 ∧
    Λ / 3 < Λ / 2 ∧
    (4 * Λ / (N : ℝ)) / (2 * Λ) = 2 / (N : ℝ) ∧
    (2 : ℝ) / (N : ℝ) < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hrat : (4 * Λ / (N : ℝ)) / (2 * Λ) = 2 / (N : ℝ) := by
    have h2L : (2 * Λ) ≠ 0 := by linarith
    have hmul : (2 / (N : ℝ)) * (2 * Λ) = 4 * Λ / (N : ℝ) := by ring
    exact (div_eq_iff h2L).mpr hmul.symm
  have hlt1 : (2 : ℝ) / (N : ℝ) < 1 := by
    rw [div_lt_one hN_pos]
    linarith
  exact ⟨by linarith, by linarith, hrat, hlt1⟩

/-- **Theorem 10 (`ofdm_cpe_ici_sir_threshold_equivalence`)**:
Under exact OFDM phase-noise Parseval conservation `pCPE + pICI = 1` (`0 < pCPE < 1`),
the post-CPE ICI signal-to-interference ratio satisfies
`sirTarget ≤ pCPE / pICI ↔ sirTarget / (1 + sirTarget) ≤ pCPE` for every `sirTarget > 0`,
yielding exact rational thresholds `100 / 101` (20 dB, 64-QAM) and `10 / 11` (10 dB, QPSK). -/
theorem ofdm_cpe_ici_sir_threshold_equivalence (pCPE pICI sirTarget : ℝ)
    (hsum : pCPE + pICI = 1) (hp1 : pCPE < 1) (hsir : 0 < sirTarget) :
    (sirTarget ≤ pCPE / pICI ↔ sirTarget / (1 + sirTarget) ≤ pCPE) ∧
    ((100 : ℚ) / (1 + 100) = 100 / 101) ∧
    ((10 : ℚ) / (1 + 10) = 10 / 11) := by
  have hpICI : 0 < pICI := by linarith
  have h1s : 0 < 1 + sirTarget := by linarith
  have hiff : sirTarget ≤ pCPE / pICI ↔ sirTarget / (1 + sirTarget) ≤ pCPE := by
    rw [le_div_iff₀ hpICI, div_le_iff₀ h1s]
    have hsub : pICI = 1 - pCPE := by linarith
    rw [hsub]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  exact ⟨hiff, by norm_num, by norm_num⟩

end EMFFUnified.PhaseNoisePolarimetric
