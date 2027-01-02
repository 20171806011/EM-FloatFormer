/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# OC03 Wave 4 Higher-Dim Sphere Phase Transition & Repelling-Tiling Law
(`EMFFUnified/HigherDimSpherePhaseOC03.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-07 Wave 4
(`modules/GUT_07_W4_higher_dim_exact_and_repelling_oc03.md` and
`certificates/check_gut07_w4_higher_dim_oc03.py`, GUT-14 CLEARED, Master Suite v5.0):

1. **Section 1 — Theorem `OC03-W4-SPHERE-PHASE` (Exact Radius-2 Sphere Phase Transition)**:
   - `binom2_mul_two`: `2 * binom2 m = m * (m - 1)` for recursive pair count `binom2`.
   - `ball2Card_eq_poly`: exact Hamming radius-2 ball size `ball2Card n = 2 * n ^ 2 + n + 1`.
   - `sphere2_covers_pow2_le_six`: `n ≤ 6 → 2 ^ n ≤ 2 * n ^ 2 + n + 1`.
   - `pow2_gt_sphere2_ge_seven`: induction proof `7 ≤ n → 2 * n ^ 2 + n + 1 < 2 ^ n`.
   - `sphere2_phase_transition_iff`: sharp iff `2 ^ n ≤ 2 * n ^ 2 + n + 1 ↔ n ≤ 6`.
2. **Section 2 — `OC03-W4-GEN-TYPEB` & `OC03-W4-N6-EXACT` Zero-Gap Algebraic Core**:
   - `n6_multishell_typeB_zero_excess`: non-even `[12, 6, 4]` multi-shell identity
     `c₀(s) + 2 c_f(s) = 312`, `D₀ + 2 D₆ = 13 / 32`, and `c₀(s) - c_f(s) = 60 + 6 s`.
   - `n6_noneven_zero_gap_closure`: exact zero-gap mixing weight `λ₆ = 15 - 128 (a - b) ∈ (0, 1)`
     hitting `g₆^rand = 13 / 96 - (a + 2 b) / 3` identically.
   - `n6_beats_product_24_and_15`: exact superiority over `2 + 4` and `1 + 5` product archives.
   - `n6_beats_product_33_and_linear`: exact superiority over `3 + 3` product & all 6D linear codes.
3. **Section 3 — `OC03-W4-REPEL-LAW` & `OC03-W4-DILUTION` (Repulsion-vs.-Pressure & Dilution)**:
   - `harmonicNumber_one_and_two`: `H₁ = 1` and `H₂ = 3 / 2`.
   - `repel_law_decomposition`: exact `K`-block identity
     `-ln M_tile - H_K + ln K = (-ln M_FK - γ_E) + ln(M_FK / M_tile) - (H_K - ln K - γ_E)`.
   - `repel_law_beat_threshold_iff`: exact iff condition for beating `-ln M_FK - γ_E - Δ_KCO`.
   - `log_succ_div_lt_trapezoid`: calculus-free proof of `ln((K + 1) / K) < (2 K + 1) / (2 K(K+1))`
     via Bernoulli quadratic lower bound at `m = (2 K + 1)^2 + 1`.
   - `harmonic_sub_log_antitone` & `repel_gain_finite_telescope_lt_half_inv`: monotone decay of
     `H_K - ln K` and exact finite-telescope bound `(H_K - ln K) - (H_M - ln M) < 1/(2K) - 1/(2M)`.
   - `repel_exponential_dilution_and_macro_floor`: exponential dilution `Δ_repel < L / (2 * 2^n)`,
     macroscopic threshold `2 * Δ_KCO < L / 2^n`, and certified `n = 60, L = 60^4` bound `< 6e-12`.

All logarithms are in **nats** (`Real.log`). Zero `sorry`, zero custom `axiom`, zero `opaque`,
zero `native_decide`, zero `field_simp`, zero `try`, zero single-goal `<;>`.
-/

@[expose] public section

namespace EMFFUnified.HigherDimSpherePhaseOC03

open Finset BigOperators

-- ============================================================================
-- Section 1: Theorem OC03-W4-SPHERE-PHASE (Radius-2 Sphere Phase Transition)
-- ============================================================================

section SphereVolumePhaseTransition

/-- Recursive pair count `binom2 m = ∑_{j=0}^{m-1} j = m (m - 1) / 2 = C(m, 2)`. -/
def binom2 : ℕ → ℕ
  | 0 => 0
  | m + 1 => binom2 m + m

/-- Exact cardinality of the radius-2 Hamming ball `B_2^{(2n)}(0)` in `{0, 1}^{2n}`:
`1 + 2n + C(2n, 2)`. -/
def ball2Card (n : ℕ) : ℕ :=
  1 + 2 * n + binom2 (2 * n)

/-- Exact identity `2 * binom2 m = m * (m - 1)` for every natural number `m`. -/
theorem binom2_mul_two (m : ℕ) : 2 * binom2 m = m * (m - 1) := by
  induction m with
  | zero =>
      simp [binom2]
  | succ k ih =>
      cases k with
      | zero =>
          simp [binom2]
      | succ r =>
          simp only [binom2]
          have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
          have hsub2 : r + 1 - 1 = r := by omega
          rw [hsub1]
          rw [hsub2] at ih
          calc
            2 * (binom2 (r + 1) + (r + 1)) = 2 * binom2 (r + 1) + 2 * (r + 1) := by ring
            _ = (r + 1) * r + 2 * (r + 1) := by rw [ih]
            _ = (r + 1 + 1) * (r + 1) := by ring

/-- **Radius-2 Hamming Ball Polynomial Identity**:
`|B_2^{(2n)}(0)| = 1 + 2n + C(2n, 2) = 2 n^2 + n + 1` for every `n : ℕ`. -/
theorem ball2Card_eq_poly (n : ℕ) : ball2Card n = 2 * n ^ 2 + n + 1 := by
  unfold ball2Card
  have h2 := binom2_mul_two (2 * n)
  cases n with
  | zero =>
      simp [binom2]
  | succ k =>
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub] at h2
      have hpoly : 2 * (2 * (k + 1) ^ 2 + (k + 1) + 1) =
          2 * (1 + 2 * (k + 1)) + 2 * (k + 1) * (2 * k + 1) := by
        ring
      omega

/-- **Sub-Critical Regime (`n ≤ 6`)**:
For every `n ≤ 6`, the radius-2 Hamming ball in `{0, 1}^{2n}` is at least as large as `2^n`. -/
theorem sphere2_covers_pow2_le_six (n : ℕ) (hn : n ≤ 6) :
    2 ^ n ≤ 2 * n ^ 2 + n + 1 := by
  match n with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | 3 => norm_num
  | 4 => norm_num
  | 5 => norm_num
  | 6 => norm_num
  | _ + 7 => omega

private lemma pow2_gt_sphere2_shift (k : ℕ) :
    2 * (k + 7) ^ 2 + (k + 7) + 1 < 2 ^ (k + 7) := by
  induction k with
  | zero =>
      norm_num
  | succ r ih =>
      have hpow : 2 ^ (r + 1 + 7) = 2 * 2 ^ (r + 7) := by
        have hexp : r + 1 + 7 = (r + 7) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hpoly :
          2 * (r + 1 + 7) ^ 2 + (r + 1 + 7) + 1 ≤
            2 * (2 * (r + 7) ^ 2 + (r + 7) + 1) := by
        have h1 : 2 * (r + 1 + 7) ^ 2 + (r + 1 + 7) + 1 =
            2 * r ^ 2 + 33 * r + 137 := by ring
        have h2 : 2 * (2 * (r + 7) ^ 2 + (r + 7) + 1) =
            4 * r ^ 2 + 58 * r + 212 := by ring
        rw [h1, h2]
        omega
      omega

/-- **Super-Critical Regime (`n ≥ 7`)**:
For every `n ≥ 7`, `2 n^2 + n + 1 < 2^n` strictly, forcing genuine weight-3 shells in every
dual-bank archive past `n_crit = 7`. -/
theorem pow2_gt_sphere2_ge_seven (n : ℕ) (hn : 7 ≤ n) :
    2 * n ^ 2 + n + 1 < 2 ^ n := by
  have hshift : n = (n - 7) + 7 := by omega
  rw [hshift]
  exact pow2_gt_sphere2_shift (n - 7)

/-- **Theorem `OC03-W4-SPHERE-PHASE` (Exact Radius-2 Sphere Phase Transition at `n_crit = 7`)**:
`2^n ≤ |B_2^{(2n)}(0)| = 2 n^2 + n + 1` holds if and only if `n ≤ 6`. -/
theorem sphere2_phase_transition_iff (n : ℕ) :
    2 ^ n ≤ ball2Card n ↔ n ≤ 6 := by
  rw [ball2Card_eq_poly]
  constructor
  · intro hle
    by_contra hgt
    have h7 : 7 ≤ n := by omega
    have hlt := pow2_gt_sphere2_ge_seven n h7
    omega
  · exact sphere2_covers_pow2_le_six n

end SphereVolumePhaseTransition

-- ============================================================================
-- Section 2: OC03-W4-GEN-TYPEB & OC03-W4-N6-EXACT Zero-Gap Algebraic Core
-- ============================================================================

section DimensionSixZeroGap

/-- **Theorem `OC03-W4-GEN-TYPEB` (Non-Even `[12, 6, 4]` Multi-Shell Singleton Identity)**:
For any multi-shell weight-3 count `s ≤ 42`, setting `c₀ = 144 + 4 s` and `c_f = 84 - 2 s`
satisfies `c₀ + 2 c_f = 312`, normalized LP equality `c₀ / 768 + 2 * (c_f / 768) = 13 / 32`,
and exact balance difference `c₀ - c_f = 60 + 6 s`. -/
theorem n6_multishell_typeB_zero_excess (s : ℕ) (hs : s ≤ 42) :
    let c0 : ℕ := 144 + 4 * s
    let cf : ℕ := 84 - 2 * s
    (c0 + 2 * cf = 312) ∧
    ((c0 : ℝ) / 768 + 2 * ((cf : ℝ) / 768) = 13 / 32) ∧
    ((c0 : ℝ) - (cf : ℝ) = 60 + 6 * (s : ℝ)) := by
  dsimp only
  have h2s : 2 * s ≤ 84 := by omega
  have hnat : (144 + 4 * s) + 2 * (84 - 2 * s) = 312 := by omega
  have hcf_cast : ((84 - 2 * s : ℕ) : ℝ) = (84 : ℝ) - 2 * (s : ℝ) := by
    rw [Nat.cast_sub h2s]
    push_cast
    ring
  have hc0_cast : ((144 + 4 * s : ℕ) : ℝ) = (144 : ℝ) + 4 * (s : ℝ) := by
    push_cast
    ring
  refine ⟨hnat, ?_, ?_⟩
  · rw [hc0_cast, hcf_cast]
    ring
  · rw [hc0_cast, hcf_cast]
    ring

/-- **Theorem `OC03-W4-N6-EXACT` (Exact Zero-Gap Closure of `R_6^rand`)**:
Mixing the two certified non-even `[12, 6, 4]` witnesses `T6_160_76` (`(5/24, 19/192)`) and
`T6_164_74` (`(41/192, 37/384)`) with balance weight `λ₆ = 15 - 128 (a - b) ∈ (0, 1)` hits the
exact `OC03-W2-ISO` LP lower bound `g₆^rand = 13 / 96 - (a + 2 b) / 3` with ZERO gap! -/
theorem n6_noneven_zero_gap_closure (a b : ℝ)
    (hd_lo : (7 : ℝ) / 64 < a - b) (hd_hi : a - b < (15 : ℝ) / 128) :
    let lam6 : ℝ := 15 - 128 * (a - b)
    let D0m : ℝ := lam6 * (5 / 24) + (1 - lam6) * (41 / 192)
    let D6m : ℝ := lam6 * (19 / 192) + (1 - lam6) * (37 / 384)
    let g6_opt : ℝ := 13 / 96 - (a + 2 * b) / 3
    (0 < lam6 ∧ lam6 < 1) ∧
    (D0m - a = g6_opt ∧ D6m - b = g6_opt) ∧
    (D0m + 2 * D6m = 13 / 32) := by
  dsimp only
  exact ⟨⟨by linarith, by linarith⟩, ⟨by ring, by ring⟩, by ring⟩

/-- **Exact `n = 6` Superiority Over `2 + 4` and `1 + 5` Tensor-Product Archives**:
Both exact `2 + 4` and `1 + 5` product archives lie on `g₆_prod24 = 17 / 96 - (a + b) / 2`.
The zero-gap `n = 6` archive strictly beats both by `1 / 24 - (a - b) / 6 > 17 / 768 > 0`. -/
theorem n6_beats_product_24_and_15 (a b : ℝ) (hd_hi : a - b < (15 : ℝ) / 128) :
    let g6_opt : ℝ := 13 / 96 - (a + 2 * b) / 3
    let g6_prod24 : ℝ := 17 / 96 - (a + b) / 2
    (g6_prod24 - g6_opt = 1 / 24 - (a - b) / 6) ∧
    ((17 : ℝ) / 768 < g6_prod24 - g6_opt) := by
  dsimp only
  exact ⟨by ring, by linarith⟩

/-- **Exact `n = 6` Superiority Over `3 + 3` Product and All 6D Linear Codes**:
For `a - b < 15 / 128`, `g₆^rand` strictly beats the `3 + 3` product archive
`g₆_prod33 = 25 / 152 - (15 a + 23 b) / 38` by `> 319 / 14592` and strictly beats the
universal Rank-Nullity linear barrier `g₆_lin = 1 / 4 - (a + b) / 2` by `> 73 / 768`. -/
theorem n6_beats_product_33_and_linear (a b : ℝ) (hd_hi : a - b < (15 : ℝ) / 128) :
    let g6_opt : ℝ := 13 / 96 - (a + 2 * b) / 3
    let g6_prod33 : ℝ := 25 / 152 - (15 * a + 23 * b) / 38
    let g6_lin : ℝ := 1 / 4 - (a + b) / 2
    (g6_prod33 - g6_opt = 53 / 1824 - 7 * (a - b) / 114 ∧
      (319 : ℝ) / 14592 < g6_prod33 - g6_opt) ∧
    (g6_lin - g6_opt = 11 / 96 - (a - b) / 6 ∧
      (73 : ℝ) / 768 < g6_lin - g6_opt) := by
  dsimp only
  exact ⟨⟨by ring, by linarith⟩, ⟨by ring, by linarith⟩⟩

end DimensionSixZeroGap

-- ============================================================================
-- Section 3: OC03-W4-REPEL-LAW & OC03-W4-DILUTION (Repulsion & Dilution)
-- ============================================================================

section RepulsionLawAndDilution

/-- The `K`-th harmonic number `H_K = ∑_{j=0}^{K-1} 1 / (j + 1)`. -/
noncomputable def harmonicNumber (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1)

/-- Exact base values `H₁ = 1` and `H₂ = 3 / 2`. -/
theorem harmonicNumber_one_and_two :
    harmonicNumber 1 = 1 ∧ harmonicNumber 2 = 3 / 2 := by
  constructor
  · unfold harmonicNumber
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · unfold harmonicNumber
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num

/-- **Theorem `OC03-W4-REPEL-LAW` (Exact `K`-Block Repulsion-vs.-Pressure Decomposition)**:
For any `K : ℕ` and positive single-cell pressures `M_FK, M_tile > 0`, the exact `K`-block
expected normalized residual `-ln M_tile - H_K + ln K` decomposes identically into
`C₀ + Packing Pressure Loss - Repulsion Gain`. -/
theorem repel_law_decomposition (M_FK M_tile gammaE : ℝ) (K : ℕ)
    (hFK : 0 < M_FK) (htile : 0 < M_tile) :
    -Real.log M_tile - harmonicNumber K + Real.log (K : ℝ) =
      (-Real.log M_FK - gammaE) + Real.log (M_FK / M_tile) -
        (harmonicNumber K - Real.log (K : ℝ) - gammaE) := by
  rw [Real.log_div hFK.ne' htile.ne']
  ring

/-- **Exact Repulsion-vs.-Pressure Beating Threshold (`OC03-W4-REPEL-LAW` Corollary)**:
Beating Wave 1's record `-ln M_FK - γ_E - Δ_KCO` holds if and only if the single-cell packing
efficiency satisfies `exp(-(H_K - ln K - γ_E - Δ_KCO)) < M_tile / M_FK`. -/
theorem repel_law_beat_threshold_iff (M_FK M_tile gammaE deltaKCO : ℝ) (K : ℕ)
    (hFK : 0 < M_FK) (htile : 0 < M_tile) :
    (-Real.log M_tile - harmonicNumber K + Real.log (K : ℝ)) <
        (-Real.log M_FK - gammaE - deltaKCO) ↔
      Real.exp (-(harmonicNumber K - Real.log (K : ℝ) - gammaE - deltaKCO)) <
        M_tile / M_FK := by
  set r : ℝ := -(harmonicNumber K - Real.log (K : ℝ) - gammaE - deltaKCO)
  have hq_pos : 0 < M_tile / M_FK := div_pos htile hFK
  have hlog_div : Real.log (M_tile / M_FK) = Real.log M_tile - Real.log M_FK :=
    Real.log_div htile.ne' hFK.ne'
  have hequiv :
      (-Real.log M_tile - harmonicNumber K + Real.log (K : ℝ)) <
          (-Real.log M_FK - gammaE - deltaKCO) ↔
        r < Real.log (M_tile / M_FK) := by
    rw [hlog_div]
    dsimp only [r]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  rw [hequiv]
  constructor
  · intro hlt
    by_contra hnot
    have hge : M_tile / M_FK ≤ Real.exp r := not_lt.mp hnot
    have hlog_le : Real.log (M_tile / M_FK) ≤ Real.log (Real.exp r) :=
      Real.log_le_log hq_pos hge
    rw [Real.log_exp] at hlog_le
    linarith
  · intro hexp_lt
    have hlog_lt := Real.log_lt_log (Real.exp_pos r) hexp_lt
    rwa [Real.log_exp] at hlog_lt

private lemma one_add_quad_le_pow {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2 ≤ (1 + u) ^ m := by
  induction m with
  | zero =>
      norm_num
  | succ k ih =>
      have h1u_nn : 0 ≤ 1 + u := by linarith
      have hmul := mul_le_mul_of_nonneg_right ih h1u_nn
      have hstep :
          (1 + (k : ℝ) * u + ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 2) * (1 + u) =
            1 + ((k + 1 : ℕ) : ℝ) * u +
              (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2) * u ^ 2 +
              ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3 := by
        push_cast
        ring
      have hrem_nn : 0 ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * u ^ 3 := by
        cases k with
        | zero =>
            simp
        | succ r =>
            have hfac : (((r + 1 : ℕ) : ℝ) - 1) = (r : ℝ) := by
              push_cast
              ring
            rw [hfac]
            exact mul_nonneg
              (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num))
              (pow_nonneg hu 3)
      rw [pow_succ (1 + u) k]
      linarith

/-- **Calculus-Free Logarithmic Trapezoid Inequality**:
For every integer `K ≥ 1`, `ln((K + 1) / K) < (1 / 2) * (1 / K + 1 / (K + 1))`.
Proved purely from `Real.add_one_le_exp` and `Real.exp_nat_mul` at `m = (2 K + 1)^2 + 1`,
where the cleared polynomial gap equals `+1` identically! -/
theorem log_succ_div_lt_trapezoid (K : ℕ) (hK : 1 ≤ K) :
    Real.log (((K + 1 : ℕ) : ℝ) / (K : ℝ)) <
      (1 / 2 : ℝ) * (1 / (K : ℝ) + 1 / ((K + 1 : ℕ) : ℝ)) := by
  set k : ℝ := (K : ℝ)
  have hk_ge1 : (1 : ℝ) ≤ k := by
    dsimp only [k]
    exact_mod_cast hK
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk1_pos : (0 : ℝ) < k + 1 := by linarith
  have hcast_succ : ((K + 1 : ℕ) : ℝ) = k + 1 := by
    dsimp only [k]
    push_cast
    rfl
  rw [hcast_succ]
  set y : ℝ := (2 * k + 1) / (2 * k * (k + 1))
  have hden_pos : (0 : ℝ) < 2 * k * (k + 1) := by positivity
  have hy_eq : (1 / 2 : ℝ) * (1 / k + 1 / (k + 1)) = y := by
    dsimp only [y]
    symm
    rw [div_eq_iff hden_pos.ne']
    have h1 : 1 / k * (2 * k * (k + 1)) = 2 * (k + 1) := by
      have hc : k * (1 / k) = 1 := mul_div_cancel₀ 1 hk_pos.ne'
      calc
        1 / k * (2 * k * (k + 1)) = 2 * (k + 1) * (k * (1 / k)) := by ring
        _ = 2 * (k + 1) * 1 := by rw [hc]
        _ = 2 * (k + 1) := by ring
    have h2 : 1 / (k + 1) * (2 * k * (k + 1)) = 2 * k := by
      have hc : (k + 1) * (1 / (k + 1)) = 1 := mul_div_cancel₀ 1 hk1_pos.ne'
      calc
        1 / (k + 1) * (2 * k * (k + 1)) = 2 * k * ((k + 1) * (1 / (k + 1))) := by ring
        _ = 2 * k * 1 := by rw [hc]
        _ = 2 * k := by ring
    symm
    calc
      (1 / 2 : ℝ) * (1 / k + 1 / (k + 1)) * (2 * k * (k + 1))
          = (1 / 2 : ℝ) * (1 / k * (2 * k * (k + 1)) +
              1 / (k + 1) * (2 * k * (k + 1))) := by ring
      _ = (1 / 2 : ℝ) * (2 * (k + 1) + 2 * k) := by rw [h1, h2]
      _ = 2 * k + 1 := by ring
  rw [hy_eq]
  set m : ℕ := (2 * K + 1) ^ 2 + 1
  have hm_cast : (m : ℝ) = (2 * k + 1) ^ 2 + 1 := by
    dsimp only [m, k]
    push_cast
    rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    rw [hm_cast]
    positivity
  set u : ℝ := y / (m : ℝ)
  have hy_nn : 0 ≤ y := by
    dsimp only [y]
    positivity
  have hu_nn : 0 ≤ u := by
    dsimp only [u]
    exact div_nonneg hy_nn hm_pos.le
  have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpow : (1 + u) ^ m ≤ Real.exp u ^ m := pow_le_pow_left₀ (by linarith) h1u m
  have hexp_m : Real.exp u ^ m = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [u]
    exact mul_div_cancel₀ y hm_pos.ne'
  have hbern : 1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2 ≤ Real.exp y :=
    le_trans (one_add_quad_le_pow hu_nn m) (hexp_m ▸ hpow)
  -- Clear positive denominator D = 8 k^2 (k + 1)^2 m; the exact polynomial gap is +1!
  set D : ℝ := 8 * k ^ 2 * (k + 1) ^ 2 * (m : ℝ)
  have hD_pos : 0 < D := by
    dsimp only [D]
    positivity
  have hmu : (m : ℝ) * u = y := by
    dsimp only [u]
    exact mul_div_cancel₀ y hm_pos.ne'
  have hky : (2 * k * (k + 1)) * y = 2 * k + 1 := by
    dsimp only [y]
    exact mul_div_cancel₀ (2 * k + 1) hden_pos.ne'
  have hku : (2 * k * (k + 1) * (m : ℝ)) * u = 2 * k + 1 := by
    calc
      (2 * k * (k + 1) * (m : ℝ)) * u = (2 * k * (k + 1)) * ((m : ℝ) * u) := by ring
      _ = (2 * k * (k + 1)) * y := by rw [hmu]
      _ = 2 * k + 1 := hky
  have hlhs_D : D * ((k + 1) / k) = 8 * k * (k + 1) ^ 3 * (m : ℝ) := by
    have hc : k * ((k + 1) / k) = k + 1 := mul_div_cancel₀ (k + 1) hk_pos.ne'
    dsimp only [D]
    calc
      (8 * k ^ 2 * (k + 1) ^ 2 * (m : ℝ)) * ((k + 1) / k)
          = (8 * k * (k + 1) ^ 2 * (m : ℝ)) * (k * ((k + 1) / k)) := by ring
      _ = (8 * k * (k + 1) ^ 2 * (m : ℝ)) * (k + 1) := by rw [hc]
      _ = 8 * k * (k + 1) ^ 3 * (m : ℝ) := by ring
  have hrhs_D :
      D * (1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2) =
        8 * k ^ 2 * (k + 1) ^ 2 * (m : ℝ) +
          4 * k * (k + 1) * (2 * k + 1) * (m : ℝ) +
          ((m : ℝ) - 1) * (2 * k + 1) ^ 2 := by
    have hterm1 : D * ((m : ℝ) * u) = 4 * k * (k + 1) * (2 * k + 1) * (m : ℝ) := by
      dsimp only [D]
      calc
        (8 * k ^ 2 * (k + 1) ^ 2 * (m : ℝ)) * ((m : ℝ) * u)
            = (4 * k * (k + 1) * (m : ℝ)) * ((2 * k * (k + 1)) * y) := by
              rw [hmu]
              ring
        _ = 4 * k * (k + 1) * (2 * k + 1) * (m : ℝ) := by
              rw [hky]
              ring
    have hterm2 :
        D * (((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2) =
          ((m : ℝ) - 1) * (2 * k + 1) ^ 2 := by
      dsimp only [D]
      calc
        (8 * k ^ 2 * (k + 1) ^ 2 * (m : ℝ)) * (((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2)
            = ((m : ℝ) - 1) * ((2 * k * (k + 1) * (m : ℝ)) * u) ^ 2 := by ring
        _ = ((m : ℝ) - 1) * (2 * k + 1) ^ 2 := by rw [hku]
    have hD_def : D = 8 * k ^ 2 * (k + 1) ^ 2 * (m : ℝ) := rfl
    calc
      D * (1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2)
          = D + D * ((m : ℝ) * u) + D * (((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2) := by ring
      _ = 8 * k ^ 2 * (k + 1) ^ 2 * (m : ℝ) +
            4 * k * (k + 1) * (2 * k + 1) * (m : ℝ) +
            ((m : ℝ) - 1) * (2 * k + 1) ^ 2 := by
          rw [hterm1, hterm2, hD_def]
  have hgap_one :
      D * (1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2) -
        D * ((k + 1) / k) = 1 := by
    rw [hrhs_D, hlhs_D, hm_cast]
    ring
  have hmul_lt :
      D * ((k + 1) / k) < D * (1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2) := by
    linarith
  have hratio_lt :
      (k + 1) / k < 1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2 := by
    by_contra hnot
    have hle :
        1 + (m : ℝ) * u + ((m : ℝ) * ((m : ℝ) - 1) / 2) * u ^ 2 ≤ (k + 1) / k :=
      not_lt.mp hnot
    have hmul_le := mul_le_mul_of_nonneg_left hle hD_pos.le
    linarith
  have hlt_exp : (k + 1) / k < Real.exp y := lt_of_lt_of_le hratio_lt hbern
  have hlog_lt := Real.log_lt_log (div_pos hk1_pos hk_pos) hlt_exp
  rwa [Real.log_exp] at hlog_lt

/-- **Monotone Decay of `H_K - ln K`**:
For every `K ≥ 1`, `H_{K+1} - ln(K + 1) ≤ H_K - ln K` (proved via `Real.log_le_sub_one_of_pos`). -/
theorem harmonic_sub_log_antitone (K : ℕ) (hK : 1 ≤ K) :
    harmonicNumber (K + 1) - Real.log ((K + 1 : ℕ) : ℝ) ≤
      harmonicNumber K - Real.log (K : ℝ) := by
  have hk_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hk_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hH : harmonicNumber (K + 1) = harmonicNumber K + 1 / ((K + 1 : ℕ) : ℝ) := by
    unfold harmonicNumber
    rw [Finset.sum_range_succ]
    congr 1
    push_cast
    rfl
  have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
  rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog_sub
  have hsum1 : (K : ℝ) / ((K + 1 : ℕ) : ℝ) + 1 / ((K + 1 : ℕ) : ℝ) = 1 := by
    rw [← add_div, div_eq_iff hk1_pos.ne']
    push_cast
    ring
  rw [hH]
  linarith

private lemma trapezoid_step_strict_inc (K : ℕ) (hK : 1 ≤ K) :
    harmonicNumber K - Real.log (K : ℝ) - 1 / (2 * (K : ℝ)) <
      harmonicNumber (K + 1) - Real.log ((K + 1 : ℕ) : ℝ) -
        1 / (2 * ((K + 1 : ℕ) : ℝ)) := by
  have hk_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hk_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hH : harmonicNumber (K + 1) = harmonicNumber K + 1 / ((K + 1 : ℕ) : ℝ) := by
    unfold harmonicNumber
    rw [Finset.sum_range_succ]
    congr 1
    push_cast
    rfl
  have htrap := log_succ_div_lt_trapezoid K hK
  rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at htrap
  have hhalfK : (1 / 2 : ℝ) * (1 / (K : ℝ)) = 1 / (2 * (K : ℝ)) := by
    have h2K_pos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
    symm
    rw [div_eq_iff h2K_pos.ne']
    have hc : (K : ℝ) * (1 / (K : ℝ)) = 1 := mul_div_cancel₀ 1 hk_pos.ne'
    symm
    calc
      (1 / 2 : ℝ) * (1 / (K : ℝ)) * (2 * (K : ℝ)) = (K : ℝ) * (1 / (K : ℝ)) := by ring
      _ = 1 := hc
  have hhalfK1 : (1 / 2 : ℝ) * (1 / ((K + 1 : ℕ) : ℝ)) = 1 / (2 * ((K + 1 : ℕ) : ℝ)) := by
    have h2K1_pos : (0 : ℝ) < 2 * ((K + 1 : ℕ) : ℝ) := by positivity
    symm
    rw [div_eq_iff h2K1_pos.ne']
    have hc : ((K + 1 : ℕ) : ℝ) * (1 / ((K + 1 : ℕ) : ℝ)) = 1 := mul_div_cancel₀ 1 hk1_pos.ne'
    symm
    calc
      (1 / 2 : ℝ) * (1 / ((K + 1 : ℕ) : ℝ)) * (2 * ((K + 1 : ℕ) : ℝ))
          = ((K + 1 : ℕ) : ℝ) * (1 / ((K + 1 : ℕ) : ℝ)) := by ring
      _ = 1 := hc
  have hlin :
      (1 / 2 : ℝ) * (1 / (K : ℝ) + 1 / ((K + 1 : ℕ) : ℝ)) =
        1 / (2 * (K : ℝ)) + 1 / (2 * ((K + 1 : ℕ) : ℝ)) := by
    rw [mul_add, hhalfK, hhalfK1]
  have hsplit : 1 / ((K + 1 : ℕ) : ℝ) =
      1 / (2 * ((K + 1 : ℕ) : ℝ)) + 1 / (2 * ((K + 1 : ℕ) : ℝ)) := by
    have h2K1_pos : (0 : ℝ) < 2 * ((K + 1 : ℕ) : ℝ) := by positivity
    rw [div_eq_iff hk1_pos.ne']
    have hc : (2 * ((K + 1 : ℕ) : ℝ)) * (1 / (2 * ((K + 1 : ℕ) : ℝ))) = 1 :=
      mul_div_cancel₀ 1 h2K1_pos.ne'
    symm
    calc
      (1 / (2 * ((K + 1 : ℕ) : ℝ)) + 1 / (2 * ((K + 1 : ℕ) : ℝ))) * ((K + 1 : ℕ) : ℝ)
          = (2 * ((K + 1 : ℕ) : ℝ)) * (1 / (2 * ((K + 1 : ℕ) : ℝ))) := by ring
      _ = 1 := hc
  rw [hH]
  linarith

/-- **Finite-Telescope Repulsion-Gain Upper Bound (`1 / (2 K)` Ceiling)**:
For every `1 ≤ K < M`, the exact finite repulsion-gain difference satisfies
`(H_K - ln K) - (H_M - ln M) < 1 / (2 K) - 1 / (2 M) < 1 / (2 K)`. -/
theorem repel_gain_finite_telescope_lt_half_inv (K M : ℕ) (hK : 1 ≤ K) (hKM : K < M) :
    (harmonicNumber K - Real.log (K : ℝ)) - (harmonicNumber M - Real.log (M : ℝ)) <
      1 / (2 * (K : ℝ)) - 1 / (2 * (M : ℝ)) ∧
    (harmonicNumber K - Real.log (K : ℝ)) - (harmonicNumber M - Real.log (M : ℝ)) <
      1 / (2 * (K : ℝ)) := by
  have hstrict :
      harmonicNumber K - Real.log (K : ℝ) - 1 / (2 * (K : ℝ)) <
        harmonicNumber M - Real.log (M : ℝ) - 1 / (2 * (M : ℝ)) := by
    have hshift : ∀ d : ℕ,
        harmonicNumber K - Real.log (K : ℝ) - 1 / (2 * (K : ℝ)) <
          harmonicNumber (K + d + 1) - Real.log ((K + d + 1 : ℕ) : ℝ) -
            1 / (2 * ((K + d + 1 : ℕ) : ℝ)) := by
      intro d
      induction d with
      | zero =>
          exact trapezoid_step_strict_inc K hK
      | succ r ih =>
          have hstep := trapezoid_step_strict_inc (K + r + 1) (by omega)
          have hidx : K + (r + 1) + 1 = (K + r + 1) + 1 := by omega
          rw [hidx]
          exact lt_trans ih hstep
    have hM_eq : M = K + (M - K - 1) + 1 := by omega
    rw [hM_eq]
    exact hshift (M - K - 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hM1 : 1 ≤ M := by omega
    have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    linarith
  have hterm_pos : 0 < 1 / (2 * (M : ℝ)) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- **Theorem `OC03-W4-DILUTION` (Exponential Dilution & Macroscopic Repulsion Floor)**:
Given a `K`-block partition of `2^n` archive cells into blocks of size `L` (`K * L = 2^n`)
whose repulsion gain satisfies `Δ_repel < 1 / (2 K)`:
1. `Δ_repel < L / (2 * 2^n)` (exponential dilution for every sub-exponential `L = o(2^n)`);
2. Any repelling archive beating Wave 1's micro-phase gain `Δ_KCO` (`Δ_KCO ≤ Δ_repel`) must have
   macroscopic block fraction `1 - κ₂ = L / 2^n > 2 * Δ_KCO`;
3. Explicit polynomial-block witness at `n = 60, L = 60^4`: `60^4 / (2 * 2^60) < 6 / 10^12`. -/
theorem repel_exponential_dilution_and_macro_floor
    (n : ℕ) (K L deltaRepel deltaKCO : ℝ)
    (hK : 0 < K) (hKL : K * L = (2 : ℝ) ^ n)
    (hrepel_ub : deltaRepel < 1 / (2 * K))
    (hbeat : deltaKCO ≤ deltaRepel) :
    (deltaRepel < L / (2 * (2 : ℝ) ^ n)) ∧
    (2 * deltaKCO < L / (2 : ℝ) ^ n) ∧
    ((60 : ℝ) ^ 4 / (2 * (2 : ℝ) ^ 60) < (6 : ℝ) / 10 ^ 12) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2K_pos : (0 : ℝ) < 2 * K := by positivity
  have h2pow_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ n := by positivity
  have hfrac_eq : 1 / (2 * K) = L / (2 * (2 : ℝ) ^ n) := by
    symm
    rw [div_eq_iff h2pow_pos.ne']
    have hc : (2 * K) * (1 / (2 * K)) = 1 := mul_div_cancel₀ 1 h2K_pos.ne'
    symm
    calc
      1 / (2 * K) * (2 * (2 : ℝ) ^ n) = 1 / (2 * K) * (2 * (K * L)) := by rw [← hKL]
      _ = ((2 * K) * (1 / (2 * K))) * L := by ring
      _ = 1 * L := by rw [hc]
      _ = L := by ring
  have hdil : deltaRepel < L / (2 * (2 : ℝ) ^ n) := hfrac_eq ▸ hrepel_ub
  have hmacro : 2 * deltaKCO < L / (2 : ℝ) ^ n := by
    have hlt : deltaKCO < L / (2 * (2 : ℝ) ^ n) := lt_of_le_of_lt hbeat hdil
    have hmul2 : 2 * (L / (2 * (2 : ℝ) ^ n)) = L / (2 : ℝ) ^ n := by
      have hc : (2 * (2 : ℝ) ^ n) * (L / (2 * (2 : ℝ) ^ n)) = L :=
        mul_div_cancel₀ L h2pow_pos.ne'
      symm
      rw [div_eq_iff hpow_pos.ne']
      calc
        L = (2 * (2 : ℝ) ^ n) * (L / (2 * (2 : ℝ) ^ n)) := hc.symm
        _ = 2 * (L / (2 * (2 : ℝ) ^ n)) * (2 : ℝ) ^ n := by ring
    linarith
  have hn60 : (60 : ℝ) ^ 4 / (2 * (2 : ℝ) ^ 60) < (6 : ℝ) / 10 ^ 12 := by
    norm_num
  exact ⟨hdil, hmacro, hn60⟩

end RepulsionLawAndDilution

end EMFFUnified.HigherDimSpherePhaseOC03
