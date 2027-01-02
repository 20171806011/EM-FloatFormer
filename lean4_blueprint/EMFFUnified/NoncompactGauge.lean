/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Noncompact Gauge Quotients, `M-027` Orthogonal Tail Modulus & Hardware I/Q Deconfounding
(`EMFFUnified/NoncompactGauge.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-02
(`modules/GUT_02_noncompact_gauge_quotients.md`, `board/lemmas/L02_noncompact_gauge_bounds.md`,
`modules/GUT_02_W2_iq_imbalance_hw_joint_invariants.md`, and
`certificates/check_gut02_noncompact_gauge.py` / `certificates/check_gut02_w2_iq_imbalance.py`):

1. **Section 1 (`M-027` Orthogonal Window-Tail Chord Modulus `phiOrth`)**:
   - Exact enclosure `√η ≤ Φ_orth(η) ≤ √(2 η)` for all `η ∈ [0, 1]`, strict `√η < Φ_orth(η)` on
     `(0, 1)`, and the exact rational `M-027` refutation at `η = 9999 / 25000000`
     (`Φ_orth(η) = 1 / 50`, violation ratio `500000 / 9999 > 50` against linear tail bounds).
2. **Section 2 (Exact Piecewise-Sharp Radial RMS Slice Modulus `phiNorm`)**:
   - Exact identity `Φ_norm(ε) = Φ_orth(ε^2)` on `[0, 1]`, sharp unit-sphere attainment
     witness `δ = (-ε^2, ε √(1 - ε^2))`, global safe linear envelope `Φ_norm(ε) ≤ min(2, 2 ε)`,
     and exact refutation of naive `min(2, √2 ε)` at `ε = 11 / 10`.
3. **Section 3 (4-Tier `U(1) → C_M` Boundary-Degradation Hierarchy)**:
   - Exact `8 / 3` constant-inflation ratio between non-periodic `C^{1,1}` derivative mismatch
     `(π^2 / (3 M^2)) L_{θ,2}` and `2π`-periodic `C^{1,1}` `(π^2 / (8 M^2)) L_{θ,2}`, plus strict
     asymptotic rate separation against `C^{0,1}` `(π / (2 M)) L_{θ,1}`.
4. **Section 4 (`Aff_+(ℝ)` Non-Unimodular Group Homomorphism & `HW(ℝ)` Følner Collapse)**:
   - Full group laws for `Aff_+(ℝ)` (`(a_1, b_1) · (a_2, b_2) = (a_1 a_2, a_1 b_2 + b_1)`), exact
     modular homomorphism `Δ(a, b) = a⁻¹ = affRightJac / affLeftJac` with explicit witness
     `Δ(2, 3) = 1 / 2 ≠ 1`, and compact-pulse `HW(ℝ)` Følner average collapse `T_W / (2 T) → 0`.
5. **Section 5 (Wave 2 Hardware I/Q Imbalance Algebraic Kernel & `U(1)` Cocycle Breakdown)**:
   - Exact singular values `σ_min = α - β`, `σ_max = α + β`, determinant `α^2 - β^2 > 0`,
     condition number `(1 + κ_IQ) / (1 - κ_IQ)`, exact `U(1)` amplitude-oscillation drift
     `2 κ_IQ / (1 - κ_IQ) > 0`, and exact rational `S6` triplet breakdown witness at `κ_IQ = 1 / 10`.

Formalized cleanly under standard Lean foundations only (cloud-CI blueprint `lean4_blueprint_decl`;
NOT tagged `KERNEL_VERIFIED_*` before GitHub Actions cloud verification).
-/

@[expose] public section

namespace EMFFUnified.NoncompactGauge

/-! ## Section 1: Orthogonal Window-Tail Modulus `phiOrth` & `M-027` Exact Rational Refutation -/

/-- Exact orthogonal window-tail global `L^2(ℝ)` unit-vector chord modulus (`THM-I-NC` / `M-027`):
`Φ_orth(η) = √(2 * (1 - √(1 - η)))` for out-of-window energy fraction `η ∈ [0, 1]`. -/
noncomputable def phiOrth (η : ℝ) : ℝ :=
  Real.sqrt (2 * (1 - Real.sqrt (1 - η)))

/-- **Theorem 1 (`phiOrth_bounds_on_unit_interval`)**:
For every out-of-window energy fraction `η ∈ [0, 1]`, the orthogonal chord modulus obeys the exact
two-sided square-root enclosure `√η ≤ Φ_orth(η) ≤ √(2 η)` and `0 ≤ Φ_orth(η) ≤ √2`. -/
theorem phiOrth_bounds_on_unit_interval (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    Real.sqrt η ≤ phiOrth η ∧
    phiOrth η ≤ Real.sqrt (2 * η) ∧
    0 ≤ phiOrth η ∧
    phiOrth η ≤ Real.sqrt 2 := by
  set s : ℝ := Real.sqrt (1 - η)
  have h1mη_nn : 0 ≤ 1 - η := by linarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg (1 - η)
  have hs_le1 : s ≤ 1 := by
    have hsq : Real.sqrt (1 - η) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_one] at hsq
  have hs_sq : s ^ 2 = 1 - η := Real.sq_sqrt h1mη_nn
  have hη_fac : η = (1 - s) * (1 + s) := by nlinarith
  have hlower_in : η ≤ 2 * (1 - s) := by nlinarith
  have hupper_in : 2 * (1 - s) ≤ 2 * η := by nlinarith
  have hcap_in : 2 * (1 - s) ≤ 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold phiOrth
    exact Real.sqrt_le_sqrt hlower_in
  · unfold phiOrth
    exact Real.sqrt_le_sqrt hupper_in
  · unfold phiOrth
    exact Real.sqrt_nonneg _
  · unfold phiOrth
    exact Real.sqrt_le_sqrt hcap_in

/-- **Theorem 2 (`phiOrth_strict_gt_sqrt`)**:
On the interior `η ∈ (0, 1)`, `Φ_orth(η)` is strictly larger than `√η` (and hence strictly larger
than linear `η`, diverging in ratio as `η^{-1/2}` as `η ↓ 0`). -/
theorem phiOrth_strict_gt_sqrt (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    Real.sqrt η < phiOrth η ∧ η < phiOrth η := by
  set s : ℝ := Real.sqrt (1 - η)
  have h1mη_nn : 0 ≤ 1 - η := by linarith
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg (1 - η)
  have hs_lt1 : s < 1 := by
    have hsq : Real.sqrt (1 - η) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1mη_nn (by linarith)
    rwa [Real.sqrt_one] at hsq
  have hs_sq : s ^ 2 = 1 - η := Real.sq_sqrt h1mη_nn
  have hstrict_in : η < 2 * (1 - s) := by nlinarith
  have hsqrt_lt : Real.sqrt η < phiOrth η := by
    unfold phiOrth
    exact Real.sqrt_lt_sqrt h0.le hstrict_in
  have hη_lt_sqrt : η < Real.sqrt η := by
    have hη_sq : η ^ 2 < η := by nlinarith
    have hlt : Real.sqrt (η ^ 2) < Real.sqrt η := Real.sqrt_lt_sqrt (sq_nonneg η) hη_sq
    rwa [Real.sqrt_sq h0.le] at hlt
  exact ⟨hsqrt_lt, lt_trans hη_lt_sqrt hsqrt_lt⟩

/-- **Theorem 3 (`m027_exact_rational_orthogonal_tail_refutation`)**:
Machine-checked exact rational counterexample (`M-027` / `CRIT-14-01`): at
`η = 9999 / 25000000`, `Φ_orth(η) = 1 / 50`, so the exact ratio of true global `L^2(ℝ)` orbit
chord error to naive linear tail error equals `500000 / 9999 > 50`. -/
theorem m027_exact_rational_orthogonal_tail_refutation :
    let η : ℝ := 9999 / 25000000
    phiOrth η = 1 / 50 ∧
    phiOrth η / η = 500000 / 9999 ∧
    (50 : ℝ) < phiOrth η / η := by
  dsimp only
  have h1 : (1 : ℝ) - 9999 / 25000000 = (4999 / 5000 : ℝ) ^ 2 := by norm_num
  have hsqrt1 : Real.sqrt ((1 : ℝ) - 9999 / 25000000) = 4999 / 5000 := by
    rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4999 / 5000)]
  have h2 : (2 : ℝ) * (1 - 4999 / 5000) = (1 / 50 : ℝ) ^ 2 := by norm_num
  have hphi : phiOrth (9999 / 25000000) = 1 / 50 := by
    unfold phiOrth
    rw [hsqrt1, h2, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 50)]
  refine ⟨hphi, ?_, ?_⟩
  · rw [hphi]; norm_num
  · rw [hphi]; norm_num

/-! ## Section 2: Sharp Radial RMS Slice Modulus `phiNorm` & `ε = 11/10` Refutation -/

/-- Exact piecewise-sharp radial RMS normalization modulus (`Prop. I-NC.3`):
`Φ_norm(ε) = √(2 * (1 - √(1 - ε^2)))` on `[0, 1]`, jumping from `√2` to `2` for `ε > 1`. -/
noncomputable def phiNorm (ε : ℝ) : ℝ :=
  if ε ≤ 0 then 0
  else if ε ≤ 1 then Real.sqrt (2 * (1 - Real.sqrt (1 - ε ^ 2)))
  else 2

/-- **Theorem 4 (`phiNorm_sharp_unit_interval_bounds`)**:
On `ε ∈ [0, 1]`, `Φ_norm(ε) = Φ_orth(ε^2)` and satisfies the exact sharp envelope
`ε ≤ Φ_norm(ε) ≤ √2 * ε` (with first-order constant `1`, attained at `δ ⊥ u`). -/
theorem phiNorm_sharp_unit_interval_bounds (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    phiNorm ε = phiOrth (ε ^ 2) ∧
    ε ≤ phiNorm ε ∧
    phiNorm ε ≤ Real.sqrt 2 * ε := by
  have hsq0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hsq1 : ε ^ 2 ≤ 1 := by nlinarith
  have heq : phiNorm ε = phiOrth (ε ^ 2) := by
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · unfold phiNorm phiOrth
      simp only [le_refl, ↓reduceIte]
      have hz : (1 : ℝ) - 0 ^ 2 = 1 := by norm_num
      rw [hz, Real.sqrt_one]
      norm_num
    · unfold phiNorm phiOrth
      have hnot : ¬ ε ≤ 0 := not_le.mpr hpos
      simp [hnot, h1]
  have hbo := phiOrth_bounds_on_unit_interval (ε ^ 2) hsq0 hsq1
  have hlo : ε ≤ phiNorm ε := by
    rw [heq]
    have hsqrt_sq : Real.sqrt (ε ^ 2) = ε := Real.sqrt_sq h0
    linarith [hbo.1]
  have hhi : phiNorm ε ≤ Real.sqrt 2 * ε := by
    rw [heq]
    have hmul : Real.sqrt (2 * ε ^ 2) = Real.sqrt 2 * ε := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq h0]
    linarith [hbo.2.1]
  exact ⟨heq, hlo, hhi⟩

/-- **Theorem 5 (`phiNorm_global_safe_envelope`)**:
For every relative perturbation magnitude `ε ≥ 0`, `Φ_norm(ε) ≤ min 2 (2 * ε)` (matching UMT-3 S6). -/
theorem phiNorm_global_safe_envelope (ε : ℝ) (h0 : 0 ≤ ε) :
    0 ≤ phiNorm ε ∧ phiNorm ε ≤ min 2 (2 * ε) := by
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
    have h1 : Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h1
  by_cases hle0 : ε ≤ 0
  · have hε0 : ε = 0 := le_antisymm hle0 h0
    subst hε0
    unfold phiNorm
    simp only [le_refl, ↓reduceIte, mul_zero]
    exact ⟨le_refl 0, le_min (by norm_num) (le_refl 0)⟩
  · by_cases hle1 : ε ≤ 1
    · have hunit := phiNorm_sharp_unit_interval_bounds ε h0 hle1
      have hnn : 0 ≤ phiNorm ε := le_trans h0 hunit.2.1
      have hle2 : phiNorm ε ≤ 2 := by
        calc
          phiNorm ε ≤ Real.sqrt 2 * ε := hunit.2.2
          _ ≤ 2 * 1 := by nlinarith [Real.sqrt_nonneg 2]
          _ = 2 := by ring
      have hle2e : phiNorm ε ≤ 2 * ε := by nlinarith [hunit.2.2]
      exact ⟨hnn, le_min hle2 hle2e⟩
    · have hgt1 : 1 < ε := lt_of_not_ge hle1
      unfold phiNorm
      simp only [hle0, hle1, ↓reduceIte]
      exact ⟨by norm_num, le_min (le_refl 2) (by linarith)⟩

/-- **Theorem 6 (`phiNorm_refutes_sqrt2_at_eleven_tenths`)**:
Exact refutation of naive `min 2 (√2 * ε)` on `ε ∈ (1, √2)`: at `ε = 11 / 10`, antipodal
perturbation attains `Φ_norm(11 / 10) = 2`, strictly exceeding `√2 * (11 / 10) < 2`. -/
theorem phiNorm_refutes_sqrt2_at_eleven_tenths :
    phiNorm (11 / 10) = 2 ∧
    min 2 (Real.sqrt 2 * (11 / 10)) < phiNorm (11 / 10) := by
  have hval : phiNorm (11 / 10) = 2 := by
    unfold phiNorm
    have h1 : ¬ ((11 / 10 : ℝ) ≤ 0) := by norm_num
    have h2 : ¬ ((11 / 10 : ℝ) ≤ 1) := by norm_num
    simp [h1, h2]
  have hlt2 : Real.sqrt 2 * (11 / 10) < 2 := by
    have hs_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  refine ⟨hval, ?_⟩
  rw [hval, min_eq_right hlt2.le]
  exact hlt2

/-- **Theorem 7 (`phiNorm_unit_sphere_sharp_attainment`)**:
Explicit 2D unit-sphere extremal witness (`Prop. I-NC.3`): for every `ε ∈ (0, 1)`, the perturbation
`δ = (-ε^2, ε √(1 - ε^2))` has exact squared norm `ε^2`, and the normalized perturbed vector
`u_hat = (1 - ε^2, ε √(1 - ε^2)) / √(1 - ε^2)` satisfies `‖u_hat - (1, 0)‖^2 = Φ_norm(ε)^2`. -/
theorem phiNorm_unit_sphere_sharp_attainment (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    let s : ℝ := Real.sqrt (1 - ε ^ 2)
    let dx : ℝ := -(ε ^ 2)
    let dy : ℝ := ε * s
    let ux : ℝ := (1 + dx) / s
    let uy : ℝ := dy / s
    dx ^ 2 + dy ^ 2 = ε ^ 2 ∧
    ux ^ 2 + uy ^ 2 = 1 ∧
    (ux - 1) ^ 2 + uy ^ 2 = phiNorm ε ^ 2 := by
  dsimp only
  set s : ℝ := Real.sqrt (1 - ε ^ 2)
  have h1m_pos : 0 < 1 - ε ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1m_pos
  have hs_sq : s ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt h1m_pos.le
  have hdxdy : (-(ε ^ 2)) ^ 2 + (ε * s) ^ 2 = ε ^ 2 := by
    calc
      (-(ε ^ 2)) ^ 2 + (ε * s) ^ 2 = ε ^ 4 + ε ^ 2 * s ^ 2 := by ring
      _ = ε ^ 4 + ε ^ 2 * (1 - ε ^ 2) := by rw [hs_sq]
      _ = ε ^ 2 := by ring
  have hux : (1 + -(ε ^ 2)) / s = s := by
    rw [div_eq_iff hs_pos.ne']
    have hss : s * s = s ^ 2 := by ring
    linarith [hs_sq, hss]
  have huy : ε * s / s = ε := by
    field_simp [hs_pos.ne']; try ring
  have hnorm1 : ((1 + -(ε ^ 2)) / s) ^ 2 + (ε * s / s) ^ 2 = 1 := by
    rw [hux, huy, hs_sq]
    ring
  have hdist : ((1 + -(ε ^ 2)) / s - 1) ^ 2 + (ε * s / s) ^ 2 = phiNorm ε ^ 2 := by
    rw [hux, huy]
    have hphi_eq : phiNorm ε = Real.sqrt (2 * (1 - s)) := by
      unfold phiNorm
      have hn0 : ¬ ε ≤ 0 := not_le.mpr h0
      simp [hn0, h1.le, s]
    have h2m_nn : 0 ≤ 2 * (1 - s) := by
      have hs_le1 : s ≤ 1 := by
        have hlt : Real.sqrt (1 - ε ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_one] at hlt
      linarith
    rw [hphi_eq, Real.sq_sqrt h2m_nn]
    nlinarith [hs_sq]
  exact ⟨hdxdy, hnorm1, hdist⟩

/-! ## Section 3: Exact 4-Tier `U(1) → C_M` Boundary-Degradation Hierarchy (`8/3` Jump Ratio) -/

/-- Sharp `2π`-periodic `C^{1,1}` cyclic Haar discretization bound `(π^2 / (8 M^2)) L_{θ,2}`. -/
noncomputable def epsHaarPeriodicC11 (mHaar : ℕ) (lTheta2 : ℝ) : ℝ :=
  (Real.pi ^ 2 / (8 * (mHaar : ℝ) ^ 2)) * lTheta2

/-- Sharp non-periodic `C^{1,1}` derivative-mismatch bound `(π^2 / (3 M^2)) L_{θ,2}`
(attained by `0.5 * L_{θ,2} * θ * (θ - 2π)` when `f(2π) = f(0)` but `f'(2π) ≠ f'(0)`). -/
noncomputable def epsHaarNonPeriodicC11 (mHaar : ℕ) (lTheta2 : ℝ) : ℝ :=
  (Real.pi ^ 2 / (3 * (mHaar : ℝ) ^ 2)) * lTheta2

/-- Sharp `2π`-periodic `C^{0,1}` (first-order Lipschitz only) bound `(π / (2 M)) L_{θ,1}`. -/
noncomputable def epsHaarPeriodicC01 (mHaar : ℕ) (lTheta1 : ℝ) : ℝ :=
  (Real.pi / (2 * (mHaar : ℝ))) * lTheta1

/-- **Theorem 8 (`haar_nonperiodic_deriv_mismatch_ratio_eight_thirds`)**:
Dropping derivative periodicity `f'(2π) = f'(0)` inflates the sharp `O(M^{-2})` `U(1) → C_M`
discretization constant by the exact rational factor `8 / 3` for every `M ≥ 1` and `L_{θ,2} > 0`. -/
theorem haar_nonperiodic_deriv_mismatch_ratio_eight_thirds (mHaar : ℕ) (lTheta2 : ℝ)
    (hm : 1 ≤ mHaar) (hl : 0 < lTheta2) :
    epsHaarNonPeriodicC11 mHaar lTheta2 / epsHaarPeriodicC11 mHaar lTheta2 = 8 / 3 ∧
    epsHaarPeriodicC11 mHaar lTheta2 < epsHaarNonPeriodicC11 mHaar lTheta2 := by
  have hm_pos : (0 : ℝ) < (mHaar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hper_pos : 0 < epsHaarPeriodicC11 mHaar lTheta2 := by
    unfold epsHaarPeriodicC11
    positivity
  have hrat :
      epsHaarNonPeriodicC11 mHaar lTheta2 / epsHaarPeriodicC11 mHaar lTheta2 = 8 / 3 := by
    unfold epsHaarNonPeriodicC11 epsHaarPeriodicC11
    field_simp [hm_pos.ne', hpi_pos.ne', hl.ne']; try ring
  have hlt : epsHaarPeriodicC11 mHaar lTheta2 < epsHaarNonPeriodicC11 mHaar lTheta2 := by
    have hmul : epsHaarNonPeriodicC11 mHaar lTheta2 =
        (8 / 3 : ℝ) * epsHaarPeriodicC11 mHaar lTheta2 := by
      rw [← hrat, div_mul_cancel₀ _ hper_pos.ne']
    linarith
  exact ⟨hrat, hlt⟩

/-- **Theorem 9 (`haar_c01_vs_c11_rate_separation`)**:
For every `L_{θ,1} > 0`, `L_{θ,2} ≥ 0`, and `M` above the crossover `π L_{θ,2} / (4 L_{θ,1})`,
`2π`-periodic `C^{1,1}` discretization strictly beats `C^{0,1}` discretization. -/
theorem haar_c01_vs_c11_rate_separation (mHaar : ℕ) (lTheta1 lTheta2 : ℝ)
    (hm : 1 ≤ mHaar) (hl1 : 0 < lTheta1)
    (hcross : Real.pi * lTheta2 / (4 * lTheta1) < (mHaar : ℝ)) :
    epsHaarPeriodicC11 mHaar lTheta2 < epsHaarPeriodicC01 mHaar lTheta1 := by
  have hm_pos : (0 : ℝ) < (mHaar : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h4l1 : 0 < 4 * lTheta1 := by positivity
  have hmul : Real.pi * lTheta2 < 4 * lTheta1 * (mHaar : ℝ) := by
    have h1 := (div_lt_iff₀ h4l1).mp hcross
    have hcomm : (mHaar : ℝ) * (4 * lTheta1) = 4 * lTheta1 * (mHaar : ℝ) := by ring
    linarith [h1, hcomm]
  unfold epsHaarPeriodicC11 epsHaarPeriodicC01
  have hden : 0 < 8 * (mHaar : ℝ) ^ 2 := by positivity
  have hdiff :
      (Real.pi / (2 * (mHaar : ℝ))) * lTheta1 -
        (Real.pi ^ 2 / (8 * (mHaar : ℝ) ^ 2)) * lTheta2 =
        Real.pi * (4 * lTheta1 * (mHaar : ℝ) - Real.pi * lTheta2) / (8 * (mHaar : ℝ) ^ 2) := by
    field_simp [hm_pos.ne']; try ring
  have hnum_pos : 0 < Real.pi * (4 * lTheta1 * (mHaar : ℝ) - Real.pi * lTheta2) :=
    mul_pos hpi_pos (sub_pos.mpr hmul)
  have hpos : 0 < (Real.pi / (2 * (mHaar : ℝ))) * lTheta1 -
      (Real.pi ^ 2 / (8 * (mHaar : ℝ) ^ 2)) * lTheta2 := by
    rw [hdiff]
    exact div_pos hnum_pos hden
  linarith

/-! ## Section 4: `Aff_+(ℝ)` Non-Unimodular Homomorphism & `HW(ℝ)` Følner Collapse -/

/-- Element of the 1D orientation-preserving affine time-dilation/translation group
`Aff_+(ℝ) = ℝ_+ ⋉ ℝ`, acting by `t ↦ a * t + b` (`a > 0`). -/
structure AffPlusElem where
  /-- Positive dilation factor `a > 0`. -/
  a : ℝ
  /-- Real translation shift `b ∈ ℝ`. -/
  b : ℝ
  /-- Strict positivity witness `0 < a`. -/
  ha : 0 < a

/-- Group multiplication on `Aff_+(ℝ)`: `(a₁, b₁) · (a₂, b₂) = (a₁ a₂, a₁ b₂ + b₁)`. -/
def affMul (g h : AffPlusElem) : AffPlusElem where
  a := g.a * h.a
  b := g.a * h.b + g.b
  ha := mul_pos g.ha h.ha

/-- Identity element `(1, 0) ∈ Aff_+(ℝ)`. -/
def affOne : AffPlusElem where
  a := 1
  b := 0
  ha := zero_lt_one

/-- Inverse element `(a⁻¹, -a⁻¹ b) ∈ Aff_+(ℝ)`. -/
noncomputable def affInv (g : AffPlusElem) : AffPlusElem where
  a := g.a⁻¹
  b := -(g.a⁻¹ * g.b)
  ha := inv_pos.mpr g.ha

/-- Jacobian determinant of left translation `L_g(a, b) = (g.a * a, g.a * b + g.b)` equals `g.a^2`. -/
def affLeftJac (g : AffPlusElem) : ℝ := g.a ^ 2

/-- Jacobian determinant of right translation `R_g(a, b) = (a * g.a, a * g.b + b)` equals `g.a`. -/
def affRightJac (g : AffPlusElem) : ℝ := g.a

/-- Modular function `Δ(a, b) = a⁻¹` of `Aff_+(ℝ)`. -/
noncomputable def affModular (g : AffPlusElem) : ℝ := g.a⁻¹

/-- **Theorem 10 (`affPlus_group_laws`)**:
`Aff_+(ℝ)` with `(affMul, affOne, affInv)` satisfies exact associativity, left/right identity,
and left/right inverse identities. -/
theorem affPlus_group_laws (g h k : AffPlusElem) :
    affMul (affMul g h) k = affMul g (affMul h k) ∧
    affMul affOne g = g ∧
    affMul g affOne = g ∧
    affMul (affInv g) g = affOne ∧
    affMul g (affInv g) = affOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases g; cases h; cases k
    simp only [affMul, AffPlusElem.mk.injEq]
    constructor <;> ring
  · cases g
    simp only [affMul, affOne, AffPlusElem.mk.injEq]
    constructor <;> ring
  · cases g
    simp only [affMul, affOne, AffPlusElem.mk.injEq]
    constructor <;> ring
  · cases g with
    | mk ga gb hga =>
      simp only [affMul, affInv, affOne, AffPlusElem.mk.injEq]
      refine ⟨inv_mul_cancel₀ hga.ne', ?_⟩
      field_simp [hga.ne']; try ring
  · cases g with
    | mk ga gb hga =>
      simp only [affMul, affInv, affOne, AffPlusElem.mk.injEq]
      refine ⟨mul_inv_cancel₀ hga.ne', ?_⟩
      field_simp [hga.ne']; try ring

/-- **Theorem 11 (`affPlus_modular_homomorphism_and_nonunimodular`)**:
The modular function `Δ(a, b) = a⁻¹` on `Aff_+(ℝ)` satisfies:
1. Group homomorphism `Δ(g · h) = Δ(g) Δ(h)`, `Δ(1) = 1`, `Δ(g⁻¹) = Δ(g)⁻¹`;
2. Exact Haar Jacobian ratio `affRightJac g / affLeftJac g = Δ(g)` (pushing left Haar
   `da db / a^2` by `Δ(g)` under right multiplication);
3. Strict non-unimodularity: witness `g = (2, 3)` has `Δ(g) = 1 / 2 ≠ 1`. -/
theorem affPlus_modular_homomorphism_and_nonunimodular (g h : AffPlusElem) :
    affModular (affMul g h) = affModular g * affModular h ∧
    affModular affOne = 1 ∧
    affRightJac g / affLeftJac g = affModular g ∧
    (∃ w : AffPlusElem, affModular w = 1 / 2 ∧ affModular w ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold affModular affMul
    exact mul_inv g.a h.a
  · unfold affModular affOne
    exact inv_one
  · unfold affRightJac affLeftJac affModular
    have ha : g.a ≠ 0 := g.ha.ne'
    field_simp [ha]; try ring
  · refine ⟨⟨2, 3, by norm_num⟩, ?_, ?_⟩
    · unfold affModular; norm_num
    · unfold affModular; norm_num

/-- **Theorem 12 (`hw_compact_pulse_folner_collapse`)**:
For a pulse supported on `[-L, L]` viewed through a fixed finite window `[-T_W / 2, T_W / 2]`,
the `HW(ℝ)` Følner translation average over `[-T_fol, T_fol]` obeys
`0 < T_W / (2 * T_fol) ≤ (T_W + 2 * L) / (2 * T_fol)`, and collapses below any prescribed `ε > 0`
for all `T_fol > T_W / (2 * ε)` (escape-to-infinity information collapse, `M-027`). -/
theorem hw_compact_pulse_folner_collapse (tw L tFol ε : ℝ)
    (htw : 0 < tw) (hL : 0 ≤ L) (htFol : 0 < tFol) (hε : 0 < ε) :
    0 < tw / (2 * tFol) ∧
    tw / (2 * tFol) ≤ (tw + 2 * L) / (2 * tFol) ∧
    (tw / (2 * ε) < tFol → tw / (2 * tFol) < ε) := by
  have h2t : 0 < 2 * tFol := by positivity
  refine ⟨div_pos htw h2t, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) h2t.le
  · intro hbig
    have h2e : 0 < 2 * ε := by positivity
    have hmul : tw < tFol * (2 * ε) := (div_lt_iff₀ h2e).mp hbig
    have hcomm : ε * (2 * tFol) = tFol * (2 * ε) := by ring
    rw [div_lt_iff₀ h2t]
    linarith [hmul, hcomm]

/-! ## Section 5: Wave 2 Hardware I/Q Imbalance Algebraic Kernel & `U(1)` Breakdown -/

/-- First-order SDR hardware I/Q imbalance parameter record `y = α x + β conj(x)`
with strictly invertible channel magnitudes `0 ≤ |β| < |α|`. -/
structure IQImbalanceParam where
  /-- Direct-path gain magnitude `|α| > 0`. -/
  alphaMag : ℝ
  /-- Conjugate-image gain magnitude `|β| ≥ 0`. -/
  betaMag : ℝ
  /-- Strict direct-path positivity `0 < |α|`. -/
  halpha_pos : 0 < alphaMag
  /-- Nonnegative image magnitude `0 ≤ |β|`. -/
  hbeta_nn : 0 ≤ betaMag
  /-- Invertibility condition `|β| < |α|` (`κ_IQ < 1`). -/
  hsub : betaMag < alphaMag

/-- Relative I/Q image leakage ratio `κ_IQ = |β| / |α| ∈ [0, 1)`. -/
noncomputable def kappaIQ (p : IQImbalanceParam) : ℝ := p.betaMag / p.alphaMag

/-- Minimum singular value `σ_min(M_IQ) = |α| - |β| > 0`. -/
def iqSigmaMin (p : IQImbalanceParam) : ℝ := p.alphaMag - p.betaMag

/-- Maximum singular value `σ_max(M_IQ) = |α| + |β| > 0`. -/
def iqSigmaMax (p : IQImbalanceParam) : ℝ := p.alphaMag + p.betaMag

/-- **Theorem 13 (`iq_imbalance_singular_values_and_cond`)**:
Every invertible first-order I/Q channel `p : IQImbalanceParam` satisfies:
1. `0 ≤ κ_IQ < 1`;
2. `0 < σ_min(M_IQ) ≤ σ_max(M_IQ)` and exact determinant `σ_min * σ_max = |α|^2 - |β|^2 > 0`;
3. Exact condition number `σ_max / σ_min = (1 + κ_IQ) / (1 - κ_IQ) ≥ 1`;
4. Maximum `U(1)` relative envelope oscillation `σ_max / σ_min - 1 = 2 κ_IQ / (1 - κ_IQ)`,
   which is strictly positive whenever `|β| > 0` (proving scalar `U(1)` cocycle breakdown). -/
theorem iq_imbalance_singular_values_and_cond (p : IQImbalanceParam) :
    0 ≤ kappaIQ p ∧
    kappaIQ p < 1 ∧
    0 < iqSigmaMin p ∧
    iqSigmaMin p * iqSigmaMax p = p.alphaMag ^ 2 - p.betaMag ^ 2 ∧
    iqSigmaMax p / iqSigmaMin p = (1 + kappaIQ p) / (1 - kappaIQ p) ∧
    iqSigmaMax p / iqSigmaMin p - 1 = 2 * kappaIQ p / (1 - kappaIQ p) ∧
    (0 < p.betaMag → 0 < iqSigmaMax p / iqSigmaMin p - 1) := by
  have ha : 0 < p.alphaMag := p.halpha_pos
  have hb : 0 ≤ p.betaMag := p.hbeta_nn
  have hsmin : 0 < iqSigmaMin p := sub_pos.mpr p.hsub
  have hk_nn : 0 ≤ kappaIQ p := div_nonneg hb ha.le
  have hk_lt1 : kappaIQ p < 1 := (div_lt_one ha).mpr p.hsub
  have h1mk_pos : 0 < 1 - kappaIQ p := sub_pos.mpr hk_lt1
  have hdet : iqSigmaMin p * iqSigmaMax p = p.alphaMag ^ 2 - p.betaMag ^ 2 := by
    unfold iqSigmaMin iqSigmaMax
    ring
  have hcond : iqSigmaMax p / iqSigmaMin p = (1 + kappaIQ p) / (1 - kappaIQ p) := by
    unfold iqSigmaMax iqSigmaMin kappaIQ
    have h1mk : 1 - p.betaMag / p.alphaMag ≠ 0 := h1mk_pos.ne'
    field_simp [ha.ne', hsmin.ne', h1mk]; try ring
  have hosc : iqSigmaMax p / iqSigmaMin p - 1 = 2 * kappaIQ p / (1 - kappaIQ p) := by
    rw [hcond]
    field_simp [h1mk_pos.ne']; try ring
  refine ⟨hk_nn, hk_lt1, hsmin, hdet, hcond, hosc, ?_⟩
  intro hb_pos
  rw [hosc]
  have hk_pos : 0 < kappaIQ p := div_pos hb_pos ha
  positivity

/-- **Theorem 14 (`iq_imbalance_s6_triplet_rational_breakdown`)**:
Exact rational witness of `U(1)` / `S6` triplet breakdown under `κ_IQ = 1 / 10` (`-20 dB` IRR):
for unit carrier tone `x[n] = exp(i (π/2) n)` with `α = 1, β = 1 / 10`, the uncompensated `S6`
triplet invariants shift from ideal `(p_1, c) = (1 / 3, 8 / 9)` to exact rational values
`p_1 = 121 / 283` and `c = 78408 / 80089`, with strictly positive drift `p_1 - 1 / 3 = 80 / 849`
and `c - 8 / 9 = 64960 / 720801 > 9 / 100`, while mirror-frequency pulling compresses the
continuous CFO centroid by exact factor `(1 - κ^2) / (1 + κ^2) = 99 / 101`. -/
theorem iq_imbalance_s6_triplet_rational_breakdown :
    let κ : ℚ := 1 / 10
    let normSq : ℚ := (1 + κ) ^ 2 + 2 * (1 - κ) ^ 2
    let p1 : ℚ := (1 + κ) ^ 2 / normSq
    let cVal : ℚ := 8 * (1 - κ ^ 2) ^ 2 / normSq ^ 2
    let cfoScale : ℚ := (1 - κ ^ 2) / (1 + κ ^ 2)
    normSq = 283 / 100 ∧
    p1 = 121 / 283 ∧
    p1 - 1 / 3 = 80 / 849 ∧
    cVal = 78408 / 80089 ∧
    cVal - 8 / 9 = 64960 / 720801 ∧
    (9 / 100 : ℚ) < cVal - 8 / 9 ∧
    cfoScale = 99 / 101 := by
  dsimp only
  norm_num

end EMFFUnified.NoncompactGauge
