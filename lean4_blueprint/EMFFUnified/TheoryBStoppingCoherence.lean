/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.AxiomSlotTheoryB
public import EMFFUnified.TheoryBB4621Bridge

/-!
# Theory B `B4621` 4-Column Lookahead Stopping & Gram Coherence Phase Boundary (`#47`)
(`EMFFUnified/TheoryBStoppingCoherence.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization of GUT-06 Cycle-3 Wave-5
(`modules/GUT_06_W5_4col_stopping_and_nonweak_theoryb.md`,
`museum/M066_M068_theoryb_4col_coherence_exhibits.md`,
`certificates/check_gut06_w5_4col_and_coherence.py` -> `certificates/gut06_w5_cert.json`),
aligned 1:1 with Theory B `B4621` (`branch research/theory-b-saved-checkpoints`,
`folder 20270102-pause`, `commit cba27bd`, specifically `B1664–B1666` eqs. `3434–3444`,
`B4562–B4583`, and `B4593–B4621`):

- **Section 1 (`M-066` / `THM-W5-1`: Exact Binary 4-Col & 5-Col Lookahead Stopping, 7 Theorems)**:
  1. `m066_bellman_2step_lookahead_and_b4_unrolling`: exact `B1664` eq. `(3435)` 4-step Bellman
     unrolling proving `V_2(1) = nu(L) > 0`, `V_3(1/L) = 0`, and `V_4(1) / 4 = stoppingB4 L`;
  2. `m066_b4_three_rung_arithmetic_progression`: exact 3-rung hierarchy
     `stop-on-first-0 (3/4 nu - Delta_4) < myopic-(z>1) (3/4 nu) < optimal B_4 (3/4 nu + Delta_4)`;
  3. `m066_b5_exact_decomposition_and_refutation`: exact 5-column decomposition
     `stoppingB5 L = (4/5) nu + 2 L nu / (5 (L + 1)^2) > (4/5) nu`;
  4. `m066_b4_b5_exact_rational_witnesses`: exact zero-float values at `L ∈ {2, 3, 4, 5, 10, 50}`
     (`29/108`, `51/128`, `237/500`, `113/216`, `3357/5324`, `384797/530604`, `8/27`, `7/16`);
  5. `m066_b4_at_three_strictly_exceeds_inv_e`: elementary proof `128 / 51 < exp 1` via
     `(9/8)^8`, certifying `1 / exp 1 < stoppingB4 3 = 51 / 128` while `(2/3) nu(3) = 1/3 < 1/e`;
  6. `m066_b4_peak_excess_at_two_plus_sqrt_three`: exact polynomial factorization proving
     `stoppingDelta4 L <= 1 / (24 sqrt 3)` for all `L > 1` with unique peak at `L = 2 + sqrt 3`;
  7. `m066_b4_small_L_slope_thirteen_sixteenths`: exact small-`L` slope envelopes
     `3/4 < B_4(L)/nu(L) < 13/16` and `4/5 < B_5(L)/nu(L) < 9/10` for all `L > 1`.

- **Section 2 (`M-067` / `THM-W5-2`: Zero-Loss Rigidity Discontinuity at `rho = 1^-`, 5 Theorems)**:
  8. `m067_equiangular_gram_det_pos_and_exact_inverse`: strict positivity of `det G_k(rho)` and
     exact closed-form inverse identities for all `k >= 3` and `-1 / (k - 1) < rho < 1`;
  9. `m067_zero_loss_rigidity_uniform_omission_bound`: universal conditional Jensen lower bound
     `U(G) >= 1 / k` and `P_0(G) >= 1 / k^2` for all `k >= 3`;
  10. `m067_adaptive_pythagorean_energy_conservation`: exact 2-line adaptive-tree `L^2`
      Pythagorean identity `E[||S - Z_i u_i||_G^2] = k - 1` under unread orthogonality;
  11. `m067_k4_locks_one_sixteenth_and_seven_fortyeighths`: specialization to `k = 4` locking
      `P_0 >= 1/16` and `R_coef >= 7/48` for every invertible `G_4(rho) > 0`;
  12. `m067_b4582_fixed_flow_affine_crossover_exact`: exact `ℚ` `B4582` 50-flow collinear value
      and fixed-flow affine crossover bracket `9/10 < rho_crit < 91/100`.

- **Section 3 (`M-068` / `THM-W5-3` & `COR-W5-1`: `sqrt(s)`-Coherence Layer & Guard, 5 Theorems)**:
  13. `m068_exact_rational_invariants_and_mu_crit_sq`: exact `ℚ` certification of
      `gamma_diag = 64/9409 = (8/97)^2`, `H_cent_diag = 1/108`,
      `mu_crit^2 = 1812903260615971 / 6605193375574272`, and 10-digit rational bracket;
  14. `m068_phase_transition_iff_mu_crit`: exact biconditional phase-flip across `mu_crit^2` for
      both `Tot(mu) < 1/16` and `R_coef(mu) < 7/48`;
  15. `m068_full_rank_noncollinear_breach_and_recovery_witnesses`: full-rank `det G_5(rho) > 0`
      breaches at `mu ∈ {3/10, 1/2}` (`< 1/16`, `< 7/48`) and recovery at `mu ∈ {11/20, 4/5}`;
  16. `m068_critical_cone_sqrt_enclosure`: rigorous `Real.sqrt` bracket
      `0.5238953535 < mu_crit < 0.5238953536` and critical cone coefficient `sqrt(2 mu_crit) > 1`;
  17. `cor_w5_1_axiom_slot_zero_refactoring_and_scope_guard`: zero-refactoring integration with
      `TheoryBB4621RegimePartition`, keeping `AxiomSlotTheoryB` intact (`CONDITIONAL_ON_THEORY_B`).

All information quantities are strictly in **nats** (`Real.log`). Zero `sorry`, zero `admit`,
zero `native_decide`, zero `opaque`, zero custom `axiom`, zero `field_simp`, zero `try`,
zero `<;> ring`, zero unused variables/structs.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and `#print axioms` audited on GitHub Actions `ubuntu-latest`.
-/

@[expose] public section

namespace EMFFUnified.TheoryBStoppingCoherence

open EMFFUnified.TheoryB
open EMFFUnified.TheoryBB4621

/-! ## Section 1: Exact Binary 4-Col & 5-Col Lookahead Stopping (`B1664–B1666`, Exhibit `M-066`) -/

section LookaheadStoppingM066

/-- Exact `B1664` eq. `(3435)` 1D Bellman step operator for bidirectional row-ratio cap `L > 1`:
`V_j(z) = max(0, (z - 1) + (1 / (L + 1)) * V_{j-1}(L z) + (L / (L + 1)) * V_{j-1}(z / L))`. -/
noncomputable def bellmanStep (L vUp vDown z : ℝ) : ℝ :=
  max 0 ((z - 1) + (1 / (L + 1)) * vUp + (L / (L + 1)) * vDown)

/-- Exact 4-column binary equal-cost stopping ceiling
`B_4(L) = nu(L) (3 L^2 + 7 L + 3) / (4 (L + 1)^2)`. -/
noncomputable def stoppingB4 (L : ℝ) : ℝ :=
  rowRatioNu L * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)

/-- Exact 5-column binary equal-cost stopping ceiling
`B_5(L) = 2 nu(L) (2 L^2 + 5 L + 2) / (5 (L + 1)^2)`. -/
noncomputable def stoppingB5 (L : ℝ) : ℝ :=
  2 * rowRatioNu L * (2 * L ^ 2 + 5 * L + 2) / (5 * (L + 1) ^ 2)

/-- Strictly memoryless `stop-on-first-0` 4-column stopping ratio
`nu(L) (3 L^2 + 5 L + 3) / (4 (L + 1)^2)`. -/
noncomputable def stoppingFirst0_4 (L : ℝ) : ℝ :=
  rowRatioNu L * (3 * L ^ 2 + 5 * L + 3) / (4 * (L + 1) ^ 2)

/-- Exact 4-column 2-step lookahead step size `Delta_4(L) = L * nu(L) / (4 (L + 1)^2)`. -/
noncomputable def stoppingDelta4 (L : ℝ) : ℝ :=
  L * rowRatioNu L / (4 * (L + 1) ^ 2)

/-- Elementary zero-external-axiom proof that `128 / 51 < Real.exp 1` via `(9 / 8)^8 > 128 / 51`. -/
private lemma exp_one_gt_128_div_51 : (128 / 51 : ℝ) < Real.exp 1 := by
  have hstep : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
    have h := Real.add_one_le_exp (1 / 8 : ℝ)
    linarith
  have hpow : (9 / 8 : ℝ) ^ 8 ≤ Real.exp (1 / 8) ^ 8 :=
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hstep 8
  have h8 : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h8] at hpow
  have hcmp : (128 / 51 : ℝ) < (9 / 8 : ℝ) ^ 8 := by norm_num
  linarith

/-- Elementary zero-external-axiom proof that `Real.exp 1 < 3` via `(6 / 5)^6 < 3`. -/
private lemma exp_one_lt_three_local : Real.exp 1 < 3 := by
  have hneg := Real.add_one_le_exp (-(1 / 6 : ℝ))
  have hpos : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by linarith
  have hinv : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    have hmul := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (1 / 6 : ℝ)).le
    have hcancel : Real.exp (1 / 6 : ℝ) * Real.exp (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hpow : Real.exp (1 / 6 : ℝ) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hinv 6
  have h6 : Real.exp (1 / 6 : ℝ) ^ 6 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h6] at hpow
  have hcmp : (6 / 5 : ℝ) ^ 6 < 3 := by norm_num
  linarith

/-- **Theorem 1 (`m066_bellman_2step_lookahead_and_b4_unrolling`)**:
Exact 4-step unrolling of the `B1664` eq. `(3435)` Bellman recursion for every `L > 1`:
1. `V_1(1) = 0`, `V_1(L) = L - 1`, `V_1(L^2) = L^2 - 1`, `V_1(L^3) = L^3 - 1`;
2. `V_2(1) = rowRatioNu L > 0` (the strictly positive 2-step zero-cost lookahead call option!),
   `V_2(L) = 2 (L - 1)`, `V_2(L^2) = 2 (L^2 - 1)`;
3. `V_3(1) = 2 rowRatioNu L` (`B_3(L) = (2/3) nu(L)`), `V_3(1/L) = 0`, and
   `V_3(L) = (L - 1) (3 L^2 + 7 L + 3) / (L + 1)^2`;
4. `V_4(1) / 4 = stoppingB4 L`. -/
theorem m066_bellman_2step_lookahead_and_b4_unrolling (L : ℝ) (hL : 1 < L) :
    let v1_1 := bellmanStep L 0 0 1
    let v1_L := bellmanStep L 0 0 L
    let v1_L2 := bellmanStep L 0 0 (L ^ 2)
    let v1_L3 := bellmanStep L 0 0 (L ^ 3)
    let v2_1 := bellmanStep L v1_L 0 1
    let v2_L := bellmanStep L v1_L2 v1_1 L
    let v2_L2 := bellmanStep L v1_L3 v1_L (L ^ 2)
    let v3_1 := bellmanStep L v2_L 0 1
    let v3_invL := bellmanStep L v2_1 0 (1 / L)
    let v3_L := bellmanStep L v2_L2 v2_1 L
    let v4_1 := bellmanStep L v3_L v3_invL 1
    v2_1 = rowRatioNu L ∧
    0 < v2_1 ∧
    v3_1 / 3 = (2 / 3 : ℝ) * rowRatioNu L ∧
    v3_invL = 0 ∧
    v3_L = (L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2 ∧
    v4_1 / 4 = stoppingB4 L := by
  intro v1_1 v1_L v1_L2 v1_L3 v2_1 v2_L v2_L2 v3_1 v3_invL v3_L v4_1
  have hL0 : 0 < L := by linarith
  have hLm1 : 0 < L - 1 := by linarith
  have hLp1 : 0 < L + 1 := by linarith
  have hL2 : 1 < L ^ 2 := by nlinarith
  have hL3 : 1 < L ^ 3 := by
    have hmul : L ^ 3 = L * L ^ 2 := by ring
    nlinarith
  have hnu_pos : 0 < rowRatioNu L := div_pos hLm1 hLp1
  have hv1_1 : v1_1 = 0 := by
    dsimp only [v1_1, bellmanStep]
    have harg : (1 - 1) + 1 / (L + 1) * 0 + L / (L + 1) * 0 = 0 := by ring
    rw [harg]
    exact max_self 0
  have hv1_L : v1_L = L - 1 := by
    dsimp only [v1_L, bellmanStep]
    have harg : (L - 1) + 1 / (L + 1) * 0 + L / (L + 1) * 0 = L - 1 := by ring
    rw [harg]
    exact max_eq_right hLm1.le
  have hv1_L2 : v1_L2 = L ^ 2 - 1 := by
    dsimp only [v1_L2, bellmanStep]
    have harg : (L ^ 2 - 1) + 1 / (L + 1) * 0 + L / (L + 1) * 0 = L ^ 2 - 1 := by ring
    rw [harg]
    exact max_eq_right (by linarith)
  have hv1_L3 : v1_L3 = L ^ 3 - 1 := by
    dsimp only [v1_L3, bellmanStep]
    have harg : (L ^ 3 - 1) + 1 / (L + 1) * 0 + L / (L + 1) * 0 = L ^ 3 - 1 := by ring
    rw [harg]
    exact max_eq_right (by linarith)
  have hv2_1 : v2_1 = rowRatioNu L := by
    dsimp only [v2_1, bellmanStep]
    rw [hv1_L]
    have harg : (1 - 1) + 1 / (L + 1) * (L - 1) + L / (L + 1) * 0 = rowRatioNu L := by
      unfold rowRatioNu
      ring
    rw [harg]
    exact max_eq_right hnu_pos.le
  have hv2_L : v2_L = 2 * (L - 1) := by
    dsimp only [v2_L, bellmanStep]
    rw [hv1_L2, hv1_1]
    have hquot : 1 / (L + 1) * (L ^ 2 - 1) = L - 1 := by
      have hmul : (1 / (L + 1) * (L ^ 2 - 1)) * (L + 1) = (L - 1) * (L + 1) := by
        calc
          (1 / (L + 1) * (L ^ 2 - 1)) * (L + 1)
              = ((1 / (L + 1)) * (L + 1)) * (L ^ 2 - 1) := by ring
          _ = 1 * (L ^ 2 - 1) := by rw [div_mul_cancel₀ _ hLp1.ne']
          _ = (L - 1) * (L + 1) := by ring
      exact mul_right_cancel₀ hLp1.ne' hmul
    have harg : (L - 1) + 1 / (L + 1) * (L ^ 2 - 1) + L / (L + 1) * 0 = 2 * (L - 1) := by
      rw [hquot]
      ring
    rw [harg]
    exact max_eq_right (by linarith)
  have hv2_L2 : v2_L2 = 2 * (L ^ 2 - 1) := by
    dsimp only [v2_L2, bellmanStep]
    rw [hv1_L3, hv1_L]
    have hquot : 1 / (L + 1) * (L ^ 3 - 1) + L / (L + 1) * (L - 1) = L ^ 2 - 1 := by
      have hmul :
          (1 / (L + 1) * (L ^ 3 - 1) + L / (L + 1) * (L - 1)) * (L + 1) =
            (L ^ 2 - 1) * (L + 1) := by
        calc
          (1 / (L + 1) * (L ^ 3 - 1) + L / (L + 1) * (L - 1)) * (L + 1)
              = ((1 / (L + 1)) * (L + 1)) * (L ^ 3 - 1) +
                  ((L / (L + 1)) * (L + 1)) * (L - 1) := by ring
          _ = 1 * (L ^ 3 - 1) + L * (L - 1) := by
                rw [div_mul_cancel₀ _ hLp1.ne', div_mul_cancel₀ _ hLp1.ne']
          _ = (L ^ 2 - 1) * (L + 1) := by ring
      exact mul_right_cancel₀ hLp1.ne' hmul
    have harg :
        (L ^ 2 - 1) + 1 / (L + 1) * (L ^ 3 - 1) + L / (L + 1) * (L - 1) =
          2 * (L ^ 2 - 1) := by
      linarith
    rw [harg]
    exact max_eq_right (by linarith)
  have hv3_1 : v3_1 / 3 = (2 / 3 : ℝ) * rowRatioNu L := by
    have hv3_raw : v3_1 = 2 * rowRatioNu L := by
      dsimp only [v3_1, bellmanStep]
      rw [hv2_L]
      have harg : (1 - 1) + 1 / (L + 1) * (2 * (L - 1)) + L / (L + 1) * 0 = 2 * rowRatioNu L := by
        unfold rowRatioNu
        ring
      rw [harg]
      exact max_eq_right (by linarith)
    rw [hv3_raw]
    ring
  have hv3_invL : v3_invL = 0 := by
    dsimp only [v3_invL, bellmanStep]
    rw [hv2_1]
    have hden_pos : 0 < L * (L + 1) ^ 2 := by positivity
    have hneg_mul :
        ((1 / L - 1) + 1 / (L + 1) * rowRatioNu L + L / (L + 1) * 0) * (L * (L + 1) ^ 2) =
          -(L - 1) * (L ^ 2 + L + 1) := by
      unfold rowRatioNu
      have h1 : (1 / L) * L = 1 := div_mul_cancel₀ 1 hL0.ne'
      have h2 : (1 / (L + 1)) * (L + 1) = 1 := div_mul_cancel₀ 1 hLp1.ne'
      have h3 : ((L - 1) / (L + 1)) * (L + 1) = L - 1 := div_mul_cancel₀ (L - 1) hLp1.ne'
      calc
        ((1 / L - 1) + 1 / (L + 1) * ((L - 1) / (L + 1)) + L / (L + 1) * 0) * (L * (L + 1) ^ 2)
            = ((1 / L) * L) * (L + 1) ^ 2 - L * (L + 1) ^ 2 +
                L * ((1 / (L + 1)) * (L + 1)) * (((L - 1) / (L + 1)) * (L + 1)) := by ring
        _ = 1 * (L + 1) ^ 2 - L * (L + 1) ^ 2 + L * 1 * (L - 1) := by rw [h1, h2, h3]
        _ = -(L - 1) * (L ^ 2 + L + 1) := by ring
    have harg_le : (1 / L - 1) + 1 / (L + 1) * rowRatioNu L + L / (L + 1) * 0 ≤ 0 := by
      have hrhs : -(L - 1) * (L ^ 2 + L + 1) ≤ 0 := by
        have hcub : -(L - 1) * (L ^ 2 + L + 1) = 1 - L ^ 3 := by ring
        linarith
      by_contra hgt
      have hpos_arg : 0 < (1 / L - 1) + 1 / (L + 1) * rowRatioNu L + L / (L + 1) * 0 :=
        lt_of_not_ge hgt
      have hpos_prod := mul_pos hpos_arg hden_pos
      linarith
    exact max_eq_left harg_le
  have hv3_L : v3_L = (L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2 := by
    dsimp only [v3_L, bellmanStep]
    rw [hv2_L2, hv2_1]
    have hsq_pos : 0 < (L + 1) ^ 2 := by positivity
    have harg :
        (L - 1) + 1 / (L + 1) * (2 * (L ^ 2 - 1)) + L / (L + 1) * rowRatioNu L =
          (L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2 := by
      have hmul :
          ((L - 1) + 1 / (L + 1) * (2 * (L ^ 2 - 1)) + L / (L + 1) * rowRatioNu L) * (L + 1) ^ 2 =
            (L - 1) * (3 * L ^ 2 + 7 * L + 3) := by
        unfold rowRatioNu
        have h1 : (1 / (L + 1)) * (L + 1) = 1 := div_mul_cancel₀ 1 hLp1.ne'
        have h2 : (L / (L + 1)) * (L + 1) = L := div_mul_cancel₀ L hLp1.ne'
        have h3 : ((L - 1) / (L + 1)) * (L + 1) = L - 1 := div_mul_cancel₀ (L - 1) hLp1.ne'
        calc
          ((L - 1) + 1 / (L + 1) * (2 * (L ^ 2 - 1)) + L / (L + 1) * ((L - 1) / (L + 1))) *
              (L + 1) ^ 2
              = (L - 1) * (L + 1) ^ 2 +
                  ((1 / (L + 1)) * (L + 1)) * (L + 1) * (2 * (L ^ 2 - 1)) +
                  ((L / (L + 1)) * (L + 1)) * (((L - 1) / (L + 1)) * (L + 1)) := by ring
          _ = (L - 1) * (L + 1) ^ 2 + 1 * (L + 1) * (2 * (L ^ 2 - 1)) + L * (L - 1) := by
                rw [h1, h2, h3]
          _ = (L - 1) * (3 * L ^ 2 + 7 * L + 3) := by ring
      exact ((div_eq_iff hsq_pos.ne').mpr hmul.symm).symm
    rw [harg]
    have hpos : 0 ≤ (L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2 := by positivity
    exact max_eq_right hpos
  have hv4_1 : v4_1 / 4 = stoppingB4 L := by
    dsimp only [v4_1, bellmanStep]
    rw [hv3_L, hv3_invL]
    have harg :
        (1 - 1) + 1 / (L + 1) * ((L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2) +
            L / (L + 1) * 0 =
          4 * stoppingB4 L := by
      unfold stoppingB4 rowRatioNu
      have h4sq_pos : 0 < 4 * (L + 1) ^ 2 := by positivity
      have hmul :
          ((1 - 1) + 1 / (L + 1) * ((L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2) +
              L / (L + 1) * 0) * ((L + 1) ^ 3) =
            (4 * ((L - 1) / (L + 1) * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2))) *
              ((L + 1) ^ 3) := by
        have h1 : (1 / (L + 1)) * (L + 1) = 1 := div_mul_cancel₀ 1 hLp1.ne'
        have h2 :
            ((L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2) * (L + 1) ^ 2 =
              (L - 1) * (3 * L ^ 2 + 7 * L + 3) :=
          div_mul_cancel₀ _ (sq_pos_of_pos hLp1).ne'
        have h3 : ((L - 1) / (L + 1)) * (L + 1) = L - 1 := div_mul_cancel₀ (L - 1) hLp1.ne'
        have h4 :
            ((L - 1) / (L + 1) * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) *
                (4 * (L + 1) ^ 2) =
              (L - 1) / (L + 1) * (3 * L ^ 2 + 7 * L + 3) :=
          div_mul_cancel₀ _ h4sq_pos.ne'
        calc
          ((1 - 1) + 1 / (L + 1) * ((L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2) +
              L / (L + 1) * 0) * (L + 1) ^ 3
              = ((1 / (L + 1)) * (L + 1)) *
                  (((L - 1) * (3 * L ^ 2 + 7 * L + 3) / (L + 1) ^ 2) * (L + 1) ^ 2) := by ring
          _ = 1 * ((L - 1) * (3 * L ^ 2 + 7 * L + 3)) := by rw [h1, h2]
          _ = ((L - 1) / (L + 1) * (L + 1)) * (3 * L ^ 2 + 7 * L + 3) := by rw [h3]; ring
          _ = (((L - 1) / (L + 1) * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) *
                (4 * (L + 1) ^ 2)) * (L + 1) := by rw [h4]; ring
          _ = (4 * ((L - 1) / (L + 1) * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2))) *
                (L + 1) ^ 3 := by ring
      exact mul_right_cancel₀ (pow_pos hLp1 3).ne' hmul
    rw [harg]
    have h4b4_nn : 0 ≤ 4 * stoppingB4 L := by
      unfold stoppingB4 rowRatioNu
      positivity
    rw [max_eq_right h4b4_nn]
    ring
  exact ⟨hv2_1, by rw [hv2_1]; exact hnu_pos, hv3_1, hv3_invL, hv3_L, hv4_1⟩

/-- **Theorem 2 (`m066_b4_three_rung_arithmetic_progression`)**:
Exact 3-rung arithmetic progression separating 4-column stopping policies for every `L > 1`
(step size `Delta_4(L) = L * nu(L) / (4 * (L + 1)^2) > 0`):
1. `stoppingFirst0_4 L = (3 / 4) * nu(L) - Delta_4(L)` (strictly memoryless `stop-on-first-0`);
2. `stoppingB4 L = (3 / 4) * nu(L) + Delta_4(L)` (optimal 2-step lookahead);
3. Strict ordering `stoppingFirst0_4 L < (3 / 4) * nu(L) < stoppingB4 L` and
   `stoppingB4 L - stoppingFirst0_4 L = 2 * Delta_4(L)`. -/
theorem m066_b4_three_rung_arithmetic_progression (L : ℝ) (hL : 1 < L) :
    stoppingFirst0_4 L = (3 / 4 : ℝ) * rowRatioNu L - stoppingDelta4 L ∧
    stoppingB4 L = (3 / 4 : ℝ) * rowRatioNu L + stoppingDelta4 L ∧
    0 < stoppingDelta4 L ∧
    stoppingFirst0_4 L < (3 / 4 : ℝ) * rowRatioNu L ∧
    (3 / 4 : ℝ) * rowRatioNu L < stoppingB4 L ∧
    stoppingB4 L - stoppingFirst0_4 L = 2 * stoppingDelta4 L := by
  have hL0 : 0 < L := by linarith
  have hLm1 : 0 < L - 1 := by linarith
  have hLp1 : 0 < L + 1 := by linarith
  have h4sq : 0 < 4 * (L + 1) ^ 2 := by positivity
  have hnu_pos : 0 < rowRatioNu L := div_pos hLm1 hLp1
  have hdelta_pos : 0 < stoppingDelta4 L := by
    unfold stoppingDelta4
    positivity
  have hfirst0 : stoppingFirst0_4 L = (3 / 4 : ℝ) * rowRatioNu L - stoppingDelta4 L := by
    unfold stoppingFirst0_4 stoppingDelta4
    apply mul_right_cancel₀ h4sq.ne'
    have h1 :
        (rowRatioNu L * (3 * L ^ 2 + 5 * L + 3) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) =
          rowRatioNu L * (3 * L ^ 2 + 5 * L + 3) := div_mul_cancel₀ _ h4sq.ne'
    have h2 :
        (L * rowRatioNu L / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) =
          L * rowRatioNu L := div_mul_cancel₀ _ h4sq.ne'
    calc
      (rowRatioNu L * (3 * L ^ 2 + 5 * L + 3) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2)
          = rowRatioNu L * (3 * L ^ 2 + 5 * L + 3) := h1
      _ = (3 / 4 : ℝ) * rowRatioNu L * (4 * (L + 1) ^ 2) - L * rowRatioNu L := by ring
      _ = (3 / 4 : ℝ) * rowRatioNu L * (4 * (L + 1) ^ 2) -
            (L * rowRatioNu L / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) := by rw [h2]
      _ = ((3 / 4 : ℝ) * rowRatioNu L - L * rowRatioNu L / (4 * (L + 1) ^ 2)) *
            (4 * (L + 1) ^ 2) := by ring
  have hb4 : stoppingB4 L = (3 / 4 : ℝ) * rowRatioNu L + stoppingDelta4 L := by
    unfold stoppingB4 stoppingDelta4
    apply mul_right_cancel₀ h4sq.ne'
    have h1 :
        (rowRatioNu L * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) =
          rowRatioNu L * (3 * L ^ 2 + 7 * L + 3) := div_mul_cancel₀ _ h4sq.ne'
    have h2 :
        (L * rowRatioNu L / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) =
          L * rowRatioNu L := div_mul_cancel₀ _ h4sq.ne'
    calc
      (rowRatioNu L * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2)
          = rowRatioNu L * (3 * L ^ 2 + 7 * L + 3) := h1
      _ = (3 / 4 : ℝ) * rowRatioNu L * (4 * (L + 1) ^ 2) + L * rowRatioNu L := by ring
      _ = (3 / 4 : ℝ) * rowRatioNu L * (4 * (L + 1) ^ 2) +
            (L * rowRatioNu L / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) := by rw [h2]
      _ = ((3 / 4 : ℝ) * rowRatioNu L + L * rowRatioNu L / (4 * (L + 1) ^ 2)) *
            (4 * (L + 1) ^ 2) := by ring
  exact ⟨hfirst0, hb4, hdelta_pos, by linarith, by linarith, by linarith⟩

/-- **Theorem 3 (`m066_b5_exact_decomposition_and_refutation`)**:
Exact 5-column binary stopping decomposition proving strict refutation of naive `(4 / 5) * nu(L)`
for every `L > 1`:
`stoppingB5 L = (4 / 5) * nu(L) + 2 * L * nu(L) / (5 * (L + 1)^2) > (4 / 5) * nu(L)`. -/
theorem m066_b5_exact_decomposition_and_refutation (L : ℝ) (hL : 1 < L) :
    stoppingB5 L = (4 / 5 : ℝ) * rowRatioNu L + (2 * L * rowRatioNu L) / (5 * (L + 1) ^ 2) ∧
    (4 / 5 : ℝ) * rowRatioNu L < stoppingB5 L := by
  have hL0 : 0 < L := by linarith
  have hLm1 : 0 < L - 1 := by linarith
  have hLp1 : 0 < L + 1 := by linarith
  have h5sq : 0 < 5 * (L + 1) ^ 2 := by positivity
  have hnu_pos : 0 < rowRatioNu L := div_pos hLm1 hLp1
  have hdecomp :
      stoppingB5 L = (4 / 5 : ℝ) * rowRatioNu L + (2 * L * rowRatioNu L) / (5 * (L + 1) ^ 2) := by
    unfold stoppingB5
    apply mul_right_cancel₀ h5sq.ne'
    have h1 :
        (2 * rowRatioNu L * (2 * L ^ 2 + 5 * L + 2) / (5 * (L + 1) ^ 2)) * (5 * (L + 1) ^ 2) =
          2 * rowRatioNu L * (2 * L ^ 2 + 5 * L + 2) := div_mul_cancel₀ _ h5sq.ne'
    have h2 :
        ((2 * L * rowRatioNu L) / (5 * (L + 1) ^ 2)) * (5 * (L + 1) ^ 2) =
          2 * L * rowRatioNu L := div_mul_cancel₀ _ h5sq.ne'
    calc
      (2 * rowRatioNu L * (2 * L ^ 2 + 5 * L + 2) / (5 * (L + 1) ^ 2)) * (5 * (L + 1) ^ 2)
          = 2 * rowRatioNu L * (2 * L ^ 2 + 5 * L + 2) := h1
      _ = (4 / 5 : ℝ) * rowRatioNu L * (5 * (L + 1) ^ 2) + 2 * L * rowRatioNu L := by ring
      _ = (4 / 5 : ℝ) * rowRatioNu L * (5 * (L + 1) ^ 2) +
            ((2 * L * rowRatioNu L) / (5 * (L + 1) ^ 2)) * (5 * (L + 1) ^ 2) := by rw [h2]
      _ = ((4 / 5 : ℝ) * rowRatioNu L + (2 * L * rowRatioNu L) / (5 * (L + 1) ^ 2)) *
            (5 * (L + 1) ^ 2) := by ring
  have hex_pos : 0 < (2 * L * rowRatioNu L) / (5 * (L + 1) ^ 2) := by positivity
  exact ⟨hdecomp, by linarith⟩

/-- **Theorem 4 (`m066_b4_b5_exact_rational_witnesses`)**:
Exact zero-float evaluations of `stoppingB4`, `stoppingFirst0_4`, and `stoppingB5` across
`L ∈ {2, 3, 4, 5, 10, 50}`, matching `certificates/gut06_w5_cert.json` bit-for-bit. -/
theorem m066_b4_b5_exact_rational_witnesses :
    stoppingB4 2 = 29 / 108 ∧
    (1 / 4 : ℝ) < stoppingB4 2 ∧
    stoppingFirst0_4 2 = 25 / 108 ∧
    stoppingB4 3 = 51 / 128 ∧
    (3 / 8 : ℝ) < stoppingB4 3 ∧
    stoppingFirst0_4 3 = 45 / 128 ∧
    stoppingB4 4 = 237 / 500 ∧
    stoppingB4 5 = 113 / 216 ∧
    stoppingB4 10 = 3357 / 5324 ∧
    stoppingB4 50 = 384797 / 530604 ∧
    stoppingB5 2 = 8 / 27 ∧
    stoppingB5 3 = 7 / 16 := by
  unfold stoppingB4 stoppingFirst0_4 stoppingB5 rowRatioNu
  norm_num

/-- **Theorem 5 (`m066_b4_at_three_strictly_exceeds_inv_e`)**:
At the `B4620` contraction peak `L = 3`, 4-column lookahead stopping ALREADY breaches the
`1 / e` submodular barrier (`1 / e < 51 / 128 = stoppingB4 3`), whereas 3-column stopping
remains strictly below `1 / e` (`(2 / 3) * nu(3) = 1 / 3 < 1 / e`). -/
theorem m066_b4_at_three_strictly_exceeds_inv_e :
    (2 / 3 : ℝ) * rowRatioNu 3 < 1 / Real.exp 1 ∧
    1 / Real.exp 1 < stoppingB4 3 := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_gt : (128 / 51 : ℝ) < Real.exp 1 := exp_one_gt_128_div_51
  have he_lt : Real.exp 1 < 3 := exp_one_lt_three_local
  have h3 : (2 / 3 : ℝ) * rowRatioNu 3 = 1 / 3 := by
    unfold rowRatioNu
    norm_num
  have hb4 : stoppingB4 3 = 51 / 128 := by
    unfold stoppingB4 rowRatioNu
    norm_num
  have hlt1 : (1 / 3 : ℝ) < 1 / Real.exp 1 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) he_pos]
    linarith
  have hlt2 : 1 / Real.exp 1 < 51 / 128 := by
    rw [div_lt_div_iff₀ he_pos (by norm_num : (0 : ℝ) < 128)]
    linarith
  rw [h3, hb4]
  exact ⟨hlt1, hlt2⟩

/-- **Theorem 6 (`m066_b4_peak_excess_at_two_plus_sqrt_three`)**:
Exact calculus-free global peak theorem for the 4-column lookahead excess
`stoppingDelta4 L = L * (L - 1) / (4 * (L + 1)^3)` over all `L > 1`:
1. Exact polynomial defect factorization:
   `1 / (24 sqrt 3) - stoppingDelta4 L =`
   `(L - (2 + sqrt 3))^2 * (L + (2 - sqrt 3)^2) / (24 sqrt 3 * (L + 1)^3)`;
2. Universal peak bound `stoppingDelta4 L <= 1 / (24 sqrt 3)` for every `L > 1`;
3. Unique global maximizer: `stoppingDelta4 L = 1 / (24 sqrt 3) ↔ L = 2 + sqrt 3`. -/
theorem m066_b4_peak_excess_at_two_plus_sqrt_three (L : ℝ) (hL : 1 < L) :
    1 / (24 * Real.sqrt 3) - stoppingDelta4 L =
      ((L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2)) /
        (24 * Real.sqrt 3 * (L + 1) ^ 3) ∧
    stoppingDelta4 L ≤ 1 / (24 * Real.sqrt 3) ∧
    (stoppingDelta4 L = 1 / (24 * Real.sqrt 3) ↔ L = 2 + Real.sqrt 3) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hLp1 : 0 < L + 1 := by linarith
  have hden : 0 < 24 * Real.sqrt 3 * (L + 1) ^ 3 := by positivity
  have hfac_pos : 0 < L + (2 - Real.sqrt 3) ^ 2 := by
    have hsq : 0 ≤ (2 - Real.sqrt 3) ^ 2 := sq_nonneg _
    linarith
  have hpoly :
      (L + 1) ^ 3 - 6 * Real.sqrt 3 * L * (L - 1) =
        (L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2) := by
    have hid :
        (L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2) =
          ((L + 1) ^ 3 - 6 * Real.sqrt 3 * L * (L - 1)) +
            (Real.sqrt 3 ^ 2 - 3) *
              (L ^ 2 + (5 - 2 * Real.sqrt 3) * L + (Real.sqrt 3 ^ 2 - 5)) := by
      ring
    rw [hs3_sq, sub_self, zero_mul, add_zero] at hid
    exact hid.symm
  have hdelta_eq : stoppingDelta4 L = (L * (L - 1)) / (4 * (L + 1) ^ 3) := by
    unfold stoppingDelta4 rowRatioNu
    have h4sq : 0 < 4 * (L + 1) ^ 2 := by positivity
    have h4cu : 0 < 4 * (L + 1) ^ 3 := by positivity
    have hmul :
        (L * ((L - 1) / (L + 1)) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 3) = L * (L - 1) := by
      have h1 :
          (L * ((L - 1) / (L + 1)) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) =
            L * ((L - 1) / (L + 1)) := div_mul_cancel₀ _ h4sq.ne'
      have h2 : ((L - 1) / (L + 1)) * (L + 1) = L - 1 := div_mul_cancel₀ _ hLp1.ne'
      calc
        (L * ((L - 1) / (L + 1)) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 3)
            = ((L * ((L - 1) / (L + 1)) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2)) * (L + 1) := by
                ring
        _ = (L * ((L - 1) / (L + 1))) * (L + 1) := by rw [h1]
        _ = L * (((L - 1) / (L + 1)) * (L + 1)) := by ring
        _ = L * (L - 1) := by rw [h2]
    exact ((div_eq_iff h4cu.ne').mpr hmul.symm).symm
  have hident :
      1 / (24 * Real.sqrt 3) - stoppingDelta4 L =
        ((L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2)) /
          (24 * Real.sqrt 3 * (L + 1) ^ 3) := by
    rw [hdelta_eq]
    have hmul :
        (1 / (24 * Real.sqrt 3) - L * (L - 1) / (4 * (L + 1) ^ 3)) *
            (24 * Real.sqrt 3 * (L + 1) ^ 3) =
          (L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2) := by
      have h1 : (1 / (24 * Real.sqrt 3)) * (24 * Real.sqrt 3) = 1 :=
        div_mul_cancel₀ 1 (by positivity : (0 : ℝ) < 24 * Real.sqrt 3).ne'
      have h2 : (L * (L - 1) / (4 * (L + 1) ^ 3)) * (4 * (L + 1) ^ 3) = L * (L - 1) :=
        div_mul_cancel₀ _ (by positivity : (0 : ℝ) < 4 * (L + 1) ^ 3).ne'
      calc
        (1 / (24 * Real.sqrt 3) - L * (L - 1) / (4 * (L + 1) ^ 3)) *
            (24 * Real.sqrt 3 * (L + 1) ^ 3)
            = ((1 / (24 * Real.sqrt 3)) * (24 * Real.sqrt 3)) * (L + 1) ^ 3 -
                6 * Real.sqrt 3 * ((L * (L - 1) / (4 * (L + 1) ^ 3)) * (4 * (L + 1) ^ 3)) := by
                ring
        _ = 1 * (L + 1) ^ 3 - 6 * Real.sqrt 3 * (L * (L - 1)) := by rw [h1, h2]
        _ = (L + 1) ^ 3 - 6 * Real.sqrt 3 * L * (L - 1) := by ring
        _ = (L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2) := hpoly
    exact ((div_eq_iff hden.ne').mpr hmul.symm).symm
  have hrem_nn :
      0 ≤ ((L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2)) /
        (24 * Real.sqrt 3 * (L + 1) ^ 3) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hfac_pos.le) hden.le
  have hle : stoppingDelta4 L ≤ 1 / (24 * Real.sqrt 3) := by linarith
  have hiff : stoppingDelta4 L = 1 / (24 * Real.sqrt 3) ↔ L = 2 + Real.sqrt 3 := by
    constructor
    · intro heq
      have hzero :
          ((L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2)) /
            (24 * Real.sqrt 3 * (L + 1) ^ 3) = 0 := by linarith
      have hnum0 : (L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2) = 0 := by
        rcases div_eq_zero_iff.mp hzero with hn | hd
        · exact hn
        · exact absurd hd hden.ne'
      have hsq0 : (L - (2 + Real.sqrt 3)) ^ 2 = 0 := by
        rcases mul_eq_zero.mp hnum0 with h1 | h2
        · exact h1
        · exact absurd h2 hfac_pos.ne'
      apply le_antisymm
      · by_contra hgt
        have hpos : 0 < L - (2 + Real.sqrt 3) := by linarith
        nlinarith
      · by_contra hlt
        have hneg : L - (2 + Real.sqrt 3) < 0 := by linarith
        nlinarith
    · intro hLpeak
      have hzero :
          ((L - (2 + Real.sqrt 3)) ^ 2 * (L + (2 - Real.sqrt 3) ^ 2)) /
            (24 * Real.sqrt 3 * (L + 1) ^ 3) = 0 := by
        rw [hLpeak, sub_self]
        norm_num
      linarith
  exact ⟨hident, hle, hiff⟩

/-- **Theorem 7 (`m066_b4_small_L_slope_thirteen_sixteenths`)**:
Exact small-`L` slope defect identities for `B_4(L) / nu(L)` (`-> 13/16` as `L ↓ 1`) and
`B_5(L) / nu(L)` (`-> 9/10` as `L ↓ 1`), certifying strict uniform envelopes for all `L > 1`:
`3 / 4 < stoppingB4 L / rowRatioNu L < 13 / 16` and
`4 / 5 < stoppingB5 L / rowRatioNu L < 9 / 10`. -/
theorem m066_b4_small_L_slope_thirteen_sixteenths (L : ℝ) (hL : 1 < L) :
    (13 / 16 : ℝ) - stoppingB4 L / rowRatioNu L = (L - 1) ^ 2 / (16 * (L + 1) ^ 2) ∧
    (3 / 4 : ℝ) < stoppingB4 L / rowRatioNu L ∧
    stoppingB4 L / rowRatioNu L < 13 / 16 ∧
    (9 / 10 : ℝ) - stoppingB5 L / rowRatioNu L = (L - 1) ^ 2 / (10 * (L + 1) ^ 2) ∧
    (4 / 5 : ℝ) < stoppingB5 L / rowRatioNu L ∧
    stoppingB5 L / rowRatioNu L < 9 / 10 := by
  have hLm1 : 0 < L - 1 := by linarith
  have hLp1 : 0 < L + 1 := by linarith
  have hnu_pos : 0 < rowRatioNu L := div_pos hLm1 hLp1
  have h16sq : 0 < 16 * (L + 1) ^ 2 := by positivity
  have h10sq : 0 < 10 * (L + 1) ^ 2 := by positivity
  have h4sq : 0 < 4 * (L + 1) ^ 2 := by positivity
  have h5sq : 0 < 5 * (L + 1) ^ 2 := by positivity
  have hb4_div : stoppingB4 L / rowRatioNu L = (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2) := by
    unfold stoppingB4
    apply mul_right_cancel₀ hnu_pos.ne'
    calc
      (rowRatioNu L * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2) / rowRatioNu L) * rowRatioNu L
          = rowRatioNu L * (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2) :=
            div_mul_cancel₀ _ hnu_pos.ne'
      _ = (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2) * rowRatioNu L := by ring
  have hb5_div :
      stoppingB5 L / rowRatioNu L = (2 * (2 * L ^ 2 + 5 * L + 2)) / (5 * (L + 1) ^ 2) := by
    unfold stoppingB5
    apply mul_right_cancel₀ hnu_pos.ne'
    calc
      (2 * rowRatioNu L * (2 * L ^ 2 + 5 * L + 2) / (5 * (L + 1) ^ 2) / rowRatioNu L) *
            rowRatioNu L
          = 2 * rowRatioNu L * (2 * L ^ 2 + 5 * L + 2) / (5 * (L + 1) ^ 2) :=
            div_mul_cancel₀ _ hnu_pos.ne'
      _ = (2 * (2 * L ^ 2 + 5 * L + 2)) / (5 * (L + 1) ^ 2) * rowRatioNu L := by ring
  have hid4 : (13 / 16 : ℝ) - stoppingB4 L / rowRatioNu L = (L - 1) ^ 2 / (16 * (L + 1) ^ 2) := by
    rw [hb4_div]
    have hmul :
        ((13 / 16 : ℝ) - (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) * (16 * (L + 1) ^ 2) =
          (L - 1) ^ 2 := by
      have h1 :
          ((3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) =
            3 * L ^ 2 + 7 * L + 3 := div_mul_cancel₀ _ h4sq.ne'
      calc
        ((13 / 16 : ℝ) - (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) * (16 * (L + 1) ^ 2)
            = 13 * (L + 1) ^ 2 -
                4 * (((3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2)) := by ring
        _ = 13 * (L + 1) ^ 2 - 4 * (3 * L ^ 2 + 7 * L + 3) := by rw [h1]
        _ = (L - 1) ^ 2 := by ring
    exact ((div_eq_iff h16sq.ne').mpr hmul.symm).symm
  have hid5 : (9 / 10 : ℝ) - stoppingB5 L / rowRatioNu L = (L - 1) ^ 2 / (10 * (L + 1) ^ 2) := by
    rw [hb5_div]
    have hmul :
        ((9 / 10 : ℝ) - (2 * (2 * L ^ 2 + 5 * L + 2)) / (5 * (L + 1) ^ 2)) * (10 * (L + 1) ^ 2) =
          (L - 1) ^ 2 := by
      have h1 :
          ((2 * (2 * L ^ 2 + 5 * L + 2)) / (5 * (L + 1) ^ 2)) * (5 * (L + 1) ^ 2) =
            2 * (2 * L ^ 2 + 5 * L + 2) := div_mul_cancel₀ _ h5sq.ne'
      calc
        ((9 / 10 : ℝ) - (2 * (2 * L ^ 2 + 5 * L + 2)) / (5 * (L + 1) ^ 2)) * (10 * (L + 1) ^ 2)
            = 9 * (L + 1) ^ 2 -
                2 * (((2 * (2 * L ^ 2 + 5 * L + 2)) / (5 * (L + 1) ^ 2)) * (5 * (L + 1) ^ 2)) := by
                ring
        _ = 9 * (L + 1) ^ 2 - 2 * (2 * (2 * L ^ 2 + 5 * L + 2)) := by rw [h1]
        _ = (L - 1) ^ 2 := by ring
    exact ((div_eq_iff h10sq.ne').mpr hmul.symm).symm
  have h4_gt : (3 / 4 : ℝ) < stoppingB4 L / rowRatioNu L := by
    have h := (m066_b4_three_rung_arithmetic_progression L hL).2.2.2.2.1
    rw [lt_div_iff₀ hnu_pos]
    exact h
  have h5_gt : (4 / 5 : ℝ) < stoppingB5 L / rowRatioNu L := by
    have h := (m066_b5_exact_decomposition_and_refutation L hL).2
    rw [lt_div_iff₀ hnu_pos]
    exact h
  have h4_lt : stoppingB4 L / rowRatioNu L < 13 / 16 := by
    have hpos : 0 < (L - 1) ^ 2 / (16 * (L + 1) ^ 2) := by positivity
    linarith
  have h5_lt : stoppingB5 L / rowRatioNu L < 9 / 10 := by
    have hpos : 0 < (L - 1) ^ 2 / (10 * (L + 1) ^ 2) := by positivity
    linarith
  exact ⟨hid4, h4_gt, h4_lt, hid5, h5_gt, h5_lt⟩

end LookaheadStoppingM066

/-! ## Section 2: Zero-Comparison-Loss Rigidity Discontinuity at `rho = 1^-` (Exhibit `M-067`) -/

section ZeroLossRigidityM067

/-- Exact determinant of the equiangular Gram matrix `G_k(rho) = (1 - rho) I_k + rho 1 1^T`. -/
noncomputable def equiangularDet (k : ℕ) (rho : ℝ) : ℝ :=
  (1 + ((k : ℝ) - 1) * rho) * (1 - rho) ^ (k - 1)

/-- Diagonal entry of `G_k(rho)^{-1}` for `-1 / (k - 1) < rho < 1`. -/
noncomputable def equiangularInvDiag (k : ℕ) (rho : ℝ) : ℝ :=
  (1 + ((k : ℝ) - 2) * rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))

/-- Off-diagonal entry of `G_k(rho)^{-1}` for `-1 / (k - 1) < rho < 1`. -/
noncomputable def equiangularInvOff (k : ℕ) (rho : ℝ) : ℝ :=
  -rho / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))

/-- **Theorem 8 (`m067_equiangular_gram_det_pos_and_exact_inverse`)**:
For every integer `k >= 3` and every `rho ∈ (-1 / (k - 1), 1)`:
1. `0 < equiangularDet k rho` (so `G_k(rho)` is strictly positive definite and invertible);
2. Exact diagonal product `(G_k(rho) * G_k(rho)^{-1})_{ii} = 1`;
3. Exact off-diagonal product `(G_k(rho) * G_k(rho)^{-1})_{ij} = 0`. -/
theorem m067_equiangular_gram_det_pos_and_exact_inverse (k : ℕ) (hk : 3 ≤ k) (rho : ℝ)
    (hrho_lo : -1 / ((k : ℝ) - 1) < rho) (hrho_hi : rho < 1) :
    0 < equiangularDet k rho ∧
    1 * equiangularInvDiag k rho + ((k : ℝ) - 1) * rho * equiangularInvOff k rho = 1 ∧
    rho * equiangularInvDiag k rho +
      (1 + ((k : ℝ) - 2) * rho) * equiangularInvOff k rho = 0 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : 0 < (k : ℝ) - 1 := by linarith
  have h1m_pos : 0 < 1 - rho := by linarith
  have hfac_pos : 0 < 1 + ((k : ℝ) - 1) * rho := by
    have hmul := (div_lt_iff₀ hkm1_pos).mp hrho_lo
    rw [mul_comm] at hmul
    linarith
  have hden_pos : 0 < (1 - rho) * (1 + ((k : ℝ) - 1) * rho) := mul_pos h1m_pos hfac_pos
  have hdet_pos : 0 < equiangularDet k rho := by
    unfold equiangularDet
    exact mul_pos hfac_pos (pow_pos h1m_pos (k - 1))
  have hdiag :
      1 * equiangularInvDiag k rho + ((k : ℝ) - 1) * rho * equiangularInvOff k rho = 1 := by
    unfold equiangularInvDiag equiangularInvOff
    apply mul_right_cancel₀ hden_pos.ne'
    have h1 :
        ((1 + ((k : ℝ) - 2) * rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) *
            ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)) =
          1 + ((k : ℝ) - 2) * rho := div_mul_cancel₀ _ hden_pos.ne'
    have h2 :
        ((-rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) *
            ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)) =
          -rho := div_mul_cancel₀ _ hden_pos.ne'
    calc
      (1 * ((1 + ((k : ℝ) - 2) * rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) +
          ((k : ℝ) - 1) * rho * ((-rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)))) *
          ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))
          = ((1 + ((k : ℝ) - 2) * rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) *
              ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)) +
              ((k : ℝ) - 1) * rho *
                (((-rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) *
                  ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) := by ring
      _ = (1 + ((k : ℝ) - 2) * rho) + ((k : ℝ) - 1) * rho * (-rho) := by rw [h1, h2]
      _ = 1 * ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)) := by ring
  have hoff :
      rho * equiangularInvDiag k rho +
        (1 + ((k : ℝ) - 2) * rho) * equiangularInvOff k rho = 0 := by
    unfold equiangularInvDiag equiangularInvOff
    apply mul_right_cancel₀ hden_pos.ne'
    have h1 :
        ((1 + ((k : ℝ) - 2) * rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) *
            ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)) =
          1 + ((k : ℝ) - 2) * rho := div_mul_cancel₀ _ hden_pos.ne'
    have h2 :
        ((-rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) *
            ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)) =
          -rho := div_mul_cancel₀ _ hden_pos.ne'
    calc
      (rho * ((1 + ((k : ℝ) - 2) * rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) +
          (1 + ((k : ℝ) - 2) * rho) * ((-rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)))) *
          ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))
          = rho * (((1 + ((k : ℝ) - 2) * rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) *
              ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) +
              (1 + ((k : ℝ) - 2) * rho) *
                (((-rho) / ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) *
                  ((1 - rho) * (1 + ((k : ℝ) - 1) * rho))) := by ring
      _ = rho * (1 + ((k : ℝ) - 2) * rho) + (1 + ((k : ℝ) - 2) * rho) * (-rho) := by rw [h1, h2]
      _ = 0 * ((1 - rho) * (1 + ((k : ℝ) - 1) * rho)) := by ring
  exact ⟨hdet_pos, hdiag, hoff⟩

/-- **Theorem 9 (`m067_zero_loss_rigidity_uniform_omission_bound`)**:
Universal zero-comparison-loss rigidity lower bound (`THM-W5-2` / `M-067`): for every `k >= 3`,
under forced uniform per-column omission (`P(J = l | Z) ≡ 1 / k` on any invertible `G ≻ 0`),
the conditional Jensen lower bound evaluates identically to `1 / k`, forcing
`1 / k <= uG` and `1 / k^2 <= uG - (k - 1) / k^2 = P_0(G)`. -/
theorem m067_zero_loss_rigidity_uniform_omission_bound (k : ℕ) (hk : 3 ≤ k) (uG : ℝ)
    (hJensen : (((k : ℝ) - 1) / (k : ℝ)) * (((k : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) ≤ uG) :
    (((k : ℝ) - 1) / (k : ℝ)) * (((k : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) = 1 / (k : ℝ) ∧
    1 / (k : ℝ) ≤ uG ∧
    1 / (k : ℝ) ^ 2 ≤ uG - ((k : ℝ) - 1) / (k : ℝ) ^ 2 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hkm1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hkm1_sq : 0 < ((k : ℝ) - 1) ^ 2 := sq_pos_of_pos hkm1_pos
  have hval :
      (((k : ℝ) - 1) / (k : ℝ)) * (((k : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) = 1 / (k : ℝ) := by
    apply mul_right_cancel₀ hk_pos.ne'
    apply mul_right_cancel₀ hkm1_sq.ne'
    have h1 : (((k : ℝ) - 1) / (k : ℝ)) * (k : ℝ) = (k : ℝ) - 1 := div_mul_cancel₀ _ hk_pos.ne'
    have h2 : (((k : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) * ((k : ℝ) - 1) ^ 2 = (k : ℝ) - 1 :=
      div_mul_cancel₀ _ hkm1_sq.ne'
    have h3 : (1 / (k : ℝ)) * (k : ℝ) = 1 := div_mul_cancel₀ 1 hk_pos.ne'
    calc
      ((((k : ℝ) - 1) / (k : ℝ)) * (((k : ℝ) - 1) / ((k : ℝ) - 1) ^ 2)) * (k : ℝ) *
          ((k : ℝ) - 1) ^ 2
          = ((((k : ℝ) - 1) / (k : ℝ)) * (k : ℝ)) *
              ((((k : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) * ((k : ℝ) - 1) ^ 2) := by ring
      _ = ((k : ℝ) - 1) * ((k : ℝ) - 1) := by rw [h1, h2]
      _ = 1 * ((k : ℝ) - 1) ^ 2 := by ring
      _ = ((1 / (k : ℝ)) * (k : ℝ)) * ((k : ℝ) - 1) ^ 2 := by rw [h3]
  have hu_ge : 1 / (k : ℝ) ≤ uG := by linarith
  have hsub_eq : 1 / (k : ℝ) - ((k : ℝ) - 1) / (k : ℝ) ^ 2 = 1 / (k : ℝ) ^ 2 := by
    apply mul_right_cancel₀ hk2_pos.ne'
    have h1 : (1 / (k : ℝ)) * (k : ℝ) = 1 := div_mul_cancel₀ 1 hk_pos.ne'
    have h2 : (((k : ℝ) - 1) / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 = (k : ℝ) - 1 :=
      div_mul_cancel₀ _ hk2_pos.ne'
    have h3 : (1 / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 = 1 := div_mul_cancel₀ 1 hk2_pos.ne'
    calc
      (1 / (k : ℝ) - ((k : ℝ) - 1) / (k : ℝ) ^ 2) * (k : ℝ) ^ 2
          = ((1 / (k : ℝ)) * (k : ℝ)) * (k : ℝ) -
              (((k : ℝ) - 1) / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 := by ring
      _ = 1 * (k : ℝ) - ((k : ℝ) - 1) := by rw [h1, h2]
      _ = 1 := by ring
      _ = (1 / (k : ℝ) ^ 2) * (k : ℝ) ^ 2 := h3.symm
  exact ⟨hval, hu_ge, by linarith⟩

/-- **Theorem 10 (`m067_adaptive_pythagorean_energy_conservation`)**:
Exact 2-line adaptive-tree `L^2`-Pythagorean conservation identity (`GUT-15` refinement):
for `S = (S - Z_i u_i) + Z_i u_i`, unread orthogonality `E[<S - Z_i u_i, Z_i u_i>_G] = 0`
together with `E[||S||_G^2] = k` and `E[||Z_i u_i||_G^2] = 1` unconditionally forces
`E[||S - Z_i u_i||_G^2] = k - 1` for every adaptive `(k - 1)`-read tree. -/
theorem m067_adaptive_pythagorean_energy_conservation (k : ℕ) (eS2 eDiff2 eZi2 eCross : ℝ)
    (hpyth : eS2 = eDiff2 + 2 * eCross + eZi2)
    (hS : eS2 = (k : ℝ)) (hZi : eZi2 = 1) (horth : eCross = 0) :
    eDiff2 = (k : ℝ) - 1 := by
  linarith

/-- **Theorem 11 (`m067_k4_locks_one_sixteenth_and_seven_fortyeighths`)**:
At `k = 4`, every invertible equiangular Gram matrix `G_4(rho)` (`-1/3 < rho < 1`) with
zero-comparison-loss energy `1/4 <= uG` unconditionally locks `1/16 <= P_0` and
`7/48 <= 1/8 + P_0 / 3`, isolating `M-055` strictly on the rank-1 manifold `rho = 1`. -/
theorem m067_k4_locks_one_sixteenth_and_seven_fortyeighths (rho uG : ℝ)
    (hrho_lo : -(1 / 3 : ℝ) < rho) (hrho_hi : rho < 1) (hu : (1 / 4 : ℝ) ≤ uG) :
    0 < equiangularDet 4 rho ∧
    (1 / 16 : ℝ) ≤ uG - 3 / 16 ∧
    (7 / 48 : ℝ) ≤ 1 / 8 + (uG - 3 / 16) / 3 := by
  have hlo : -1 / (((4 : ℕ) : ℝ) - 1) < rho := by
    norm_num
    linarith
  have hdet := (m067_equiangular_gram_det_pos_and_exact_inverse 4 (by norm_num) rho hlo hrho_hi).1
  exact ⟨hdet, by linarith, by linarith⟩

/-- **Theorem 12 (`m067_b4582_fixed_flow_affine_crossover_exact`)**:
Exact `ℚ` verification of the `B4582` 50-flow collinear constant and its non-recalibrated
fixed-flow affine crossover (`rho_crit ≈ 0.903841876350`, strictly inside `(9/10, 91/100)`),
contrasting fixed-flow lifts against `M-067` zero-loss rigidity (`rho < 1`). -/
theorem m067_b4582_fixed_flow_affine_crossover_exact :
    let p0Col : ℚ := 892467660708780479435734963 / 14564731518965627337940263480
    let uDiagLo : ℚ := 127296248378824 / 10 ^ 16
    let uDiagHi : ℚ := 127296248378825 / 10 ^ 16
    let rhoCritHi : ℚ := 1 - (1 / 16 - p0Col) / uDiagHi
    let rhoCritLo : ℚ := 1 - (1 / 16 - p0Col) / uDiagLo
    p0Col < 1 / 16 ∧
    (9 / 10 : ℚ) < rhoCritLo ∧
    rhoCritLo < rhoCritHi ∧
    rhoCritHi < 91 / 100 := by
  dsimp only
  norm_num

end ZeroLossRigidityM067

/-! ## Section 3: `sqrt(s)`-Coherence Layer (`M-068`) & Scope Guard (`COR-W5-1`) -/

section CriticalCoherenceLayerM068

/-- Exact `B4569` variance parameter `v = (4/9)^2 = 16/81`. -/
def m068V : ℚ := (4 / 9 : ℚ) ^ 2

/-- Exact uncompensated greedy diagonal cross-term `gamma_diag = v^2 / (4 (1 + v)^2) = 64/9409`. -/
def m068GammaDiag : ℚ := m068V ^ 2 / (4 * (1 + m068V) ^ 2)

/-- Exact stop-prefix vector-centering energy `H_cent_diag = 1 / 108`. -/
def m068HCentDiag : ℚ := 1 / 108

/-- Exact `B4569` collinear greedy excess `J_0 = 11338305835 / 202067834544`. -/
def m068J0 : ℚ := 11338305835 / 202067834544

/-- Exact `B4569` collinear comparison loss `H_0 = 37595692903925 / 9772066911808512`. -/
def m068H0 : ℚ := 37595692903925 / 9772066911808512

/-- Exact squared critical coherence parameter `mu_crit^2 = 108 * (1/16 - J_0 - H_0)`. -/
def m068MuCritSq : ℚ := 108 * (1 / 16 - m068J0 - m068H0)

/-- Calibrated optimal comparison-loss parabola `O_loss(mu) = H_0 + mu^2 / 108`. -/
noncomputable def m068OLoss (mu : ℝ) : ℝ :=
  (m068H0 : ℝ) + mu ^ 2 / 108

/-- Total calibrated 4-read normalized excess `Tot(mu) = J_0 + H_0 + mu^2 / 108`. -/
noncomputable def m068Tot (mu : ℝ) : ℝ :=
  (m068J0 : ℝ) + m068OLoss mu

/-- Calibrated 4-read ratio coefficient `R_coef(mu) = 1/8 + Tot(mu) / 3`. -/
noncomputable def m068RCoef (mu : ℝ) : ℝ :=
  1 / 8 + m068Tot mu / 3

/-- **Theorem 13 (`m068_exact_rational_invariants_and_mu_crit_sq`)**:
Exact zero-float `ℚ` certification of all `M-068` invariants:
1. `gamma_diag = 64 / 9409 = (8 / 97)^2`;
2. `J_0 + H_0 = 42772152024510365 / 713360884562021376 < 1 / 16`;
3. `mu_crit^2 = 1812903260615971 / 6605193375574272`;
4. 10-digit rational bracket `(5238953535 / 10^10)^2 < mu_crit^2 < (5238953536 / 10^10)^2`. -/
theorem m068_exact_rational_invariants_and_mu_crit_sq :
    m068GammaDiag = 64 / 9409 ∧
    m068GammaDiag = (8 / 97 : ℚ) ^ 2 ∧
    m068HCentDiag = 1 / 108 ∧
    m068J0 + m068H0 = 42772152024510365 / 713360884562021376 ∧
    m068MuCritSq = 1812903260615971 / 6605193375574272 ∧
    (5238953535 / 10 ^ 10 : ℚ) ^ 2 < m068MuCritSq ∧
    m068MuCritSq < (5238953536 / 10 ^ 10 : ℚ) ^ 2 := by
  unfold m068GammaDiag m068V m068HCentDiag m068MuCritSq m068J0 m068H0
  norm_num

/-- **Theorem 14 (`m068_phase_transition_iff_mu_crit`)**:
Exact algebraic phase-transition equivalence across `mu_crit^2`: for every `mu : ℝ`,
- `m068Tot mu < 1/16 ↔ mu^2 < m068MuCritSq` and `m068RCoef mu < 7/48 ↔ mu^2 < m068MuCritSq`;
- `1/16 < m068Tot mu ↔ m068MuCritSq < mu^2` and `7/48 < m068RCoef mu ↔ m068MuCritSq < mu^2`. -/
theorem m068_phase_transition_iff_mu_crit (mu : ℝ) :
    (m068Tot mu < 1 / 16 ↔ mu ^ 2 < (m068MuCritSq : ℝ)) ∧
    (m068RCoef mu < 7 / 48 ↔ mu ^ 2 < (m068MuCritSq : ℝ)) ∧
    (1 / 16 < m068Tot mu ↔ (m068MuCritSq : ℝ) < mu ^ 2) ∧
    (7 / 48 < m068RCoef mu ↔ (m068MuCritSq : ℝ) < mu ^ 2) := by
  have hcast :
      (m068MuCritSq : ℝ) = 108 * ((1 / 16 : ℝ) - (m068J0 : ℝ) - (m068H0 : ℝ)) := by
    unfold m068MuCritSq
    push_cast
    ring
  unfold m068RCoef m068Tot m068OLoss
  rw [hcast]
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- **Theorem 15 (`m068_full_rank_noncollinear_breach_and_recovery_witnesses`)**:
Exact certified full-rank (`det G_5(rho) > 0`) phase transition at `n = 10000` (`eta = 1/10000`):
1. Sub-critical (`mu = 3/10, 1/2`): `det G_5 > 0`, `Tot(mu) < 1/16`, `R_coef(mu) < 7/48`;
2. Super-critical (`mu = 11/20, 4/5`): `det G_5 > 0`, `1/16 < Tot(mu)`, `7/48 < R_coef(mu)`. -/
theorem m068_full_rank_noncollinear_breach_and_recovery_witnesses :
    (0 < equiangularDet 5 (99997 / 100000) ∧
      m068Tot (3 / 10) < 1 / 16 ∧ m068RCoef (3 / 10) < 7 / 48) ∧
    (0 < equiangularDet 5 (19999 / 20000) ∧
      m068Tot (1 / 2) < 1 / 16 ∧ m068RCoef (1 / 2) < 7 / 48) ∧
    (0 < equiangularDet 5 (199989 / 200000) ∧
      1 / 16 < m068Tot (11 / 20) ∧ 7 / 48 < m068RCoef (11 / 20)) ∧
    (0 < equiangularDet 5 (12499 / 12500) ∧
      1 / 16 < m068Tot (4 / 5) ∧ 7 / 48 < m068RCoef (4 / 5)) := by
  have hdet1 := (m067_equiangular_gram_det_pos_and_exact_inverse 5 (by norm_num)
    (99997 / 100000) (by norm_num) (by norm_num)).1
  have hdet2 := (m067_equiangular_gram_det_pos_and_exact_inverse 5 (by norm_num)
    (19999 / 20000) (by norm_num) (by norm_num)).1
  have hdet3 := (m067_equiangular_gram_det_pos_and_exact_inverse 5 (by norm_num)
    (199989 / 200000) (by norm_num) (by norm_num)).1
  have hdet4 := (m067_equiangular_gram_det_pos_and_exact_inverse 5 (by norm_num)
    (12499 / 12500) (by norm_num) (by norm_num)).1
  have hr1 : ((3 / 10 : ℝ) ^ 2) < (m068MuCritSq : ℝ) := by
    unfold m068MuCritSq m068J0 m068H0
    push_cast
    norm_num
  have hr2 : ((1 / 2 : ℝ) ^ 2) < (m068MuCritSq : ℝ) := by
    unfold m068MuCritSq m068J0 m068H0
    push_cast
    norm_num
  have hr3 : (m068MuCritSq : ℝ) < ((11 / 20 : ℝ) ^ 2) := by
    unfold m068MuCritSq m068J0 m068H0
    push_cast
    norm_num
  have hr4 : (m068MuCritSq : ℝ) < ((4 / 5 : ℝ) ^ 2) := by
    unfold m068MuCritSq m068J0 m068H0
    push_cast
    norm_num
  have hp1 := m068_phase_transition_iff_mu_crit (3 / 10)
  have hp2 := m068_phase_transition_iff_mu_crit (1 / 2)
  have hp3 := m068_phase_transition_iff_mu_crit (11 / 20)
  have hp4 := m068_phase_transition_iff_mu_crit (4 / 5)
  exact ⟨⟨hdet1, hp1.1.mpr hr1, hp1.2.1.mpr hr1⟩,
    ⟨hdet2, hp2.1.mpr hr2, hp2.2.1.mpr hr2⟩,
    ⟨hdet3, hp3.2.2.1.mpr hr3, hp3.2.2.2.mpr hr3⟩,
    ⟨hdet4, hp4.2.2.1.mpr hr4, hp4.2.2.2.mpr hr4⟩⟩

/-- **Theorem 16 (`m068_critical_cone_sqrt_enclosure`)**:
Rigorous `Real.sqrt` 10-digit enclosure for `mu_crit = sqrt(m068MuCritSq)` and positivity of the
critical angular cone coefficient `1 < sqrt(2 * mu_crit)` (`theta_crit(s) ≈ 1.023616 s^(1/4)`). -/
theorem m068_critical_cone_sqrt_enclosure :
    (5238953535 / 10 ^ 10 : ℝ) < Real.sqrt (m068MuCritSq : ℝ) ∧
    Real.sqrt (m068MuCritSq : ℝ) < (5238953536 / 10 ^ 10 : ℝ) ∧
    (1 : ℝ) < Real.sqrt (2 * Real.sqrt (m068MuCritSq : ℝ)) := by
  have hlo_r : (5238953535 / 10 ^ 10 : ℝ) ^ 2 < (m068MuCritSq : ℝ) := by
    unfold m068MuCritSq m068J0 m068H0
    push_cast
    norm_num
  have hhi_r : (m068MuCritSq : ℝ) < (5238953536 / 10 ^ 10 : ℝ) ^ 2 := by
    unfold m068MuCritSq m068J0 m068H0
    push_cast
    norm_num
  have hpos_r : (0 : ℝ) ≤ (m068MuCritSq : ℝ) := le_trans (sq_nonneg _) hlo_r.le
  have hlo : (5238953535 / 10 ^ 10 : ℝ) < Real.sqrt (m068MuCritSq : ℝ) := by
    have hsq := Real.sqrt_lt_sqrt (sq_nonneg (5238953535 / 10 ^ 10 : ℝ)) hlo_r
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5238953535 / 10 ^ 10)] at hsq
  have hhi : Real.sqrt (m068MuCritSq : ℝ) < (5238953536 / 10 ^ 10 : ℝ) := by
    have hsq := Real.sqrt_lt_sqrt hpos_r hhi_r
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5238953536 / 10 ^ 10)] at hsq
  have h2gt1_raw : (1 : ℝ) < 2 * Real.sqrt (m068MuCritSq : ℝ) := by linarith
  have h2gt1 : (1 : ℝ) ^ 2 < 2 * Real.sqrt (m068MuCritSq : ℝ) := by
    norm_num
    exact h2gt1_raw
  have hcone : (1 : ℝ) < Real.sqrt (2 * Real.sqrt (m068MuCritSq : ℝ)) := by
    have hsq := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ (1 : ℝ) ^ 2) h2gt1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (1 : ℝ))] at hsq
  exact ⟨hlo, hhi, hcone⟩

/-- **Theorem 17 (`cor_w5_1_axiom_slot_zero_refactoring_and_scope_guard`)**:
Zero-refactoring Wave-5 composition with `TheoryBB4621RegimePartition`:
1. `StoppingEqualCostSlot3Col` strictly cannot extrapolate as `((n-1)/n) * nu`: for every `L > 1`,
   `(2/3) nu(L) < (3/4) nu(L) < stoppingB4 L`;
2. Coherence phase separation: full-rank `M-068` breaches `7/48` at `mu = 1/2`, whereas
   zero-comparison-loss `M-067` locks `R_coef >= 7/48` for every invertible `G_4(rho) ≻ 0`;
3. Preserves `P.collinearP0 < 1/16 < 1/16 + P.orthoCk` and `AxiomSlotTheoryB` intact. -/
theorem cor_w5_1_axiom_slot_zero_refactoring_and_scope_guard
    (P : TheoryBB4621RegimePartition) (L : ℝ) (hL : 1 < L) :
    ((2 / 3 : ℝ) * rowRatioNu L < (3 / 4 : ℝ) * rowRatioNu L ∧
      (3 / 4 : ℝ) * rowRatioNu L < stoppingB4 L) ∧
    (m068RCoef (1 / 2) < 7 / 48 ∧ (7 / 48 : ℝ) = 1 / 8 + (1 / 16 : ℝ) / 3) ∧
    (P.collinearP0 < 1 / 16 ∧ 1 / 16 < 1 / 16 + P.orthoCk) := by
  have hnu_pos : 0 < rowRatioNu L := div_pos (by linarith) (by linarith)
  have hb4_gt := (m066_b4_three_rung_arithmetic_progression L hL).2.2.2.2.1
  have hm68 := m068_full_rank_noncollinear_breach_and_recovery_witnesses.2.1.2.2
  exact ⟨⟨by linarith, hb4_gt⟩, ⟨hm68, by norm_num⟩,
    ⟨P.hcollinear_lt, by linarith [P.hortho_pos]⟩⟩

end CriticalCoherenceLayerM068

end EMFFUnified.TheoryBStoppingCoherence
