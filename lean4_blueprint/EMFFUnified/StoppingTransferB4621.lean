/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.MasterObject
public import EMFFUnified.AdaptiveTransferOC04
public import EMFFUnified.ConformalTopKRescue
public import EMFFUnified.TheoryBB4621Bridge
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# OC04 Adaptive Stopping Transfer & `B4621` SDPI Ceilings (`EMFFUnified/StoppingTransferB4621.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization of GUT-08 Wave 4 (`OC04-W4-T1..T5`,
dual-cleared by `GUT-14` & `GUT-15`, aligned 1:1 with Theory B `B4621` on branch
`research/theory-b-saved-checkpoints`, commit `cba27bd`, folder `20270102-pause`,
`modules/GUT_08_W4_oc04_b4621_upgrade_and_stopping_transfer.md`, and
`certificates/check_gut08_w4_b4621_transfer.py`):

1. **Exact 3-Column Stopping-Count Offset Amplification Geometry (`Section 1`, `OC04-W4-T3(c)`)**:
   - `stoppingOffsetAmp L = (3 L^2 + 3 L + 1) / (2 (L^2 - 1))` (arising from early halt on
     `(+, -)` in `B4615` Sec. 12009);
   - `stoppingOffsetAmp_exact_asymptote_decomp`: exact decomposition
     `stoppingOffsetAmp L - 3 / 2 = (3 L + 4) / (2 (L^2 - 1))`, floor `3 / 2 < stoppingOffsetAmp L`,
     and algebraic `eps`-envelope `< 3 / 2 + eps` for `L > 1 + 2 / eps` (exact asymptote `3 / 2`);
   - `stoppingOffsetAmp_strict_antitone`: strict decrease on `(1, ∞)` via polynomial factorization;
   - `stoppingOffsetAmp_blowup_as_L_to_one`: unbounded blowup as `L ↓ 1`
     (`∀ M > 0, ∃ L > 1, M < stoppingOffsetAmp L`);
   - `stoppingOffsetAmp_exact_rational_witnesses`: zero-float certificates at `L ∈ {2, 3, 5, 10}`
     (`19/6`, `37/16`, `91/48`, `331/198`).
2. **Generalized `n`-Column SDPI Output-TC Ceiling (`Section 2`, `OC04-W4-T2`)**:
   - `rowRatioNu_bounds_and_monotone`: `0 < rowRatioNu L < 1`, `0 < (rowRatioNu L)^2 < 1`, and
     strict monotonicity on `(1, ∞)`;
   - `sdpi_tc_tight_le_sym_general`: universal proof for ALL `n ≥ 1` that
     `0 ≤ nu^2 * ∑ i : Fin n, (n - 1 - i) * h_i ≤ (n (n - 1) / 2) * nu^2 * h_max`;
   - `sdpi_tc_3col_refines_b4620`: exact 3-column form `nu^2 * (2 h_0 + h_1) ≤ 3 nu^2 h_max`
     strictly refining `B4620` Eq. (10611);
   - `sdpi_tc_dual_coupling_mi_sum_gap`: combining `OC04-T1b` dual coupling (`delta_0 = 0`) with the
     SDPI TC ceiling yields `∑ h_i - sdpiTcTightBound nu h ≤ H ≤ ∑ h_i`.
3. **Unconditional 3-Column Stopping Archive Transfer (`Section 3`, `OC04-W4-T1`, `T3`)**:
   - `structure StoppingArchiveTransferProfile` (wrapping `StoppingEqualCostSlot3Col`, bit budget
     `bBits`, and archive-conditioned fiber decomposition — consumed by Theorems 9–15);
   - `oc04_w4_unconditional_3col_stopping_logloss_transfer`: unconditional log-loss net gap,
     bit-to-nat floor (`bBits * Real.log 2`, `M-024`), and exact stopping-count offset bound;
   - `oc04_w4_stopping_brier_transfer`: unconditional Brier transfer via
     `oc04_t2_brier_le_kl_from_pinsker`;
   - `oc04_w4_stopping_tv_pinsker_downstream_transfer`: unified `1`-Lipschitz TV + Pinsker transfer
     covering 0-1, Top-`k` conformal, and Chow abstention losses (`min R_max (sqrt(Delta_ub / 2))`);
   - `oc04_w4_stopping_hard_margin_linear_transfer`: sharp `1 / lambda_0` linear upgrade under hard
     log-odds margin;
   - `oc04_w4_stopping_chow_conformal_cap_transfer`: coupling with
     `ConformalTopKRescue.chow_anomaly_le_cost` for non-degraded Chow separation (`|r_g - r*| ≤ c`).
4. **Submodular `1 / e` Threshold `L_3*` Transfer & Constructive Non-Vacuity (`Section 4`)**:
   - `oc04_w4_submodular_inv_e_threshold_transfer`: exact transfer of `L ≤ L_3* = (2e + 3)/(2e - 3)`
     into `J* - J_g ≤ (1 / e) * (iFull - iArchive)` plus elementary proof `3 < L_3*` (`exp 1 < 3`);
   - `oc04_w4_b4621_canonical_stopping_profile_nonvacuous`: constructive witness at the `B4620`
     peak `L = 3` certifying `bBits = 1`, `L = 3 < L_3*`, `J* - J_g ≤ (1/e) ln 2`,
     and strict stopping-count offset `I* - I_g = (1/2) ln 2 > (1/3) ln 2 = J* - J_g`.

All information quantities and stopping costs are strictly in **nats** (`Real.log`); archive bit
budgets enter solely via `bBits * Real.log 2`. Zero `sorry`, zero `admit`, zero `native_decide`,
zero `opaque`, zero custom `axiom`, zero `field_simp`, zero `try`, zero single-goal `<;> ring`.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and `#print axioms` audited on GitHub Actions `ubuntu-latest`.
-/

@[expose] public section

namespace EMFFUnified.StoppingTransferB4621

open scoped BigOperators
open EMFFUnified.MasterObject
open EMFFUnified.AdaptiveTransferOC04
open EMFFUnified.ConformalTopKRescue
open EMFFUnified.TheoryBB4621

/-! ## Section 1: Exact 3-Column Stopping-Count Offset Amplification Geometry (`OC04-W4-T3(c)`) -/

section StoppingOffsetGeometry

/-- Exact `B4615` Sec. 12009 / `OC04-W4-T3(c)` optimal-stopping amplification ratio
`Phi(L) = (3 L^2 + 3 L + 1) / (2 (L^2 - 1))` measuring `lim_{p ↓ 0} (I* - I_g) / (J* - J_g)`
for bidirectional row-ratio cap `L > 1`. -/
noncomputable def stoppingOffsetAmp (L : ℝ) : ℝ :=
  (3 * L ^ 2 + 3 * L + 1) / (2 * (L ^ 2 - 1))

/-- **Theorem 1 (`stoppingOffsetAmp_exact_asymptote_decomp`)**:
For every `L > 1`:
1. Exact decomposition `stoppingOffsetAmp L - 3 / 2 = (3 L + 4) / (2 (L^2 - 1))`;
2. Strict lower floor `3 / 2 < stoppingOffsetAmp L`;
3. Explicit upper envelope `stoppingOffsetAmp L < 3 / 2 + 2 / (L - 1)`;
4. Exact algebraic asymptote `3 / 2` as `L → ∞`: for every `eps > 0` and every `L > 1 + 2 / eps`,
   `3 / 2 < stoppingOffsetAmp L ∧ stoppingOffsetAmp L < 3 / 2 + eps`. -/
theorem stoppingOffsetAmp_exact_asymptote_decomp (L : ℝ) (hL : 1 < L) :
    (stoppingOffsetAmp L - 3 / 2 = (3 * L + 4) / (2 * (L ^ 2 - 1))) ∧
    ((3 / 2 : ℝ) < stoppingOffsetAmp L) ∧
    (stoppingOffsetAmp L < 3 / 2 + 2 / (L - 1)) ∧
    (∀ eps : ℝ, 0 < eps → 1 + 2 / eps < L → stoppingOffsetAmp L < 3 / 2 + eps) := by
  have hLm1 : 0 < L - 1 := by linarith
  have hL2m1 : 0 < L ^ 2 - 1 := by nlinarith
  have hden : 0 < 2 * (L ^ 2 - 1) := by linarith
  have hnum_pos : 0 < 3 * L + 4 := by linarith
  have hdecomp : stoppingOffsetAmp L - 3 / 2 = (3 * L + 4) / (2 * (L ^ 2 - 1)) := by
    unfold stoppingOffsetAmp
    set qVal : ℝ := (3 * L ^ 2 + 3 * L + 1) / (2 * (L ^ 2 - 1))
    have hq_cancel : qVal * (2 * (L ^ 2 - 1)) = 3 * L ^ 2 + 3 * L + 1 :=
      div_mul_cancel₀ _ hden.ne'
    have hmul : (qVal - 3 / 2) * (2 * (L ^ 2 - 1)) = 3 * L + 4 := by
      calc
        (qVal - 3 / 2) * (2 * (L ^ 2 - 1))
            = qVal * (2 * (L ^ 2 - 1)) - 3 * (L ^ 2 - 1) := by ring
        _ = (3 * L ^ 2 + 3 * L + 1) - 3 * (L ^ 2 - 1) := by rw [hq_cancel]
        _ = 3 * L + 4 := by ring
    exact ((div_eq_iff hden.ne').mpr hmul.symm).symm
  have hrem_pos : 0 < (3 * L + 4) / (2 * (L ^ 2 - 1)) := div_pos hnum_pos hden
  have hgt_three_halves : (3 / 2 : ℝ) < stoppingOffsetAmp L := by linarith
  have hrem_lt : (3 * L + 4) / (2 * (L ^ 2 - 1)) < 2 / (L - 1) := by
    rw [div_lt_div_iff₀ hden hLm1]
    have hid : 2 * (2 * (L ^ 2 - 1)) - (3 * L + 4) * (L - 1) = L * (L - 1) := by ring
    have hpos : 0 < L * (L - 1) := mul_pos (by linarith) hLm1
    linarith
  have hupper : stoppingOffsetAmp L < 3 / 2 + 2 / (L - 1) := by linarith
  have hasymp : ∀ eps : ℝ, 0 < eps → 1 + 2 / eps < L → stoppingOffsetAmp L < 3 / 2 + eps := by
    intro eps heps hLbig
    have h1 : 2 / eps < L - 1 := by linarith
    have h2 : 2 < eps * (L - 1) := by
      have h2' := (div_lt_iff₀ heps).mp h1
      rw [mul_comm] at h2'
      exact h2'
    have h3 : 2 / (L - 1) < eps := (div_lt_iff₀ hLm1).mpr (by linarith)
    linarith
  exact ⟨hdecomp, hgt_three_halves, hupper, hasymp⟩

/-- **Theorem 2 (`stoppingOffsetAmp_strict_antitone`)**:
On `(1, ∞)`, the stopping-count offset amplification ratio `stoppingOffsetAmp` is **strictly
decreasing**: `1 < L1 → L1 < L2 → stoppingOffsetAmp L2 < stoppingOffsetAmp L1`. -/
theorem stoppingOffsetAmp_strict_antitone {L1 L2 : ℝ} (hL1 : 1 < L1) (h12 : L1 < L2) :
    stoppingOffsetAmp L2 < stoppingOffsetAmp L1 := by
  have hL2 : 1 < L2 := by linarith
  have hd1 : 0 < 2 * (L1 ^ 2 - 1) := by nlinarith
  have hd2 : 0 < 2 * (L2 ^ 2 - 1) := by nlinarith
  unfold stoppingOffsetAmp
  rw [div_lt_div_iff₀ hd2 hd1]
  have hdiff :
      (3 * L1 ^ 2 + 3 * L1 + 1) * (2 * (L2 ^ 2 - 1)) -
          (3 * L2 ^ 2 + 3 * L2 + 1) * (2 * (L1 ^ 2 - 1)) =
        2 * (L2 - L1) * (3 * L1 * L2 + 4 * (L1 + L2) + 3) := by ring
  have hfac1 : 0 < L2 - L1 := by linarith
  have hfac2 : 0 < 3 * L1 * L2 + 4 * (L1 + L2) + 3 := by nlinarith
  have hpos : 0 < 2 * (L2 - L1) * (3 * L1 * L2 + 4 * (L1 + L2) + 3) := by positivity
  linarith

/-- **Theorem 3 (`stoppingOffsetAmp_blowup_as_L_to_one`)**:
As `L ↓ 1`, the stopping-count offset amplification `stoppingOffsetAmp L` diverges to `+∞`:
for every target `M > 0`, taking `L = 1 + 1 / (M + 1) > 1` yields `M < stoppingOffsetAmp L`,
proving that omitting `+ tau * (EN* - EN_g)` can underestimate pure MI discrepancy by an
arbitrarily large factor! -/
theorem stoppingOffsetAmp_blowup_as_L_to_one (M : ℝ) (hM : 0 < M) :
    ∃ L : ℝ, 1 < L ∧ M < stoppingOffsetAmp L := by
  have hMp1 : 0 < M + 1 := by linarith
  refine ⟨1 + 1 / (M + 1), ?_, ?_⟩
  · have hinv : 0 < 1 / (M + 1) := div_pos zero_lt_one hMp1
    linarith
  · set L : ℝ := 1 + 1 / (M + 1)
    have hinv_pos : 0 < 1 / (M + 1) := div_pos zero_lt_one hMp1
    have hinv_le1 : 1 / (M + 1) ≤ 1 := (div_le_one hMp1).mpr (by linarith)
    have hL : 1 < L := by linarith
    have hLp1_le3 : L + 1 ≤ 3 := by linarith
    have hLm1 : L - 1 = 1 / (M + 1) := by
      dsimp only [L]
      ring
    have hden_pos : 0 < 2 * (L ^ 2 - 1) := by nlinarith
    have hden_le : 2 * (L ^ 2 - 1) ≤ 6 * (1 / (M + 1)) := by
      have hfac : 2 * (L ^ 2 - 1) = 2 * (L + 1) * (1 / (M + 1)) := by
        rw [← hLm1]
        ring
      rw [hfac]
      have h1 : 2 * (L + 1) ≤ 6 := by linarith
      exact mul_le_mul_of_nonneg_right h1 hinv_pos.le
    have hdecomp := (stoppingOffsetAmp_exact_asymptote_decomp L hL).1
    have h7_lt_num : (7 : ℝ) < 3 * L + 4 := by linarith
    have hdiv_ge : (7 : ℝ) / (6 * (1 / (M + 1))) ≤ (3 * L + 4) / (2 * (L ^ 2 - 1)) := by
      have hstep1 : (7 : ℝ) / (6 * (1 / (M + 1))) ≤ (7 : ℝ) / (2 * (L ^ 2 - 1)) :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 7) hden_pos hden_le
      have hstep2 : (7 : ℝ) / (2 * (L ^ 2 - 1)) ≤ (3 * L + 4) / (2 * (L ^ 2 - 1)) :=
        div_le_div_of_nonneg_right h7_lt_num.le hden_pos.le
      exact le_trans hstep1 hstep2
    have hsimp : (7 : ℝ) / (6 * (1 / (M + 1))) = (7 / 6 : ℝ) * (M + 1) := by
      set u : ℝ := 1 / (M + 1)
      have h6_pos : (0 : ℝ) < 6 * u := by positivity
      have hm : u * (M + 1) = 1 := one_div_mul_cancel hMp1.ne'
      have hmul : ((7 / 6 : ℝ) * (M + 1)) * (6 * u) = 7 := by
        calc
          ((7 / 6 : ℝ) * (M + 1)) * (6 * u) = 7 * (u * (M + 1)) := by ring
          _ = 7 * 1 := by rw [hm]
          _ = 7 := by ring
      exact (div_eq_iff h6_pos.ne').mpr hmul.symm
    rw [hsimp] at hdiv_ge
    linarith

/-- **Theorem 4 (`stoppingOffsetAmp_exact_rational_witnesses`)**:
Zero-float exact verification of the four canonical `OC04-W4-T3(c)` witnesses
(`check_gut08_w4_b4621_transfer.py` Module 2):
`Phi(2) = 19 / 6`, `Phi(3) = 37 / 16`, `Phi(5) = 91 / 48`, and `Phi(10) = 331 / 198`. -/
theorem stoppingOffsetAmp_exact_rational_witnesses :
    stoppingOffsetAmp 2 = 19 / 6 ∧
    stoppingOffsetAmp 3 = 37 / 16 ∧
    stoppingOffsetAmp 5 = 91 / 48 ∧
    stoppingOffsetAmp 10 = 331 / 198 := by
  unfold stoppingOffsetAmp
  norm_num

end StoppingOffsetGeometry

/-! ## Section 2: Generalized `n`-Column SDPI Output-TC Ceiling (`OC04-W4-T2`) -/

section GeneralizedSdpiTotalCorrelation

/-- Tight `OC04-W4-T2` `n`-column SDPI output total-correlation upper bound
`nu^2 * ∑_{i=0}^{n-1} (n - 1 - i) * h_i` for ascending sorted column MIs `h : Fin n → ℝ`. -/
noncomputable def sdpiTcTightBound {n : ℕ} (nu : ℝ) (h : Fin n → ℝ) : ℝ :=
  nu ^ 2 * ∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) * h i

/-- Symmetric `OC04-W4-T2` `n`-column SDPI output total-correlation upper bound
`((n * (n - 1)) / 2) * nu^2 * hMax`. -/
noncomputable def sdpiTcSymBound (n : ℕ) (nu hMax : ℝ) : ℝ :=
  ((n * (n - 1) : ℕ) : ℝ) / 2 * nu ^ 2 * hMax

/-- Elementary natural-number sum identity: `2 * ∑ i : Fin n, (n - 1 - i.val) = n * (n - 1)`. -/
private lemma two_mul_sum_fin_rev_nat (n : ℕ) :
    2 * ∑ i : Fin n, (n - 1 - i.val) = n * (n - 1) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : m + 1 - 1 - (0 : Fin (m + 1)).val = m := by simp
    have hsucc :
        ∀ j : Fin m, m + 1 - 1 - j.succ.val = m - 1 - j.val := by
      intro j
      simp only [Fin.val_succ]
      omega
    have hsum_eq :
        (∑ j : Fin m, (m + 1 - 1 - j.succ.val)) = ∑ j : Fin m, (m - 1 - j.val) :=
      Finset.sum_congr rfl (fun j _ => hsucc j)
    rw [h0, hsum_eq, mul_add, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Real-cast triangular weight sum `∑ i : Fin n, (n - 1 - i.val) = (n * (n - 1)) / 2`. -/
private lemma sum_fin_rev_real (n : ℕ) :
    (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) / 2 := by
  have hnat : (2 * ∑ i : Fin n, (n - 1 - i.val) : ℕ) = n * (n - 1) :=
    two_mul_sum_fin_rev_nat n
  have hcast : (((2 * ∑ i : Fin n, (n - 1 - i.val) : ℕ) : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] at hcast
  linarith

/-- **Theorem 5 (`rowRatioNu_bounds_and_monotone`)**:
For every bidirectional row-ratio cap `L > 1`:
1. `0 < rowRatioNu L < 1` and `0 < (rowRatioNu L)^2 < 1`;
2. Strict monotonicity: `1 < L1 → L1 < L2 → rowRatioNu L1 < rowRatioNu L2`. -/
theorem rowRatioNu_bounds_and_monotone {L1 L2 : ℝ} (hL1 : 1 < L1) (h12 : L1 < L2) :
    (0 < rowRatioNu L1 ∧ rowRatioNu L1 < 1) ∧
    (0 < rowRatioNu L1 ^ 2 ∧ rowRatioNu L1 ^ 2 < 1) ∧
    (rowRatioNu L1 < rowRatioNu L2) := by
  have hLp1 : 0 < L1 + 1 := by linarith
  have hLm1 : 0 < L1 - 1 := by linarith
  have hL2p1 : 0 < L2 + 1 := by linarith
  have hpos : 0 < rowRatioNu L1 := by
    unfold rowRatioNu
    exact div_pos hLm1 hLp1
  have hlt1 : rowRatioNu L1 < 1 := by
    unfold rowRatioNu
    exact (div_lt_one hLp1).mpr (by linarith)
  have hsq_pos : 0 < rowRatioNu L1 ^ 2 := sq_pos_of_pos hpos
  have hsq_lt1 : rowRatioNu L1 ^ 2 < 1 := by nlinarith
  have hmono : rowRatioNu L1 < rowRatioNu L2 := by
    unfold rowRatioNu
    rw [div_lt_div_iff₀ hLp1 hL2p1]
    have hdiff : (L2 - 1) * (L1 + 1) - (L1 - 1) * (L2 + 1) = 2 * (L2 - L1) := by ring
    linarith
  exact ⟨⟨hpos, hlt1⟩, ⟨hsq_pos, hsq_lt1⟩, hmono⟩

/-- **Theorem 6 (`sdpi_tc_tight_le_sym_general`)**:
Universal `OC04-W4-T2` inequality for ALL `n : ℕ`, ALL marginal MI profiles `h : Fin n → ℝ`
obeying `0 ≤ h i ≤ hMax`, and any contraction parameter `nu : ℝ`:
`0 ≤ sdpiTcTightBound nu h ≤ sdpiTcSymBound n nu hMax`. -/
theorem sdpi_tc_tight_le_sym_general {n : ℕ} (nu hMax : ℝ) (h : Fin n → ℝ)
    (hh_nn : ∀ i : Fin n, 0 ≤ h i) (hh_le : ∀ i : Fin n, h i ≤ hMax) :
    0 ≤ sdpiTcTightBound nu h ∧
    sdpiTcTightBound nu h ≤ sdpiTcSymBound n nu hMax := by
  have hnu2 : 0 ≤ nu ^ 2 := sq_nonneg nu
  have hsum_nn : 0 ≤ ∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) * h i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hh_nn i))
  have hsum_le :
      (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) * h i) ≤
        ((n * (n - 1) : ℕ) : ℝ) / 2 * hMax := by
    calc
      ∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) * h i
          ≤ ∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ) * hMax :=
            Finset.sum_le_sum (fun i _ =>
              mul_le_mul_of_nonneg_left (hh_le i) (Nat.cast_nonneg _))
      _ = (∑ i : Fin n, ((n - 1 - i.val : ℕ) : ℝ)) * hMax :=
            (Finset.sum_mul Finset.univ (fun i : Fin n => ((n - 1 - i.val : ℕ) : ℝ)) hMax).symm
      _ = ((n * (n - 1) : ℕ) : ℝ) / 2 * hMax := by rw [sum_fin_rev_real n]
  refine ⟨mul_nonneg hnu2 hsum_nn, ?_⟩
  unfold sdpiTcTightBound sdpiTcSymBound
  have hmul := mul_le_mul_of_nonneg_left hsum_le hnu2
  have hrearr :
      nu ^ 2 * (((n * (n - 1) : ℕ) : ℝ) / 2 * hMax) =
        ((n * (n - 1) : ℕ) : ℝ) / 2 * nu ^ 2 * hMax := by ring
  linarith

/-- **Theorem 7 (`sdpi_tc_3col_refines_b4620`)**:
Exact 3-column specialization of `OC04-W4-T2`: for any `h : Fin 3 → ℝ` with `h 0 ≤ h 1 ≤ h 2`,
`sdpiTcTightBound nu h = nu^2 * (2 * h 0 + h 1) ≤ 3 * nu^2 * h 2 = sdpiTcSymBound 3 nu (h 2)`,
strictly refining `B4620` Eq. (10611) whenever `nu ≠ 0` and `h 0 < h 2`. -/
theorem sdpi_tc_3col_refines_b4620 (nu : ℝ) (h : Fin 3 → ℝ)
    (h01 : h 0 ≤ h 1) (h12 : h 1 ≤ h 2) :
    sdpiTcTightBound nu h = nu ^ 2 * (2 * h 0 + h 1) ∧
    sdpiTcSymBound 3 nu (h 2) = 3 * nu ^ 2 * h 2 ∧
    sdpiTcTightBound nu h ≤ 3 * nu ^ 2 * h 2 ∧
    (nu ≠ 0 → h 0 < h 2 → sdpiTcTightBound nu h < 3 * nu ^ 2 * h 2) := by
  have htight : sdpiTcTightBound nu h = nu ^ 2 * (2 * h 0 + h 1) := by
    unfold sdpiTcTightBound
    rw [Fin.sum_univ_three]
    have hv0 : (0 : Fin 3).val = 0 := rfl
    have hv1 : (1 : Fin 3).val = 1 := rfl
    have hv2 : (2 : Fin 3).val = 2 := rfl
    rw [hv0, hv1, hv2]
    have hc0 : ((3 - 1 - 0 : ℕ) : ℝ) = 2 := by norm_num
    have hc1 : ((3 - 1 - 1 : ℕ) : ℝ) = 1 := by norm_num
    have hc2 : ((3 - 1 - 2 : ℕ) : ℝ) = 0 := by norm_num
    rw [hc0, hc1, hc2]
    ring
  have hsym : sdpiTcSymBound 3 nu (h 2) = 3 * nu ^ 2 * h 2 := by
    unfold sdpiTcSymBound
    have hc3 : ((3 * (3 - 1) : ℕ) : ℝ) = 6 := by norm_num
    rw [hc3]
    ring
  have hnu2_nn : 0 ≤ nu ^ 2 := sq_nonneg nu
  have h02 : h 0 ≤ h 2 := le_trans h01 h12
  have hle : sdpiTcTightBound nu h ≤ 3 * nu ^ 2 * h 2 := by
    rw [htight]
    nlinarith [h02, h12]
  have hstrict : nu ≠ 0 → h 0 < h 2 → sdpiTcTightBound nu h < 3 * nu ^ 2 * h 2 := by
    intro hnu h02
    have hnu2_pos : 0 < nu ^ 2 := sq_pos_of_ne_zero hnu
    rw [htight]
    nlinarith
  exact ⟨htight, hsym, hle, hstrict⟩

/-- **Theorem 8 (`sdpi_tc_dual_coupling_mi_sum_gap`)**:
Under conditional independence (`delta_0 = 0`), combining `OC04-T1b`'s dual identity
`tcOut = (∑ i, h i) - hJoint` with `0 ≤ tcOut ≤ sdpiTcTightBound nu h` yields the exact
two-sided joint mutual-information envelope
`(∑ i, h i) - sdpiTcTightBound nu h ≤ hJoint ≤ ∑ i, h i`. -/
theorem sdpi_tc_dual_coupling_mi_sum_gap {n : ℕ} (nu tcOut hJoint : ℝ) (h : Fin n → ℝ)
    (hdual : tcOut = (∑ i : Fin n, h i) - hJoint)
    (htc_nn : 0 ≤ tcOut) (htc_le : tcOut ≤ sdpiTcTightBound nu h) :
    (∑ i : Fin n, h i) - sdpiTcTightBound nu h ≤ hJoint ∧
    hJoint ≤ ∑ i : Fin n, h i := by
  constructor
  · linarith
  · linarith

end GeneralizedSdpiTotalCorrelation

/-! ## Section 3: Unconditional 3-Column Stopping Transfer (Log-Loss, Brier, 0-1, Top-`k`, Chow) -/

section UnconditionalStoppingArchiveTransfer

/-- Archive-conditioned 3-column equal-cost stopping profile wrapping `StoppingEqualCostSlot3Col`
from `EMFFUnified.TheoryBB4621Bridge`, archive bit capacity `bBits`, and fiberwise full MI
`slot3.hFull = iFull - iArchive` (`nats`, `M-024` & `CRIT-15-07` W2-3 compliant). -/
structure StoppingArchiveTransferProfile where
  /-- Unconditional `B4615–B4621` 3-column equal-cost stopping slot on the archive fiber. -/
  slot3 : StoppingEqualCostSlot3Col
  /-- Archive capacity in **bits** (`log_2 |S| <= bBits`). -/
  bBits : ℝ
  /-- Full-source mutual information `I(Θ; Z)` (nats). -/
  iFull : ℝ
  /-- Archive mutual information `I(Θ; S)` (nats). -/
  iArchive : ℝ
  /-- Nonnegative archive bit budget. -/
  hbBits_nn : 0 ≤ bBits
  /-- Capacity ceiling `I(Θ; S) <= bBits * ln 2` (nats, `M-024`). -/
  hiArchive_le : iArchive ≤ bBits * Real.log 2
  /-- Fiberwise zero-read residual identity `H_fiber = I(Θ; Z | S) = I(Θ; Z) - I(Θ; S)`. -/
  hfiber_full : slot3.hFull = iFull - iArchive
  /-- Optimal stopping MI cannot exceed full fiber MI (`I* <= H_fiber`). -/
  hopt_le_full : slot3.iStar ≤ slot3.hFull
  /-- Greedy stopping MI cannot exceed full fiber MI (`I_g <= H_fiber`). -/
  hgreedy_le_full : slot3.iGreedy ≤ slot3.hFull

/-- Optimal stopping residual conditional MI `Delta_I^{opt-stop} = H_fiber - I*` (nats). -/
noncomputable def deltaIOptStop (prof : StoppingArchiveTransferProfile) : ℝ :=
  prof.slot3.hFull - prof.slot3.iStar

/-- Greedy stopping residual conditional MI `Delta_I^{greedy-stop} = H_fiber - I_g` (nats). -/
noncomputable def deltaIGreedyStop (prof : StoppingArchiveTransferProfile) : ℝ :=
  prof.slot3.hFull - prof.slot3.iGreedy

/-- Unconditional `OC04-W4-T3` stopping residual MI upper bound `Delta_ub(tau)` (nats):
`Delta_I^{opt-stop} + (2/3) * nu(L) * H_fiber + tau * max 0 (EN* - EN_g)`. -/
noncomputable def deltaStoppingUpper (prof : StoppingArchiveTransferProfile) : ℝ :=
  deltaIOptStop prof +
    (2 / 3 : ℝ) * rowRatioNu prof.slot3.lRat * prof.slot3.hFull +
    prof.slot3.tau * max 0 (prof.slot3.eNStar - prof.slot3.eNGreedy)

/-- **Theorem 9 (`oc04_w4_unconditional_3col_stopping_logloss_transfer`)**:
For every `prof : StoppingArchiveTransferProfile` (zero `AxiomSlotTheoryB` dependency!):
1. Unconditional net-value gap `0 ≤ J* - J_g ≤ (2 / 3) * nu(L) * (iFull - iArchive)`;
2. Bit-to-nat capacity floor `max 0 (iFull - bBits * ln 2) ≤ slot3.hFull`;
3. Exact stopping-count offset identity:
   `deltaIGreedyStop prof = deltaIOptStop prof + (J* - J_g) + tau * (EN* - EN_g)`;
4. Unconditional residual MI ceiling: `0 ≤ deltaIGreedyStop prof ≤ deltaStoppingUpper prof`. -/
theorem oc04_w4_unconditional_3col_stopping_logloss_transfer
    (prof : StoppingArchiveTransferProfile) :
    (0 ≤ prof.slot3.jStar - prof.slot3.jGreedy ∧
      prof.slot3.jStar - prof.slot3.jGreedy ≤
        (2 / 3 : ℝ) * rowRatioNu prof.slot3.lRat * (prof.iFull - prof.iArchive)) ∧
    (0 ≤ prof.bBits * Real.log 2 ∧
      max 0 (prof.iFull - prof.bBits * Real.log 2) ≤ prof.slot3.hFull) ∧
    (deltaIGreedyStop prof =
      deltaIOptStop prof + (prof.slot3.jStar - prof.slot3.jGreedy) +
        prof.slot3.tau * (prof.slot3.eNStar - prof.slot3.eNGreedy)) ∧
    (0 ≤ deltaIGreedyStop prof ∧ deltaIGreedyStop prof ≤ deltaStoppingUpper prof) := by
  have hgap := prof.slot3.hb4615_gap
  have hgap_full :
      prof.slot3.jStar - prof.slot3.jGreedy ≤
        (2 / 3 : ℝ) * rowRatioNu prof.slot3.lRat * (prof.iFull - prof.iArchive) := by
    rw [← prof.hfiber_full]
    exact hgap.2
  have hbnats_nn : 0 ≤ prof.bBits * Real.log 2 :=
    mul_nonneg prof.hbBits_nn (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hcap_floor : max 0 (prof.iFull - prof.bBits * Real.log 2) ≤ prof.slot3.hFull := by
    refine max_le prof.slot3.hhFull_nn ?_
    linarith [prof.hfiber_full, prof.hiArchive_le]
  have hmain := b4615_stopping_offset_and_oc04_transfer prof.slot3
  dsimp only at hmain
  have hoffset := hmain.1
  have hdelta_eq :
      deltaIGreedyStop prof =
        deltaIOptStop prof + (prof.slot3.jStar - prof.slot3.jGreedy) +
          prof.slot3.tau * (prof.slot3.eNStar - prof.slot3.eNGreedy) := by
    unfold deltaIGreedyStop deltaIOptStop
    linarith
  have hdelta_nn : 0 ≤ deltaIGreedyStop prof := by
    unfold deltaIGreedyStop
    linarith [prof.hgreedy_le_full]
  have hstep_le :
      prof.slot3.tau * (prof.slot3.eNStar - prof.slot3.eNGreedy) ≤
        prof.slot3.tau * max 0 (prof.slot3.eNStar - prof.slot3.eNGreedy) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) prof.slot3.htau_nn
  have hdelta_le : deltaIGreedyStop prof ≤ deltaStoppingUpper prof := by
    unfold deltaStoppingUpper
    linarith [hdelta_eq, hgap.2, hstep_le]
  exact ⟨⟨hgap.1, hgap_full⟩, ⟨hbnats_nn, hcap_floor⟩, hdelta_eq, ⟨hdelta_nn, hdelta_le⟩⟩

/-- **Theorem 10 (`oc04_w4_stopping_brier_transfer`)**:
Unconditional multi-class Brier transfer (`C_Br = 1` in **nats**) for 3-column equal-cost stopping:
composing `oc04_t2_brier_le_kl_from_pinsker` with Theorem 9 proves
`∑ x, (p.prob x - q.prob x)^2 ≤ deltaStoppingUpper prof`. -/
theorem oc04_w4_stopping_brier_transfer {α : Type*} [Fintype α]
    (prof : StoppingArchiveTransferProfile) (p q : FinDist α)
    (hpinsker : (1 / 2 : ℝ) * (∑ x : α, |p.prob x - q.prob x|) ^ 2 ≤ deltaIGreedyStop prof) :
    ∑ x : α, (p.prob x - q.prob x) ^ 2 ≤ deltaStoppingUpper prof := by
  have hbrier : ∑ x : α, (p.prob x - q.prob x) ^ 2 ≤ deltaIGreedyStop prof :=
    oc04_t2_brier_le_kl_from_pinsker p q (deltaIGreedyStop prof) hpinsker
  have hup := (oc04_w4_unconditional_3col_stopping_logloss_transfer prof).2.2.2.2
  exact le_trans hbrier hup

/-- **Theorem 11 (`oc04_w4_stopping_tv_pinsker_downstream_transfer`)**:
Unified unconditional downstream transfer for EVERY `1`-Lipschitz-in-TV loss capped by `rMax ≥ 0`
(covering 0-1 error `rMax = 1 - 1/q`, size-`k` conformal miscoverage `rMax = 1 - k/q`,
and Chow abstention risk `rMax = c`): if `0 ≤ rGap ≤ rMax`, `rGap ≤ tv`, and Pinsker
`2 * tv^2 ≤ deltaIGreedyStop prof`, then
`rGap ≤ min rMax (Real.sqrt (deltaStoppingUpper prof / 2))`. -/
theorem oc04_w4_stopping_tv_pinsker_downstream_transfer
    (prof : StoppingArchiveTransferProfile) (rGap rMax tv : ℝ)
    (hr_nn : 0 ≤ rGap) (hr_cap : rGap ≤ rMax) (hr_lip : rGap ≤ tv)
    (hpinsker : 2 * tv ^ 2 ≤ deltaIGreedyStop prof) :
    rGap ≤ min rMax (Real.sqrt (deltaStoppingUpper prof / 2)) := by
  have hup := (oc04_w4_unconditional_3col_stopping_logloss_transfer prof).2.2.2.2
  have htv_sq : tv ^ 2 ≤ deltaStoppingUpper prof / 2 := by linarith
  have htv_nn : 0 ≤ tv := le_trans hr_nn hr_lip
  have htv_le : tv ≤ Real.sqrt (deltaStoppingUpper prof / 2) := by
    have hsqrt := Real.sqrt_le_sqrt htv_sq
    rwa [Real.sqrt_sq htv_nn] at hsqrt
  exact le_min hr_cap (le_trans hr_lip htv_le)

/-- **Theorem 12 (`oc04_w4_stopping_hard_margin_linear_transfer`)**:
Under a hard log-odds margin `lambda0 > 0` (`OC04-T4`, `deltaRBit ≤ (1/lambda0)*deltaIGreedyStop`),
the greedy-stopping bit-error gap upgrades unconditionally to linear transfer
`deltaRBit ≤ (1 / lambda0) * deltaStoppingUpper prof`. -/
theorem oc04_w4_stopping_hard_margin_linear_transfer
    (prof : StoppingArchiveTransferProfile) (lambda0 deltaRBit : ℝ)
    (hlam : 0 < lambda0) (hmargin : deltaRBit ≤ (1 / lambda0) * deltaIGreedyStop prof) :
    deltaRBit ≤ (1 / lambda0) * deltaStoppingUpper prof := by
  have hup := (oc04_w4_unconditional_3col_stopping_logloss_transfer prof).2.2.2.2
  have hinv_nn : 0 ≤ 1 / lambda0 := (div_pos zero_lt_one hlam).le
  exact le_trans hmargin (mul_le_mul_of_nonneg_left hup hinv_nn)

/-- **Theorem 13 (`oc04_w4_stopping_chow_conformal_cap_transfer`)**:
Coupling 3-column equal-cost stopping with Wave 3 Chow abstention
(`ConformalTopKRescue.chow_anomaly_le_cost`): for any cost `c ≥ 0`, greedy-vs-full Chow risk gap
obeys both `min c (sqrt (deltaStoppingUpper prof / 2))` AND, for **non-degraded** `(pi_g, pi*)`
with `rGreedy, rStar ∈ [0, c]`, the universal cap `|rGreedy - rStar| ≤ c` (`M-051` compliant). -/
theorem oc04_w4_stopping_chow_conformal_cap_transfer
    (prof : StoppingArchiveTransferProfile) (c rFull rGreedy rStar tv : ℝ)
    (hrf0 : 0 ≤ rFull) (hrg0 : 0 ≤ rGreedy) (hrgc : rGreedy ≤ c)
    (hrs0 : 0 ≤ rStar) (hrsc : rStar ≤ c)
    (hfg_nn : 0 ≤ rGreedy - rFull) (hfg_lip : rGreedy - rFull ≤ tv)
    (hpinsker : 2 * tv ^ 2 ≤ deltaIGreedyStop prof) :
    (rGreedy - rFull ≤ min c (Real.sqrt (deltaStoppingUpper prof / 2))) ∧
    (|rGreedy - rStar| ≤ c) := by
  have hcap : rGreedy - rFull ≤ c := by linarith
  have hfull_bound :=
    oc04_w4_stopping_tv_pinsker_downstream_transfer prof (rGreedy - rFull) c tv
      hfg_nn hcap hfg_lip hpinsker
  have hnondeg : |rGreedy - rStar| ≤ c :=
    chow_anomaly_le_cost hrg0 hrgc hrs0 hrsc
  exact ⟨hfull_bound, hnondeg⟩

end UnconditionalStoppingArchiveTransfer

/-! ## Section 4: Submodular `1 / e` Threshold `L_3*` Transfer & Constructive Non-Vacuity -/

section SubmodularThresholdTransfer

/-- Elementary zero-external-axiom proof that `2 < Real.exp 1` (`(3/2)^2 = 9/4 > 2`). -/
private lemma two_lt_exp_one_local : (2 : ℝ) < Real.exp 1 := by
  have hhalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]
    congr 1
    norm_num
  have hge : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    rw [hsq]
    nlinarith
  linarith

/-- Elementary zero-external-axiom proof that `Real.exp 1 < 3`:
from `1 - 1/6 = 5/6 ≤ exp(-1/6)` we get `exp(1/6) ≤ 6/5`, hence
`exp(1) = exp(1/6)^6 ≤ (6/5)^6 = 46656 / 15625 < 3`. -/
private lemma exp_one_lt_three : Real.exp 1 < 3 := by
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
  norm_num at hpow
  linarith

/-- **Theorem 14 (`oc04_w4_submodular_inv_e_threshold_transfer`)**:
Exact transfer of the `B4615` Eq. (10584) submodular `1 / e` threshold `L_3* = (2e + 3) / (2e - 3)`
into `OC04` 3-column archive stopping:
1. Strict threshold location `3 < (2e + 3) / (2e - 3)` (so the entire `B4620` contraction-peak
   interval `(1, 3]` lies strictly inside the `1 / e` submodular regime!);
2. Whenever `prof.slot3.lRat ≤ (2e + 3) / (2e - 3)`, the unconditional archive net-value gap obeys
   `prof.slot3.jStar - prof.slot3.jGreedy ≤ (1 / e) * (prof.iFull - prof.iArchive)`. -/
theorem oc04_w4_submodular_inv_e_threshold_transfer
    (prof : StoppingArchiveTransferProfile)
    (hL_le : prof.slot3.lRat ≤ (2 * Real.exp 1 + 3) / (2 * Real.exp 1 - 3)) :
    (3 : ℝ) < (2 * Real.exp 1 + 3) / (2 * Real.exp 1 - 3) ∧
    prof.slot3.jStar - prof.slot3.jGreedy ≤ (1 / Real.exp 1) * (prof.iFull - prof.iArchive) := by
  have he_gt2 : (2 : ℝ) < Real.exp 1 := two_lt_exp_one_local
  have he_lt3 : Real.exp 1 < 3 := exp_one_lt_three
  have hden : 0 < 2 * Real.exp 1 - 3 := by linarith
  have h3_lt_L3 : (3 : ℝ) < (2 * Real.exp 1 + 3) / (2 * Real.exp 1 - 3) := by
    rw [lt_div_iff₀ hden]
    linarith
  have hmain := b4615_inv_e_critical_row_ratio_equivalence prof.slot3.lRat prof.slot3.hlRat_gt1
  dsimp only at hmain
  have heq := hmain.1
  have hcoeff : (2 / 3 : ℝ) * rowRatioNu prof.slot3.lRat ≤ 1 / Real.exp 1 := heq.mpr hL_le
  have hbase := (oc04_w4_unconditional_3col_stopping_logloss_transfer prof).1.2
  have hfib_nn : 0 ≤ prof.iFull - prof.iArchive := by
    rw [← prof.hfiber_full]
    exact prof.slot3.hhFull_nn
  have hmul :
      (2 / 3 : ℝ) * rowRatioNu prof.slot3.lRat * (prof.iFull - prof.iArchive) ≤
        (1 / Real.exp 1) * (prof.iFull - prof.iArchive) :=
    mul_le_mul_of_nonneg_right hcoeff hfib_nn
  exact ⟨h3_lt_L3, le_trans hbase hmul⟩

/-- Constructive inhabitant of `StoppingArchiveTransferProfile` at the `B4620` contraction peak
`L = 3` with 1-bit archive (`bBits = 1`, `iFull = 2 ln 2`, `iArchive = ln 2`). -/
noncomputable def b4621CanonicalArchiveProfile : StoppingArchiveTransferProfile where
  slot3 := b4621CanonicalStopping3Col
  bBits := 1
  iFull := 2 * Real.log 2
  iArchive := Real.log 2
  hbBits_nn := by norm_num
  hiArchive_le := by
    have h1 : (1 : ℝ) * Real.log 2 = Real.log 2 := one_mul _
    linarith
  hfiber_full := by
    change Real.log 2 = 2 * Real.log 2 - Real.log 2
    ring
  hopt_le_full := by
    change (1 / 2 : ℝ) * Real.log 2 ≤ Real.log 2
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    linarith
  hgreedy_le_full := by
    change (0 : ℝ) ≤ Real.log 2
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- **Theorem 15 (`oc04_w4_b4621_canonical_stopping_profile_nonvacuous`)**:
Certifies constructive non-vacuity of `b4621CanonicalArchiveProfile` (`L = 3`, `bBits = 1`):
1. `L = 3 < L_3*`, yielding `J* - J_g = (1 / 3) ln 2 ≤ (1 / e) ln 2`;
2. Strict stopping-count offset gap `I* - I_g = (1 / 2) ln 2 > (1 / 3) ln 2 = J* - J_g`;
3. Exact residual MI `deltaIGreedyStop = ln 2` and `deltaStoppingUpper = (1 + 0) ln 2 = ln 2`
   (attaining exact tightness!). -/
theorem oc04_w4_b4621_canonical_stopping_profile_nonvacuous :
    b4621CanonicalArchiveProfile.slot3.lRat = 3 ∧
    b4621CanonicalArchiveProfile.slot3.lRat < (2 * Real.exp 1 + 3) / (2 * Real.exp 1 - 3) ∧
    b4621CanonicalArchiveProfile.slot3.jStar - b4621CanonicalArchiveProfile.slot3.jGreedy ≤
      (1 / Real.exp 1) * Real.log 2 ∧
    b4621CanonicalArchiveProfile.slot3.jStar - b4621CanonicalArchiveProfile.slot3.jGreedy <
      b4621CanonicalArchiveProfile.slot3.iStar - b4621CanonicalArchiveProfile.slot3.iGreedy ∧
    deltaIGreedyStop b4621CanonicalArchiveProfile = Real.log 2 ∧
    deltaStoppingUpper b4621CanonicalArchiveProfile = Real.log 2 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hL3 : b4621CanonicalArchiveProfile.slot3.lRat = 3 := rfl
  have he_gt2 : (2 : ℝ) < Real.exp 1 := two_lt_exp_one_local
  have hden : 0 < 2 * Real.exp 1 - 3 := by linarith
  have h3_lt : (3 : ℝ) < (2 * Real.exp 1 + 3) / (2 * Real.exp 1 - 3) := by
    rw [lt_div_iff₀ hden]
    linarith [exp_one_lt_three]
  have hL_lt : b4621CanonicalArchiveProfile.slot3.lRat <
      (2 * Real.exp 1 + 3) / (2 * Real.exp 1 - 3) := by
    rw [hL3]
    exact h3_lt
  have hsub := oc04_w4_submodular_inv_e_threshold_transfer b4621CanonicalArchiveProfile hL_lt.le
  have hsub_ln2 :
      b4621CanonicalArchiveProfile.slot3.jStar - b4621CanonicalArchiveProfile.slot3.jGreedy ≤
        (1 / Real.exp 1) * Real.log 2 := by
    have hfib : b4621CanonicalArchiveProfile.iFull - b4621CanonicalArchiveProfile.iArchive =
        Real.log 2 := by
      change 2 * Real.log 2 - Real.log 2 = Real.log 2
      ring
    rw [hfib] at hsub
    exact hsub.2
  have hoff_strict :
      b4621CanonicalArchiveProfile.slot3.jStar - b4621CanonicalArchiveProfile.slot3.jGreedy <
        b4621CanonicalArchiveProfile.slot3.iStar - b4621CanonicalArchiveProfile.slot3.iGreedy := by
    change (1 / 3 : ℝ) * Real.log 2 - 0 < (1 / 2 : ℝ) * Real.log 2 - 0
    linarith
  have hdg : deltaIGreedyStop b4621CanonicalArchiveProfile = Real.log 2 := by
    unfold deltaIGreedyStop
    change Real.log 2 - 0 = Real.log 2
    ring
  have hdu : deltaStoppingUpper b4621CanonicalArchiveProfile = Real.log 2 := by
    unfold deltaStoppingUpper deltaIOptStop rowRatioNu
    change (Real.log 2 - (1 / 2 : ℝ) * Real.log 2) +
      (2 / 3 : ℝ) * ((3 - 1) / (3 + 1)) * Real.log 2 +
      ((1 / 6 : ℝ) * Real.log 2) * max 0 (1 - 0) = Real.log 2
    have hnu3 : ((3 - 1 : ℝ) / (3 + 1)) = 1 / 2 := by norm_num
    have hmax : max (0 : ℝ) (1 - 0) = 1 := by
      rw [sub_zero]
      exact max_eq_right (by norm_num)
    rw [hnu3, hmax]
    ring
  exact ⟨hL3, hL_lt, hsub_ln2, hoff_strict, hdg, hdu⟩

end SubmodularThresholdTransfer

end EMFFUnified.StoppingTransferB4621
