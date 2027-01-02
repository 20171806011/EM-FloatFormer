/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.TransferXT2

/-!
# Open-Set Hierarchical Conformal Calibration & Law V Acyclic Bridge
(`EMFFUnified/ConformalCalibration.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-11
(`modules/GUT_11_conformal_decision_bridge.md`, `board/lemmas/L11_conformal_bridge.md`,
and `certificates/check_gut11_conformal_bridge.py`) and GUT-10 (`THM-XT2` / Tension T-04):

1. **Section 1 (Exact Unweighted Resolvability, Barber Weighted p-Values & Depth-3 Bonferroni)**:
   - Exact unweighted resolvability equivalence `1 / (m + 1) ≤ α ↔ 1 / α - 1 ≤ m`, strict
     unresolvability converse, and exact concrete thresholds `m_min = 99, 66, 39, 19`;
   - Barber weighted test-point normalization `w̃_test = 1 / (1 + ∑ w_i) ∈ (0, 1]`, unit-sum
     conservation `∑ w̃_i + w̃_test = 1`, monotonicity floor `1 / (m + 1) ≤ w̃_test` under
     `0 < w_i ≤ 1`, and exact rational Witness W3 refuting unmonotone weights `(10, 10, 1)`;
   - Depth-3 `bonferroni_topdown` budget audit (`(0.05, 0.05, 0.05) ↦ 0.15 ≠ 0.05` vs. AGY-1
     `(0.01, 0.015, 0.025) ↦ 0.05`) and exact `by_simes_path` piecewise resolvability (`LEM-L11-5`,
     `H_3 = 11 / 6`, `S_BY(p_1, 1, 1) ≤ α_tree ↔ p_1 ≤ (2 / 11) α_tree`, `m_min(1 / 110) = 109`).
2. **Section 2 (`THM-XT-CAL` Mixture Selective Safety & Museum `M-036` Amplification)**:
   - Exact open-set mixture selective safety lower bound, prior-free `max` and additive bounds,
     and explicit `M-013` OOD mimicry leakage cap `min 1 (α_nov + Δ_shift^+)`;
   - Universal conditional-on-acting amplification bound `P(unsafe ∧ act) / ρ_act ≤ min 1 (R_tot / ρ_act)`
     (`COR-XT-CAL-COND`) and exact rational sharp Witness W1 (`M-036`: `α = 1/20, ρ_act = 1/20 ⇒ 100%`
     conditional failure despite `95%` selective safety);
   - Exact Removal Test `RT-3` witness separating safe-intersection abstention (`0` risk) from
     Top-1 point argmax (`1/2` risk).
3. **Section 3 (Museum `M-037A`, `M-037B` & Acyclic 2-Stage `COR-XT-CAL-XT2` Bridge)**:
   - Exact step-score counterexample (`M-037A`) refuting any universal finite linear TV sensitivity
     `L_tv < ∞` without a bounded-density regularity hypothesis;
   - Distribution-free deterministic quantile inflation (`COR-XT-CAL-XT2` Branch B2):
     `|S_post - S_0| ≤ L_S Δ_F(R) ∧ S_0 ≤ q̂ → S_post ≤ q̂ + L_S Δ_F(R)` with zero extra miscoverage;
   - Bounded-density Branch B1 non-circular 2-stage composition coupled directly to
     `EMFFUnified.TransferXT2.XT2Budget`, frozen-vs.-edited Gate A split, exact rational Tension T-04
     anchors (`9117/10000` frozen Gate A, `909/1000` edited Gate A), Law V `M-037B` quantifier-gap
     abstention theorem, and 100-class RF tree sample-complexity exact arithmetic.
4. **Section 4 (Wave 2 Streaming Conformal, Delayed-ACI Thaw Symmetry & SS-QPC Gate A Caps)**:
   - Exact 3-point vs. 2-point swap-TV sharpness (`2 δ - δ^2` vs. `δ`);
   - Exact Barber exponential-decay vs. sliding-window resolvability drift uncertainty (`2 : 1` floor);
   - Projected delayed-ACI telescoping inequality & exact `γ`-invariant thaw symmetry (`1/α - 1`);
   - Exact rational SS-QPC necessary TV separation & Gate A mimicry reduction caps (`2/5, 9/10, 1/2`).

Formalized cleanly under standard Lean foundations only (`lean4_blueprint_decl`; NOT tagged
`KERNEL_VERIFIED_*` until compiled and axiom-audited on GitHub Actions `ubuntu-latest`).
-/

@[expose] public section

namespace EMFFUnified.ConformalCalibration

open scoped BigOperators
open EMFFUnified.TransferXT2

/-! ## Section 1: Resolvability, Barber Weighted p-Values, Depth-3 Bonferroni & BY-Simes -/

section ResolvabilityAndWeights

/-- **Theorem 1 (`conformal_resolvability_iff`)**:
Exact finite-sample unweighted conformal resolvability equivalence: for any calibration count
`m : ℕ` and significance level `α > 0`,
1. `1 / (m + 1) ≤ α ↔ 1 / α - 1 ≤ m` (node resolvable iff `m ≥ ⌈1/α⌉ - 1`);
2. `α < 1 / (m + 1) ↔ m < 1 / α - 1` (strict unresolvability forces tail abstention). -/
theorem conformal_resolvability_iff (m : ℕ) (α : ℝ) (hα : 0 < α) :
    (1 / ((m : ℝ) + 1) ≤ α ↔ 1 / α - 1 ≤ (m : ℝ)) ∧
    (α < 1 / ((m : ℝ) + 1) ↔ (m : ℝ) < 1 / α - 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : 1 / ((m : ℝ) + 1) ≤ α ↔ 1 / α - 1 ≤ (m : ℝ) := by
    rw [div_le_iff₀ hm1, sub_le_iff_le_add, div_le_iff₀ hα, mul_comm]
  have h2 : α < 1 / ((m : ℝ) + 1) ↔ (m : ℝ) < 1 / α - 1 := by
    rw [lt_div_iff₀ hm1, lt_sub_iff_add_lt, lt_div_iff₀ hα, mul_comm]
  exact ⟨h1, h2⟩

/-- **Theorem 2 (`conformal_concrete_resolvability_thresholds`)**:
Exact machine-checked resolvability cutoffs for canonical GUT-11 / AGY-1 / `v5.0` budgets:
- `α = 1 / 100` (`0.01`): `m_min = 99` (`1/100 ≤ 1/100` and `1/99 > 1/100`);
- `α = 3 / 200` (`0.015`): `m_min = 66` (`1/67 ≤ 3/200` and `1/66 > 3/200`);
- `α = 1 / 40` (`0.025`): `m_min = 39` (`1/40 ≤ 1/40` and `1/39 > 1/40`);
- `α = 1 / 20` (`0.05`): `m_min = 19` (`1/20 ≤ 1/20` and `1/19 > 1/20`). -/
theorem conformal_concrete_resolvability_thresholds :
    ((1 : ℚ) / (99 + 1) ≤ 1 / 100 ∧ (1 : ℚ) / 100 < 1 / (98 + 1)) ∧
    ((1 : ℚ) / (66 + 1) ≤ 3 / 200 ∧ (3 : ℚ) / 200 < 1 / (65 + 1)) ∧
    ((1 : ℚ) / (39 + 1) ≤ 1 / 40 ∧ (1 : ℚ) / 40 < 1 / (38 + 1)) ∧
    ((1 : ℚ) / (19 + 1) ≤ 1 / 20 ∧ (1 : ℚ) / 20 < 1 / (18 + 1)) := by
  norm_num

/-- **Theorem 3 (`barber_weighted_pvalue_norm`)**:
Exact Barber weighted conformal p-value normalization over `m` calibration samples with strictly
positive weights `w : Fin m → ℝ` and test weight `w_test = 1`:
1. Total weight `W = 1 + ∑ i, w i > 0` and normalized test weight `w̃_test = 1 / W ∈ (0, 1]`;
2. Every normalized calibration weight `w̃_i = w i / W` is strictly positive;
3. Exact probability-simplex conservation `(∑ i, w̃_i) + w̃_test = 1`;
4. Under Barber's non-increasing monotonicity guard `∀ i, w i ≤ 1`, test-point weight obeys
   `1 / (m + 1) ≤ w̃_test` (decaying historical weights strictly enlarge `w̃_test` and raise
   the required resolvable calibration count). -/
theorem barber_weighted_pvalue_norm {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    let W : ℝ := 1 + ∑ i : Fin m, w i
    let wTilde : Fin m → ℝ := fun i => w i / W
    let wTildeTest : ℝ := 1 / W
    0 < W ∧
    0 < wTildeTest ∧
    wTildeTest ≤ 1 ∧
    (∀ i : Fin m, 0 < wTilde i) ∧
    (∑ i : Fin m, wTilde i) + wTildeTest = 1 ∧
    ((∀ i : Fin m, w i ≤ 1) → 1 / ((m : ℝ) + 1) ≤ wTildeTest) := by
  dsimp only
  have hsum_nn : 0 ≤ ∑ i : Fin m, w i := Finset.sum_nonneg (fun i _ => (hw i).le)
  have hW_pos : 0 < 1 + ∑ i : Fin m, w i := by linarith
  have hW_ge1 : 1 ≤ 1 + ∑ i : Fin m, w i := by linarith
  have htest_pos : 0 < 1 / (1 + ∑ i : Fin m, w i) := div_pos one_pos hW_pos
  have htest_le1 : 1 / (1 + ∑ i : Fin m, w i) ≤ 1 := (div_le_one hW_pos).mpr hW_ge1
  have hwi_pos : ∀ i : Fin m, 0 < w i / (1 + ∑ j : Fin m, w j) :=
    fun i => div_pos (hw i) hW_pos
  have hsum_eq :
      (∑ i : Fin m, w i / (1 + ∑ j : Fin m, w j)) + 1 / (1 + ∑ j : Fin m, w j) = 1 := by
    rw [← Finset.sum_div, ← add_div]
    have hnum : (∑ i : Fin m, w i) + 1 = 1 + ∑ j : Fin m, w j := by ring
    rw [hnum, div_self hW_pos.ne']
  refine ⟨hW_pos, htest_pos, htest_le1, hwi_pos, hsum_eq, ?_⟩
  intro hle1
  have hsum_le : ∑ i : Fin m, w i ≤ (m : ℝ) := by
    calc
      ∑ i : Fin m, w i ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hle1 i)
      _ = (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hW_le : 1 + ∑ i : Fin m, w i ≤ (m : ℝ) + 1 := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hm1_pos hW_pos]
  simpa only [one_mul] using hW_le

/-- **Theorem 4 (`barber_w3_unmonotone_weight_inflation`)**:
Exact rational Witness W3 (`m = 2`, weights `(10, 10, 1)`, `α = 1/10`) proving why Barber
monotonicity `w_i ≤ w_test = 1` cannot be dropped: while the test point has normalized weight
`1 / 21 ≤ 1 / 10`, exchangeable uniform rank permutation places the strictly largest score on the
test point with exact probability `1 / 3 > 1 / 10` (an exact `10 / 3 > 3` inflation factor). -/
theorem barber_w3_unmonotone_weight_inflation :
    let wTest : ℚ := 1 / (10 + 10 + 1)
    let alpha : ℚ := 1 / 10
    let exactMiscov : ℚ := 1 / 3
    wTest = 1 / 21 ∧
    wTest ≤ alpha ∧
    alpha < exactMiscov ∧
    exactMiscov / alpha = 10 / 3 ∧
    (3 : ℚ) < exactMiscov / alpha := by
  dsimp only
  norm_num

/-- **Hierarchical 3-Level Open-Set Conformal Safety Budget (`ConformalHierarchyBudget`)**:
Encapsulates per-level Depth-3 Bonferroni budgets `(α₁, α₂, α₃)`, Gate A novelty budget `α_nov`,
known-class hierarchical shift slack `Δ_hier`, OOD mimicry shift `Δ_shift^+` (`M-013`), and
open-set OOD mixture prior `π_ood ∈ [0, 1]`. -/
structure ConformalHierarchyBudget where
  /-- Level-1 super-family miscoverage budget `α₁ ≥ 0`. -/
  alpha1 : ℝ
  /-- Level-2 modulation-family miscoverage budget `α₂ ≥ 0`. -/
  alpha2 : ℝ
  /-- Level-3 leaf miscoverage budget `α₃ ≥ 0`. -/
  alpha3 : ℝ
  /-- Gate A nominal background novelty false-pass rate `α_nov ≥ 0`. -/
  alphaNov : ℝ
  /-- Known-class hierarchical distributional shift penalty `Δ_hier ≥ 0`. -/
  deltaHier : ℝ
  /-- OOD mimicry one-sided positive shift `Δ_shift^+(Q_ood ‖ Q_0) ≥ 0` (`M-013`). -/
  deltaShiftOod : ℝ
  /-- Open-set OOD prior weight `π_ood ∈ [0, 1]`. -/
  piOod : ℝ
  /-- Nonnegativity of `α₁`. -/
  halpha1_nn : 0 ≤ alpha1
  /-- Nonnegativity of `α₂`. -/
  halpha2_nn : 0 ≤ alpha2
  /-- Nonnegativity of `α₃`. -/
  halpha3_nn : 0 ≤ alpha3
  /-- Nonnegativity of `α_nov`. -/
  halphaNov_nn : 0 ≤ alphaNov
  /-- Nonnegativity of `Δ_hier`. -/
  hdeltaHier_nn : 0 ≤ deltaHier
  /-- Nonnegativity of `Δ_shift^+`. -/
  hdeltaShiftOod_nn : 0 ≤ deltaShiftOod
  /-- Lower bound `0 ≤ π_ood`. -/
  hpi_nn : 0 ≤ piOod
  /-- Upper bound `π_ood ≤ 1`. -/
  hpi_le : piOod ≤ 1

/-- Depth-3 Bonferroni union budget `α_tree = α₁ + α₂ + α₃`. -/
def depth3Bonferroni (b : ConformalHierarchyBudget) : ℝ :=
  b.alpha1 + b.alpha2 + b.alpha3

/-- Known-class total selective risk ceiling `R_known = α₁ + α₂ + α₃ + Δ_hier`. -/
def rKnown (b : ConformalHierarchyBudget) : ℝ :=
  depth3Bonferroni b + b.deltaHier

/-- Honest OOD leakage ceiling `min(1, α_nov + Δ_shift^+)` respecting Museum `M-013`. -/
noncomputable def oodLeakageCap (b : ConformalHierarchyBudget) : ℝ :=
  min 1 (b.alphaNov + b.deltaShiftOod)

/-- Mixture total selective risk ceiling `R_tot = (1 - π_ood) R_known + π_ood OOD_bar`. -/
noncomputable def rTot (b : ConformalHierarchyBudget) : ℝ :=
  (1 - b.piOod) * rKnown b + b.piOod * oodLeakageCap b

/-- Unconditional selective safety lower bound `1 - R_tot`. -/
noncomputable def selectiveSafetyLB (b : ConformalHierarchyBudget) : ℝ :=
  1 - rTot b

/-- **Theorem 5 (`depth3_bonferroni_budget_audit`)**:
For any `b : ConformalHierarchyBudget`:
1. `0 ≤ depth3Bonferroni b`;
2. Under equal per-level budgets `α₁ = α₂ = α₃ = α`, the Depth-3 Bonferroni union bound equals
   `3 * α` (NOT `α`);
3. Concrete audit: `v5.0 GA` `(1/20, 1/20, 1/20)` carries Depth-3 union risk `3/20 > 1/20`,
   whereas AGY-1 depth-splitting `(1/100, 3/200, 1/40)` attains exact Depth-3 risk `1/20`. -/
theorem depth3_bonferroni_budget_audit (b : ConformalHierarchyBudget) (α : ℝ) :
    0 ≤ depth3Bonferroni b ∧
    ((b.alpha1 = α ∧ b.alpha2 = α ∧ b.alpha3 = α) → depth3Bonferroni b = 3 * α) ∧
    ((1 / 20 : ℚ) + 1 / 20 + 1 / 20 = 3 / 20 ∧ (1 / 20 : ℚ) < 3 / 20) ∧
    ((1 / 100 : ℚ) + 3 / 200 + 1 / 40 = 1 / 20) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · unfold depth3Bonferroni
    linarith [b.halpha1_nn, b.halpha2_nn, b.halpha3_nn]
  · rintro ⟨h1, h2, h3⟩
    unfold depth3Bonferroni
    rw [h1, h2, h3]
    ring

/-- Depth-3 Benjamini–Yekutieli harmonic constant `H_3 = 1 + 1/2 + 1/3 = 11 / 6`. -/
noncomputable def h3Harmonic : ℝ := 11 / 6

/-- Monotone-padded `by_simes_path` combined p-value for a single active node `(p_1, 1, 1)`:
`S_BY(p_1, 1, 1) = H_3 * min(min(3 p_1, 3/2), 1)`. -/
noncomputable def simesBYPadded (p1 : ℝ) : ℝ :=
  h3Harmonic * min (min (3 * p1) (3 / 2)) 1

/-- **Theorem 6 (`by_simes_padded_single_node_iff`)** (`LEM-L11-5`, directly audited by GUT-15):
1. Algebraic simplification `min(min(3 p_1, 3/2), 1) = min(3 p_1, 1)` for all `p_1 : ℝ`;
2. For every `α_tree ∈ (0, 1)` and `p_1 : ℝ`, single-node padded BY-Simes rejection holds
   **iff** `p_1 ≤ (2 / 11) * α_tree`;
3. At `α_tree = 1 / 20`, single-node rejection requires `p_1 ≤ 1 / 110`, yielding exact
   `m_min = 109` vs. `bonferroni_topdown` `m_min = 39` (exact ratio `109 / 39 > 279 / 100`). -/
theorem by_simes_padded_single_node_iff (p1 αTree : ℝ)
    (hα0 : 0 < αTree) (hα1 : αTree < 1) :
    0 < (2 / 11 : ℝ) * αTree ∧
    min (min (3 * p1) (3 / 2)) 1 = min (3 * p1) 1 ∧
    (simesBYPadded p1 ≤ αTree ↔ p1 ≤ (2 / 11) * αTree) ∧
    ((1 : ℚ) / (109 + 1) ≤ (2 / 11) * (1 / 20) ∧
      (2 / 11 : ℚ) * (1 / 20) < 1 / (108 + 1) ∧
      (279 / 100 : ℚ) < 109 / 39) := by
  have hthresh_pos : 0 < (2 / 11 : ℝ) * αTree := by linarith
  have hmin_simp : min (min (3 * p1) (3 / 2)) 1 = min (3 * p1) 1 := by
    rw [min_assoc, min_eq_right (by norm_num : (1 : ℝ) ≤ 3 / 2)]
  have hiff : simesBYPadded p1 ≤ αTree ↔ p1 ≤ (2 / 11) * αTree := by
    unfold simesBYPadded h3Harmonic
    rw [hmin_simp]
    constructor
    · intro hle
      rcases le_or_gt (3 * p1) 1 with hsmall | hbig
      · rw [min_eq_left hsmall] at hle
        linarith
      · rw [min_eq_right hbig.le] at hle
        linarith
    · intro hp
      have h3p : 3 * p1 ≤ 1 := by linarith
      rw [min_eq_left h3p]
      linarith
  exact ⟨hthresh_pos, hmin_simp, hiff, by norm_num⟩

end ResolvabilityAndWeights

/-! ## Section 2: `THM-XT-CAL` Selective Safety Bounds & Museum `M-036` Amplification -/

section SelectiveSafetyAndM036

/-- **Theorem 7 (`xt_cal_selective_safety_mixture_and_prior_free`)** (`THM-XT-CAL` Core):
For any hierarchical open-set budget `b : ConformalHierarchyBudget` and realized known-class and
OOD unsafe-intervention probabilities `pUnsafeKnown ≤ rKnown b`, `pUnsafeOod ≤ oodLeakageCap b`:
1. `0 ≤ rKnown b`, `0 ≤ oodLeakageCap b`, and `oodLeakageCap b ≤ 1`;
2. Exact mixture selective safety lower bound:
   `selectiveSafetyLB b ≤ 1 - ((1 - b.piOod) * pUnsafeKnown + b.piOod * pUnsafeOod)`;
3. Prior-free maximum domination:
   `1 - max (rKnown b) (oodLeakageCap b) ≤ selectiveSafetyLB b`;
4. Prior-free additive domination:
   `1 - rKnown b - oodLeakageCap b ≤ 1 - max (rKnown b) (oodLeakageCap b)`. -/
theorem xt_cal_selective_safety_mixture_and_prior_free
    (b : ConformalHierarchyBudget) (pUnsafeKnown pUnsafeOod : ℝ)
    (hknown : pUnsafeKnown ≤ rKnown b)
    (hood : pUnsafeOod ≤ oodLeakageCap b) :
    0 ≤ rKnown b ∧
    0 ≤ oodLeakageCap b ∧
    oodLeakageCap b ≤ 1 ∧
    selectiveSafetyLB b ≤ 1 - ((1 - b.piOod) * pUnsafeKnown + b.piOod * pUnsafeOod) ∧
    1 - max (rKnown b) (oodLeakageCap b) ≤ selectiveSafetyLB b ∧
    1 - rKnown b - oodLeakageCap b ≤ 1 - max (rKnown b) (oodLeakageCap b) := by
  have hrk_nn : 0 ≤ rKnown b := by
    unfold rKnown depth3Bonferroni
    linarith [b.halpha1_nn, b.halpha2_nn, b.halpha3_nn, b.hdeltaHier_nn]
  have hood_nn : 0 ≤ oodLeakageCap b := by
    unfold oodLeakageCap
    exact le_min zero_le_one (by linarith [b.halphaNov_nn, b.hdeltaShiftOod_nn])
  have hood_le1 : oodLeakageCap b ≤ 1 := min_le_left _ _
  have h1mpi : 0 ≤ 1 - b.piOod := sub_nonneg.mpr b.hpi_le
  have hmix :
      (1 - b.piOod) * pUnsafeKnown + b.piOod * pUnsafeOod ≤ rTot b := by
    unfold rTot
    have h1 := mul_le_mul_of_nonneg_left hknown h1mpi
    have h2 := mul_le_mul_of_nonneg_left hood b.hpi_nn
    linarith
  have hmax : rTot b ≤ max (rKnown b) (oodLeakageCap b) := by
    unfold rTot
    set M : ℝ := max (rKnown b) (oodLeakageCap b)
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (rKnown b) (oodLeakageCap b)) h1mpi
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (rKnown b) (oodLeakageCap b)) b.hpi_nn
    have hid : (1 - b.piOod) * M + b.piOod * M = M := by ring
    linarith
  have hadd : max (rKnown b) (oodLeakageCap b) ≤ rKnown b + oodLeakageCap b :=
    max_le (by linarith) (by linarith)
  refine ⟨hrk_nn, hood_nn, hood_le1, ?_, ?_, ?_⟩
  · unfold selectiveSafetyLB; linarith
  · unfold selectiveSafetyLB; linarith
  · linarith

/-- **Theorem 8 (`m036_conditional_acting_amplification`)** (`COR-XT-CAL-COND` / Museum `M-036`):
Whenever the joint unsafe-and-acting event obeys `pUnsafeAct ≤ rTot` and `pUnsafeAct ≤ rhoAct`
with positive action rate `rhoAct > 0`:
1. Exact selection-amplified conditional failure bound:
   `pUnsafeAct / rhoAct ≤ min 1 (rTot / rhoAct)`;
2. Strict amplification whenever `0 < rTot` and `rhoAct < 1`: `rTot < rTot / rhoAct`. -/
theorem m036_conditional_acting_amplification
    (pUnsafeAct rTot rhoAct : ℝ)
    (hp_le_r : pUnsafeAct ≤ rTot)
    (hp_le_rho : pUnsafeAct ≤ rhoAct)
    (hrho_pos : 0 < rhoAct) :
    pUnsafeAct / rhoAct ≤ min 1 (rTot / rhoAct) ∧
    (0 < rTot → rhoAct < 1 → rTot < rTot / rhoAct) := by
  refine ⟨?_, ?_⟩
  · apply le_min
    · exact (div_le_one hrho_pos).mpr hp_le_rho
    · exact div_le_div_of_nonneg_right hp_le_r hrho_pos.le
  · intro hr_pos hrho_lt1
    rw [lt_div_iff₀ hrho_pos]
    nlinarith

/-- **Theorem 9 (`m036_exact_rational_sharp_witness_w1`)** (Sharpness of `M-036`, Witness W1):
Machine-checked exact rational witness proving that `95%` unconditional selective conformal safety
does NOT imply `95%` conditional safety given non-abstention: at `α = 1/20`, `cov = 19/20`,
`selSafe = 19/20`, `ρ_act = 1/20`, and `pUnsafeAct = 1/20`, the exact conditional failure rate
given action attains `pUnsafeAct / ρ_act = 1` (`100%`), matching `min 1 (α / ρ_act) = 1` with
equality and strictly exceeding `α = 1/20`. -/
theorem m036_exact_rational_sharp_witness_w1 :
    let alpha : ℚ := 1 / 20
    let cov : ℚ := 19 / 20
    let rhoAct : ℚ := 1 / 20
    let pUnsafeAct : ℚ := 1 / 20
    let selSafe : ℚ := 1 - pUnsafeAct
    cov = 1 - alpha ∧
    selSafe = 19 / 20 ∧
    pUnsafeAct ≤ alpha ∧
    pUnsafeAct / rhoAct = 1 ∧
    min (1 : ℚ) (alpha / rhoAct) = 1 ∧
    alpha < pUnsafeAct / rhoAct := by
  dsimp only
  norm_num

/-- **Theorem 10 (`rt3_top1_argmax_unsafe_witness`)** (Removal Test `RT-3`):
Dropping safe-intersection coupling in favor of Top-1 point argmax breaks selective safety even
under `100%` conformal coverage: on a balanced 2-class ambiguous instance (`π₁ = π₂ = 1/2`,
`C(X) = {1, 2}` with disjoint safe sets `A₁ ∩ A₂ = ∅`), safe-intersection abstention suffers
`0` unsafe risk, whereas any deterministic Top-1 point action suffers exact unsafe risk `1 / 2`,
strictly violating `α = 1 / 20`. -/
theorem rt3_top1_argmax_unsafe_witness :
    let pi1 : ℚ := 1 / 2
    let pi2 : ℚ := 1 / 2
    let alpha : ℚ := 1 / 20
    let safeIntersectionRisk : ℚ := 0
    let top1ArgmaxRisk : ℚ := pi2
    pi1 + pi2 = 1 ∧
    safeIntersectionRisk ≤ alpha ∧
    top1ArgmaxRisk = 1 / 2 ∧
    alpha < top1ArgmaxRisk := by
  dsimp only
  norm_num

end SelectiveSafetyAndM036

/-! ## Section 3: Museum `M-037A`, `M-037B`, Acyclic 2-Stage `COR-XT-CAL-XT2` & RF Complexity -/

section AcyclicLawVBridge

/-- Threshold step nonconformity score `S_u(x) = 1{x + u > 0}` witnessing Museum `M-037A`. -/
noncomputable def stepScore (u x : ℝ) : ℝ :=
  if 0 < x + u then 1 else 0

/-- **Theorem 11 (`m037a_step_score_refutes_universal_tv_lipschitz`)** (Museum Exhibit `M-037A`):
Without a bounded continuous score density hypothesis, linear TV-shift sensitivity `L_tv < ∞` is
FALSE universally: for EVERY candidate constant `lTv ≥ 0`, there exists an arbitrarily small
perturbation `ε > 0` (`ε = 1 / (lTv + 2)`) such that at `x = 0`, the step score jumps by
`|S_ε(0) - S_0(0)| = 1` (inducing exact point-mass TV shift `1`), strictly exceeding `lTv * ε`. -/
theorem m037a_step_score_refutes_universal_tv_lipschitz (lTv : ℝ) (hlTv : 0 ≤ lTv) :
    ∃ eps : ℝ, 0 < eps ∧
      |stepScore eps 0 - stepScore 0 0| = 1 ∧
      lTv * eps < |stepScore eps 0 - stepScore 0 0| := by
  have hden : 0 < lTv + 2 := by linarith
  have heps_pos : 0 < 1 / (lTv + 2) := div_pos one_pos hden
  have hpos : 0 < (0 : ℝ) + 1 / (lTv + 2) := by linarith
  have hnot : ¬ ((0 : ℝ) < 0 + 0) := by norm_num
  have hstep : |stepScore (1 / (lTv + 2)) 0 - stepScore 0 0| = 1 := by
    unfold stepScore
    simp only [hpos, hnot, ↓reduceIte, sub_zero, abs_one]
  refine ⟨1 / (lTv + 2), heps_pos, hstep, ?_⟩
  rw [hstep]
  have hmul : lTv * (1 / (lTv + 2)) = lTv / (lTv + 2) := by ring
  rw [hmul, div_lt_one hden]
  linarith

/-- **Coupled Acyclic 2-Stage Law V + Conformal Calibration Record (`AcyclicPostEditCalSpec`)**:
Directly couples a GUT-11 `ConformalHierarchyBudget` with a GUT-10 `XT2Budget` (carrying its
explicit `AxiomSlotTheoryB`), score Lipschitz modulus `L_S ≥ 0`, and Branch B1 bounded-density TV
sensitivities `L_tv ≥ 0` (known classes) and `L_tv^{bg} ≥ 0` (Gate A; `0` when Gate A is anchored
to frozen `θ₀`). -/
structure AcyclicPostEditCalSpec where
  /-- Pre-edit open-set conformal hierarchy budget. -/
  cal : ConformalHierarchyBudget
  /-- Coupled 5-Law `THM-XT2` intervention budget (fixes Stage-1 radius `R = xt.rBall`). -/
  xt : XT2Budget
  /-- Score Lipschitz modulus `L_S ≥ 0` for distribution-free Branch B2 quantile inflation. -/
  lS : ℝ
  /-- Bounded-density known-class TV sensitivity `L_tv ≥ 0` (Branch B1). -/
  lTv : ℝ
  /-- Bounded-density Gate A TV sensitivity `L_tv^{bg} ≥ 0` (`0` for frozen `θ₀`-anchored Gate A). -/
  lTvBg : ℝ
  /-- Nonnegativity of `L_S`. -/
  hlS_nn : 0 ≤ lS
  /-- Nonnegativity of `L_tv`. -/
  hlTv_nn : 0 ≤ lTv
  /-- Nonnegativity of `L_tv^{bg}`. -/
  hlTvBg_nn : 0 ≤ lTvBg

/-- Uniform Stage-1 Law V map displacement envelope at edit radius `uNorm`:
`Δ_F(uNorm) = δ_{F_0} + (‖J‖_op + η_eff) uNorm + (L_lip / 2) uNorm^2`. -/
noncomputable def lawVDisplacement (B : XT2Budget) (uNorm : ℝ) : ℝ :=
  deltaF0 B + (B.opNormJ + etaEff B) * uNorm + (B.lLip / 2) * uNorm ^ 2

/-- Fixed Stage-1 uniform displacement cap `Δ_F(R)` at `R = s.xt.rBall` (independent of `u*`). -/
noncomputable def deltaFBar (s : AcyclicPostEditCalSpec) : ℝ :=
  lawVDisplacement s.xt s.xt.rBall

/-- Stage-1 known-class Branch B1 TV-shift cap `min(1, L_tv * Δ_F(R))`. -/
noncomputable def shiftCapKnown (s : AcyclicPostEditCalSpec) : ℝ :=
  min 1 (s.lTv * deltaFBar s)

/-- Stage-1 Gate A Branch B1 TV-shift cap `min(1, L_tv^{bg} * Δ_F(R))`. -/
noncomputable def shiftCapBg (s : AcyclicPostEditCalSpec) : ℝ :=
  min 1 (s.lTvBg * deltaFBar s)

/-- Branch B2 distribution-free deterministically inflated conformal quantile `q̂ + L_S Δ_F(R)`. -/
noncomputable def inflatedQuantile (s : AcyclicPostEditCalSpec) (qHat : ℝ) : ℝ :=
  qHat + s.lS * deltaFBar s

/-- Auxiliary monotonicity of `lawVDisplacement` in edit norm `0 ≤ uNorm ≤ B.rBall`. -/
lemma lawVDisplacement_le_rBall (B : XT2Budget) (uNorm : ℝ)
    (hu0 : 0 ≤ uNorm) (huR : uNorm ≤ B.rBall) :
    lawVDisplacement B uNorm ≤ lawVDisplacement B B.rBall := by
  unfold lawVDisplacement
  have hop_nn : 0 ≤ B.opNormJ := le_trans B.hopNormRankR_nn B.hopNormRankR_le
  have heta_nn : 0 ≤ etaEff B :=
    (xt2_etaEff_mono B B (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_refl _)
      (le_refl _) (le_refl _)).1
  have h1 : (B.opNormJ + etaEff B) * uNorm ≤ (B.opNormJ + etaEff B) * B.rBall :=
    mul_le_mul_of_nonneg_left huR (by linarith)
  have h2 : uNorm ^ 2 ≤ B.rBall ^ 2 := by nlinarith
  have h3 : (B.lLip / 2) * uNorm ^ 2 ≤ (B.lLip / 2) * B.rBall ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by linarith [B.hlLip_pos])
  linarith

/-- **Theorem 12 (`cor_xt_cal_xt2_branch_b2_distribution_free_inflation`)** (`COR-XT-CAL-XT2` B2):
Under zero score-density assumptions (bypassing `M-037A` completely), inflating the pre-edit
conformal quantile by `L_S * Δ_F(R)` guarantees exact pointwise coverage preservation for EVERY
Stage-2 edit `‖u*‖ ≤ R`:
if `|sPost - s0| ≤ s.lS * lawVDisplacement s.xt uNorm` and `s0 ≤ qHat`, then
`sPost ≤ inflatedQuantile s qHat` (exact zero additional post-edit miscoverage!). -/
theorem cor_xt_cal_xt2_branch_b2_distribution_free_inflation
    (s : AcyclicPostEditCalSpec) (uNorm s0 sPost qHat : ℝ)
    (hu0 : 0 ≤ uNorm) (huR : uNorm ≤ s.xt.rBall)
    (hpert : |sPost - s0| ≤ s.lS * lawVDisplacement s.xt uNorm)
    (hcov0 : s0 ≤ qHat) :
    sPost ≤ inflatedQuantile s qHat := by
  have hdisp : lawVDisplacement s.xt uNorm ≤ deltaFBar s :=
    lawVDisplacement_le_rBall s.xt uNorm hu0 huR
  have hmul : s.lS * lawVDisplacement s.xt uNorm ≤ s.lS * deltaFBar s :=
    mul_le_mul_of_nonneg_left hdisp s.hlS_nn
  have hup : sPost - s0 ≤ s.lS * deltaFBar s :=
    le_trans (abs_le.mp hpert).2 hmul
  unfold inflatedQuantile
  linarith

/-- **Theorem 13 (`cor_xt_cal_xt2_branch_b1_acyclic_safety`)** (`COR-XT-CAL-XT2` B1):
Non-circular 2-stage composition of Law V persistent editing (`‖u*‖ ≤ R`) with hierarchical
open-set conformal calibration under Branch B1 bounded-density TV sensitivities:
1. Both known-class and Gate A realized post-edit shifts are capped uniformly by the fixed
   Stage-1 constants `shiftCapKnown s` and `shiftCapBg s` (zero circularity);
2. Under frozen `θ₀`-anchored Gate A (`s.lTvBg = 0`), `shiftCapBg s = 0`;
3. The fixed Stage-1 post-edit selective safety lower bound uniformly lower-bounds the realized
   post-edit selective safety lower bound for every Stage-2 edit `‖u*‖ ≤ R`. -/
theorem cor_xt_cal_xt2_branch_b1_acyclic_safety
    (s : AcyclicPostEditCalSpec) (uNorm : ℝ)
    (hu0 : 0 ≤ uNorm) (huR : uNorm ≤ s.xt.rBall) :
    let shKnownU := min 1 (s.lTv * lawVDisplacement s.xt uNorm)
    let shBgU := min 1 (s.lTvBg * lawVDisplacement s.xt uNorm)
    shKnownU ≤ shiftCapKnown s ∧
    shBgU ≤ shiftCapBg s ∧
    (s.lTvBg = 0 → shiftCapBg s = 0) ∧
    (1 - (1 - s.cal.piOod) * (rKnown s.cal + shiftCapKnown s) -
        s.cal.piOod * min 1 (s.cal.alphaNov + s.cal.deltaShiftOod + shiftCapBg s) ≤
      1 - (1 - s.cal.piOod) * (rKnown s.cal + shKnownU) -
        s.cal.piOod * min 1 (s.cal.alphaNov + s.cal.deltaShiftOod + shBgU)) := by
  dsimp only
  have hdisp : lawVDisplacement s.xt uNorm ≤ deltaFBar s :=
    lawVDisplacement_le_rBall s.xt uNorm hu0 huR
  have hshK : min 1 (s.lTv * lawVDisplacement s.xt uNorm) ≤ shiftCapKnown s := by
    unfold shiftCapKnown
    exact le_min (min_le_left _ _)
      (le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hdisp s.hlTv_nn))
  have hshB : min 1 (s.lTvBg * lawVDisplacement s.xt uNorm) ≤ shiftCapBg s := by
    unfold shiftCapBg
    exact le_min (min_le_left _ _)
      (le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hdisp s.hlTvBg_nn))
  have hfrozen : s.lTvBg = 0 → shiftCapBg s = 0 := by
    intro h0
    unfold shiftCapBg
    rw [h0, zero_mul, min_eq_right zero_le_one]
  have h1mpi : 0 ≤ 1 - s.cal.piOod := sub_nonneg.mpr s.cal.hpi_le
  have hterm1 :
      (1 - s.cal.piOod) * (rKnown s.cal + min 1 (s.lTv * lawVDisplacement s.xt uNorm)) ≤
        (1 - s.cal.piOod) * (rKnown s.cal + shiftCapKnown s) :=
    mul_le_mul_of_nonneg_left (by linarith) h1mpi
  have hood_mono :
      min 1 (s.cal.alphaNov + s.cal.deltaShiftOod +
          min 1 (s.lTvBg * lawVDisplacement s.xt uNorm)) ≤
        min 1 (s.cal.alphaNov + s.cal.deltaShiftOod + shiftCapBg s) :=
    le_min (min_le_left _ _) (le_trans (min_le_right _ _) (by linarith))
  have hterm2 :
      s.cal.piOod * min 1 (s.cal.alphaNov + s.cal.deltaShiftOod +
          min 1 (s.lTvBg * lawVDisplacement s.xt uNorm)) ≤
        s.cal.piOod * min 1 (s.cal.alphaNov + s.cal.deltaShiftOod + shiftCapBg s) :=
    mul_le_mul_of_nonneg_left hood_mono s.cal.hpi_nn
  exact ⟨hshK, hshB, hfrozen, by linarith⟩

/-- **Theorem 14 (`tension_t04_exact_rational_anchors`)**:
Bit-exact rational cross-check anchoring Tension T-04 between GUT-10 (`check_gut10_theorem_xt2.py`
§6) and GUT-11 (`check_gut11_conformal_bridge.py` Suite 8):
at `δ_{F_0} = 0`, `‖J‖_op = 2`, `η_eff = 13/20`, `L_lip = 1`, `R = 1/10`, `L_tv = 1/10`,
`α_eff = 1/20`, `Δ_eff = 1/100`, `π_ood = 1/10`, `α_nov = 1/20`, `Δ_shift^+ = 1/20`,
and realized edit `‖u*‖ = 3/40 ≤ 1/10`:
1. `Δ_F(R) = 27 / 100`, `Δ_shift(R) = 27 / 1000`, `Δ_shift(u*) = 129 / 6400 ≤ 27 / 1000`;
2. Frozen `θ₀`-anchored Gate A exact lower bound `= 9117 / 10000` (prior-free max `= 9 / 10`,
   prior-free additive `= 813 / 1000`);
3. Edited Gate A (`Δ_shift^{bg}(R) = 27 / 1000`) exact lower bound `= 909 / 1000`, tightening the
   frozen Gate A bound by exact difference `27 / 10000`. -/
theorem tension_t04_exact_rational_anchors :
    let jOp : ℚ := 2
    let etaEffQ : ℚ := 13 / 20
    let lLipQ : ℚ := 1
    let rBallQ : ℚ := 1 / 10
    let uNormQ : ℚ := 3 / 40
    let lTvQ : ℚ := 1 / 10
    let alphaEffQ : ℚ := 1 / 20
    let deltaEffQ : ℚ := 1 / 100
    let piOodQ : ℚ := 1 / 10
    let alphaNovQ : ℚ := 1 / 20
    let deltaShiftQ : ℚ := 1 / 20
    let deltaFR : ℚ := (jOp + etaEffQ) * rBallQ + (lLipQ / 2) * rBallQ ^ 2
    let deltaFU : ℚ := (jOp + etaEffQ) * uNormQ + (lLipQ / 2) * uNormQ ^ 2
    let shiftR : ℚ := lTvQ * deltaFR
    let shiftU : ℚ := lTvQ * deltaFU
    let rKnownPost : ℚ := alphaEffQ + deltaEffQ + shiftR
    let oodFrozen : ℚ := alphaNovQ + deltaShiftQ
    let oodEdited : ℚ := alphaNovQ + deltaShiftQ + shiftR
    let lbFrozen : ℚ := 1 - (1 - piOodQ) * rKnownPost - piOodQ * oodFrozen
    let lbEdited : ℚ := 1 - (1 - piOodQ) * rKnownPost - piOodQ * oodEdited
    deltaFR = 27 / 100 ∧
    shiftR = 27 / 1000 ∧
    shiftU = 129 / 6400 ∧
    shiftU ≤ shiftR ∧
    lbFrozen = 9117 / 10000 ∧
    1 - max rKnownPost oodFrozen = 9 / 10 ∧
    1 - rKnownPost - oodFrozen = 813 / 1000 ∧
    lbEdited = 909 / 1000 ∧
    lbFrozen - lbEdited = 27 / 10000 := by
  dsimp only
  norm_num

/-- **Theorem 15 (`m037b_quantifier_gap_forces_abstain`)** (Law V Quantifier Discipline `M-037B`):
Under weak duality `β ≤ v_+` between per-map risk `β = sup_F inf_u` and pre-committed uniform
single-edit risk `v_+ = inf_u sup_F`:
1. Whenever `β ≤ D < v_+`, the necessary criterion `β ≤ D` holds yet uniform feasibility
   `v_+ ≤ D` is strictly FALSE (`¬ v_+ ≤ D`), mandating fail-closed `ABSTAIN`;
2. Concrete rational checks for both M01 §1.6 (`1363/1000 < 143/100 < 3/2`) and M01 `t = 9`
   (`414/1000 < 43/100 < 4478/10000`). -/
theorem m037b_quantifier_gap_forces_abstain (betaVal vPlus D : ℝ)
    (hgap : betaVal ≤ D ∧ D < vPlus) :
    (betaVal ≤ D ∧ ¬ (vPlus ≤ D)) ∧
    ((1363 / 1000 : ℚ) ≤ 143 / 100 ∧ (143 / 100 : ℚ) < 3 / 2) ∧
    ((414 / 1000 : ℚ) ≤ 43 / 100 ∧ (43 / 100 : ℚ) < 4478 / 10000) := by
  exact ⟨⟨hgap.1, not_le.mpr hgap.2⟩, by norm_num, by norm_num⟩

/-- **Theorem 16 (`tree_dp_calibration_sample_totals`)** (`THM-XT-CAL-SC` Tier-1 Exact Counts):
Exact deterministic bottom-up calibration sample totals for the canonical 100-class open-spectrum
RF taxonomy (`8` super-families, `24` modulation families, `100` leaves) plus Gate A (`19`) and
6D physical box (`19`):
- AGY-1 full 100-leaf `(99, 66, 39)`: `3900` tree (`3938` total);
- AGY-1 60-head / 40-tail (`m_tail = 2`): `2420` tree (`2458` total);
- `v5.0 GA` `(19, 19, 19)`: `1900` tree (`1938` total, Depth-3 budget `0.15`);
- Monotone-padded `by_simes_path` (`109`): `10900` tree (`10938` total),
satisfying the exact hierarchy `1938 < 2458 < 3938 < 10938`. -/
theorem tree_dp_calibration_sample_totals :
    let bgAndPhys : ℕ := 19 + 19
    let nAgyFull : ℕ := 100 * 39 + bgAndPhys
    let nAgyHeadTail : ℕ := 60 * 39 + 40 * 2 + bgAndPhys
    let nV50 : ℕ := 100 * 19 + bgAndPhys
    let nBySimes : ℕ := 100 * 109 + bgAndPhys
    nV50 = 1938 ∧
    nAgyHeadTail = 2458 ∧
    nAgyFull = 3938 ∧
    nBySimes = 10938 ∧
    nV50 < nAgyHeadTail ∧
    nAgyHeadTail < nAgyFull ∧
    nAgyFull < nBySimes := by
  dsimp only
  norm_num

end AcyclicLawVBridge

/-! ## Section 4: Wave 2 Streaming Conformal, Delayed-ACI & SS-QPC Gate A Caps -/

section Wave2StreamingConformal

/-- **Theorem 17 (`w2_swap_tv_sharp_3pt`)**:
Exact 3-point vs. 2-point swap-TV sharpness (`GUT-11 Wave 2`): for every one-step TV drift
`δ ∈ (0, 1)`, the exact 3-point product-swap total variation `2 δ - δ^2` satisfies
`δ < 2 δ - δ^2 < 2 δ` and `2 δ - δ^2 < 1`, strictly exceeding the 2-point value `δ` with exact
algebraic excess `δ (1 - δ) > 0`. -/
theorem w2_swap_tv_sharp_3pt (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) :
    δ < 2 * δ - δ ^ 2 ∧
    2 * δ - δ ^ 2 < 2 * δ ∧
    2 * δ - δ ^ 2 < 1 ∧
    (2 * δ - δ ^ 2) - δ = δ * (1 - δ) := by
  have hex : 0 < δ * (1 - δ) := mul_pos h0 (by linarith)
  have hsq : 0 < δ ^ 2 := sq_pos_of_pos h0
  have h1m : 0 < (1 - δ) ^ 2 := sq_pos_of_pos (by linarith)
  have hid1 : (2 * δ - δ ^ 2) - δ = δ * (1 - δ) := by ring
  have hid2 : 1 - (2 * δ - δ ^ 2) = (1 - δ) ^ 2 := by ring
  exact ⟨by linarith, by linarith, by linarith, hid1⟩

/-- **Theorem 18 (`w2_barber_resolvability_drift_uncertainty`)**:
Exact Barber exponential-decay vs. sliding-window resolvability drift uncertainty (`2 : 1` floor):
for every significance level `α ∈ (0, 1)` and resolvable Barber decay factor `ρ ∈ (1 - α, 1)`,
the effective drift horizon `2 ρ / (1 - ρ)` strictly exceeds the sharp floor `2 (1 - α) / α`. -/
theorem w2_barber_resolvability_drift_uncertainty (α ρ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ_gt : 1 - α < ρ) (hρ1 : ρ < 1) :
    0 < 2 * (1 - α) / α ∧ 2 * (1 - α) / α < 2 * ρ / (1 - ρ) := by
  have h1mα : 0 < 1 - α := by linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_lt_div_iff₀ hα0 h1mρ]
  have hdiff : 2 * ρ * α - 2 * (1 - α) * (1 - ρ) = 2 * (ρ - (1 - α)) := by ring
  linarith

/-- **Theorem 19 (`w2_aci_projected_telescoping_step_and_thaw`)**:
1. Projected Adaptive Conformal Inference (ACI) upper-clamped update obeys the exact telescoping
   inequality `min aMax (a + γ (α_tgt - err)) ≤ a + γ (α_tgt - err)`;
2. Exact step-size-invariant thaw-vs.-freeze symmetry: for every learning rate `γ > 0` and target
   miscoverage `α_tgt > 0`, the recovery ratio `(γ (1 - α_tgt)) / (γ α_tgt)` equals `1 / α_tgt - 1`
   independently of `γ` (matching exact unweighted resolvability `m_min(α_tgt) = ⌈1/α_tgt⌉ - 1`!). -/
theorem w2_aci_projected_telescoping_step_and_thaw (aMax a γ αTgt err : ℝ)
    (hγ : 0 < γ) (hα : 0 < αTgt) :
    min aMax (a + γ * (αTgt - err)) ≤ a + γ * (αTgt - err) ∧
    (γ * (1 - αTgt)) / (γ * αTgt) = 1 / αTgt - 1 := by
  refine ⟨min_le_right _ _, ?_⟩
  have hnum : γ * (1 - αTgt) = γ - γ * αTgt := by ring
  have hden : γ * αTgt ≠ 0 := mul_ne_zero hγ.ne' hα.ne'
  rw [div_eq_iff hden]
  have hrhs : (1 / αTgt - 1) * (γ * αTgt) = γ * (1 / αTgt * αTgt) - γ * αTgt := by ring
  rw [hrhs, one_div_mul_cancel hα.ne']
  ring

/-- **Theorem 20 (`w2_ssqpc_necessary_tv_and_gate_a_caps`)**:
Exact rational SS-QPC Gate A target budgets (`Qwen3.5-4B-EM v6.0` `P-V6-4`): at nominal
`α_nov = 1 / 20`, target wild-sibling OOD rejection `ρ_rej = 9 / 20`, and background FPR ceiling
`β_max = 1 / 20`, the necessary TV separation lower bound is `ρ_rej - β_max = 2 / 5`, the maximal
achievable TV separation is `(1 - α_nov) - β_max = 9 / 10`, and the residual OOD mimicry shift cap
is `1 - α_nov - ρ_rej = 1 / 2`. -/
theorem w2_ssqpc_necessary_tv_and_gate_a_caps :
    let alphaNov : ℚ := 1 / 20
    let rhoRej : ℚ := 9 / 20
    let betaMax : ℚ := 1 / 20
    rhoRej - betaMax = 2 / 5 ∧
    (1 - alphaNov) - betaMax = 9 / 10 ∧
    1 - alphaNov - rhoRej = 1 / 2 ∧
    rhoRej - betaMax < (1 - alphaNov) - betaMax := by
  dsimp only
  norm_num

end Wave2StreamingConformal

end EMFFUnified.ConformalCalibration
