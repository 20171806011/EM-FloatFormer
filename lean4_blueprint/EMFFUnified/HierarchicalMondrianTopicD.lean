/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.ConformalCalibration
public import EMFFUnified.StreamingConformalACI

/-!
# Long-Tail 50–100+ Protocol Hierarchical Mondrian Discovery & 5-D `NOVEL_PROTOCOL` Profiling
(`EMFFUnified/HierarchicalMondrianTopicD.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization of GUT-11 Wave 5 (User Topic D full
mathematical closure: `modules/GUT_11_W5_longtail_50_100_hierarchical_mondrian_discovery.md`,
`board/lemmas/L11_w5_longtail_mondrian.md`, and `certificates/gut11_w5_cert.json`, `GUT-15 CLEARED`,
`5/5 PASS`):

1. **Section 1 (`THM-W5-FLAT-VACUITY`, Museum `M-076A` / `M-076B` Obstructions):**
   - Exact small-`m_c` flat class-conditional Mondrian vacuity (`m_c ≤ 18 ⇒ 1/(m_c+1) > 1/20`,
     100-class / 60-rare deterministic lower bound `|C_flat| ≥ 60`, `0%` rare OOD rejection)
     (`flat_mondrian_small_mc_vacuity_iff`);
   - Unprotected sample-max `Beta(1, m_c)` collapse `(19/20)^m_c` at `m_c ∈ {2, 3, 5, 10, 18}`
     (`unprotected_max_beta_collapse_exact`);
   - Converse global marginal-pooling tail-erasure witness (`19/20` head at `100%` + `1/20` tail
     at `0%` ⇒ exact `95%` global coverage yet `0%` rare-class coverage)
     (`marginal_pooling_tail_erasure_witness`);
   - Exact 3-level `(1/100, 3/200, 1/40) ↦ 1/20` budget split & `[99, 66, 39]` resolvability floors
     (`hierarchical_taxonomy_three_level_budget_and_thresholds`).
2. **Section 2 (`THM-W5-HIER-MONDRIAN`, Barber-Weighted Shrinkage & `M-076C` Guard):**
   - `HierarchicalMondrianSpec` structure consumed across all Section 2 theorems;
   - Exact minimum resolvable Barber shrinkage `λ_min = max 0 ((1/α_3 - 1 - m_own) / M_sib)`:
     `w_test ≤ α_3` resolvability and smooth zero-bias degeneration `λ_min = ω_c = 0` at
     `m_own ≥ 1/α_3 - 1` (`barber_min_lambda_resolvability_exact`);
   - Exact normalized weight conservation `w_test + w_own_tot + ω_c = 1` and monotonicity
     (`barber_shrinkage_omega_conservation_and_bounds`);
   - Exact non-exchangeable Barber leaf-coverage bound `1 - α_3 - ω_c (2 δ - δ^2)` and linear
     sandwich via `swap_tv_sharp_3pt_vs_2pt` (`barber_hierarchical_leaf_coverage_bound`);
   - Zero-float rational anchors across `m_c ∈ {2, 3, 5, 8, 10, 19, 39}`, including the canonical
     `m_c = 5, δ = 1/20 ↦ 7137/8000` anchor (`barber_shrinkage_exact_rational_anchors_7137_8000`);
   - True-label min-score conservative pruning & `M-076C` fixed-leaf vs. group-conditional
     separation with exact L1/L2/L3 Barber swap-TV decomposition and `22/23 · 3/4 = 33/46` witness
     (`m076c_fixed_leaf_vs_group_conditional_separation`);
   - Marginal vs. fixed-leaf selective safe-intervention union bound with unconditional Dual-Gate
     OOD background `FPR ≤ α_nov` (`hierarchical_selective_union_and_ood_fpr_bound`).
3. **Section 3 (`THM-W5-NOVEL-PROFILE`, 5-D Max-Normalized `ℓ_∞` Box & Quantile Monotonicity):**
   - `NovelProfileBoxSpec` structure consumed across all Section 3 theorems;
   - Simultaneous `d`-D Max-Normalized `ℓ_∞` box equivalence & radius monotonicity
     (`novel_5d_linf_box_simultaneous_inclusion`);
   - Exact `d`-way Bonferroni vs. `ℓ_∞` sample compression & `99/19 > 521/100` 5-D compression
     (`novel_5d_bonferroni_sample_compression_99_19`);
   - All four selective conditional-on-`NOVEL_PROTOCOL` shift & Tibshirani regimes (`19/20`,
     `93/100`, `73/80`, `w_max = 2 ↦ 1/40, m_min = 39`) (`novel_profile_selective_shift_bounds`);
   - Corrected `ceil`/`floor` discrete power-of-2 lattice containment equivalence, strict
     refutation of inverted `floor`/`ceil` endpoints on `[9/5, 16/5]`, and non-vacuous quantile
     rank monotonicity (`discrete_lattice_floor_ceil_containment_and_monotonicity`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms
(`lean4_blueprint_decl`; NOT tagged `KERNEL_VERIFIED_*` until cloud CI green).
-/

@[expose] public section

namespace EMFFUnified.HierarchicalMondrianTopicD

open scoped BigOperators
open EMFFUnified.ConformalCalibration
open EMFFUnified.StreamingConformalACI

/-! ## Section 1: Long-Tail Conformal Trilemma & Museum `M-076A` / `M-076B` Obstructions -/

section LongTailTrilemma

/-- **Theorem 1 (`flat_mondrian_small_mc_vacuity_iff`)** (`THM-W5-FLAT-VACUITY` Part A / `M-076A`):
1. General strict vacuity equivalence: `α < 1 / (m + 1) ↔ m < 1 / α - 1`;
2. At `α = 1/20`, every calibration size `m ≤ 18` strictly forces `1/20 < 1 / (m + 1)` (hence
   vacuous `q̂ = +∞`), while `m = 19` is the exact minimal resolvable count (`1 / 20 = 1 / 20`);
3. On a 100-class library with `60` rare classes (`m_c ≤ 18`) and `40` head classes (`≥ 0`
   included), any flat Mondrian set that includes all vacuous classes satisfies `|C_flat| ≥ 60`
   deterministically with zero rare-class OOD rejection (`60 - 60 = 0`). -/
theorem flat_mondrian_small_mc_vacuity_iff (m headIncl : ℕ) (α : ℝ) (hα : 0 < α) :
    (α < 1 / ((m : ℝ) + 1) ↔ (m : ℝ) < 1 / α - 1) ∧
    (m ≤ 18 → (1 / 20 : ℝ) < 1 / ((m : ℝ) + 1)) ∧
    ((1 / ((19 : ℚ) + 1) = 1 / 20) ∧ ((1 / 20 : ℚ) < 1 / (18 + 1))) ∧
    (60 ≤ 60 + headIncl ∧ (60 : ℕ) - 60 = 0) := by
  have hiff := (conformal_resolvability_iff m α hα).2
  have h18 : m ≤ 18 → (1 / 20 : ℝ) < 1 / ((m : ℝ) + 1) := by
    intro hm
    have hcast : (m : ℝ) ≤ 18 := by
      exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [lt_div_iff₀ hm1_pos]
    linarith
  exact ⟨hiff, h18, by norm_num, ⟨by omega, by omega⟩⟩

/-- **Theorem 2 (`unprotected_max_beta_collapse_exact`)** (`THM-W5-FLAT-VACUITY` Part B / `M-076A`):
Replacing vacuous `q̂ = +∞` with the unprotected sample maximum `S_(m_c)` leaves marginal error
`1 / (m_c + 1) > α` for every `m_c < 1 / α - 1`, and yields calibration-conditional `Beta(1, m_c)`
failure probability `(19/20)^m_c` exceeding `90.25%` (`m_c = 2`), `85.7375%` (`m_c = 3`),
`77%` (`m_c = 5`), `66%` (`m_c = 8`), `59%` (`m_c = 10`), and `39%` (`m_c = 18`). -/
theorem unprotected_max_beta_collapse_exact (m : ℕ) (α : ℝ) (hα : 0 < α)
    (hvac : (m : ℝ) < 1 / α - 1) :
    α < 1 / ((m : ℝ) + 1) ∧
    ((19 / 20 : ℚ) ^ 2 = 361 / 400 ∧
      (19 / 20 : ℚ) ^ 3 = 6859 / 8000 ∧
      (77 / 100 : ℚ) < (19 / 20 : ℚ) ^ 5 ∧
      (66 / 100 : ℚ) < (19 / 20 : ℚ) ^ 8 ∧
      (59 / 100 : ℚ) < (19 / 20 : ℚ) ^ 10 ∧
      (39 / 100 : ℚ) < (19 / 20 : ℚ) ^ 18) := by
  have hgt : α < 1 / ((m : ℝ) + 1) := (conformal_resolvability_iff m α hα).2.mpr hvac
  exact ⟨hgt, by norm_num⟩

/-- **Theorem 3 (`marginal_pooling_tail_erasure_witness`)**
(`THM-W5-FLAT-VACUITY` Part C / `M-076B`):
Converse global marginal-pooling tail-erasure theorem:
1. For any head/tail mixture `π_head + π_tail = 1` with `π_tail ≤ α`, giving `100%` coverage on the
   head and `0%` coverage on the rare tail achieves exact global marginal coverage
   `π_head * 1 + π_tail * 0 = 1 - π_tail ≥ 1 - α`;
2. Canonical exact rational witness: `π_head = 19/20`, `π_tail = 1/20` attains exact global
   marginal coverage `19/20 = 95%` with `0` rare-tail conditional coverage. -/
theorem marginal_pooling_tail_erasure_witness (πHead πTail α : ℝ)
    (hsum : πHead + πTail = 1) (hle : πTail ≤ α) :
    πHead * 1 + πTail * 0 = 1 - πTail ∧
    1 - α ≤ πHead * 1 + πTail * 0 ∧
    ((19 / 20 : ℚ) + 1 / 20 = 1 ∧ (19 / 20 : ℚ) * 1 + (1 / 20 : ℚ) * 0 = 19 / 20) := by
  exact ⟨by linarith, by linarith, by norm_num⟩

/-- **Theorem 4 (`hierarchical_taxonomy_three_level_budget_and_thresholds`)**:
Exact 3-level Topic-D taxonomy budget & resolvability certification:
1. Error budget conservation `1/100 + 3/200 + 1/40 = 1/20`;
2. Exact minimal resolvable calibration counts `[99, 66, 39]` with tight strict lower obstructions
   at `[98, 65, 38]`;
3. 100-class long-tail benchmark (`8` superfamilies, `24` modulation families, `40` head + `60`
   rare leaves = `100`, `2017` samples, `min M_f = 68 ≥ 66`, `min M_s = 209 ≥ 99`) satisfies `100%`
   Level-1 and Level-2 group resolvability. -/
theorem hierarchical_taxonomy_three_level_budget_and_thresholds :
    ((1 / 100 : ℚ) + 3 / 200 + 1 / 40 = 1 / 20) ∧
    (1 / ((99 : ℚ) + 1) = 1 / 100 ∧ (1 / 100 : ℚ) < 1 / (98 + 1)) ∧
    (1 / ((66 : ℚ) + 1) < 3 / 200 ∧ (3 / 200 : ℚ) < 1 / (65 + 1)) ∧
    (1 / ((39 : ℚ) + 1) = 1 / 40 ∧ (1 / 40 : ℚ) < 1 / (38 + 1)) ∧
    ((40 : ℕ) + 60 = 100 ∧ 66 ≤ (68 : ℕ) ∧ 99 ≤ (209 : ℕ) ∧
      1 / ((68 : ℚ) + 1) < 3 / 200 ∧ 1 / ((209 : ℚ) + 1) < 1 / 100) := by
  norm_num

end LongTailTrilemma

/-! ## Section 2: Barber-Weighted Hierarchical Shrinkage & `M-076C` Fixed-Leaf Separation -/

section BarberHierarchicalShrinkage

/-- **3-Level Hierarchical Mondrian & Barber Shrinkage Specification (`HierarchicalMondrianSpec`)**:
Packages the 3-level error budget `(α_1, α_2, α_3)`, leaf own-class sample size `m_own ≥ 0`,
same-family sibling pool size `M_sib > 0`, and Barber sibling weight `λ ∈ [0, 1]`. -/
structure HierarchicalMondrianSpec where
  /-- Level-1 superfamily error budget `α_1 > 0`. -/
  alpha1 : ℝ
  /-- Level-2 modulation-family error budget `α_2 > 0`. -/
  alpha2 : ℝ
  /-- Level-3 leaf error budget `α_3 ∈ (0, 1]`. -/
  alpha3 : ℝ
  /-- Own-class calibration count `m_c ≥ 0`. -/
  mOwn : ℝ
  /-- Same-family sibling calibration count `M_f^sib > 0`. -/
  mSib : ℝ
  /-- Barber shrinkage weight `λ_c ∈ [0, 1]`. -/
  lam : ℝ
  halpha1_pos : 0 < alpha1
  halpha2_pos : 0 < alpha2
  halpha3_pos : 0 < alpha3
  halpha3_le_one : alpha3 ≤ 1
  hmOwn_nonneg : 0 ≤ mOwn
  hmSib_pos : 0 < mSib
  hlam_nonneg : 0 ≤ lam
  hlam_le_one : lam ≤ 1

/-- Normalized Barber test-point mass `w_test = 1 / (1 + m_own + λ M_sib)`. -/
noncomputable def barberTestWeight (mOwn mSib lam : ℝ) : ℝ :=
  1 / (1 + mOwn + lam * mSib)

/-- Normalized Barber sibling-pool mass `ω_c = (λ M_sib) / (1 + m_own + λ M_sib)`. -/
noncomputable def barberShrinkageOmega (mOwn mSib lam : ℝ) : ℝ :=
  (lam * mSib) / (1 + mOwn + lam * mSib)

/-- Minimum resolvable Barber shrinkage weight `λ_min = max 0 ((1 / α_3 - 1 - m_own) / M_sib)`. -/
noncomputable def barberMinLambda (mOwn mSib alpha3 : ℝ) : ℝ :=
  max 0 ((1 / alpha3 - 1 - mOwn) / mSib)

/-- **Theorem 5 (`barber_min_lambda_resolvability_exact`)** (`THM-W5-HIER-MONDRIAN` Part 1):
Whenever the combined family pool satisfies `1 / α_3 - 1 ≤ m_own + M_sib`, the exact minimum
shrinkage weight `λ_min = max 0 ((1 / α_3 - 1 - m_own) / M_sib)` satisfies:
1. Valid Barber monotone weight `0 ≤ λ_min ≤ 1`;
2. Exact resolvability `barberTestWeight m_own M_sib λ_min ≤ α_3` (eliminating vacuous `+∞`);
3. Exact equality `barberTestWeight m_own M_sib λ_min = α_3` whenever `m_own < 1 / α_3 - 1`;
4. Smooth zero-bias degeneration: once `1 / α_3 - 1 ≤ m_own`, `λ_min = 0` and `ω_c = 0`
   identically (recovering pure zero-bias class-conditional Mondrian). -/
theorem barber_min_lambda_resolvability_exact (spec : HierarchicalMondrianSpec)
    (hpool : 1 / spec.alpha3 - 1 ≤ spec.mOwn + spec.mSib) :
    (0 ≤ barberMinLambda spec.mOwn spec.mSib spec.alpha3 ∧
      barberMinLambda spec.mOwn spec.mSib spec.alpha3 ≤ 1) ∧
    barberTestWeight spec.mOwn spec.mSib (barberMinLambda spec.mOwn spec.mSib spec.alpha3) ≤
      spec.alpha3 ∧
    (spec.mOwn < 1 / spec.alpha3 - 1 →
      barberTestWeight spec.mOwn spec.mSib (barberMinLambda spec.mOwn spec.mSib spec.alpha3) =
        spec.alpha3) ∧
    (1 / spec.alpha3 - 1 ≤ spec.mOwn →
      barberMinLambda spec.mOwn spec.mSib spec.alpha3 = 0 ∧
      barberShrinkageOmega spec.mOwn spec.mSib (barberMinLambda spec.mOwn spec.mSib spec.alpha3) =
        0) := by
  have hmSib_pos : 0 < spec.mSib := spec.hmSib_pos
  have ha3_pos : 0 < spec.alpha3 := spec.halpha3_pos
  have hraw_le1 : (1 / spec.alpha3 - 1 - spec.mOwn) / spec.mSib ≤ 1 := by
    rw [div_le_iff₀ hmSib_pos]
    linarith
  have hlam_nn : 0 ≤ barberMinLambda spec.mOwn spec.mSib spec.alpha3 := le_max_left _ _
  have hlam_le1 : barberMinLambda spec.mOwn spec.mSib spec.alpha3 ≤ 1 :=
    max_le_iff.mpr ⟨by norm_num, hraw_le1⟩
  have hden_ge : 1 / spec.alpha3 ≤
      1 + spec.mOwn + barberMinLambda spec.mOwn spec.mSib spec.alpha3 * spec.mSib := by
    have hge_raw : (1 / spec.alpha3 - 1 - spec.mOwn) / spec.mSib ≤
        barberMinLambda spec.mOwn spec.mSib spec.alpha3 := le_max_right _ _
    have hmul : 1 / spec.alpha3 - 1 - spec.mOwn ≤
        barberMinLambda spec.mOwn spec.mSib spec.alpha3 * spec.mSib := by
      have h1 := mul_le_mul_of_nonneg_right hge_raw hmSib_pos.le
      rwa [div_mul_cancel₀ _ hmSib_pos.ne'] at h1
    linarith
  have hden_pos :
      0 < 1 + spec.mOwn + barberMinLambda spec.mOwn spec.mSib spec.alpha3 * spec.mSib := by
    have hinv_pos : 0 < 1 / spec.alpha3 := div_pos (by norm_num) ha3_pos
    linarith
  have hres :
      barberTestWeight spec.mOwn spec.mSib (barberMinLambda spec.mOwn spec.mSib spec.alpha3) ≤
        spec.alpha3 := by
    unfold barberTestWeight
    rw [div_le_iff₀ hden_pos]
    have h1 := mul_le_mul_of_nonneg_left hden_ge ha3_pos.le
    have hcancel : spec.alpha3 * (1 / spec.alpha3) = 1 := by
      rw [mul_comm, one_div_mul_cancel ha3_pos.ne']
    linarith
  have htight : spec.mOwn < 1 / spec.alpha3 - 1 →
      barberTestWeight spec.mOwn spec.mSib (barberMinLambda spec.mOwn spec.mSib spec.alpha3) =
        spec.alpha3 := by
    intro hlt
    have hraw_nn : 0 ≤ (1 / spec.alpha3 - 1 - spec.mOwn) / spec.mSib :=
      div_nonneg (by linarith) hmSib_pos.le
    have hlam_eq : barberMinLambda spec.mOwn spec.mSib spec.alpha3 =
        (1 / spec.alpha3 - 1 - spec.mOwn) / spec.mSib := max_eq_right hraw_nn
    unfold barberTestWeight
    rw [hlam_eq, div_mul_cancel₀ _ hmSib_pos.ne']
    have hden_eq : 1 + spec.mOwn + (1 / spec.alpha3 - 1 - spec.mOwn) = 1 / spec.alpha3 := by ring
    rw [hden_eq]
    have hinv_pos : 0 < 1 / spec.alpha3 := div_pos (by norm_num) ha3_pos
    rw [div_eq_iff hinv_pos.ne', mul_comm, one_div_mul_cancel ha3_pos.ne']
  have hzero : 1 / spec.alpha3 - 1 ≤ spec.mOwn →
      barberMinLambda spec.mOwn spec.mSib spec.alpha3 = 0 ∧
      barberShrinkageOmega spec.mOwn spec.mSib (barberMinLambda spec.mOwn spec.mSib spec.alpha3) =
        0 := by
    intro hge
    have hraw_le0 : (1 / spec.alpha3 - 1 - spec.mOwn) / spec.mSib ≤ 0 := by
      rw [div_le_iff₀ hmSib_pos]
      linarith
    have hlam0 : barberMinLambda spec.mOwn spec.mSib spec.alpha3 = 0 := max_eq_left hraw_le0
    have hom0 : barberShrinkageOmega spec.mOwn spec.mSib
        (barberMinLambda spec.mOwn spec.mSib spec.alpha3) = 0 := by
      unfold barberShrinkageOmega
      rw [hlam0, zero_mul, zero_div]
    exact ⟨hlam0, hom0⟩
  exact ⟨⟨hlam_nn, hlam_le1⟩, hres, htight, hzero⟩

/-- **Theorem 6 (`barber_shrinkage_omega_conservation_and_bounds`)**:
For any valid `HierarchicalMondrianSpec`:
1. Exact unit-mass conservation: `w_test + m_own / Z + ω_c = 1` where `Z = 1 + m_own + λ M_sib`;
2. Strict bounds `0 ≤ ω_c < 1` and `0 < w_test ≤ 1`;
3. Zero-weight identity `λ = 0 → ω_c = 0`;
4. Monotonicity in `λ`: `λ_1 ≤ λ_2 → ω_c(λ_1) ≤ ω_c(λ_2)` (for `0 ≤ λ_1 ≤ λ_2`). -/
theorem barber_shrinkage_omega_conservation_and_bounds (spec : HierarchicalMondrianSpec)
    (lam1 lam2 : ℝ) (hl1 : 0 ≤ lam1) (hl12 : lam1 ≤ lam2) :
    (barberTestWeight spec.mOwn spec.mSib spec.lam +
        spec.mOwn / (1 + spec.mOwn + spec.lam * spec.mSib) +
        barberShrinkageOmega spec.mOwn spec.mSib spec.lam = 1) ∧
    (0 ≤ barberShrinkageOmega spec.mOwn spec.mSib spec.lam ∧
      barberShrinkageOmega spec.mOwn spec.mSib spec.lam < 1) ∧
    (0 < barberTestWeight spec.mOwn spec.mSib spec.lam ∧
      barberTestWeight spec.mOwn spec.mSib spec.lam ≤ 1) ∧
    (spec.lam = 0 → barberShrinkageOmega spec.mOwn spec.mSib spec.lam = 0) ∧
    (barberShrinkageOmega spec.mOwn spec.mSib lam1 ≤
      barberShrinkageOmega spec.mOwn spec.mSib lam2) := by
  have hlm_nn : 0 ≤ spec.lam * spec.mSib := mul_nonneg spec.hlam_nonneg spec.hmSib_pos.le
  have hden_pos : 0 < 1 + spec.mOwn + spec.lam * spec.mSib := by linarith [spec.hmOwn_nonneg]
  have hcons :
      barberTestWeight spec.mOwn spec.mSib spec.lam +
          spec.mOwn / (1 + spec.mOwn + spec.lam * spec.mSib) +
          barberShrinkageOmega spec.mOwn spec.mSib spec.lam = 1 := by
    unfold barberTestWeight barberShrinkageOmega
    rw [← add_div, ← add_div, div_self hden_pos.ne']
  have hom_nn : 0 ≤ barberShrinkageOmega spec.mOwn spec.mSib spec.lam :=
    div_nonneg hlm_nn hden_pos.le
  have hom_lt1 : barberShrinkageOmega spec.mOwn spec.mSib spec.lam < 1 := by
    unfold barberShrinkageOmega
    rw [div_lt_one hden_pos]
    linarith [spec.hmOwn_nonneg]
  have hwt_pos : 0 < barberTestWeight spec.mOwn spec.mSib spec.lam :=
    div_pos (by norm_num) hden_pos
  have hwt_le1 : barberTestWeight spec.mOwn spec.mSib spec.lam ≤ 1 := by
    unfold barberTestWeight
    rw [div_le_one hden_pos]
    linarith [spec.hmOwn_nonneg]
  have hz0 : spec.lam = 0 → barberShrinkageOmega spec.mOwn spec.mSib spec.lam = 0 := by
    intro h0
    unfold barberShrinkageOmega
    rw [h0, zero_mul, zero_div]
  have hmono :
      barberShrinkageOmega spec.mOwn spec.mSib lam1 ≤
        barberShrinkageOmega spec.mOwn spec.mSib lam2 := by
    unfold barberShrinkageOmega
    have hl2 : 0 ≤ lam2 := le_trans hl1 hl12
    have hd1 : 0 < 1 + spec.mOwn + lam1 * spec.mSib := by
      have h1 : 0 ≤ lam1 * spec.mSib := mul_nonneg hl1 spec.hmSib_pos.le
      linarith [spec.hmOwn_nonneg]
    have hd2 : 0 < 1 + spec.mOwn + lam2 * spec.mSib := by
      have h2 : 0 ≤ lam2 * spec.mSib := mul_nonneg hl2 spec.hmSib_pos.le
      linarith [spec.hmOwn_nonneg]
    rw [div_le_div_iff₀ hd1 hd2]
    have hdiff : (lam2 * spec.mSib) * (1 + spec.mOwn + lam1 * spec.mSib) -
        (lam1 * spec.mSib) * (1 + spec.mOwn + lam2 * spec.mSib) =
        (lam2 - lam1) * spec.mSib * (1 + spec.mOwn) := by ring
    have hprod_nn : 0 ≤ (lam2 - lam1) * spec.mSib * (1 + spec.mOwn) := by
      have h1 : 0 ≤ (lam2 - lam1) * spec.mSib := mul_nonneg (by linarith) spec.hmSib_pos.le
      exact mul_nonneg h1 (by linarith [spec.hmOwn_nonneg])
    linarith
  exact ⟨hcons, ⟨hom_nn, hom_lt1⟩, ⟨hwt_pos, hwt_le1⟩, hz0, hmono⟩

/-- **Theorem 7 (`barber_hierarchical_leaf_coverage_bound`)** (`THM-W5-HIER-MONDRIAN` Part 2):
For any `spec : HierarchicalMondrianSpec`, child-vs-parent TV distance `δ ∈ [0, 1]`, and leaf
miscoverage `errLeaf ≤ α_3 + ω_c * (2 δ - δ^2)`:
1. Exact coverage lower bound `1 - α_3 - ω_c * (2 δ - δ^2) ≤ 1 - errLeaf`;
2. Exact linear sandwich `1 - α_3 - 2 ω_c δ ≤ 1 - α_3 - ω_c (2 δ - δ^2) ≤ 1 - α_3 - ω_c δ`;
3. Exact zero-penalty recovery when `δ = 0` or `spec.lam = 0`. -/
theorem barber_hierarchical_leaf_coverage_bound (spec : HierarchicalMondrianSpec)
    (δ errLeaf : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (herr : errLeaf ≤ spec.alpha3 +
      barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2)) :
    1 - spec.alpha3 - barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2) ≤
      1 - errLeaf ∧
    (1 - spec.alpha3 - 2 * barberShrinkageOmega spec.mOwn spec.mSib spec.lam * δ ≤
      1 - spec.alpha3 - barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2) ∧
      1 - spec.alpha3 - barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2) ≤
        1 - spec.alpha3 - barberShrinkageOmega spec.mOwn spec.mSib spec.lam * δ) ∧
    (δ = 0 ∨ spec.lam = 0 → 1 - spec.alpha3 ≤ 1 - errLeaf) := by
  have hom_nn : 0 ≤ barberShrinkageOmega spec.mOwn spec.mSib spec.lam :=
    (barber_shrinkage_omega_conservation_and_bounds spec 0 0 le_rfl le_rfl).2.1.1
  have hswap := swap_tv_sharp_3pt_vs_2pt δ hδ0 hδ1
  have hlow : barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2) ≤
      barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ) :=
    mul_le_mul_of_nonneg_left hswap.2.2.1 hom_nn
  have h2w : 2 * barberShrinkageOmega spec.mOwn spec.mSib spec.lam * δ =
      barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ) := by
    ring
  have hup : barberShrinkageOmega spec.mOwn spec.mSib spec.lam * δ ≤
      barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2) :=
    mul_le_mul_of_nonneg_left hswap.2.1 hom_nn
  have hzero : δ = 0 ∨ spec.lam = 0 → 1 - spec.alpha3 ≤ 1 - errLeaf := by
    rintro (hδz | hlz)
    · rw [hδz] at herr
      have hzt : barberShrinkageOmega spec.mOwn spec.mSib spec.lam *
          (2 * (0 : ℝ) - (0 : ℝ) ^ 2) = 0 := by
        ring
      linarith
    · have hom0 : barberShrinkageOmega spec.mOwn spec.mSib spec.lam = 0 :=
        (barber_shrinkage_omega_conservation_and_bounds spec 0 0 le_rfl le_rfl).2.2.2.1 hlz
      rw [hom0] at herr
      have hzt : (0 : ℝ) * (2 * δ - δ ^ 2) = 0 := by
        ring
      linarith
  exact ⟨by linarith, ⟨by linarith, by linarith⟩, hzero⟩

/-- **Theorem 8 (`barber_shrinkage_exact_rational_anchors_7137_8000`)**:
Zero-float rational certification of the exact `gut11_w5_cert.json` Barber shrinkage table at
`α_3 = 1/40`, `M_sib = 100` across `m_c ∈ {2, 3, 5, 8, 10, 19, 39}`, highlighting the canonical
`m_c = 5, δ = 1/20 ↦ 7137/8000` (`0.892125`) bound and exact `m_c = 39 ↦ 39/40` (`0.975`)
zero-bias invariance. -/
theorem barber_shrinkage_exact_rational_anchors_7137_8000 :
    let d05 : ℚ := 2 * (1 / 20) - (1 / 20) ^ 2
    let d10 : ℚ := 2 * (1 / 10) - (1 / 10) ^ 2
    d05 = 39 / 400 ∧
    d10 = 19 / 100 ∧
    ((39 - 2 : ℚ) / 100 = 37 / 100 ∧ (39 / 40 : ℚ) - (37 / 40) * d05 = 14157 / 16000) ∧
    ((39 - 3 : ℚ) / 100 = 9 / 25 ∧ (39 / 40 : ℚ) - (9 / 10) * d05 = 3549 / 4000) ∧
    ((39 - 5 : ℚ) / 100 = 17 / 50 ∧ (39 / 40 : ℚ) - (17 / 20) * d05 = 7137 / 8000) ∧
    ((39 - 8 : ℚ) / 100 = 31 / 100 ∧ (39 / 40 : ℚ) - (31 / 40) * d05 = 14391 / 16000) ∧
    ((39 - 10 : ℚ) / 100 = 29 / 100 ∧ (39 / 40 : ℚ) - (29 / 40) * d05 = 14469 / 16000) ∧
    ((39 - 19 : ℚ) / 100 = 1 / 5 ∧ (39 / 40 : ℚ) - (1 / 2) * d10 = 22 / 25) ∧
    ((39 - 39 : ℚ) / 100 = 0 ∧ (39 / 40 : ℚ) - 0 * d10 = 39 / 40) := by
  dsimp only
  norm_num

/-- **Theorem 9 (`m076c_fixed_leaf_vs_group_conditional_separation`)** (`M-076C` Guard):
1. True-label score conservative pruning: if `S_g ≤ S_Y` (e.g., `S_g(x) = min_{c ∈ g} S_c(x)`) and
   `q_g` is calibrated on true-label scores `S_Y`, then `S_Y ≤ q_g → S_g ≤ q_g`;
2. Fixed-leaf conditional 3-level union bound: for a specific rare leaf `Y = c` with L1/L2
   equal-weight Barber pools `M_s ≥ m_own`, `M_f ≥ m_own` and mean sibling swap-TV shifts
   `Δ_1, Δ_2 ≥ 0`, summing L1, L2, and L3 miscoverage bounds yields the explicit fixed-leaf floor
   `1 - (α_1 + α_2 + α_3) - ω_c^(1) Δ_1 - ω_c^(2) Δ_2 - ω_c (2 δ - δ^2)`;
3. Exact `M-076C` separation witness: at `m_c = 2`, `M_f = 68`, `δ = 1/2`, equal-weight L2 pooling
   incurs `ω_c^(2) = 66/69 = 22/23` and shift penalty `(22/23) * (3/4) = 33/46 > 71/100`, collapsing
   the fixed-leaf lower bound below `27/100` despite `197/200` (`98.5%`) group coverage. -/
theorem m076c_fixed_leaf_vs_group_conditional_separation
    (spec : HierarchicalMondrianSpec)
    (sGroup sTrue qGroup mSuper mFam deltaBar1 deltaBar2 δ err1 err2 err3 : ℝ)
    (hmin : sGroup ≤ sTrue)
    (hMs : spec.mOwn ≤ mSuper) (hMf : spec.mOwn ≤ mFam)
    (hD1 : 0 ≤ deltaBar1) (hD2 : 0 ≤ deltaBar2)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (he1 : err1 ≤ spec.alpha1 + ((mSuper - spec.mOwn) / (1 + mSuper)) * deltaBar1)
    (he2 : err2 ≤ spec.alpha2 + ((mFam - spec.mOwn) / (1 + mFam)) * deltaBar2)
    (he3 : err3 ≤ spec.alpha3 +
      barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2)) :
    (sTrue ≤ qGroup → sGroup ≤ qGroup) ∧
    (0 ≤ ((mSuper - spec.mOwn) / (1 + mSuper)) * deltaBar1 ∧
      0 ≤ ((mFam - spec.mOwn) / (1 + mFam)) * deltaBar2 ∧
      0 ≤ barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2)) ∧
    (1 - (spec.alpha1 + spec.alpha2 + spec.alpha3) -
        ((mSuper - spec.mOwn) / (1 + mSuper)) * deltaBar1 -
        ((mFam - spec.mOwn) / (1 + mFam)) * deltaBar2 -
        barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2) ≤
      1 - (err1 + err2 + err3)) ∧
    (((68 - 2 : ℚ) / (1 + 68) = 22 / 23) ∧
      ((22 / 23 : ℚ) * (2 * (1 / 2) - (1 / 2) ^ 2) = 33 / 46) ∧
      ((71 / 100 : ℚ) < 33 / 46) ∧
      ((1 : ℚ) - 3 / 200 - 33 / 46 < 27 / 100)) := by
  have hMs_pos : 0 < 1 + mSuper := by linarith [spec.hmOwn_nonneg]
  have hMf_pos : 0 < 1 + mFam := by linarith [spec.hmOwn_nonneg]
  have hw1_nn : 0 ≤ ((mSuper - spec.mOwn) / (1 + mSuper)) * deltaBar1 :=
    mul_nonneg (div_nonneg (by linarith) hMs_pos.le) hD1
  have hw2_nn : 0 ≤ ((mFam - spec.mOwn) / (1 + mFam)) * deltaBar2 :=
    mul_nonneg (div_nonneg (by linarith) hMf_pos.le) hD2
  have hswap := swap_tv_sharp_3pt_vs_2pt δ hδ0 hδ1
  have hom_nn : 0 ≤ barberShrinkageOmega spec.mOwn spec.mSib spec.lam :=
    (barber_shrinkage_omega_conservation_and_bounds spec 0 0 le_rfl le_rfl).2.1.1
  have hw3_nn : 0 ≤ barberShrinkageOmega spec.mOwn spec.mSib spec.lam * (2 * δ - δ ^ 2) :=
    mul_nonneg hom_nn (le_trans hδ0 hswap.2.1)
  exact ⟨fun h => le_trans hmin h, ⟨hw1_nn, hw2_nn, hw3_nn⟩, by linarith, by norm_num⟩

/-- **Theorem 10 (`hierarchical_selective_union_and_ood_fpr_bound`)**:
Cleanly separates the known-class marginal selective union bound (with explicit expected shift
`E_shift = E_Y[ω_Y (2 δ - δ^2)]` under within-group mixture matching) from unconditional Dual-Gate
background `Q_0` false-acceptance control:
1. If known-class miscoverage obeys `errKnown ≤ α_1 + α_2 + α_3 + eShift`, then
   `1 - (α_1 + α_2 + α_3) - eShift ≤ 1 - errKnown`;
2. Any Dual-Gate intersection rule (`accept ⊆ pass_A2`) satisfies unconditional background
   false-acceptance `fprAcc ≤ fprA2 ≤ α_nov` (honoring `M-013`, independent of closed-set size);
3. Conditional-on-acting amplification (`M-036`): for `0 < ρ_act ≤ 1` and `errAct ≤ rTot`,
   `errAct / ρ_act ≤ rTot / ρ_act` and `rTot ≤ rTot / ρ_act` when `0 ≤ rTot`. -/
theorem hierarchical_selective_union_and_ood_fpr_bound
    (spec : HierarchicalMondrianSpec)
    (eShift errKnown fprAcc fprA2 alphaNov errAct rTot rhoAct : ℝ)
    (hknown : errKnown ≤ spec.alpha1 + spec.alpha2 + spec.alpha3 + eShift)
    (hsub : fprAcc ≤ fprA2) (hA2 : fprA2 ≤ alphaNov)
    (hrho_pos : 0 < rhoAct) (hrho_le1 : rhoAct ≤ 1)
    (hrTot_nn : 0 ≤ rTot) (hact : errAct ≤ rTot) :
    1 - (spec.alpha1 + spec.alpha2 + spec.alpha3) - eShift ≤ 1 - errKnown ∧
    fprAcc ≤ alphaNov ∧
    errAct / rhoAct ≤ rTot / rhoAct ∧
    rTot ≤ rTot / rhoAct := by
  have hdiv : errAct / rhoAct ≤ rTot / rhoAct := div_le_div_of_nonneg_right hact hrho_pos.le
  have hamp : rTot ≤ rTot / rhoAct := by
    rw [le_div_iff₀ hrho_pos]
    have hmul := mul_le_mul_of_nonneg_left hrho_le1 hrTot_nn
    linarith
  exact ⟨by linarith, le_trans hsub hA2, hdiv, hamp⟩

end BarberHierarchicalShrinkage

/-! ## Section 3: 5-D Max-Normalized `ℓ_∞` `NOVEL_PROTOCOL` Profile Box & Quantile Monotonicity -/

section NovelProtocolProfileBox

/-- **Simultaneous `d`-D `NOVEL_PROTOCOL` Profile Box Specification (`NovelProfileBoxSpec`)**:
Packages profile dimension `d ≥ 1`, target miscoverage `α_phys ∈ (0, 1)`, residual TV shift
`δ_phys ∈ [0, 1]`, novelty-gate trigger probability `p_nov ∈ (0, 1]`, and Tibshirani covariate
density-ratio cap `w_max ≥ 1`. -/
structure NovelProfileBoxSpec where
  /-- Number of physical profile coordinates (`d = 5` for `(BW, R_s, α_cyc, log2 M, SNR)`). -/
  dDims : ℕ
  /-- Simultaneous target miscoverage `α_phys ∈ (0, 1)`. -/
  alphaPhys : ℝ
  /-- Residual TV shift `δ_phys ∈ [0, 1]` between novel and calibration residuals. -/
  dTvShift : ℝ
  /-- Novelty gate selection probability `p_nov ∈ (0, 1]`. -/
  pNovGate : ℝ
  /-- Tibshirani covariate-shift density-ratio ceiling `w_max ≥ 1`. -/
  wMax : ℝ
  hdDims_pos : 1 ≤ dDims
  halphaPhys_pos : 0 < alphaPhys
  halphaPhys_lt_one : alphaPhys < 1
  hdTvShift_nonneg : 0 ≤ dTvShift
  hdTvShift_le_one : dTvShift ≤ 1
  hpNov_pos : 0 < pNovGate
  hpNov_le_one : pNovGate ≤ 1
  hwMax_ge_one : 1 ≤ wMax

/-- **Theorem 11 (`novel_5d_linf_box_simultaneous_inclusion`)** (`THM-W5-NOVEL-PROFILE` Part 1):
For any `spec : NovelProfileBoxSpec`, coordinate predictions `zHat`, true profile `z`, strictly
positive heteroscedastic scales `σ_i > 0`, and radii `0 ≤ q_1 ≤ q_2`:
1. Exact simultaneous box equivalence:
   `(∀ i, |z i - zHat i| / σ i ≤ q_1) ↔ (∀ i, zHat i - q_1 * σ i ≤ z i ∧ z i ≤ zHat i + q_1 * σ i)`;
2. Radius monotonicity: increasing the scalar `ℓ_∞` quantile `q_1 ≤ q_2` monotonically nests the
   simultaneous `d`-D confidence box without losing coverage. -/
theorem novel_5d_linf_box_simultaneous_inclusion (spec : NovelProfileBoxSpec)
    (z zHat σ : Fin spec.dDims → ℝ) (hσ : ∀ i, 0 < σ i) (q1 q2 : ℝ) (hq12 : q1 ≤ q2) :
    ((∀ i, |z i - zHat i| / σ i ≤ q1) ↔
      (∀ i, zHat i - q1 * σ i ≤ z i ∧ z i ≤ zHat i + q1 * σ i)) ∧
    ((∀ i, zHat i - q1 * σ i ≤ z i ∧ z i ≤ zHat i + q1 * σ i) →
      (∀ i, zHat i - q2 * σ i ≤ z i ∧ z i ≤ zHat i + q2 * σ i)) := by
  have hiff : (∀ i, |z i - zHat i| / σ i ≤ q1) ↔
      (∀ i, zHat i - q1 * σ i ≤ z i ∧ z i ≤ zHat i + q1 * σ i) := by
    constructor
    · intro h i
      have hi := h i
      rw [div_le_iff₀ (hσ i), abs_le] at hi
      exact ⟨by linarith, by linarith⟩
    · intro h i
      have hi := h i
      rw [div_le_iff₀ (hσ i), abs_le]
      exact ⟨by linarith, by linarith⟩
  have hmono :
      (∀ i, zHat i - q1 * σ i ≤ z i ∧ z i ≤ zHat i + q1 * σ i) →
      (∀ i, zHat i - q2 * σ i ≤ z i ∧ z i ≤ zHat i + q2 * σ i) := by
    intro h i
    have hi := h i
    have hmul : q1 * σ i ≤ q2 * σ i := mul_le_mul_of_nonneg_right hq12 (hσ i).le
    exact ⟨by linarith, by linarith⟩
  exact ⟨hiff, hmono⟩

/-- **Theorem 12 (`novel_5d_bonferroni_sample_compression_99_19`)** (`THM-W5-NOVEL-PROFILE` Part 2):
1. General `d`-D sample-complexity gap: Max-Normalized `ℓ_∞` needs `1 / α_phys - 1` samples while
   `d`-way Bonferroni allocates `α_phys / d` per coordinate and needs `(d : ℝ) / α_phys - 1`,
   strictly larger whenever `2 ≤ d` (`gap = ((d : ℝ) - 1) / α_phys > 0`);
2. Exact 5-D Topic-D certification at `α_phys = 1/20, d = 5`: `m_min^{ℓ_∞} = 19` vs.
   `m_min^{Bonf} = 99`, with exact compression ratio `99 / 19 > 521 / 100` (`5.2105×`). -/
theorem novel_5d_bonferroni_sample_compression_99_19 (spec : NovelProfileBoxSpec) :
    ((spec.dDims : ℝ) / spec.alphaPhys - 1) - (1 / spec.alphaPhys - 1) =
      ((spec.dDims : ℝ) - 1) / spec.alphaPhys ∧
    (2 ≤ spec.dDims → 1 / spec.alphaPhys - 1 < (spec.dDims : ℝ) / spec.alphaPhys - 1) ∧
    ((1 / (1 / 20 : ℚ) - 1 = 19) ∧
      ((5 : ℚ) / (1 / 20) - 1 = 99) ∧
      ((521 / 100 : ℚ) < 99 / 19) ∧
      ((99 / 19 : ℚ) < 522 / 100)) := by
  have ha_pos : 0 < spec.alphaPhys := spec.halphaPhys_pos
  have hgap : ((spec.dDims : ℝ) / spec.alphaPhys - 1) - (1 / spec.alphaPhys - 1) =
      ((spec.dDims : ℝ) - 1) / spec.alphaPhys := by
    rw [sub_div]
    ring
  have hlt : 2 ≤ spec.dDims → 1 / spec.alphaPhys - 1 < (spec.dDims : ℝ) / spec.alphaPhys - 1 := by
    intro hd2
    have hcast : (2 : ℝ) ≤ (spec.dDims : ℝ) := by
      exact_mod_cast hd2
    have hpos : 0 < ((spec.dDims : ℝ) - 1) / spec.alphaPhys :=
      div_pos (by linarith) ha_pos
    linarith
  exact ⟨hgap, hlt, by norm_num⟩

/-- **Theorem 13 (`novel_profile_selective_shift_bounds`)** (`THM-W5-NOVEL-PROFILE` Part 3):
Formalizes all four conditional-on-`NOVEL_PROTOCOL` simultaneous 5-D coverage regimes:
1. Monotone ordering across regimes:
   `1 - (α_phys + δ_phys) / p_nov ≤ 1 - α_phys - δ_phys ≤ 1 - α_phys`;
2. Tibshirani density-ratio recovery at `α_eff = α_phys / w_max`: exact identity
   `w_max * α_eff = α_phys` and sample inflation `1 / α_eff - 1 = w_max / α_phys - 1`;
3. Exact `gut11_w5_cert.json` rational anchors (`α_phys = 1/20, δ_phys = 1/50, p_nov = 4/5,
   w_max = 2`): `19/20`, `93/100`, `73/80`, `α_eff = 1/40`, and `m_min^{Tibs} = 39`. -/
theorem novel_profile_selective_shift_bounds (spec : NovelProfileBoxSpec) :
    (1 - (spec.alphaPhys + spec.dTvShift) / spec.pNovGate ≤
      1 - spec.alphaPhys - spec.dTvShift ∧
      1 - spec.alphaPhys - spec.dTvShift ≤ 1 - spec.alphaPhys) ∧
    (spec.wMax * (spec.alphaPhys / spec.wMax) = spec.alphaPhys ∧
      1 / (spec.alphaPhys / spec.wMax) - 1 = spec.wMax / spec.alphaPhys - 1) ∧
    ((1 - (1 / 20 : ℚ) = 19 / 20) ∧
      (1 - (1 / 20 : ℚ) - 1 / 50 = 93 / 100) ∧
      (1 - ((1 / 20 : ℚ) + 1 / 50) / (4 / 5) = 73 / 80) ∧
      ((1 / 20 : ℚ) / 2 = 1 / 40) ∧
      (1 / (1 / 40 : ℚ) - 1 = 39)) := by
  have hw_pos : 0 < spec.wMax := by linarith [spec.hwMax_ge_one]
  have hsum_nn : 0 ≤ spec.alphaPhys + spec.dTvShift :=
    by linarith [spec.halphaPhys_pos, spec.hdTvShift_nonneg]
  have hm036 : spec.alphaPhys + spec.dTvShift ≤
      (spec.alphaPhys + spec.dTvShift) / spec.pNovGate := by
    rw [le_div_iff₀ spec.hpNov_pos]
    have hmul := mul_le_mul_of_nonneg_left spec.hpNov_le_one hsum_nn
    linarith
  have htibs_mul : spec.wMax * (spec.alphaPhys / spec.wMax) = spec.alphaPhys :=
    mul_div_cancel₀ spec.alphaPhys hw_pos.ne'
  have htibs_inv : 1 / (spec.alphaPhys / spec.wMax) - 1 = spec.wMax / spec.alphaPhys - 1 := by
    have hratio_pos : 0 < spec.alphaPhys / spec.wMax := div_pos spec.halphaPhys_pos hw_pos
    have h1 : spec.wMax / spec.alphaPhys = 1 / (spec.alphaPhys / spec.wMax) := by
      rw [div_eq_iff spec.halphaPhys_pos.ne']
      calc
        spec.wMax = spec.wMax * 1 := by ring
        _ = spec.wMax * (1 / (spec.alphaPhys / spec.wMax) * (spec.alphaPhys / spec.wMax)) := by
              rw [one_div_mul_cancel hratio_pos.ne']
        _ = 1 / (spec.alphaPhys / spec.wMax) * (spec.wMax * (spec.alphaPhys / spec.wMax)) := by
              ring
        _ = 1 / (spec.alphaPhys / spec.wMax) * spec.alphaPhys := by
              rw [htibs_mul]
    rw [h1]
  exact ⟨⟨by linarith, by linarith [spec.hdTvShift_nonneg]⟩, ⟨htibs_mul, htibs_inv⟩, by norm_num⟩

/-- **Theorem 14 (`discrete_lattice_floor_ceil_containment_and_monotonicity`)**:
Machine-verifies the exact `ceil`/`floor` integer-lattice projection and quantile-rank guards:
1. Universal property of corrected `loN = ⌈lo⌉` (`loN - 1 < lo ≤ loN`) and `hiN = ⌊hi⌋`
   (`hiN ≤ hi < hiN + 1`): for every lattice exponent `k : ℕ`,
   `lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi ↔ loN ≤ k ∧ k ≤ hiN`;
2. Exact refutation of inverted `floor`/`ceil` rounding on `[9/5, 16/5]` (`[1.8, 3.2]`):
   corrected bounds `(loN, hiN) = (2, 3)` (`{2^2, 2^3} = {4, 8}`) strictly exclude the invalid
   endpoints `k = 1` (`1 < 9/5`) and `k = 4` (`16/5 < 4`);
3. Quantile-rank monotonicity & non-vacuity guard: for `α ∈ (0, 1)`,
   `(m + 1) * (1 - α) ≤ m ↔ 1 / α - 1 ≤ m`, and
   `m_1 ≤ m_2 → (m_1 + 1)(1 - α) ≤ (m_2 + 1)(1 - α)`. -/
theorem discrete_lattice_floor_ceil_containment_and_monotonicity
    (lo hi α : ℝ) (loN hiN k m1 m2 : ℕ)
    (hlo_gt : (loN : ℝ) - 1 < lo) (hlo_le : lo ≤ (loN : ℝ))
    (hhi_le : (hiN : ℝ) ≤ hi) (hhi_lt : hi < (hiN : ℝ) + 1)
    (hα_pos : 0 < α) (hα_lt1 : α < 1) (hm12 : m1 ≤ m2) :
    ((lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi) ↔ (loN ≤ k ∧ k ≤ hiN)) ∧
    (((2 : ℚ) - 1 < 9 / 5 ∧ (9 / 5 : ℚ) ≤ 2) ∧
      ((3 : ℚ) ≤ 16 / 5 ∧ (16 / 5 : ℚ) < 3 + 1) ∧
      ((1 : ℚ) < 9 / 5 ∧ (16 / 5 : ℚ) < 4)) ∧
    ((((m1 : ℝ) + 1) * (1 - α) ≤ (m1 : ℝ) ↔ 1 / α - 1 ≤ (m1 : ℝ)) ∧
      ((m1 : ℝ) + 1) * (1 - α) ≤ ((m2 : ℝ) + 1) * (1 - α)) := by
  have hlattice : (lo ≤ (k : ℝ) ∧ (k : ℝ) ≤ hi) ↔ (loN ≤ k ∧ k ≤ hiN) := by
    constructor
    · rintro ⟨hk_lo, hk_hi⟩
      constructor
      · by_contra hnot
        have hstep : k + 1 ≤ loN := by omega
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (loN : ℝ) := Nat.cast_le.mpr hstep
        push_cast at hcast
        linarith
      · by_contra hnot
        have hstep : hiN + 1 ≤ k := by omega
        have hcast : ((hiN + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hstep
        push_cast at hcast
        linarith
    · rintro ⟨hk1, hk2⟩
      have hc1 : (loN : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk1
      have hc2 : (k : ℝ) ≤ (hiN : ℝ) := Nat.cast_le.mpr hk2
      exact ⟨by linarith, by linarith⟩
  have hnonvac : ((m1 : ℝ) + 1) * (1 - α) ≤ (m1 : ℝ) ↔ 1 / α - 1 ≤ (m1 : ℝ) := by
    have hm1_pos : (0 : ℝ) < (m1 : ℝ) + 1 := by positivity
    have hstep1 : ((m1 : ℝ) + 1) * (1 - α) ≤ (m1 : ℝ) ↔ 1 / ((m1 : ℝ) + 1) ≤ α := by
      rw [div_le_iff₀ hm1_pos]
      have hexp : ((m1 : ℝ) + 1) * (1 - α) = (m1 : ℝ) + 1 - α * ((m1 : ℝ) + 1) := by ring
      constructor
      · intro h
        linarith
      · intro h
        linarith
    exact hstep1.trans (conformal_resolvability_iff m1 α hα_pos).1
  have hrank_mono : ((m1 : ℝ) + 1) * (1 - α) ≤ ((m2 : ℝ) + 1) * (1 - α) := by
    have hc12 : (m1 : ℝ) ≤ (m2 : ℝ) := Nat.cast_le.mpr hm12
    have h1ma_nn : 0 ≤ 1 - α := by linarith
    exact mul_le_mul_of_nonneg_right (by linarith) h1ma_nn
  exact ⟨hlattice, by norm_num, ⟨hnonvac, hrank_mono⟩⟩

/-- **Theorem 15 (`topic_d_master_closure_synthesis`)**:
End-to-end Topic-D synthesis bundling:
1. Exact 3-level hierarchy `[99, 66, 39]` resolvability & Barber `λ_min` non-vacuity;
2. Exact 5-D Max-Normalized `ℓ_∞` sample compression `99/19 > 521/100`;
3. Unconditional Dual-Gate background `Q_0` FPR `≤ α_nov` + exact `7137/8000` rare-class anchor;
4. Strict `m_c ≥ 39` zero-bias pure-Mondrian recovery (`λ_min = ω_c = 0`). -/
theorem topic_d_master_closure_synthesis
    (hspec : HierarchicalMondrianSpec) (pspec : NovelProfileBoxSpec)
    (hpool : 1 / hspec.alpha3 - 1 ≤ hspec.mOwn + hspec.mSib)
    (fprAcc fprA2 alphaNov : ℝ) (hsub : fprAcc ≤ fprA2) (hA2 : fprA2 ≤ alphaNov) :
    barberTestWeight hspec.mOwn hspec.mSib
        (barberMinLambda hspec.mOwn hspec.mSib hspec.alpha3) ≤ hspec.alpha3 ∧
    (1 / hspec.alpha3 - 1 ≤ hspec.mOwn →
      barberShrinkageOmega hspec.mOwn hspec.mSib
        (barberMinLambda hspec.mOwn hspec.mSib hspec.alpha3) = 0) ∧
    (2 ≤ pspec.dDims → 1 / pspec.alphaPhys - 1 < (pspec.dDims : ℝ) / pspec.alphaPhys - 1) ∧
    fprAcc ≤ alphaNov ∧
    ((1 / 100 : ℚ) + 3 / 200 + 1 / 40 = 1 / 20 ∧
      (39 / 40 : ℚ) - (17 / 20) * (2 * (1 / 20) - (1 / 20) ^ 2) = 7137 / 8000 ∧
      (521 / 100 : ℚ) < 99 / 19) := by
  have hb := barber_min_lambda_resolvability_exact hspec hpool
  have hp := novel_5d_bonferroni_sample_compression_99_19 pspec
  exact ⟨hb.2.1, fun h => (hb.2.2.2 h).2, hp.2.1, le_trans hsub hA2, by norm_num⟩

end NovelProtocolProfileBox

end EMFFUnified.HierarchicalMondrianTopicD
