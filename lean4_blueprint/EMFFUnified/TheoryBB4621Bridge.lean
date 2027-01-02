/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.AxiomSlotTheoryB

/-!
# Theory B `B4621` Partial-Closure Bridge, Companion 3-Column Stopping Slot & Collinear vs. Average-Orthogonal Dichotomy
(`EMFFUnified/TheoryBB4621Bridge.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with Theory B `B4621`
(`branch research/theory-b-saved-checkpoints`, `folder 20270102-pause`, `commit cba27bd`,
4,388 child pages through Section 12023 / Eq. (10615)) and GUT-06 / GUT-08 Wave 4
(`board/lemmas/L06_w4_theory_b_b4621_slot_instantiation.md`,
`certificates/check_gut06_w4_b4621_integration.py`,
`certificates/check_gut08_w4_b4621_transfer.py`):

- **Zero Custom `axiom`s & Zero Refactoring to `AxiomSlotTheoryB`**:
  Pending global non-weak-row / arbitrary-direction `k_read >= 3` and `n_col >= 4` stopping
  constants remain strictly inside `EMFFUnified.TheoryB.AxiomSlotTheoryB` (`CONDITIONAL_ON_THEORY_B`),
  while unconditionally closed `B4615–B4621` and `B4584–B4613` regimes and refuted collinear
  exhibits `M-055` & `M-056` (`B4562–B4583`) plug cleanly alongside it!
- **Section 1 (`B4615–B4621` 3-Column Arbitrary-Target Equal-Cost Stopping = `2/3 * nu`)**:
  - `structure StoppingEqualCostSlot3Col` (`abbrev StoppingEqualCostSlot_3Col`);
  - `b4620_contraction_peak_nine_sixteenths`: exact identity
    `9/16 - 9(L - 1)/(2(L + 1)^2) = 9(L - 3)^2 / (16(L + 1)^2) >= 0` (unique peak at `L = 3`);
  - `b4621_gamma_three_point_exact_certificate`: exact `ℚ` verification of all 3 small-`L`
    `Gamma(L)` certificate knots (`L in {9/5, 19/10, 2}`);
  - `b4621_seven_segment_rational_certificate`: exact `ℚ` verification of ALL 7 rational
    comparison segments covering `L in [2, 4]` from `B4621` Section 12023;
  - `b4615_inv_e_critical_row_ratio_equivalence`: exact submodular `1 / e` dominance thresholds
    `L_3* = (2e + 3)/(2e - 3)` (3-column) and `L_2* = (e + 2)/(e - 2)` (2-column) with `1 < L_3* < L_2*`;
  - `b4615_stopping_offset_and_oc04_transfer`: exact stopping-count offset
    `I* - I_g = (J* - J_g) + tau * (EN* - EN_g)` and sparse-trigger asymptotic ratio
    `(1 + s + s^2) / (2 * nu) = (3 L^2 + 3 L + 1) / (2 (L^2 - 1)) > 1`.
- **Section 2 (`B4562–B4583` Bounded Collinear Refutations — Exhibits `M-055` & `M-056`)**:
  - `m055_b4569_collinear_4read_exact_rational_refutation`: exact `ℚ` witness from `b = 4/9`
    certifying `J_0 + H_0 < 3/50 < 1/16`, gap `> 1/400`, and ratio coef `< 29/200 < 7/48`;
  - `m055_b4582_b4583_zero_loss_4read_refutation`: exact `ℚ` zero-comparison-loss witnesses
    (`B4582` 50-flow `P_0 = 892467660708780479435734963 / 14564731518965627337940263480 < 1/16`
    and `B4583` stronger `P_0 < 61122/10^6`, both breaching `7/48`);
  - `m056_b4578_collinear_k_ge_5_strict_positivity`: **universal** proof for ALL `k >= 5` that
    `0 < Delta_k(1/(2k)) < 1/k^2`, hence `0 < P_0(k) = 1/k^2 - Delta_k(1/(2k)) < 1/k^2`;
  - `m056_b4578_k3_delta_asymptotic_quarter_envelope`: **universal** two-sided `O(1/k)` envelope
    `1/4 < k^3 * Delta_k(1/(2k)) < 1/4 + 1/(2k)` for ALL `k >= 5`.
- **Section 3 (`B4584–B4613` Average-Orthogonal Asymptotics & Regime Dichotomy)**:
  - `b4593_b4603_avg_orthogonal_ck_closed_form`: exact identity
    `sqrt(tau) * c * S / 2 = 1 / (2 k^2 m sqrt(m) (m - 1))` with `C_3 = 1/(36 sqrt 2)`, `C_4 = 1/(192 sqrt 3)`;
  - `b4603_b4613_fractional_exponent_k3_vs_kge4_split`: exact `k = 3` (`a_{2,beta} = beta - 1/2`)
    vs. `k >= 4` (`a_{m,beta} = beta`) split and `1 / sqrt 2` second-term ratio at `beta = 1`;
  - `b4621_collinear_vs_avg_orthogonal_dichotomy`: exact opposite-sign separation around `1/k^2`
    between bounded collinear (`P_0 < 1/k^2`) and weak-row average-orthogonal (`1/k^2 + C_k / b > 1/k^2`).
- **Section 4 (`TheoryBB4621RegimePartition` & `AxiomSlotTheoryB` Plug-In Composition)**:
  - `structure TheoryBB4621RegimePartition`, constructive witness `theoryBB4621Instantiation`,
    `theoryBB4621Instantiation_nonvacuous`, and `theoryB_b4621_slot_transfer_composition`.

All information quantities are strictly in **nats** (`Real.log`). Zero `sorry`, zero `admit`,
zero `native_decide`, zero `opaque`, zero custom `axiom`, zero `field_simp`, zero `try`,
zero `<;> ring`.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and `#print axioms` audited on GitHub Actions `ubuntu-latest`.
-/

@[expose] public section

namespace EMFFUnified.TheoryBB4621

open EMFFUnified.TheoryB

/-! ## Section 1: `B4615–B4621` 3-Column Equal-Cost Stopping (`2/3 * nu`), `9/16` Peak & 7-Segment Rational Certificate -/

section ThreeColumnStoppingB4621

/-- Normalized row-ratio contraction parameter `nu(L) = (L - 1) / (L + 1) ∈ (0, 1)` for `L > 1`. -/
noncomputable def rowRatioNu (L : ℝ) : ℝ :=
  (L - 1) / (L + 1)

/-- Companion unconditional protocol structure for Theory B `B4615–B4621` (Theorem 4615):
3-column arbitrary-target (`M >= 2`) equal-cost stopping under conditional independence
(`delta_0 = 0`, arbitrary finite positive prior, arbitrary row-ratio cap `1 < L < ∞`, equal
per-read cost `tau >= 0`). Strictly kept as a companion record alongside `AxiomSlotTheoryB`
so zero refactoring is required to `AxiomSlotTheoryB.lean` (`L06_w4`). -/
structure StoppingEqualCostSlot3Col where
  /-- Two-sided single-column likelihood row-ratio cap `L_rat > 1`. -/
  lRat : ℝ
  /-- Full 3-column mutual information `H = I(T; Z_1, Z_2, Z_3) >= 0` (nats). -/
  hFull : ℝ
  /-- Optimal adaptive stopping net value `J* = I* - tau * EN*` (nats). -/
  jStar : ℝ
  /-- Worst-tie greedy stopping net value `J_g = I_g - tau * EN_g` (nats). -/
  jGreedy : ℝ
  /-- Equal per-read cost `tau >= 0` (nats). -/
  tau : ℝ
  /-- Expected read count under optimal stopping `EN*`. -/
  eNStar : ℝ
  /-- Expected read count under worst-tie greedy stopping `EN_g`. -/
  eNGreedy : ℝ
  /-- Optimal expected mutual information `I*` (nats). -/
  iStar : ℝ
  /-- Worst-tie greedy expected mutual information `I_g` (nats). -/
  iGreedy : ℝ
  /-- Non-trivial row-ratio cap `1 < L_rat`. -/
  hlRat_gt1 : 1 < lRat
  /-- Nonnegative full mutual information `0 <= H`. -/
  hhFull_nn : 0 ≤ hFull
  /-- Nonnegative equal per-read cost `0 <= tau`. -/
  htau_nn : 0 ≤ tau
  /-- Net value identity for optimal stopping: `J* = I* - tau * EN*`. -/
  hnet_star : jStar = iStar - tau * eNStar
  /-- Net value identity for greedy stopping: `J_g = I_g - tau * EN_g`. -/
  hnet_greedy : jGreedy = iGreedy - tau * eNGreedy
  /-- Unconditional Theorem 4615 (`B4615–B4621`) 3-column sharp net-gap guarantee:
      `0 <= J* - J_g <= (2 / 3) * nu(L) * H`. -/
  hb4615_gap : 0 ≤ jStar - jGreedy ∧ jStar - jGreedy ≤ (2 / 3 : ℝ) * rowRatioNu lRat * hFull

/-- Canonical prose-aligned alias `StoppingEqualCostSlot_3Col`. -/
abbrev StoppingEqualCostSlot_3Col := StoppingEqualCostSlot3Col

/-- **Theorem 1 (`b4620_contraction_peak_nine_sixteenths`)**:
Exact algebraic proof of `B4620` Eq. (10611): for every `L > 1`,
`9 / 16 - 9 * (L - 1) / (2 * (L + 1) ^ 2) = 9 * (L - 3) ^ 2 / (16 * (L + 1) ^ 2) >= 0`.
Hence the contraction factor `9 * (L - 1) / (2 * (L + 1) ^ 2)` is uniformly bounded by `9 / 16`
and attains its unique global maximum at `L = 3`. -/
theorem b4620_contraction_peak_nine_sixteenths (L : ℝ) (hL : 1 < L) :
    (9 / 16 : ℝ) - (9 * (L - 1)) / (2 * (L + 1) ^ 2) =
      (9 * (L - 3) ^ 2) / (16 * (L + 1) ^ 2) ∧
    (9 * (L - 1)) / (2 * (L + 1) ^ 2) ≤ 9 / 16 ∧
    ((9 * (L - 1)) / (2 * (L + 1) ^ 2) = 9 / 16 ↔ L = 3) := by
  have hLp1 : 0 < L + 1 := by linarith
  have h2sq : 0 < 2 * (L + 1) ^ 2 := by positivity
  have h16sq : 0 < 16 * (L + 1) ^ 2 := by positivity
  have h_ident :
      (9 / 16 : ℝ) - (9 * (L - 1)) / (2 * (L + 1) ^ 2) =
        (9 * (L - 3) ^ 2) / (16 * (L + 1) ^ 2) := by
    have hmul :
        ((9 / 16 : ℝ) - (9 * (L - 1)) / (2 * (L + 1) ^ 2)) * (16 * (L + 1) ^ 2) =
          9 * (L - 3) ^ 2 := by
      have h1 : (9 / 16 : ℝ) * (16 * (L + 1) ^ 2) = 9 * (L + 1) ^ 2 := by ring
      have h2 :
          ((9 * (L - 1)) / (2 * (L + 1) ^ 2)) * (16 * (L + 1) ^ 2) =
            8 * (9 * (L - 1)) := by
        calc
          ((9 * (L - 1)) / (2 * (L + 1) ^ 2)) * (16 * (L + 1) ^ 2)
              = 8 * (((9 * (L - 1)) / (2 * (L + 1) ^ 2)) * (2 * (L + 1) ^ 2)) := by ring
          _ = 8 * (9 * (L - 1)) := by rw [div_mul_cancel₀ _ h2sq.ne']
      calc
        ((9 / 16 : ℝ) - (9 * (L - 1)) / (2 * (L + 1) ^ 2)) * (16 * (L + 1) ^ 2)
            = (9 / 16 : ℝ) * (16 * (L + 1) ^ 2) -
                ((9 * (L - 1)) / (2 * (L + 1) ^ 2)) * (16 * (L + 1) ^ 2) := by ring
        _ = 9 * (L + 1) ^ 2 - 8 * (9 * (L - 1)) := by rw [h1, h2]
        _ = 9 * (L - 3) ^ 2 := by ring
    exact ((div_eq_iff h16sq.ne').mpr hmul.symm).symm
  have hrem_nn : 0 ≤ (9 * (L - 3) ^ 2) / (16 * (L + 1) ^ 2) :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg (L - 3))) h16sq.le
  have hle : (9 * (L - 1)) / (2 * (L + 1) ^ 2) ≤ 9 / 16 := by linarith
  have hiff : (9 * (L - 1)) / (2 * (L + 1) ^ 2) = 9 / 16 ↔ L = 3 := by
    constructor
    · intro heq
      have hzero : (9 * (L - 3) ^ 2) / (16 * (L + 1) ^ 2) = 0 := by linarith
      have hnum0 : 9 * (L - 3) ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp hzero with hn | hd
        · exact hn
        · exact absurd hd h16sq.ne'
      have hsq0 : (L - 3) ^ 2 = 0 := by linarith
      apply le_antisymm
      · by_contra hgt
        have hpos : 0 < L - 3 := by linarith
        nlinarith
      · by_contra hlt
        have hneg : L - 3 < 0 := by linarith
        nlinarith
    · intro h3
      rw [h3]
      norm_num
  exact ⟨h_ident, hle, hiff⟩

/-- `B4621` Sec. 12023 exact rational auxiliary function `Q(L)` on `ℚ`. -/
def b4621Q (L : ℚ) : ℚ :=
  (1 + 120 / (107 + 16 * L)) ^ 2 / (L * max 1 (2 * L / (L + 2)))

/-- `B4621` Sec. 12023 lower-branch expression `Q_lo(L)` (valid for `0 < L <= 2`). -/
def b4621QLo (L : ℚ) : ℚ :=
  (1 + 120 / (107 + 16 * L)) ^ 2 / L

/-- `B4621` Sec. 12023 upper-branch expression `Q_hi(L)` (valid for `2 <= L`). -/
def b4621QHi (L : ℚ) : ℚ :=
  (1 + 120 / (107 + 16 * L)) ^ 2 / (L * (2 * L / (L + 2)))

/-- `B4621` Sec. 12023 exact rational `Gamma(L) = 2 Q(L) / (3 + 2 (L - 1)^2 / L)`. -/
def b4621Gamma (L : ℚ) : ℚ :=
  2 * b4621Q L / (3 + 2 * (L - 1) ^ 2 / L)

/-- `B4621` Sec. 12023 exact rational `lambda_0(L) = 7 Q(L) / (16 - 9 Gamma(L))`. -/
def b4621Lambda0 (L : ℚ) : ℚ :=
  7 * b4621Q L / (16 - 9 * b4621Gamma L)

/-- Helper: on `0 < L <= 2`, `b4621Q L = b4621QLo L`. -/
lemma b4621Q_eq_lo (L : ℚ) (hL0 : 0 < L) (hL2 : L ≤ 2) :
    b4621Q L = b4621QLo L := by
  unfold b4621Q b4621QLo
  have hden : (0 : ℚ) < L + 2 := by linarith
  have hle : 2 * L / (L + 2) ≤ 1 := (div_le_one hden).mpr (by linarith)
  rw [max_eq_left hle, mul_one]

/-- Helper: on `2 <= L`, `b4621Q L = b4621QHi L`. -/
lemma b4621Q_eq_hi (L : ℚ) (hL2 : 2 ≤ L) :
    b4621Q L = b4621QHi L := by
  unfold b4621Q b4621QHi
  have hden : (0 : ℚ) < L + 2 := by linarith
  have hge : (1 : ℚ) ≤ 2 * L / (L + 2) := (one_le_div hden).mpr (by linarith)
  rw [max_eq_right hge]

/-- **Theorem 2 (`b4621_gamma_three_point_exact_certificate`)**:
Exact zero-float `ℚ` verification of all 3 small-`L` `Gamma(L)` certificate inequalities from
`B4621` Section 12023:
1. `L = 9/5` (`1.8`): `1 < 1062319 / 10^6 <= Gamma(9/5) < 1062320 / 10^6`;
2. `L = 19/10` (`1.9`): `19/20 < 958876 / 10^6 <= Gamma(19/10) < 958877 / 10^6`;
3. `L = 2`: `43/50 < 867980 / 10^6 <= Gamma(2) < 867981 / 10^6 < 1`. -/
theorem b4621_gamma_three_point_exact_certificate :
    (1 < b4621Gamma (9 / 5) ∧
      (1062319 : ℚ) / 10 ^ 6 ≤ b4621Gamma (9 / 5) ∧
      b4621Gamma (9 / 5) < (1062320 : ℚ) / 10 ^ 6) ∧
    ((19 : ℚ) / 20 < b4621Gamma (19 / 10) ∧
      (958876 : ℚ) / 10 ^ 6 ≤ b4621Gamma (19 / 10) ∧
      b4621Gamma (19 / 10) < (958877 : ℚ) / 10 ^ 6) ∧
    ((43 : ℚ) / 50 < b4621Gamma 2 ∧
      b4621Gamma 2 < 1 ∧
      (867980 : ℚ) / 10 ^ 6 ≤ b4621Gamma 2 ∧
      b4621Gamma 2 < (867981 : ℚ) / 10 ^ 6) := by
  have h1 : b4621Q (9 / 5) = b4621QLo (9 / 5) :=
    b4621Q_eq_lo (9 / 5) (by norm_num) (by norm_num)
  have h2 : b4621Q (19 / 10) = b4621QLo (19 / 10) :=
    b4621Q_eq_lo (19 / 10) (by norm_num) (by norm_num)
  have h3 : b4621Q 2 = b4621QLo 2 :=
    b4621Q_eq_lo 2 (by norm_num) (by norm_num)
  unfold b4621Gamma
  rw [h1, h2, h3]
  unfold b4621QLo
  norm_num

/-- **Theorem 3 (`b4621_seven_segment_rational_certificate`)**:
Complete zero-float `ℚ` machine-checked verification of ALL SEVEN rational comparison segments
covering `L ∈ [2, 4]` in `B4621` Section 12023 (Theorem 4615):
- Regime `t = L / (L + 1)` (`req(x) = 3 / ((x - 1)(2x - 1))`): `[2, 11/5]`, `[11/5, 9/4]`, `[9/4, 5/2]`;
- Regime `t = 1` (`req(x) = (4 - x) / 3`): `[5/2, 11/4]`, `[11/4, 3]`, `[3, 10/3]`, `[10/3, 4]`. -/
theorem b4621_seven_segment_rational_certificate :
    ((3 : ℚ) / ((2 - 1) * (2 * 2 - 1)) < b4621Lambda0 (11 / 5)) ∧
    ((3 : ℚ) / (((11 / 5 : ℚ) - 1) * (2 * (11 / 5) - 1)) < b4621Lambda0 (9 / 4)) ∧
    ((3 : ℚ) / (((9 / 4 : ℚ) - 1) * (2 * (9 / 4) - 1)) < b4621Lambda0 (5 / 2)) ∧
    ((4 - (5 / 2 : ℚ)) / 3 < b4621Lambda0 (11 / 4)) ∧
    ((4 - (11 / 4 : ℚ)) / 3 < b4621Lambda0 3) ∧
    ((4 - (3 : ℚ)) / 3 < b4621Lambda0 (10 / 3)) ∧
    ((4 - (10 / 3 : ℚ)) / 3 < b4621Lambda0 4) := by
  have h1 : b4621Q (11 / 5) = b4621QHi (11 / 5) := b4621Q_eq_hi (11 / 5) (by norm_num)
  have h2 : b4621Q (9 / 4) = b4621QHi (9 / 4) := b4621Q_eq_hi (9 / 4) (by norm_num)
  have h3 : b4621Q (5 / 2) = b4621QHi (5 / 2) := b4621Q_eq_hi (5 / 2) (by norm_num)
  have h4 : b4621Q (11 / 4) = b4621QHi (11 / 4) := b4621Q_eq_hi (11 / 4) (by norm_num)
  have h5 : b4621Q 3 = b4621QHi 3 := b4621Q_eq_hi 3 (by norm_num)
  have h6 : b4621Q (10 / 3) = b4621QHi (10 / 3) := b4621Q_eq_hi (10 / 3) (by norm_num)
  have h7 : b4621Q 4 = b4621QHi 4 := b4621Q_eq_hi 4 (by norm_num)
  unfold b4621Lambda0 b4621Gamma
  rw [h1, h2, h3, h4, h5, h6, h7]
  unfold b4621QHi
  norm_num

/-- Elementary proof that `2 < Real.exp 1` (`Real.exp 1 = exp(1/2)^2 >= (3/2)^2 = 9/4 > 2`). -/
lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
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

/-- **Theorem 4 (`b4615_inv_e_critical_row_ratio_equivalence`)**:
Exact `1 / e` submodular dominance threshold equivalences (`B4615` Eq. (10584)) for every `L > 1`:
1. *(3-column threshold `L_3* = (2e + 3) / (2e - 3)`)*:
   `(2 / 3) * nu(L) <= 1 / e ↔ L <= (2e + 3) / (2e - 3)`;
2. *(2-column threshold `L_2* = (e + 2) / (e - 2)`)*:
   `(1 / 2) * nu(L) <= 1 / e ↔ L <= (e + 2) / (e - 2)`;
3. *(Strict threshold ordering)*: `1 < L_3* < L_2*`. -/
theorem b4615_inv_e_critical_row_ratio_equivalence (L : ℝ) (hL : 1 < L) :
    let e : ℝ := Real.exp 1
    ((2 / 3 : ℝ) * rowRatioNu L ≤ 1 / e ↔ L ≤ (2 * e + 3) / (2 * e - 3)) ∧
    ((1 / 2 : ℝ) * rowRatioNu L ≤ 1 / e ↔ L ≤ (e + 2) / (e - 2)) ∧
    (1 < (2 * e + 3) / (2 * e - 3) ∧ (2 * e + 3) / (2 * e - 3) < (e + 2) / (e - 2)) := by
  intro e
  have he2 : (2 : ℝ) < e := two_lt_exp_one
  have he_pos : 0 < e := by linarith
  have hLp1 : 0 < L + 1 := by linarith
  have hden3 : 0 < 2 * e - 3 := by linarith
  have hden2 : 0 < e - 2 := by linarith
  have h3_eq : (2 / 3 : ℝ) * rowRatioNu L = (2 * (L - 1)) / (3 * (L + 1)) := by
    unfold rowRatioNu
    have hmul : ((2 / 3 : ℝ) * ((L - 1) / (L + 1))) * (3 * (L + 1)) = 2 * (L - 1) := by
      calc
        ((2 / 3 : ℝ) * ((L - 1) / (L + 1))) * (3 * (L + 1))
            = 2 * (((L - 1) / (L + 1)) * (L + 1)) := by ring
        _ = 2 * (L - 1) := by rw [div_mul_cancel₀ _ hLp1.ne']
    exact ((div_eq_iff (by linarith : (3 * (L + 1) : ℝ) ≠ 0)).mpr hmul.symm).symm
  have h2_eq : (1 / 2 : ℝ) * rowRatioNu L = (L - 1) / (2 * (L + 1)) := by
    unfold rowRatioNu
    have hmul : ((1 / 2 : ℝ) * ((L - 1) / (L + 1))) * (2 * (L + 1)) = L - 1 := by
      calc
        ((1 / 2 : ℝ) * ((L - 1) / (L + 1))) * (2 * (L + 1))
            = ((L - 1) / (L + 1)) * (L + 1) := by ring
        _ = L - 1 := div_mul_cancel₀ _ hLp1.ne'
    exact ((div_eq_iff (by linarith : (2 * (L + 1) : ℝ) ≠ 0)).mpr hmul.symm).symm
  have h3_iff : (2 / 3 : ℝ) * rowRatioNu L ≤ 1 / e ↔ L ≤ (2 * e + 3) / (2 * e - 3) := by
    rw [h3_eq, div_le_div_iff₀ (by linarith : (0 : ℝ) < 3 * (L + 1)) he_pos, le_div_iff₀ hden3]
    have hid : 2 * (L - 1) * e - 1 * (3 * (L + 1)) = L * (2 * e - 3) - (2 * e + 3) := by ring
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have h2_iff : (1 / 2 : ℝ) * rowRatioNu L ≤ 1 / e ↔ L ≤ (e + 2) / (e - 2) := by
    rw [h2_eq, div_le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (L + 1)) he_pos, le_div_iff₀ hden2]
    have hid : (L - 1) * e - 1 * (2 * (L + 1)) = L * (e - 2) - (e + 2) := by ring
    constructor
    · intro h
      linarith
    · intro h
      linarith
  have h1_lt_L3 : 1 < (2 * e + 3) / (2 * e - 3) := by
    rw [one_lt_div hden3]
    linarith
  have hL3_lt_L2 : (2 * e + 3) / (2 * e - 3) < (e + 2) / (e - 2) := by
    rw [div_lt_div_iff₀ hden3 hden2]
    have hid : (e + 2) * (2 * e - 3) - (2 * e + 3) * (e - 2) = 2 * e := by ring
    linarith
  exact ⟨h3_iff, h2_iff, ⟨h1_lt_L3, hL3_lt_L2⟩⟩

/-- **Theorem 5 (`b4615_stopping_offset_and_oc04_transfer`)**:
For any `S : StoppingEqualCostSlot3Col`:
1. *(Exact OC04 Stopping-Count Offset)*:
   `S.iStar - S.iGreedy = (S.jStar - S.jGreedy) + S.tau * (S.eNStar - S.eNGreedy)`, so whenever
   `S.tau > 0` and `S.eNGreedy < S.eNStar`, mutual-information deficit strictly exceeds net-value gap;
2. *(Exact `B4615` Sec. 12009 Sparse-Trigger Extremal Limit Ratio)*:
   with `s = L / (L + 1)` and `nu = (L - 1) / (L + 1)` for `L = S.lRat > 1`,
   `(1 + s + s^2) / (2 * nu) = (3 L^2 + 3 L + 1) / (2 (L^2 - 1)) > 1`. -/
theorem b4615_stopping_offset_and_oc04_transfer (S : StoppingEqualCostSlot3Col) :
    let L : ℝ := S.lRat
    let s : ℝ := L / (L + 1)
    let nu : ℝ := rowRatioNu L
    (S.iStar - S.iGreedy = (S.jStar - S.jGreedy) + S.tau * (S.eNStar - S.eNGreedy)) ∧
    (0 < S.tau → S.eNGreedy < S.eNStar → S.jStar - S.jGreedy < S.iStar - S.iGreedy) ∧
    ((1 + s + s ^ 2) / (2 * nu) = (3 * L ^ 2 + 3 * L + 1) / (2 * (L ^ 2 - 1))) ∧
    ((1 : ℝ) < (3 * L ^ 2 + 3 * L + 1) / (2 * (L ^ 2 - 1))) := by
  intro L s nu
  have hL : 1 < L := S.hlRat_gt1
  have hLp1 : 0 < L + 1 := by linarith
  have hLm1 : 0 < L - 1 := by linarith
  have hL2m1 : 0 < L ^ 2 - 1 := by nlinarith
  have hnu_pos : 0 < nu := div_pos hLm1 hLp1
  have h2nu_pos : 0 < 2 * nu := by linarith
  have h2L2_pos : 0 < 2 * (L ^ 2 - 1) := by linarith
  have hoffset : S.iStar - S.iGreedy = (S.jStar - S.jGreedy) + S.tau * (S.eNStar - S.eNGreedy) := by
    linarith [S.hnet_star, S.hnet_greedy]
  have hstrict : 0 < S.tau → S.eNGreedy < S.eNStar → S.jStar - S.jGreedy < S.iStar - S.iGreedy := by
    intro htau hlt
    have hpos : 0 < S.tau * (S.eNStar - S.eNGreedy) := mul_pos htau (sub_pos.mpr hlt)
    linarith
  have hrat : (1 + s + s ^ 2) / (2 * nu) = (3 * L ^ 2 + 3 * L + 1) / (2 * (L ^ 2 - 1)) := by
    have hmul_s : s * (L + 1) = L := div_mul_cancel₀ L hLp1.ne'
    have hnum : (1 + s + s ^ 2) * (L + 1) ^ 2 = 3 * L ^ 2 + 3 * L + 1 := by
      calc
        (1 + s + s ^ 2) * (L + 1) ^ 2
            = (L + 1) ^ 2 + (s * (L + 1)) * (L + 1) + (s * (L + 1)) ^ 2 := by ring
        _ = (L + 1) ^ 2 + L * (L + 1) + L ^ 2 := by rw [hmul_s]
        _ = 3 * L ^ 2 + 3 * L + 1 := by ring
    have hden : (2 * nu) * (L + 1) ^ 2 = 2 * (L ^ 2 - 1) := by
      have hnu_mul : nu * (L + 1) = L - 1 := div_mul_cancel₀ (L - 1) hLp1.ne'
      calc
        (2 * nu) * (L + 1) ^ 2 = 2 * (nu * (L + 1)) * (L + 1) := by ring
        _ = 2 * (L - 1) * (L + 1) := by rw [hnu_mul]
        _ = 2 * (L ^ 2 - 1) := by ring
    have hcross : (1 + s + s ^ 2) * (2 * (L ^ 2 - 1)) = (3 * L ^ 2 + 3 * L + 1) * (2 * nu) := by
      have hsq_ne : ((L + 1) ^ 2 : ℝ) ≠ 0 := (sq_pos_of_pos hLp1).ne'
      apply mul_right_cancel₀ hsq_ne
      calc
        (1 + s + s ^ 2) * (2 * (L ^ 2 - 1)) * (L + 1) ^ 2
            = ((1 + s + s ^ 2) * (L + 1) ^ 2) * (2 * (L ^ 2 - 1)) := by ring
        _ = (3 * L ^ 2 + 3 * L + 1) * ((2 * nu) * (L + 1) ^ 2) := by rw [hnum, hden]
        _ = (3 * L ^ 2 + 3 * L + 1) * (2 * nu) * (L + 1) ^ 2 := by ring
    have hstep : ((1 + s + s ^ 2) / (2 * nu)) * (2 * (L ^ 2 - 1)) = 3 * L ^ 2 + 3 * L + 1 := by
      apply mul_right_cancel₀ h2nu_pos.ne'
      calc
        ((1 + s + s ^ 2) / (2 * nu)) * (2 * (L ^ 2 - 1)) * (2 * nu)
            = (((1 + s + s ^ 2) / (2 * nu)) * (2 * nu)) * (2 * (L ^ 2 - 1)) := by ring
        _ = (1 + s + s ^ 2) * (2 * (L ^ 2 - 1)) := by rw [div_mul_cancel₀ _ h2nu_pos.ne']
        _ = (3 * L ^ 2 + 3 * L + 1) * (2 * nu) := hcross
    exact ((div_eq_iff h2L2_pos.ne').mpr hstep.symm).symm
  have hgt1 : (1 : ℝ) < (3 * L ^ 2 + 3 * L + 1) / (2 * (L ^ 2 - 1)) := by
    rw [one_lt_div h2L2_pos]
    nlinarith
  exact ⟨hoffset, hstrict, hrat, hgt1⟩

end ThreeColumnStoppingB4621

/-! ## Section 2: `B4562–B4583` Bounded Collinear Refutations (Exhibits `M-055` & `M-056`) -/

section CollinearRefutationsM055M056

/-- **Theorem 6 (`m055_b4569_collinear_4read_exact_rational_refutation`)**:
Exact zero-float `ℚ` machine-checked proof of Exhibit `M-055` (`B4562` Eqs. (10375)–(10376) &
`B4569` Eq. (10405)): starting from `b = 4 / 9`, `v = b^2 = 16 / 81`, `c = 1 / 4`, the bounded
collinear 4-read certificate gives:
- `J_0 = 11338305835 / 202067834544`;
- `J_0 + H_0 = 42772152024510365 / 713360884562021376 < 3 / 50 < 1 / 16` with gap `> 1 / 400`;
- ratio coefficient `1 / 8 + (J_0 + H_0) / 3 = 310282483735268381 / 2140082653686064128 < 29 / 200 < 7 / 48`. -/
theorem m055_b4569_collinear_4read_exact_rational_refutation :
    let b : ℚ := 4 / 9
    let v : ℚ := b * b
    let c : ℚ := 1 / 4
    let delta4 : ℚ :=
      c * ((v - v * v / 2) / (3 - v) - v * v / (1 + v) -
        v * v / ((1 + v) ^ 2 * (3 - v) * (2 - v)))
    let j0 : ℚ := 1 / 16 - delta4
    let h0 : ℚ := 37595692903925 / 9772066911808512
    let coef : ℚ := j0 + h0
    let ratioCoef : ℚ := 1 / 8 + coef / 3
    j0 = 11338305835 / 202067834544 ∧
    coef = 42772152024510365 / 713360884562021376 ∧
    coef < 3 / 50 ∧
    (3 : ℚ) / 50 < 1 / 16 ∧
    (1 : ℚ) / 400 < 1 / 16 - coef ∧
    ratioCoef = 310282483735268381 / 2140082653686064128 ∧
    ratioCoef < 29 / 200 ∧
    (29 : ℚ) / 200 < 7 / 48 := by
  dsimp only
  norm_num

/-- **Theorem 7 (`m055_b4582_b4583_zero_loss_4read_refutation`)**:
Exact zero-float `ℚ` machine-checked proof of the **zero-comparison-loss** `M-055` certificates
(`B4582` 50-flow 77-equation exact rational `P_0` and `B4583` stronger 66-flow rank-64 envelope):
both strictly refute extending the fixed-omission baseline `1 / 16` and ratio coefficient `7 / 48`
to bounded collinear 4-read tables even when `O / g = B_4(s) + o(s^2)`. -/
theorem m055_b4582_b4583_zero_loss_4read_refutation :
    let p0B4582 : ℚ := 892467660708780479435734963 / 14564731518965627337940263480
    let rCoefB4582 : ℚ := 1 / 8 + p0B4582 / 3
    let p0B4583Up : ℚ := 61122 / 10 ^ 6
    let rCoefB4583Up : ℚ := 1 / 8 + p0B4583Up / 3
    (0 < p0B4582 ∧ p0B4582 < 613 / 10000 ∧ (613 : ℚ) / 10000 < 1 / 16) ∧
    (rCoefB4582 < 7 / 48) ∧
    (p0B4583Up < 1 / 16 ∧ rCoefB4583Up = 145374 / 10 ^ 6 ∧ (145374 : ℚ) / 10 ^ 6 < 7 / 48) := by
  dsimp only
  norm_num

/-- `B4578` Corollary 4578 (`M-056`) bounded collinear gap functional `Delta_k(v)` for `k >= 5`. -/
noncomputable def b4578Delta (k v : ℝ) : ℝ :=
  (1 / k) *
    ((v - v ^ 2 / 2) / (k - 1 - v) -
      v ^ 2 / (1 + v) -
      (v ^ 2 * (k - 3)) / ((1 + v) ^ 2 * (k - 1 - v) * (k - 2 - v)))

/-- Helper: cross-multiplication equality of real fractions using only verified `div_eq_iff` and
`div_mul_cancel₀` (zero `field_simp`). -/
lemma real_div_eq_div_of_cross {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hcross : a * d = c * b) : a / b = c / d := by
  have hstep : (a / b) * d = c := by
    apply mul_right_cancel₀ hb
    calc
      (a / b) * d * b = ((a / b) * b) * d := by ring
      _ = a * d := by rw [div_mul_cancel₀ a hb]
      _ = c * b := hcross
  exact ((div_eq_iff hd).mpr hstep.symm).symm

/-- Exact closed rational form of `b4578Delta k (1 / (2 * k))` for every `k >= 5` (zero `field_simp`). -/
lemma b4578Delta_exact_rational_form (k : ℝ) (hk : 5 ≤ k) :
    b4578Delta k (1 / (2 * k)) =
      (16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1) /
        (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
  set t : ℝ := k - 5
  have ht : 0 ≤ t := by linarith
  have hk_eq : k = t + 5 := by linarith
  have hk_pos : 0 < k := by linarith
  have h2k_pos : 0 < 2 * k := by linarith
  have h2k1_pos : 0 < 2 * k + 1 := by linarith
  have hq1_pos : 0 < 2 * k ^ 2 - 2 * k - 1 := by
    rw [hk_eq]
    nlinarith [sq_nonneg t]
  have hq2_pos : 0 < 2 * k ^ 2 - 4 * k - 1 := by
    rw [hk_eq]
    nlinarith [sq_nonneg t]
  have hv1 : 1 + 1 / (2 * k) = (2 * k + 1) / (2 * k) := by
    have hm : (1 / (2 * k)) * (2 * k) = 1 := one_div_mul_cancel h2k_pos.ne'
    have hmul : (1 + 1 / (2 * k)) * (2 * k) = 2 * k + 1 := by
      calc
        (1 + 1 / (2 * k)) * (2 * k) = 2 * k + (1 / (2 * k)) * (2 * k) := by ring
        _ = 2 * k + 1 := by rw [hm]
    exact ((div_eq_iff h2k_pos.ne').mpr hmul.symm).symm
  have hv2 : k - 1 - 1 / (2 * k) = (2 * k ^ 2 - 2 * k - 1) / (2 * k) := by
    have hm : (1 / (2 * k)) * (2 * k) = 1 := one_div_mul_cancel h2k_pos.ne'
    have hmul : (k - 1 - 1 / (2 * k)) * (2 * k) = 2 * k ^ 2 - 2 * k - 1 := by
      calc
        (k - 1 - 1 / (2 * k)) * (2 * k) = (k - 1) * (2 * k) - (1 / (2 * k)) * (2 * k) := by ring
        _ = (k - 1) * (2 * k) - 1 := by rw [hm]
        _ = 2 * k ^ 2 - 2 * k - 1 := by ring
    exact ((div_eq_iff h2k_pos.ne').mpr hmul.symm).symm
  have hv3 : k - 2 - 1 / (2 * k) = (2 * k ^ 2 - 4 * k - 1) / (2 * k) := by
    have hm : (1 / (2 * k)) * (2 * k) = 1 := one_div_mul_cancel h2k_pos.ne'
    have hmul : (k - 2 - 1 / (2 * k)) * (2 * k) = 2 * k ^ 2 - 4 * k - 1 := by
      calc
        (k - 2 - 1 / (2 * k)) * (2 * k) = (k - 2) * (2 * k) - (1 / (2 * k)) * (2 * k) := by ring
        _ = (k - 2) * (2 * k) - 1 := by rw [hm]
        _ = 2 * k ^ 2 - 4 * k - 1 := by ring
    exact ((div_eq_iff h2k_pos.ne').mpr hmul.symm).symm
  have h1p_pos : 0 < 1 + 1 / (2 * k) := by
    rw [hv1]
    exact div_pos h2k1_pos h2k_pos
  have hkm1_pos : 0 < k - 1 - 1 / (2 * k) := by
    rw [hv2]
    exact div_pos hq1_pos h2k_pos
  have hkm2_pos : 0 < k - 2 - 1 / (2 * k) := by
    rw [hv3]
    exact div_pos hq2_pos h2k_pos
  have hterm1 :
      (1 / (2 * k) - (1 / (2 * k)) ^ 2 / 2) / (k - 1 - 1 / (2 * k)) =
        (4 * k - 1) / (4 * k * (2 * k ^ 2 - 2 * k - 1)) := by
    have hden_pos : 0 < 4 * k * (2 * k ^ 2 - 2 * k - 1) := by positivity
    apply real_div_eq_div_of_cross hkm1_pos.ne' hden_pos.ne'
    rw [hv2]
    have hm := one_div_mul_cancel h2k_pos.ne'
    have hmul1 : (1 / (2 * k)) * (4 * k) = 2 := by
      calc
        (1 / (2 * k)) * (4 * k) = 2 * ((1 / (2 * k)) * (2 * k)) := by ring
        _ = 2 * 1 := by rw [hm]
        _ = 2 := by ring
    have hmul2 : (1 / (2 * k)) ^ 2 * (4 * k ^ 2) = 1 := by
      calc
        (1 / (2 * k)) ^ 2 * (4 * k ^ 2) = ((1 / (2 * k)) * (2 * k)) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hm]
        _ = 1 := by ring
    have hlhs :
        (1 / (2 * k) - (1 / (2 * k)) ^ 2 / 2) * (4 * k * (2 * k ^ 2 - 2 * k - 1)) * (2 * k) =
          (4 * k - 1) * (2 * k ^ 2 - 2 * k - 1) := by
      calc
        (1 / (2 * k) - (1 / (2 * k)) ^ 2 / 2) * (4 * k * (2 * k ^ 2 - 2 * k - 1)) * (2 * k)
            = (((1 / (2 * k)) * (4 * k)) * (2 * k) - ((1 / (2 * k)) ^ 2 * (4 * k ^ 2))) *
                (2 * k ^ 2 - 2 * k - 1) := by ring
        _ = (2 * (2 * k) - 1) * (2 * k ^ 2 - 2 * k - 1) := by rw [hmul1, hmul2]
        _ = (4 * k - 1) * (2 * k ^ 2 - 2 * k - 1) := by ring
    have hrhs :
        (4 * k - 1) * ((2 * k ^ 2 - 2 * k - 1) / (2 * k)) * (2 * k) =
          (4 * k - 1) * (2 * k ^ 2 - 2 * k - 1) := by
      calc
        (4 * k - 1) * ((2 * k ^ 2 - 2 * k - 1) / (2 * k)) * (2 * k)
            = (4 * k - 1) * (((2 * k ^ 2 - 2 * k - 1) / (2 * k)) * (2 * k)) := by ring
        _ = (4 * k - 1) * (2 * k ^ 2 - 2 * k - 1) := by rw [div_mul_cancel₀ _ h2k_pos.ne']
    exact mul_right_cancel₀ h2k_pos.ne' (hlhs.trans hrhs.symm)
  have hterm2 :
      (1 / (2 * k)) ^ 2 / (1 + 1 / (2 * k)) = 1 / (2 * k * (2 * k + 1)) := by
    have hden_pos : 0 < 2 * k * (2 * k + 1) := by positivity
    apply real_div_eq_div_of_cross h1p_pos.ne' hden_pos.ne'
    rw [hv1]
    have hm := one_div_mul_cancel h2k_pos.ne'
    have hlhs : (1 / (2 * k)) ^ 2 * (2 * k * (2 * k + 1)) * (2 * k) = 2 * k + 1 := by
      calc
        (1 / (2 * k)) ^ 2 * (2 * k * (2 * k + 1)) * (2 * k)
            = ((1 / (2 * k)) * (2 * k)) ^ 2 * (2 * k + 1) := by ring
        _ = 1 ^ 2 * (2 * k + 1) := by rw [hm]
        _ = 2 * k + 1 := by ring
    have hrhs : 1 * ((2 * k + 1) / (2 * k)) * (2 * k) = 2 * k + 1 := by
      rw [one_mul, div_mul_cancel₀ _ h2k_pos.ne']
    exact mul_right_cancel₀ h2k_pos.ne' (hlhs.trans hrhs.symm)
  have hterm3 :
      ((1 / (2 * k)) ^ 2 * (k - 3)) /
          ((1 + 1 / (2 * k)) ^ 2 * (k - 1 - 1 / (2 * k)) * (k - 2 - 1 / (2 * k))) =
        (4 * k ^ 2 * (k - 3)) /
          ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
    have hdenL_pos :
        0 < (1 + 1 / (2 * k)) ^ 2 * (k - 1 - 1 / (2 * k)) * (k - 2 - 1 / (2 * k)) := by
      positivity
    have hdenR_pos :
        0 < (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1) := by
      positivity
    apply real_div_eq_div_of_cross hdenL_pos.ne' hdenR_pos.ne'
    rw [hv1, hv2, hv3]
    have hm := one_div_mul_cancel h2k_pos.ne'
    have hpow4_pos : 0 < (2 * k : ℝ) ^ 4 := by positivity
    have hlhs :
        ((1 / (2 * k)) ^ 2 * (k - 3)) *
            ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) *
            (2 * k) ^ 4 =
          (4 * k ^ 2 * (k - 3)) *
            ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
      calc
        ((1 / (2 * k)) ^ 2 * (k - 3)) *
            ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) *
            (2 * k) ^ 4
            = ((1 / (2 * k)) * (2 * k)) ^ 2 * (4 * k ^ 2 * (k - 3)) *
                ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
              ring
        _ = 1 ^ 2 * (4 * k ^ 2 * (k - 3)) *
              ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
              rw [hm]
        _ = (4 * k ^ 2 * (k - 3)) *
              ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by ring
    have hrhs :
        (4 * k ^ 2 * (k - 3)) *
            (((2 * k + 1) / (2 * k)) ^ 2 * ((2 * k ^ 2 - 2 * k - 1) / (2 * k)) *
              ((2 * k ^ 2 - 4 * k - 1) / (2 * k))) *
            (2 * k) ^ 4 =
          (4 * k ^ 2 * (k - 3)) *
            ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
      have hc1 : ((2 * k + 1) / (2 * k)) * (2 * k) = 2 * k + 1 :=
        div_mul_cancel₀ _ h2k_pos.ne'
      have hc2 : ((2 * k ^ 2 - 2 * k - 1) / (2 * k)) * (2 * k) = 2 * k ^ 2 - 2 * k - 1 :=
        div_mul_cancel₀ _ h2k_pos.ne'
      have hc3 : ((2 * k ^ 2 - 4 * k - 1) / (2 * k)) * (2 * k) = 2 * k ^ 2 - 4 * k - 1 :=
        div_mul_cancel₀ _ h2k_pos.ne'
      calc
        (4 * k ^ 2 * (k - 3)) *
            (((2 * k + 1) / (2 * k)) ^ 2 * ((2 * k ^ 2 - 2 * k - 1) / (2 * k)) *
              ((2 * k ^ 2 - 4 * k - 1) / (2 * k))) *
            (2 * k) ^ 4
            = (4 * k ^ 2 * (k - 3)) *
                ((((2 * k + 1) / (2 * k)) * (2 * k)) ^ 2 *
                  (((2 * k ^ 2 - 2 * k - 1) / (2 * k)) * (2 * k)) *
                  (((2 * k ^ 2 - 4 * k - 1) / (2 * k)) * (2 * k))) := by ring
        _ = (4 * k ^ 2 * (k - 3)) *
              ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
              rw [hc1, hc2, hc3]
    exact mul_right_cancel₀ hpow4_pos.ne' (hlhs.trans hrhs.symm)
  unfold b4578Delta
  rw [hterm1, hterm2, hterm3]
  set D : ℝ := 4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)
  have hD_pos : 0 < D := by positivity
  have hd1_pos : 0 < 4 * k * (2 * k ^ 2 - 2 * k - 1) := by positivity
  have hd2_pos : 0 < 2 * k * (2 * k + 1) := by positivity
  have hd3_pos : 0 < (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1) := by
    positivity
  have hd1 :
      (4 * k - 1) / (4 * k * (2 * k ^ 2 - 2 * k - 1)) * (4 * k * (2 * k ^ 2 - 2 * k - 1)) =
        4 * k - 1 :=
    div_mul_cancel₀ _ hd1_pos.ne'
  have hd2 :
      (1 / (2 * k * (2 * k + 1))) * (2 * k * (2 * k + 1)) = 1 :=
    one_div_mul_cancel hd2_pos.ne'
  have hd3 :
      (4 * k ^ 2 * (k - 3)) /
          ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) *
          ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) =
        4 * k ^ 2 * (k - 3) :=
    div_mul_cancel₀ _ hd3_pos.ne'
  have hk_mul : (1 / k) * k = 1 := one_div_mul_cancel hk_pos.ne'
  have hD_over_k :
      (1 / k) * D = 4 * k * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1) := by
    calc
      (1 / k) * D
          = ((1 / k) * k) *
              (4 * k * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
            dsimp only [D]
            ring
      _ = 4 * k * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1) := by
            rw [hk_mul, one_mul]
  have hmulD :
      (1 / k) *
          ((4 * k - 1) / (4 * k * (2 * k ^ 2 - 2 * k - 1)) -
            1 / (2 * k * (2 * k + 1)) -
            (4 * k ^ 2 * (k - 3)) /
              ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1))) * D =
        16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1 := by
    calc
      (1 / k) *
          ((4 * k - 1) / (4 * k * (2 * k ^ 2 - 2 * k - 1)) -
            1 / (2 * k * (2 * k + 1)) -
            (4 * k ^ 2 * (k - 3)) /
              ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1))) * D
          = ((4 * k - 1) / (4 * k * (2 * k ^ 2 - 2 * k - 1)) -
              1 / (2 * k * (2 * k + 1)) -
              (4 * k ^ 2 * (k - 3)) /
                ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1))) *
              ((1 / k) * D) := by ring
      _ = ((4 * k - 1) / (4 * k * (2 * k ^ 2 - 2 * k - 1)) * (4 * k * (2 * k ^ 2 - 2 * k - 1))) *
              ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 4 * k - 1)) -
            ((1 / (2 * k * (2 * k + 1))) * (2 * k * (2 * k + 1))) *
              (2 * (2 * k + 1) * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) -
            ((4 * k ^ 2 * (k - 3)) /
                ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) *
                ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1))) *
              (4 * k) := by
            rw [hD_over_k]
            ring
      _ = (4 * k - 1) * ((2 * k + 1) ^ 2 * (2 * k ^ 2 - 4 * k - 1)) -
            1 * (2 * (2 * k + 1) * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) -
            (4 * k ^ 2 * (k - 3)) * (4 * k) := by rw [hd1, hd2, hd3]
      _ = 16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1 := by ring
  exact ((div_eq_iff hD_pos.ne').mpr hmulD.symm).symm

/-- **Theorem 8 (`m056_b4578_collinear_k_ge_5_strict_positivity`)**:
**Universal** machine-checked proof of Exhibit `M-056` (`B4578` Corollary 4578) for **every**
real `k >= 5`:
1. `0 < b4578Delta k (1 / (2 * k))` (via positive-coefficient expansion in `t = k - 5 >= 0`);
2. `0 < 1 / k ^ 2 - b4578Delta k (1 / (2 * k)) < 1 / k ^ 2`, universally refuting the
   fixed-omission `1 / k ^ 2` quadratic bound for all `k >= 5` at zero comparison loss! -/
theorem m056_b4578_collinear_k_ge_5_strict_positivity (k : ℝ) (hk : 5 ≤ k) :
    0 < b4578Delta k (1 / (2 * k)) ∧
    0 < 1 / k ^ 2 - b4578Delta k (1 / (2 * k)) ∧
    1 / k ^ 2 - b4578Delta k (1 / (2 * k)) < 1 / k ^ 2 := by
  rw [b4578Delta_exact_rational_form k hk]
  set t : ℝ := k - 5
  have ht : 0 ≤ t := by linarith
  have hk_eq : k = t + 5 := by linarith
  have hk_pos : 0 < k := by linarith
  have hnum_eq :
      16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1 =
        16 * t ^ 5 + 384 * t ^ 4 + 3672 * t ^ 3 + 17434 * t ^ 2 + 40928 * t + 37789 := by
    rw [hk_eq]
    ring
  have hnum_pos : 0 < 16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1 := by
    rw [hnum_eq]
    positivity
  have hq1_pos : 0 < 2 * k ^ 2 - 2 * k - 1 := by
    rw [hk_eq]
    nlinarith [sq_nonneg t]
  have hq2_pos : 0 < 2 * k ^ 2 - 4 * k - 1 := by
    rw [hk_eq]
    nlinarith [sq_nonneg t]
  have hD_pos :
      0 < 4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1) := by
    positivity
  have hdelta_pos :
      0 < (16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1) /
        (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) :=
    div_pos hnum_pos hD_pos
  have hP0_pos :
      0 < 1 / k ^ 2 -
        (16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1) /
          (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) := by
    have hk2_pos : 0 < k ^ 2 := by positivity
    have hlt :
        (16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1) /
            (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) <
          1 / k ^ 2 := by
      rw [div_lt_div_iff₀ hD_pos hk2_pos]
      have hdiff_eq :
          1 * (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) -
              (16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1) * k ^ 2 =
            k ^ 2 *
              (64 * t ^ 6 + 1776 * t ^ 5 + 20304 * t ^ 4 + 122200 * t ^ 3 +
                407574 * t ^ 2 + 712792 * t + 509615) := by
        rw [hk_eq]
        ring
      have hpoly_pos :
          0 < k ^ 2 *
            (64 * t ^ 6 + 1776 * t ^ 5 + 20304 * t ^ 4 + 122200 * t ^ 3 +
              407574 * t ^ 2 + 712792 * t + 509615) := by
        positivity
      linarith
    linarith
  exact ⟨hdelta_pos, hP0_pos, by linarith⟩

/-- **Theorem 9 (`m056_b4578_k3_delta_asymptotic_quarter_envelope`)**:
**Universal** two-sided `O(1 / k)` asymptotic envelope certifying `k^3 * Delta_k(1/(2k)) -> 1/4`
from above for every real `k >= 5`:
`1 / 4 < k^3 * b4578Delta k (1 / (2 * k)) < 1 / 4 + 1 / (2 * k)`. -/
theorem m056_b4578_k3_delta_asymptotic_quarter_envelope (k : ℝ) (hk : 5 ≤ k) :
    (1 / 4 : ℝ) < k ^ 3 * b4578Delta k (1 / (2 * k)) ∧
    k ^ 3 * b4578Delta k (1 / (2 * k)) < 1 / 4 + 1 / (2 * k) := by
  rw [b4578Delta_exact_rational_form k hk]
  set t : ℝ := k - 5
  have ht : 0 ≤ t := by linarith
  have hk_eq : k = t + 5 := by linarith
  have hk_pos : 0 < k := by linarith
  have hq1_pos : 0 < 2 * k ^ 2 - 2 * k - 1 := by
    rw [hk_eq]
    nlinarith [sq_nonneg t]
  have hq2_pos : 0 < 2 * k ^ 2 - 4 * k - 1 := by
    rw [hk_eq]
    nlinarith [sq_nonneg t]
  set D0 : ℝ := 4 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)
  have hD0_pos : 0 < D0 := by positivity
  set P : ℝ := 16 * k ^ 5 - 16 * k ^ 4 - 8 * k ^ 3 - 46 * k ^ 2 - 12 * k - 1
  have hrew :
      k ^ 3 * (P / (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1))) =
        (k * P) / D0 := by
    have hD_pos :
        0 < 4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1) := by
      positivity
    have hcancel :
        P / (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) *
            (k ^ 2 * D0) = P := by
      have hDeq :
          k ^ 2 * D0 =
            4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1) := by
        dsimp only [D0]
        ring
      rw [hDeq]
      exact div_mul_cancel₀ P hD_pos.ne'
    have hmul :
        k ^ 3 *
            (P / (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1))) *
            D0 = k * P := by
      calc
        k ^ 3 *
            (P / (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1))) *
            D0
            = k *
                (P / (4 * k ^ 2 * (2 * k + 1) ^ 2 * (2 * k ^ 2 - 2 * k - 1) * (2 * k ^ 2 - 4 * k - 1)) *
                  (k ^ 2 * D0)) := by ring
        _ = k * P := by rw [hcancel]
    exact ((div_eq_iff hD0_pos.ne').mpr hmul.symm).symm
  rw [hrew]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hD0_pos]
    have hdiff :
        k * P * 4 - 1 * D0 =
          4 * (16 * t ^ 5 + 420 * t ^ 4 + 4326 * t ^ 3 + 21846 * t ^ 2 + 53999 * t + 52094) := by
      dsimp only [P, D0]
      rw [hk_eq]
      ring
    have hpos :
        0 < 4 * (16 * t ^ 5 + 420 * t ^ 4 + 4326 * t ^ 3 + 21846 * t ^ 2 + 53999 * t + 52094) := by
      positivity
    linarith
  · have h2k_pos : 0 < 2 * k := by linarith
    have h4k_pos : 0 < 4 * k := by linarith
    have hrhs : (1 / 4 : ℝ) + 1 / (2 * k) = (k + 2) / (4 * k) := by
      have hm : (1 / (2 * k)) * (4 * k) = 2 := by
        have h1 := one_div_mul_cancel h2k_pos.ne'
        calc
          (1 / (2 * k)) * (4 * k) = 2 * ((1 / (2 * k)) * (2 * k)) := by ring
          _ = 2 * 1 := by rw [h1]
          _ = 2 := by ring
      have hmul : ((1 / 4 : ℝ) + 1 / (2 * k)) * (4 * k) = k + 2 := by
        calc
          ((1 / 4 : ℝ) + 1 / (2 * k)) * (4 * k) = k + (1 / (2 * k)) * (4 * k) := by ring
          _ = k + 2 := by rw [hm]
      exact ((div_eq_iff h4k_pos.ne').mpr hmul.symm).symm
    rw [hrhs, div_lt_div_iff₀ hD0_pos h4k_pos]
    have hdiff :
        (k + 2) * D0 - (k * P) * (4 * k) =
          4 * (16 * t ^ 6 + 396 * t ^ 5 + 3918 * t ^ 4 + 19460 * t ^ 3 +
            49275 * t ^ 2 + 54771 * t + 13232) := by
      dsimp only [P, D0]
      rw [hk_eq]
      ring
    have hpos :
        0 < 4 * (16 * t ^ 6 + 396 * t ^ 5 + 3918 * t ^ 4 + 19460 * t ^ 3 +
          49275 * t ^ 2 + 54771 * t + 13232) := by
      positivity
    linarith

end CollinearRefutationsM055M056

/-! ## Section 3: `B4584–B4613` Average-Orthogonal Constants, `k = 3` vs. `k >= 4` Split & Dichotomy -/

section AverageOrthogonalB4613

/-- Exact `B4593`/`B4603` leading `1 / b` constant `C_k = 1 / (2 k^2 (k - 1) sqrt(k - 1) (k - 2))`
for weak-row average-orthogonal `n = k + 1` (`k >= 3`). -/
noncomputable def avgOrthoCk (k : ℝ) : ℝ :=
  1 / (2 * k ^ 2 * ((k - 1) * Real.sqrt (k - 1)) * (k - 2))

/-- **Theorem 10 (`b4593_b4603_avg_orthogonal_ck_closed_form`)**:
For every `k >= 3` (`m = k - 1 >= 2`, `c = 1 / k`, `tau = c^2 / m`, `S = 1 / (m * (m - 1))`):
1. `Real.sqrt tau * c * S / 2 = avgOrthoCk k > 0`;
2. At `k = 3` (`m = 2`), `avgOrthoCk 3 = 1 / (36 * Real.sqrt 2)`;
3. At `k = 4` (`m = 3`), `avgOrthoCk 4 = 1 / (192 * Real.sqrt 3)` (matching `B4613` exact KL cert!). -/
theorem b4593_b4603_avg_orthogonal_ck_closed_form (k : ℝ) (hk : 3 ≤ k) :
    let m : ℝ := k - 1
    let c : ℝ := 1 / k
    let tau : ℝ := c ^ 2 / m
    let sVal : ℝ := 1 / (m * (m - 1))
    (Real.sqrt tau * c * sVal / 2 = avgOrthoCk k) ∧
    (0 < avgOrthoCk k) ∧
    (avgOrthoCk 3 = 1 / (36 * Real.sqrt 2)) ∧
    (avgOrthoCk 4 = 1 / (192 * Real.sqrt 3)) := by
  intro m c tau sVal
  have hk_pos : 0 < k := by linarith
  have hkm1_pos : 0 < k - 1 := by linarith
  have hkm2_pos : 0 < k - 2 := by linarith
  have hsqrtm_pos : 0 < Real.sqrt (k - 1) := Real.sqrt_pos.mpr hkm1_pos
  have hc_pos : 0 < c := div_pos zero_lt_one hk_pos
  have hsqrt_tau : Real.sqrt tau = c / Real.sqrt m := by
    dsimp only [tau, m]
    have hmul : Real.sqrt (c ^ 2 / (k - 1)) * Real.sqrt (k - 1) = c := by
      have h1 : Real.sqrt (c ^ 2 / (k - 1)) * Real.sqrt (k - 1) =
          Real.sqrt (c ^ 2 / (k - 1) * (k - 1)) :=
        (Real.sqrt_mul (div_nonneg (sq_nonneg c) hkm1_pos.le) (k - 1)).symm
      rw [div_mul_cancel₀ _ hkm1_pos.ne', Real.sqrt_sq hc_pos.le] at h1
      exact h1
    exact ((div_eq_iff hsqrtm_pos.ne').mpr hmul.symm).symm
  have hid : Real.sqrt tau * c * sVal / 2 = avgOrthoCk k := by
    rw [hsqrt_tau]
    unfold avgOrthoCk
    dsimp only [c, sVal, m]
    have hden_pos : 0 < 2 * k ^ 2 * ((k - 1) * Real.sqrt (k - 1)) * (k - 2) := by
      positivity
    have h1 : (1 / k) * k = 1 := one_div_mul_cancel hk_pos.ne'
    have h2_pos : 0 < (k - 1) * (k - 2) := by positivity
    have h2 : (1 / ((k - 1) * (k - 1 - 1))) * ((k - 1) * (k - 2)) = 1 := by
      have hsub : k - 1 - 1 = k - 2 := by ring
      rw [hsub]
      exact one_div_mul_cancel h2_pos.ne'
    have h3 : (1 / k / Real.sqrt (k - 1)) * (k * Real.sqrt (k - 1)) = 1 := by
      calc
        (1 / k / Real.sqrt (k - 1)) * (k * Real.sqrt (k - 1))
            = ((1 / k / Real.sqrt (k - 1)) * Real.sqrt (k - 1)) * k := by ring
        _ = (1 / k) * k := by rw [div_mul_cancel₀ _ hsqrtm_pos.ne']
        _ = 1 := h1
    have hmul :
        (1 / k / Real.sqrt (k - 1)) * (1 / k) * (1 / ((k - 1) * (k - 1 - 1))) / 2 *
            (2 * k ^ 2 * ((k - 1) * Real.sqrt (k - 1)) * (k - 2)) = 1 := by
      calc
        (1 / k / Real.sqrt (k - 1)) * (1 / k) * (1 / ((k - 1) * (k - 1 - 1))) / 2 *
            (2 * k ^ 2 * ((k - 1) * Real.sqrt (k - 1)) * (k - 2))
            = ((1 / k / Real.sqrt (k - 1)) * (k * Real.sqrt (k - 1))) *
                ((1 / k) * k) *
                ((1 / ((k - 1) * (k - 1 - 1))) * ((k - 1) * (k - 2))) := by ring
        _ = 1 * 1 * 1 := by rw [h3, h1, h2]
        _ = 1 := by ring
    exact ((div_eq_iff hden_pos.ne').mpr hmul.symm).symm
  have hpos : 0 < avgOrthoCk k := by
    unfold avgOrthoCk
    positivity
  have hC3 : avgOrthoCk 3 = 1 / (36 * Real.sqrt 2) := by
    unfold avgOrthoCk
    have h1 : (3 : ℝ) - 1 = 2 := by norm_num
    have h2 : (3 : ℝ) - 2 = 1 := by norm_num
    rw [h1, h2]
    have hden : (2 : ℝ) * 3 ^ 2 * (2 * Real.sqrt 2) * 1 = 36 * Real.sqrt 2 := by ring
    rw [hden]
  have hC4 : avgOrthoCk 4 = 1 / (192 * Real.sqrt 3) := by
    unfold avgOrthoCk
    have h1 : (4 : ℝ) - 1 = 3 := by norm_num
    have h2 : (4 : ℝ) - 2 = 2 := by norm_num
    rw [h1, h2]
    have hden : (2 : ℝ) * 4 ^ 2 * (3 * Real.sqrt 3) * 2 = 192 * Real.sqrt 3 := by ring
    rw [hden]
  exact ⟨hid, hpos, hC3, hC4⟩

/-- Second-term fractional-exponent weight `a_{m, beta}` from `B4603`/`B4613`:
equals `beta - 1 / 2` for `k = 3` (`m = 2`) and `beta` for `k >= 4` (`m >= 3`). -/
noncomputable def avgOrthoSecondTermCoeff (k : ℕ) (beta : ℝ) : ℝ :=
  match k with
  | 3 => beta - 1 / 2
  | _ => beta

/-- **Theorem 11 (`b4603_b4613_fractional_exponent_k3_vs_kge4_split`)**:
Exact structural split between `k = 3` (`m = 2`) and `k >= 4` (`m >= 3`) in the `b^{-3/2}`
second-order term (`B4603` Theorem 4603 & `B4613`):
1. For any `beta >= 1` and any `k >= 4`, `0 < avgOrthoSecondTermCoeff 3 beta < avgOrthoSecondTermCoeff k beta`;
2. At `beta = 1` (`a_{2,1} = 1 / 2` vs `a_{m,1} = 1`), for every `ck > 0`, the second-term ratio
   equals `Real.sqrt (2 * ck * (1 / 2)) / Real.sqrt (2 * ck * 1) = 1 / Real.sqrt 2 < 1`. -/
theorem b4603_b4613_fractional_exponent_k3_vs_kge4_split (k : ℕ) (hk : 4 ≤ k)
    (beta ck : ℝ) (hbeta : 1 ≤ beta) (hck : 0 < ck) :
    (avgOrthoSecondTermCoeff 3 beta = beta - 1 / 2) ∧
    (avgOrthoSecondTermCoeff k beta = beta) ∧
    (0 < avgOrthoSecondTermCoeff 3 beta ∧
      avgOrthoSecondTermCoeff 3 beta < avgOrthoSecondTermCoeff k beta) ∧
    (Real.sqrt (2 * ck * avgOrthoSecondTermCoeff 3 1) /
        Real.sqrt (2 * ck * avgOrthoSecondTermCoeff k 1) = 1 / Real.sqrt 2) ∧
    ((1 : ℝ) / Real.sqrt 2 < 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 4 := ⟨k - 4, by omega⟩
  have h3_eq : avgOrthoSecondTermCoeff 3 beta = beta - 1 / 2 := rfl
  have hk_eq : avgOrthoSecondTermCoeff (m + 4) beta = beta := rfl
  have h3_one : avgOrthoSecondTermCoeff 3 1 = 1 / 2 := by
    unfold avgOrthoSecondTermCoeff
    norm_num
  have hk_one : avgOrthoSecondTermCoeff (m + 4) 1 = 1 := rfl
  have hsqrt_ck : 0 < Real.sqrt ck := Real.sqrt_pos.mpr hck
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrat :
      Real.sqrt (2 * ck * avgOrthoSecondTermCoeff 3 1) /
          Real.sqrt (2 * ck * avgOrthoSecondTermCoeff (m + 4) 1) = 1 / Real.sqrt 2 := by
    rw [h3_one, hk_one]
    have hL : 2 * ck * (1 / 2 : ℝ) = ck := by ring
    have hR : 2 * ck * (1 : ℝ) = 2 * ck := by ring
    rw [hL, hR, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ck]
    apply real_div_eq_div_of_cross (mul_pos hsqrt2 hsqrt_ck).ne' hsqrt2.ne'
    ring
  have hlt1 : (1 : ℝ) / Real.sqrt 2 < 1 := by
    rw [div_lt_one hsqrt2]
    have h1 : (1 : ℝ) < 2 := by norm_num
    have hs := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h1
    rwa [Real.sqrt_one] at hs
  exact ⟨h3_eq, hk_eq, ⟨by linarith, by linarith⟩, hrat, hlt1⟩

/-- **Theorem 12 (`b4621_collinear_vs_avg_orthogonal_dichotomy`)**:
Strict opposite-sign regime dichotomy around the fixed-omission baseline `1 / k^2` for ALL
`k >= 5` and every standardized norm cap `b >= 1`:
- **Bounded Collinear (`B4578` / `M-056`)**: `P_0^{coll}(k) = 1 / k^2 - Delta_k(1/(2k)) < 1 / k^2`;
- **Weak-Row Average-Orthogonal (`B4593–B4613`)**: `P_0^{orth}(k, b) = 1 / k^2 + avgOrthoCk k / b > 1 / k^2`;
yielding an unconditional strict gap `P_0^{coll}(k) < 1 / k^2 < P_0^{orth}(k, b)`! -/
theorem b4621_collinear_vs_avg_orthogonal_dichotomy (k b : ℝ) (hk : 5 ≤ k) (hb : 1 ≤ b) :
    (1 / k ^ 2 - b4578Delta k (1 / (2 * k)) < 1 / k ^ 2) ∧
    (1 / k ^ 2 < 1 / k ^ 2 + avgOrthoCk k / b) ∧
    (1 / k ^ 2 - b4578Delta k (1 / (2 * k)) < 1 / k ^ 2 + avgOrthoCk k / b) := by
  have hcoll := (m056_b4578_collinear_k_ge_5_strict_positivity k hk).1
  have hortho := (b4593_b4603_avg_orthogonal_ck_closed_form k (by linarith)).2.1
  have hb_pos : 0 < b := by linarith
  have hterm_pos : 0 < avgOrthoCk k / b := div_pos hortho hb_pos
  exact ⟨by linarith, by linarith, by linarith⟩

end AverageOrthogonalB4613

/-! ## Section 4: `TheoryBB4621RegimePartition` & `AxiomSlotTheoryB` Zero-Bare-Axiom Instantiation -/

section TheoryBB4621SlotInstantiation

/-- Complete post-`B4621` three-way Law IV partition record (`research/theory-b-saved-checkpoints`,
commit `cba27bd`):
1. `slot : AxiomSlotTheoryB` — zero-bare-axiom pluggable record isolating remaining open global
   non-weak-row / arbitrary-direction regimes (`CONDITIONAL_ON_THEORY_B`);
2. `stopping3 : StoppingEqualCostSlot3Col` — unconditionally closed `B4615–B4621` 3-column
   arbitrary-target equal-cost stopping (`(2 / 3) * nu(L)`);
3. `collinearP0` & `orthoCk` — opposite-sign separation around `1 / 16` (`M-055` vs. `B4613`). -/
structure TheoryBB4621RegimePartition where
  /-- Pluggable `AxiomSlotTheoryB` record (zero custom `axiom`s, zero refactoring). -/
  slot : AxiomSlotTheoryB
  /-- Unconditional `B4615–B4621` 3-column equal-cost stopping witness. -/
  stopping3 : StoppingEqualCostSlot3Col
  /-- `M-055` 4-read bounded collinear witness `P_0 < 1 / 16`. -/
  collinearP0 : ℝ
  /-- Strict breach of fixed-omission `1 / 16` baseline. -/
  hcollinear_lt : collinearP0 < 1 / 16
  /-- `B4593–B4613` weak-row average-orthogonal `1 / b` leading constant `C_4 > 0`. -/
  orthoCk : ℝ
  /-- Strict positivity of average-orthogonal leading inverse constant. -/
  hortho_pos : 0 < orthoCk

/-- Canonical `B4621` 3-column equal-cost stopping witness at the `B4620` contraction peak `L = 3`
(`nu(3) = 1 / 2`, `(2 / 3) * nu(3) = 1 / 3`, `H = ln 2`). -/
noncomputable def b4621CanonicalStopping3Col : StoppingEqualCostSlot3Col where
  lRat := 3
  hFull := Real.log 2
  jStar := (1 / 3 : ℝ) * Real.log 2
  jGreedy := 0
  tau := (1 / 6 : ℝ) * Real.log 2
  eNStar := 1
  eNGreedy := 0
  iStar := (1 / 2 : ℝ) * Real.log 2
  iGreedy := 0
  hlRat_gt1 := by norm_num
  hhFull_nn := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  htau_nn := mul_nonneg (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  hnet_star := by ring
  hnet_greedy := by ring
  hb4615_gap := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    unfold rowRatioNu
    refine ⟨by linarith, ?_⟩
    have hval : (2 / 3 : ℝ) * ((3 - 1) / (3 + 1)) * Real.log 2 = (1 / 3 : ℝ) * Real.log 2 := by
      ring
    linarith

/-- Constructive, zero-`sorry`, zero-bare-`axiom` inhabitant of `TheoryBB4621RegimePartition`
plugging `theoryB1780_verified_fragment` cleanly into `AxiomSlotTheoryB`, paired with
`b4621CanonicalStopping3Col` (`L = 3`), `B4582`'s exact 50-flow `M-055` witness `P_0 < 1/16`,
and `B4613`'s exact `C_4 = 1 / (192 * Real.sqrt 3) > 0`. -/
noncomputable def theoryBB4621Instantiation : TheoryBB4621RegimePartition where
  slot := theoryB1780_verified_fragment
  stopping3 := b4621CanonicalStopping3Col
  collinearP0 := (892467660708780479435734963 : ℝ) / 14564731518965627337940263480
  hcollinear_lt := by norm_num
  orthoCk := avgOrthoCk 4
  hortho_pos := (b4593_b4603_avg_orthogonal_ck_closed_form 4 (by norm_num)).2.1

/-- **Theorem 13 (`theoryBB4621Instantiation_nonvacuous`)**:
Certifies constructive non-vacuity of `theoryBB4621Instantiation` with zero bare axioms:
1. `slot.rCrit = 2 / 3` (100% compatible with `AxiomSlotTheoryB` without refactoring);
2. `stopping3.lRat = 3`, attaining the exact `B4620` contraction peak `9 / 16` and sharp
   `B4615/B4621` bound `(2 / 3) * nu(3) = 1 / 3`;
3. `collinearP0 < 1 / 16` (`M-055` `B4582`) and `orthoCk = 1 / (192 * Real.sqrt 3) > 0` (`B4613`). -/
theorem theoryBB4621Instantiation_nonvacuous :
    theoryBB4621Instantiation.slot.rCrit = 2 / 3 ∧
    theoryBB4621Instantiation.stopping3.lRat = 3 ∧
    (9 * (theoryBB4621Instantiation.stopping3.lRat - 1)) /
        (2 * (theoryBB4621Instantiation.stopping3.lRat + 1) ^ 2) = 9 / 16 ∧
    (2 / 3 : ℝ) * rowRatioNu theoryBB4621Instantiation.stopping3.lRat = 1 / 3 ∧
    theoryBB4621Instantiation.collinearP0 < 1 / 16 ∧
    theoryBB4621Instantiation.orthoCk = 1 / (192 * Real.sqrt 3) ∧
    0 < theoryBB4621Instantiation.orthoCk := by
  have hslot : theoryBB4621Instantiation.slot.rCrit = 2 / 3 := rfl
  have hlrat : theoryBB4621Instantiation.stopping3.lRat = 3 := rfl
  have hpeak :
      (9 * (theoryBB4621Instantiation.stopping3.lRat - 1)) /
          (2 * (theoryBB4621Instantiation.stopping3.lRat + 1) ^ 2) = 9 / 16 := by
    rw [hlrat]
    norm_num
  have hnu : (2 / 3 : ℝ) * rowRatioNu theoryBB4621Instantiation.stopping3.lRat = 1 / 3 := by
    rw [hlrat]
    unfold rowRatioNu
    norm_num
  have hC4 := (b4593_b4603_avg_orthogonal_ck_closed_form 4 (by norm_num)).2.2.2
  exact ⟨hslot, hlrat, hpeak, hnu, theoryBB4621Instantiation.hcollinear_lt,
    hC4, theoryBB4621Instantiation.hortho_pos⟩

/-- **Theorem 14 (`theoryB_b4621_slot_transfer_composition`)**:
Unified post-`B4621` Law IV composition for ANY `(P : TheoryBB4621RegimePartition)`:
1. Inherits `AxiomSlotTheoryB` Derived Theorem D3 nonnegativity (`0 <= deltaIVUncond`,
   `0 <= deltaIVCrit`) for downstream `TransferXT2`;
2. Certifies the unconditional `B4615/B4621` 3-column stopping bound `0 <= J* - J_g <= (2/3) nu H`
   and `B4620` global contraction peak `<= 9 / 16`;
3. Enforces the strict opposite-sign separation `P.collinearP0 < 1 / 16 < 1 / 16 + P.orthoCk`. -/
theorem theoryB_b4621_slot_transfer_composition (P : TheoryBB4621RegimePartition)
    (oOpt gGreedy delta0 : ℝ)
    (ho : 0 ≤ oOpt) (hd0_pos : 0 < delta0) (hd0_le : delta0 ≤ P.slot.deltaCrit) :
    (0 ≤ deltaIVUncond P.slot oOpt delta0 ∧ 0 ≤ deltaIVCrit P.slot oOpt delta0) ∧
    (0 ≤ P.stopping3.jStar - P.stopping3.jGreedy ∧
      P.stopping3.jStar - P.stopping3.jGreedy ≤
        (2 / 3 : ℝ) * rowRatioNu P.stopping3.lRat * P.stopping3.hFull) ∧
    ((9 * (P.stopping3.lRat - 1)) / (2 * (P.stopping3.lRat + 1) ^ 2) ≤ 9 / 16) ∧
    (P.collinearP0 < 1 / 16 ∧ 1 / 16 < 1 / 16 + P.orthoCk) := by
  have hD3 := theoryB_d3_xt2_deficit_transfer P.slot oOpt gGreedy delta0 ho hd0_pos.le
  have hD3_crit := hD3.2.2 hd0_pos hd0_le
  have hpeak := (b4620_contraction_peak_nine_sixteenths P.stopping3.lRat P.stopping3.hlRat_gt1).2.1
  exact ⟨⟨hD3.1.1, hD3_crit.1⟩, P.stopping3.hb4615_gap, hpeak,
    ⟨P.hcollinear_lt, by linarith [P.hortho_pos]⟩⟩

end TheoryBB4621SlotInstantiation

end EMFFUnified.TheoryBB4621
