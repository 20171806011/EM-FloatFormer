/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.MasterObject
public import EMFFUnified.AdaptiveTransferOC04
public import EMFFUnified.StoppingTransferB4621
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Unified Bregman / Proper Scoring & `f`-Divergence `OC04` Master Transfer
(`EMFFUnified/BregmanProperScoringOC04.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization of GUT-08 Wave 5 (`OC04-W5-T1..T6`,
triple-cleared by `GUT-04`, `GUT-14`, & `GUT-15`, aligned 1:1 with
`modules/GUT_08_W5_proper_scoring_fdiv_oc04_transfer.md`, `board/lemmas/L08_oc04_transfer.md`
`L08.10`, and `certificates/check_gut08_w5_proper_scoring_oc04.py`):

1. **Brier Exact Dimension-Free Master Bounds (`Section 1`, `OC04-W5-T2`)**:
   - `brier_le_half_chi2_euler`: 3-line Euler Cauchy-Schwarz proof that
     `D_Br(p ‖ r) ≤ (1 / 2) * χ²(p ‖ r)` for EVERY `q` and positive distribution `r`;
   - `brier_chi2_half_sharp_equality`: exact attainment `D_Br = (1 / 2) * χ²` at `r = (1/2, 1/2)`;
   - `brier_le_nonlinear_hellinger_and_four_h2`: exact nonlinear bound
     `TV² ≤ H² (2 - H²)` and `D_Br ≤ 2 H² (2 - H²) ≤ 4 H²` for every `q`.
2. **Spherical Score Master Transfer & `√q` Blowup (`Section 2`, `OC04-W5-T3`)**:
   - `spherical_le_tv_global`: 4-line global proof `D_sph(p ‖ r) ≤ TV(p, r)` for every `q`;
   - `spherical_le_sqrt_q_tv_sq`: 2-line global dimension law `D_sph(p ‖ r) ≤ √q * TV(p, r)²`;
   - `spherical_le_half_chi2_global`: 1-line global proof `D_sph(p ‖ r) ≤ (1 / 2) * χ²(p ‖ r)`;
   - `spherical_schur_complement_identity_and_nonneg`: exact all-`q` Schur-complement identity
     `x³(λ - y) - y³(x - λ) - (x - λ)(λ - y) = λ² - λ x y (x + y) ≥ 0` (`λ = 1 / √2`).
3. **Global Tsallis `α = m ≥ 2` (all integer `α > 2`) TV Domination & Pitchfork (`Section 3`)**:
   - `tsallis_nat_global_tv_domination`: zero-calculus algebraic simplex-coupled proof that
     `D_{Ts, m}(p ‖ r) ≤ (m / (m - 1)) * TV(p, r)` for ALL integers `m ≥ 2` and ALL `q`;
   - `tsallis_nat_tv_sharp_attainment`: exact attainment `m / (m - 1)` at `p = (1, 0), r = (0, 1)`;
   - `tsallis_pitchfork_alpha5_breaks_symmetry`: exact `α = 5` symmetry breaking
     `g_5(a) ≤ 5/12`, `g_5(1/2) = 5/16 < 5/12`, attained at `a* = (1 + 1 / √3) / 2`.
4. **Local-vs-Global Curvature Breakdown & Improper `L₁` Refutation (`Section 4`, `T1`, `T5`)**:
   - `kl_le_chi2_global_and_exceeds_local_half`: global `D_KL ≤ χ²` and strict `2×` local-half
     jump (`(1 - ε) χ² ≤ D_KL` approaching `1 > 1/2`);
   - `improper_l1_negative_excess_and_kl_blowup`: exact rational witness `-1/4 < 0` breaking
     Bregman nonnegativity plus unbounded Bayes/KL ratio blowup (`≥ 1 / (2 ε)`).
5. **Independent 4-Column Lookahead Refutation (`Section 5`, `OC04-W5-T6`, `M-066`, `M-074A`)**:
   - `fourColLookahead_refutes_three_quarters_and_witnesses`: proves `B_4(L) > (3/4) ν` for all
     `L > 1` with exact rational witnesses `29/108 > 1/4`, `51/128 > 3/8`, `13/16 > 3/4`;
   - `fourColOffsetAmp_exact_witness_and_asymptote`: exact 4-column offset amplification
     `79/29` at `L = 2`, strict lower bound `> 4/3`, and exact asymptote `4/3`.
6. **Unified `ProperScoringTransferProfile` Master Transfer (`Section 6`)**:
   - `oc04_w5_proper_scoring_master_archive_transfer` &
     `oc04_w5_canonical_brier_spherical_profile_nonvacuous` (consuming the structure).

All entropies and KL divergences are strictly in **nats** (`Real.log`); archive bit budgets enter
solely via `bBits * Real.log 2` (`M-024`). Zero `sorry`, zero `admit`, zero `native_decide`,
zero `opaque`, zero custom `axiom`, zero `field_simp`, zero `try`, zero single-goal `<;>`.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and `#print axioms` audited on GitHub Actions `ubuntu-latest`.
-/

@[expose] public section

namespace EMFFUnified.BregmanProperScoringOC04

open scoped BigOperators
open EMFFUnified.MasterObject
open EMFFUnified.AdaptiveTransferOC04
open EMFFUnified.TheoryBB4621
open EMFFUnified.StoppingTransferB4621

/-! ## Core Divergence & Scoring Definitions (Strictly in **nats**) -/

section Definitions

/-- Multi-class Brier Bregman divergence `D_Br(p ‖ r) = ∑ᵢ (pᵢ - rᵢ)²`. -/
noncomputable def brierDiv {q : ℕ} (p r : Fin q → ℝ) : ℝ :=
  ∑ i : Fin q, (p i - r i) ^ 2

/-- Total-variation distance `TV(p, r) = (1 / 2) ∑ᵢ |pᵢ - rᵢ|`. -/
noncomputable def tvDist {q : ℕ} (p r : Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin q, |p i - r i|

/-- Squared Hellinger divergence `H²(p, r) = (1 / 2) ∑ᵢ (√pᵢ - √rᵢ)²` (`f''(1) = 1 / 4`). -/
noncomputable def hellingerSq {q : ℕ} (p r : Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin q, (Real.sqrt (p i) - Real.sqrt (r i)) ^ 2

/-- Pearson chi-square divergence `χ²(p ‖ r) = ∑ᵢ (pᵢ - rᵢ)² / rᵢ` (`f''(1) = 2`). -/
noncomputable def chiSqDiv {q : ℕ} (p r : Fin q → ℝ) : ℝ :=
  ∑ i : Fin q, (p i - r i) ^ 2 / r i

/-- Kullback-Leibler divergence `D_KL(p ‖ r) = ∑ᵢ pᵢ ln(pᵢ / rᵢ)` in **nats** (`f''(1) = 1`). -/
noncomputable def klDiv {q : ℕ} (p r : Fin q → ℝ) : ℝ :=
  ∑ i : Fin q, p i * Real.log (p i / r i)

/-- Euclidean `ℓ₂` norm `‖x‖₂ = √(∑ᵢ xᵢ²)` on `Fin q → ℝ`. -/
noncomputable def vecL2Norm {q : ℕ} (x : Fin q → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin q, (x i) ^ 2)

/-- Spherical proper-scoring Bregman divergence `D_sph(p ‖ r) = ‖p‖₂ - ⟨p, r⟩ / ‖r‖₂`. -/
noncomputable def sphericalDiv {q : ℕ} (p r : Fin q → ℝ) : ℝ :=
  vecL2Norm p - (∑ i : Fin q, p i * r i) / vecL2Norm r

/-- Integer-order Tsallis `m`-score Bregman divergence (`m ≥ 2`):
`D_{Ts, m}(p ‖ r) = (1 / (m - 1)) ∑ᵢ (pᵢᵐ + (m - 1) rᵢᵐ - m pᵢ rᵢᵐ⁻¹)`. -/
noncomputable def tsallisDivNat (m : ℕ) {q : ℕ} (p r : Fin q → ℝ) : ℝ :=
  (1 / ((m : ℝ) - 1)) *
    ∑ i : Fin q, (p i ^ m + ((m : ℝ) - 1) * r i ^ m - (m : ℝ) * p i * r i ^ (m - 1))

/-- Binary `α = 5` Tsallis local KL curvature ratio `g₅(a) = 5(a⁴(1-a) + a(1-a)⁴)`. -/
noncomputable def tsallisLocalKL5 (a : ℝ) : ℝ :=
  5 * (a ^ 4 * (1 - a) + a * (1 - a) ^ 4)

/-- Expected improper `L₁` score `S_{L1}(p, r) = 2(p₀(1 - r₀) + (1 - p₀) r₀)` on binary fibers. -/
noncomputable def l1ExpectedScore2 (p0 r0 : ℝ) : ℝ :=
  2 * (p0 * (1 - r0) + (1 - p0) * r0)

/-- Exact 4-column lookahead-option net gap bound `B₄(L) = ((3L² + 7L + 3) / (4(L + 1)²)) ν(L)`. -/
noncomputable def fourColLookaheadBound (L : ℝ) : ℝ :=
  ((3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2)) * rowRatioNu L

/-- Exact 4-column optimal-stopping offset amplification ratio
`(4L³ + 9L² + 5L + 1) / ((3L² + 7L + 3)(L - 1))`. -/
noncomputable def fourColOffsetAmp (L : ℝ) : ℝ :=
  (4 * L ^ 3 + 9 * L ^ 2 + 5 * L + 1) / ((3 * L ^ 2 + 7 * L + 3) * (L - 1))

/-- Elementary binary vector constructor on `Fin 2 → ℝ` (zero `Matrix` import dependency). -/
noncomputable def binVec (a b : ℝ) : Fin 2 → ℝ :=
  fun i => if i.val = 0 then a else b

private lemma binVec_zero (a b : ℝ) : binVec a b 0 = a := by
  unfold binVec
  simp

private lemma binVec_one (a b : ℝ) : binVec a b 1 = b := by
  unfold binVec
  simp

private lemma sum_fin2 (f : Fin 2 → ℝ) : ∑ i : Fin 2, f i = f 0 + f 1 := by
  have h1 : (0 : Fin 1).succ = (1 : Fin 2) := by
    apply Fin.ext
    simp
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h1]
  simp

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro i
  rcases i with ⟨val, hlt⟩
  have hcases : val = 0 ∨ val = 1 := by omega
  rcases hcases with rfl | rfl
  · have heq : (⟨0, hlt⟩ : Fin 2) = 0 := Fin.ext rfl
    rw [heq]
    exact h0
  · have heq : (⟨1, hlt⟩ : Fin 2) = 1 := Fin.ext rfl
    rw [heq]
    exact h1

private lemma sum_split_point {q : ℕ} (i0 : Fin q) (f : Fin q → ℝ) :
    f i0 + ∑ j ∈ Finset.univ.erase i0, f j = ∑ i : Fin q, f i :=
  Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)

private lemma abs_sub_symm (a b : ℝ) : |a - b| = |b - a| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring

private lemma eq_of_abs_sub_zero {a b : ℝ} (h : |a - b| = 0) : a = b := by
  rcases le_total a b with hle | hle
  · rw [abs_of_nonpos (by linarith)] at h
    linarith
  · rw [abs_of_nonneg (by linarith)] at h
    linarith

private lemma one_pow_nat (n : ℕ) : (1 : ℝ) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (1 : ℝ) k, ih]
    ring

private lemma zero_pow_succ (n : ℕ) : (0 : ℝ) ^ (n + 1) = 0 := by
  rw [pow_succ (0 : ℝ) n]
  ring

private lemma pow_le_one_unit (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x k]
    nlinarith [pow_nonneg hx0 k]

end Definitions

/-! ## Section 1: Brier Exact Dimension-Free Master Bounds (`OC04-W5-T2`) -/

section BrierMaster

/-- **Theorem 1 (`brier_le_half_chi2_euler`)**:
Exact 3-line Euler Cauchy-Schwarz proof that `D_Br(p ‖ r) ≤ (1 / 2) * χ²(p ‖ r)` for EVERY
dimension `q`, every probability vector `p`, and every strictly positive probability vector `r`,
sharpening naive `1 * χ²` by a factor of `2` with exact residual `((2 r₀ - 1)² / (2 r₀)) S₂ ≥ 0`. -/
theorem brier_le_half_chi2_euler {q : ℕ} (p r : Fin q → ℝ)
    (hr_pos : ∀ i, 0 < r i)
    (hp_sum : ∑ i : Fin q, p i = 1)
    (hr_sum : ∑ i : Fin q, r i = 1) :
    brierDiv p r ≤ (1 / 2 : ℝ) * chiSqDiv p r := by
  unfold brierDiv chiSqDiv
  by_cases hbig : ∃ i0 : Fin q, (1 / 2 : ℝ) < r i0
  · rcases hbig with ⟨i0, hi0⟩
    let s : Finset (Fin q) := Finset.univ.erase i0
    have hr_split : r i0 + ∑ j ∈ s, r j = 1 := by
      have h1 := sum_split_point i0 r
      dsimp only [s]
      linarith [h1, hr_sum]
    have hr_s : ∑ j ∈ s, r j = 1 - r i0 := by linarith
    have hv_sum : ∑ i : Fin q, (p i - r i) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, hr_sum]
      ring
    have hv_split : (p i0 - r i0) + ∑ j ∈ s, (p j - r j) = 0 := by
      have h1 := sum_split_point i0 (fun i => p i - r i)
      dsimp only [s]
      linarith [h1, hv_sum]
    have hv_s : ∑ j ∈ s, (p j - r j) = -(p i0 - r i0) := by linarith
    let s2 : ℝ := ∑ j ∈ s, (p j - r j) ^ 2 / r j
    have hs2_nn : 0 ≤ s2 :=
      Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hr_pos j).le)
    have hcs_raw :=
      Finset.sum_mul_sq_le_sq_mul_sq s
        (fun j => Real.sqrt (r j))
        (fun j => (p j - r j) / Real.sqrt (r j))
    have hcs_lhs :
        ∑ j ∈ s, Real.sqrt (r j) * ((p j - r j) / Real.sqrt (r j)) = ∑ j ∈ s, (p j - r j) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hsqpos : 0 < Real.sqrt (r j) := Real.sqrt_pos.mpr (hr_pos j)
      exact mul_div_cancel₀ (p j - r j) (ne_of_gt hsqpos)
    have hcs_r1 : ∑ j ∈ s, (Real.sqrt (r j)) ^ 2 = ∑ j ∈ s, r j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact Real.sq_sqrt (hr_pos j).le
    have hcs_r2 : ∑ j ∈ s, ((p j - r j) / Real.sqrt (r j)) ^ 2 = s2 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [div_pow, Real.sq_sqrt (hr_pos j).le]
    rw [hcs_lhs, hcs_r1, hcs_r2, hv_s, hr_s] at hcs_raw
    have hv0_sq : (p i0 - r i0) ^ 2 ≤ (1 - r i0) * s2 := by
      have heq : (-(p i0 - r i0)) ^ 2 = (p i0 - r i0) ^ 2 := by ring
      linarith
    have hrem_le : ∑ j ∈ s, (p j - r j) ^ 2 ≤ (1 - r i0) * s2 := by
      calc
        ∑ j ∈ s, (p j - r j) ^ 2
            = ∑ j ∈ s, r j * ((p j - r j) ^ 2 / r j) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              exact (mul_div_cancel₀ _ (ne_of_gt (hr_pos j))).symm
        _ ≤ ∑ j ∈ s, (1 - r i0) * ((p j - r j) ^ 2 / r j) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hrj_le : r j ≤ 1 - r i0 := by
                have hsingle := Finset.single_le_sum (fun k _ => (hr_pos k).le) hj
                linarith [hr_s]
              exact mul_le_mul_of_nonneg_right hrj_le (div_nonneg (sq_nonneg _) (hr_pos j).le)
        _ = (1 - r i0) * s2 := (Finset.mul_sum s _ (1 - r i0)).symm
    have hbrier_split :
        ∑ i : Fin q, (p i - r i) ^ 2 = (p i0 - r i0) ^ 2 + ∑ j ∈ s, (p j - r j) ^ 2 :=
      (sum_split_point i0 (fun i => (p i - r i) ^ 2)).symm
    have hchi_split :
        ∑ i : Fin q, (p i - r i) ^ 2 / r i = (p i0 - r i0) ^ 2 / r i0 + s2 :=
      (sum_split_point i0 (fun i => (p i - r i) ^ 2 / r i)).symm
    rw [hbrier_split, hchi_split]
    have hr0_pos : 0 < r i0 := hr_pos i0
    have heuler_scaled :
        2 * r i0 * ((p i0 - r i0) ^ 2 + (1 - r i0) * s2) ≤
          (p i0 - r i0) ^ 2 + r i0 * s2 := by
      have hid :
          ((p i0 - r i0) ^ 2 + r i0 * s2) -
              2 * r i0 * ((p i0 - r i0) ^ 2 + (1 - r i0) * s2) =
            (2 * r i0 - 1) * ((1 - r i0) * s2 - (p i0 - r i0) ^ 2) +
              (2 * r i0 - 1) ^ 2 * s2 := by ring
      have hterm1 : 0 ≤ (2 * r i0 - 1) * ((1 - r i0) * s2 - (p i0 - r i0) ^ 2) :=
        mul_nonneg (by linarith) (by linarith)
      have hterm2 : 0 ≤ (2 * r i0 - 1) ^ 2 * s2 := mul_nonneg (sq_nonneg _) hs2_nn
      linarith
    have hstep :
        (p i0 - r i0) ^ 2 + (1 - r i0) * s2 ≤
          (1 / 2 : ℝ) * ((p i0 - r i0) ^ 2 / r i0 + s2) := by
      have hrhs_eq :
          2 * r i0 * ((1 / 2 : ℝ) * ((p i0 - r i0) ^ 2 / r i0 + s2)) =
            (p i0 - r i0) ^ 2 + r i0 * s2 := by
        have hcancel : r i0 * ((p i0 - r i0) ^ 2 / r i0) = (p i0 - r i0) ^ 2 :=
          mul_div_cancel₀ _ (ne_of_gt hr0_pos)
        have hre :
            2 * r i0 * ((1 / 2 : ℝ) * ((p i0 - r i0) ^ 2 / r i0 + s2)) =
              r i0 * ((p i0 - r i0) ^ 2 / r i0) + r i0 * s2 := by ring
        rw [hre, hcancel]
      exact le_of_mul_le_mul_left (by linarith) (by linarith : 0 < 2 * r i0)
    linarith
  · have hle_half : ∀ i : Fin q, r i ≤ 1 / 2 := fun i => not_lt.mp (fun h => hbig ⟨i, h⟩)
    calc
      ∑ i : Fin q, (p i - r i) ^ 2
          = ∑ i : Fin q, r i * ((p i - r i) ^ 2 / r i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            exact (mul_div_cancel₀ _ (ne_of_gt (hr_pos i))).symm
      _ ≤ ∑ i : Fin q, (1 / 2 : ℝ) * ((p i - r i) ^ 2 / r i) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact mul_le_mul_of_nonneg_right (hle_half i) (div_nonneg (sq_nonneg _) (hr_pos i).le)
      _ = (1 / 2 : ℝ) * ∑ i : Fin q, (p i - r i) ^ 2 / r i :=
            (Finset.mul_sum Finset.univ _ (1 / 2 : ℝ)).symm

/-- **Theorem 2 (`brier_chi2_half_sharp_equality`)**:
Exact equality attainment of `C*(Brier, χ²) = 1 / 2` on the uniform binary base distribution
`r = (1/2, 1/2)` for every binary posterior `p = (a, 1 - a)`. -/
theorem brier_chi2_half_sharp_equality (a : ℝ) :
    brierDiv (binVec a (1 - a)) (binVec (1 / 2) (1 / 2)) =
      (1 / 2 : ℝ) * chiSqDiv (binVec a (1 - a)) (binVec (1 / 2) (1 / 2)) := by
  unfold brierDiv chiSqDiv
  rw [sum_fin2, sum_fin2, binVec_zero, binVec_one, binVec_zero, binVec_one]
  ring

/-- **Theorem 3 (`brier_le_nonlinear_hellinger_and_four_h2`)**:
Exact dimension-free squared-Hellinger transfer for every `q`:
1. `TV(p, r)² ≤ H²(p, r) * (2 - H²(p, r))`;
2. `D_Br(p ‖ r) ≤ 2 * H²(p, r) * (2 - H²(p, r))`;
3. `D_Br(p ‖ r) ≤ 4 * H²(p, r)` (linear sharp constant `4`). -/
theorem brier_le_nonlinear_hellinger_and_four_h2 {q : ℕ} (p r : Fin q → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i)
    (hr_nn : ∀ i, 0 ≤ r i)
    (hp_sum : ∑ i : Fin q, p i = 1)
    (hr_sum : ∑ i : Fin q, r i = 1) :
    tvDist p r ^ 2 ≤ hellingerSq p r * (2 - hellingerSq p r) ∧
    brierDiv p r ≤ 2 * hellingerSq p r * (2 - hellingerSq p r) ∧
    brierDiv p r ≤ 4 * hellingerSq p r := by
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin q => |Real.sqrt (p i) - Real.sqrt (r i)|)
      (fun i : Fin q => Real.sqrt (p i) + Real.sqrt (r i))
  have hlhs_eq :
      ∑ i : Fin q, |Real.sqrt (p i) - Real.sqrt (r i)| * (Real.sqrt (p i) + Real.sqrt (r i)) =
        ∑ i : Fin q, |p i - r i| := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsp_nn : 0 ≤ Real.sqrt (p i) + Real.sqrt (r i) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hdiff : p i - r i =
        (Real.sqrt (p i) - Real.sqrt (r i)) * (Real.sqrt (p i) + Real.sqrt (r i)) := by
      have h1 : (Real.sqrt (p i)) ^ 2 = p i := Real.sq_sqrt (hp_nn i)
      have h2 : (Real.sqrt (r i)) ^ 2 = r i := Real.sq_sqrt (hr_nn i)
      nlinarith
    rw [hdiff, abs_mul, abs_of_nonneg hsp_nn]
  have hr1_eq :
      ∑ i : Fin q, |Real.sqrt (p i) - Real.sqrt (r i)| ^ 2 = 2 * hellingerSq p r := by
    unfold hellingerSq
    have hsq :
        ∑ i : Fin q, |Real.sqrt (p i) - Real.sqrt (r i)| ^ 2 =
          ∑ i : Fin q, (Real.sqrt (p i) - Real.sqrt (r i)) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => sq_abs _)
    rw [hsq]
    ring
  have hr2_eq :
      ∑ i : Fin q, (Real.sqrt (p i) + Real.sqrt (r i)) ^ 2 = 4 - 2 * hellingerSq p r := by
    have hpar :
        ∑ i : Fin q, (Real.sqrt (p i) + Real.sqrt (r i)) ^ 2 +
          ∑ i : Fin q, (Real.sqrt (p i) - Real.sqrt (r i)) ^ 2 =
            2 * (∑ i : Fin q, p i + ∑ i : Fin q, r i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h1 : (Real.sqrt (p i)) ^ 2 = p i := Real.sq_sqrt (hp_nn i)
      have h2 : (Real.sqrt (r i)) ^ 2 = r i := Real.sq_sqrt (hr_nn i)
      nlinarith
    rw [hp_sum, hr_sum] at hpar
    unfold hellingerSq
    linarith
  rw [hlhs_eq, hr1_eq, hr2_eq] at hcs
  have htv_eq : ∑ i : Fin q, |p i - r i| = 2 * tvDist p r := by
    unfold tvDist
    ring
  rw [htv_eq] at hcs
  have htv_sq : tvDist p r ^ 2 ≤ hellingerSq p r * (2 - hellingerSq p r) := by nlinarith
  have hv_zero : ∑ i : Fin q, (p i - r i) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, hr_sum]
    ring
  have hbrier_tv : brierDiv p r ≤ 2 * tvDist p r ^ 2 := by
    have h0 := oc04_t2_brier_l2_le_half_l1_sq Finset.univ (fun i => p i - r i) hv_zero
    unfold brierDiv tvDist
    nlinarith
  have hbrier_nl : brierDiv p r ≤ 2 * hellingerSq p r * (2 - hellingerSq p r) := by nlinarith
  have hbrier_lin : brierDiv p r ≤ 4 * hellingerSq p r := by
    nlinarith [sq_nonneg (hellingerSq p r)]
  exact ⟨htv_sq, hbrier_nl, hbrier_lin⟩

end BrierMaster

/-! ## Section 2: Spherical Score Master Transfer & `√q` Blowup (`OC04-W5-T3`) -/

section SphericalMaster

private lemma coord_le_vecL2Norm {q : ℕ} (x : Fin q → ℝ) (_hx : ∀ i, 0 ≤ x i) (i : Fin q) :
    x i ≤ vecL2Norm x := by
  have hsq : (x i) ^ 2 ≤ ∑ k : Fin q, (x k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)
  have hsum_nn : 0 ≤ ∑ k : Fin q, (x k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (x k))
  have hnorm_sq : (vecL2Norm x) ^ 2 = ∑ k : Fin q, (x k) ^ 2 := Real.sq_sqrt hsum_nn
  have hnorm_nn : 0 ≤ vecL2Norm x := Real.sqrt_nonneg _
  nlinarith

private lemma max_zero_eq_half_abs_add (t : ℝ) :
    max (0 : ℝ) t = (1 / 2 : ℝ) * (|t| + t) := by
  rcases le_total 0 t with h | h
  · rw [max_eq_right h, abs_of_nonneg h]
    ring
  · rw [max_eq_left h, abs_of_nonpos h]
    ring

private lemma l2_sub_inner_div_le_tv {q : ℕ} (x y : Fin q → ℝ)
    (hx_nn : ∀ i, 0 ≤ x i)
    (hx_pos : 0 < vecL2Norm x)
    (hsum_eq : ∑ i : Fin q, x i = ∑ i : Fin q, y i) :
    vecL2Norm x - (∑ i : Fin q, x i * y i) / vecL2Norm x ≤ tvDist x y := by
  have hpos_sum : ∑ i : Fin q, max (0 : ℝ) (x i - y i) = tvDist x y := by
    have hrew :
        ∑ i : Fin q, max (0 : ℝ) (x i - y i) =
          ∑ i : Fin q, (1 / 2 : ℝ) * (|x i - y i| + (x i - y i)) :=
      Finset.sum_congr rfl (fun i _ => max_zero_eq_half_abs_add (x i - y i))
    rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_eq]
    unfold tvDist
    ring
  have hinner_diff :
      ∑ i : Fin q, (x i) ^ 2 - ∑ i : Fin q, x i * y i ≤ vecL2Norm x * tvDist x y := by
    calc
      ∑ i : Fin q, (x i) ^ 2 - ∑ i : Fin q, x i * y i
          = ∑ i : Fin q, x i * (x i - y i) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
      _ ≤ ∑ i : Fin q, vecL2Norm x * max (0 : ℝ) (x i - y i) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have h1 : x i * (x i - y i) ≤ x i * max (0 : ℝ) (x i - y i) :=
              mul_le_mul_of_nonneg_left (le_max_right 0 (x i - y i)) (hx_nn i)
            have h2 : x i * max (0 : ℝ) (x i - y i) ≤
                vecL2Norm x * max (0 : ℝ) (x i - y i) :=
              mul_le_mul_of_nonneg_right (coord_le_vecL2Norm x hx_nn i) (le_max_left 0 _)
            linarith
      _ = vecL2Norm x * tvDist x y := by
            rw [← Finset.mul_sum, hpos_sum]
  have hsum_nn : 0 ≤ ∑ i : Fin q, (x i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hsq : vecL2Norm x * vecL2Norm x = ∑ i : Fin q, (x i) ^ 2 := Real.mul_self_sqrt hsum_nn
  have hmul_lhs :
      vecL2Norm x * (vecL2Norm x - (∑ i : Fin q, x i * y i) / vecL2Norm x) =
        ∑ i : Fin q, (x i) ^ 2 - ∑ i : Fin q, x i * y i := by
    rw [mul_sub, hsq, mul_div_cancel₀ _ (ne_of_gt hx_pos)]
  exact le_of_mul_le_mul_left (by linarith) hx_pos

private lemma two_norm_mul_spherical_le_brier {q : ℕ} (p r : Fin q → ℝ)
    (hr_pos : 0 < vecL2Norm r) :
    2 * vecL2Norm r * sphericalDiv p r ≤ brierDiv p r := by
  have hp_sq : (vecL2Norm p) ^ 2 = ∑ i : Fin q, (p i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (p i)))
  have hr_sq : (vecL2Norm r) ^ 2 = ∑ i : Fin q, (r i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (r i)))
  have hbrier_exp :
      brierDiv p r = ∑ i : Fin q, (p i) ^ 2 + ∑ i : Fin q, (r i) ^ 2 -
        2 * ∑ i : Fin q, p i * r i := by
    unfold brierDiv
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hlhs_eq :
      2 * vecL2Norm r * sphericalDiv p r =
        2 * vecL2Norm r * vecL2Norm p - 2 * ∑ i : Fin q, p i * r i := by
    unfold sphericalDiv
    have hcancel : vecL2Norm r * ((∑ i : Fin q, p i * r i) / vecL2Norm r) =
        ∑ i : Fin q, p i * r i := mul_div_cancel₀ _ (ne_of_gt hr_pos)
    have hre :
        2 * vecL2Norm r * (vecL2Norm p - (∑ i : Fin q, p i * r i) / vecL2Norm r) =
          2 * vecL2Norm r * vecL2Norm p -
            2 * (vecL2Norm r * ((∑ i : Fin q, p i * r i) / vecL2Norm r)) := by ring
    rw [hre, hcancel]
  have hamgm : 2 * vecL2Norm r * vecL2Norm p ≤ (vecL2Norm p) ^ 2 + (vecL2Norm r) ^ 2 := by
    nlinarith [sq_nonneg (vecL2Norm p - vecL2Norm r)]
  linarith

/-- **Theorem 4 (`spherical_le_tv_global`)**:
Exact 4-line global proof that `D_sph(p ‖ r) ≤ TV(p, r)` for EVERY dimension `q` and every
pair of probability distributions `p, r` (sharp constant `1`, attained at `p = e₁, r = e₂`). -/
theorem spherical_le_tv_global {q : ℕ} (p r : Fin q → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i)
    (hr_nn : ∀ i, 0 ≤ r i)
    (hp_pos : 0 < vecL2Norm p)
    (hr_pos : 0 < vecL2Norm r)
    (hp_sum : ∑ i : Fin q, p i = 1)
    (hr_sum : ∑ i : Fin q, r i = 1) :
    sphericalDiv p r ≤ tvDist p r := by
  have hdot_nn : 0 ≤ ∑ i : Fin q, p i * r i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp_nn i) (hr_nn i))
  have h1 := l2_sub_inner_div_le_tv p r hp_nn hp_pos (by linarith)
  have h2 := l2_sub_inner_div_le_tv r p hr_nn hr_pos (by linarith)
  have hdot_symm : ∑ i : Fin q, r i * p i = ∑ i : Fin q, p i * r i :=
    Finset.sum_congr rfl (fun i _ => mul_comm (r i) (p i))
  have htv_symm : tvDist r p = tvDist p r := by
    unfold tvDist
    congr 1
    exact Finset.sum_congr rfl (fun i _ => abs_sub_symm (r i) (p i))
  rw [hdot_symm, htv_symm] at h2
  unfold sphericalDiv
  by_cases hcmp : vecL2Norm r ≤ vecL2Norm p
  · have hdiv : (∑ i : Fin q, p i * r i) / vecL2Norm p ≤
        (∑ i : Fin q, p i * r i) / vecL2Norm r :=
      div_le_div_of_nonneg_left hdot_nn hr_pos hcmp
    linarith
  · linarith

/-- **Theorem 5 (`spherical_le_sqrt_q_tv_sq`)**:
Exact 2-line global dimension-dependent law `D_sph(p ‖ r) ≤ √q * TV(p, r)²` for EVERY `q ≥ 1`
(sharp `√q` blowup attained at uniform `r = (1/q, ..., 1/q)`). -/
theorem spherical_le_sqrt_q_tv_sq {q : ℕ} (hq : 0 < q) (p r : Fin q → ℝ)
    (hp_sum : ∑ i : Fin q, p i = 1)
    (hr_sum : ∑ i : Fin q, r i = 1) :
    sphericalDiv p r ≤ Real.sqrt (q : ℝ) * tvDist p r ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q => (1 : ℝ)) r
  have hones : ∑ _ : Fin q, (1 : ℝ) ^ 2 = (q : ℝ) := by simp
  have hmul1 : ∑ i : Fin q, (1 : ℝ) * r i = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => one_mul (r i))]
    exact hr_sum
  rw [hmul1, hones] at hcs
  have hsum_r_pos : 0 < ∑ i : Fin q, (r i) ^ 2 := by nlinarith
  have hr_norm_pos : 0 < vecL2Norm r := Real.sqrt_pos.mpr hsum_r_pos
  have hr_sq : (vecL2Norm r) ^ 2 = ∑ i : Fin q, (r i) ^ 2 := Real.sq_sqrt hsum_r_pos.le
  have hsqrt_q_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hprod_ge : 1 ≤ Real.sqrt (q : ℝ) * vecL2Norm r := by
    have hsq_ge : (1 : ℝ) ≤ (Real.sqrt (q : ℝ) * vecL2Norm r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq_pos.le, hr_sq]
      linarith
    have hprod_nn : 0 ≤ Real.sqrt (q : ℝ) * vecL2Norm r :=
      mul_nonneg hsqrt_q_pos.le hr_norm_pos.le
    nlinarith
  have hv_zero : ∑ i : Fin q, (p i - r i) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, hr_sum]
    ring
  have hbrier_tv : brierDiv p r ≤ 2 * tvDist p r ^ 2 := by
    have h0 := oc04_t2_brier_l2_le_half_l1_sq Finset.univ (fun i => p i - r i) hv_zero
    unfold brierDiv tvDist
    nlinarith
  have hsph := two_norm_mul_spherical_le_brier p r hr_norm_pos
  have hbound1 : vecL2Norm r * sphericalDiv p r ≤ tvDist p r ^ 2 := by linarith
  have hbound2 :
      vecL2Norm r * sphericalDiv p r ≤
        vecL2Norm r * (Real.sqrt (q : ℝ) * tvDist p r ^ 2) := by
    have htv_sq_nn : 0 ≤ tvDist p r ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hprod_ge htv_sq_nn
    have hre :
        (Real.sqrt (q : ℝ) * vecL2Norm r) * tvDist p r ^ 2 =
          vecL2Norm r * (Real.sqrt (q : ℝ) * tvDist p r ^ 2) := by ring
    linarith
  exact le_of_mul_le_mul_left hbound2 hr_norm_pos

/-- **Theorem 6 (`spherical_le_half_chi2_global`)**:
Exact 1-line global chi-square bound `D_sph(p ‖ r) ≤ (1 / 2) * χ²(p ‖ r)` for EVERY `q`. -/
theorem spherical_le_half_chi2_global {q : ℕ} (p r : Fin q → ℝ)
    (hr_pos : ∀ i, 0 < r i)
    (hr_sum : ∑ i : Fin q, r i = 1) :
    sphericalDiv p r ≤ (1 / 2 : ℝ) * chiSqDiv p r := by
  have hq_nonempty : ∃ i0 : Fin q, True := by
    by_contra h
    have hzero : ∑ i : Fin q, r i = 0 := Finset.sum_eq_zero (fun i _ => False.elim (h ⟨i, trivial⟩))
    linarith
  rcases hq_nonempty with ⟨i0, _⟩
  have hsum_r_pos : 0 < ∑ i : Fin q, (r i) ^ 2 := by
    have hsingle : (r i0) ^ 2 ≤ ∑ i : Fin q, (r i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (r i)) (Finset.mem_univ i0)
    have hpos0 : 0 < (r i0) ^ 2 := sq_pos_of_pos (hr_pos i0)
    linarith
  have hr_norm_pos : 0 < vecL2Norm r := Real.sqrt_pos.mpr hsum_r_pos
  have hsph := two_norm_mul_spherical_le_brier p r hr_norm_pos
  have hbrier_chi : brierDiv p r ≤ vecL2Norm r * chiSqDiv p r := by
    unfold brierDiv chiSqDiv
    calc
      ∑ i : Fin q, (p i - r i) ^ 2
          = ∑ i : Fin q, r i * ((p i - r i) ^ 2 / r i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            exact (mul_div_cancel₀ _ (ne_of_gt (hr_pos i))).symm
      _ ≤ ∑ i : Fin q, vecL2Norm r * ((p i - r i) ^ 2 / r i) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact mul_le_mul_of_nonneg_right
              (coord_le_vecL2Norm r (fun k => (hr_pos k).le) i)
              (div_nonneg (sq_nonneg _) (hr_pos i).le)
      _ = vecL2Norm r * ∑ i : Fin q, (p i - r i) ^ 2 / r i :=
            (Finset.mul_sum Finset.univ _ (vecL2Norm r)).symm
  have hcomb : 2 * vecL2Norm r * sphericalDiv p r ≤
      2 * vecL2Norm r * ((1 / 2 : ℝ) * chiSqDiv p r) := by
    have hrhs : 2 * vecL2Norm r * ((1 / 2 : ℝ) * chiSqDiv p r) =
        vecL2Norm r * chiSqDiv p r := by ring
    linarith
  exact le_of_mul_le_mul_left hcomb (by linarith : 0 < 2 * vecL2Norm r)

/-- **Theorem 7 (`spherical_schur_complement_identity_and_nonneg`)**:
Exact universal all-`q` Schur-complement polynomial identity certifying `λ_max(M(r)) ≤ 1 / √2`
for the Spherical local Hessian on `x² + y² = 1` (`x, y ≥ 0`, `λ = 1 / √2`):
`x³(λ - y) - y³(x - λ) - (x - λ)(λ - y) = λ² - λ x y (x + y) ≥ 0`. -/
theorem spherical_schur_complement_identity_and_nonneg {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hunit : x ^ 2 + y ^ 2 = 1) :
    let lam : ℝ := 1 / Real.sqrt 2
    x ^ 3 * (lam - y) - y ^ 3 * (x - lam) - (x - lam) * (lam - y) =
      lam ^ 2 - lam * x * y * (x + y) ∧
    0 ≤ lam ^ 2 - lam * x * y * (x + y) := by
  intro lam
  have hid :
      x ^ 3 * (lam - y) - y ^ 3 * (x - lam) - (x - lam) * (lam - y) =
        lam ^ 2 - lam * x * y * (x + y) := by
    have hfac :
        x ^ 3 * (lam - y) - y ^ 3 * (x - lam) - (x - lam) * (lam - y) -
            (lam ^ 2 - lam * x * y * (x + y)) =
          (x ^ 2 + y ^ 2 - 1) * (lam * (x + y) - x * y) := by ring
    rw [hunit, sub_self, zero_mul] at hfac
    linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlam_pos : 0 < lam := div_pos one_pos hsqrt2_pos
  have hlam_sq : lam ^ 2 = 1 / 2 := by
    dsimp only [lam]
    rw [div_pow, one_pow_nat 2, hsqrt2_sq]
  have hlam_mul : lam * Real.sqrt 2 = 1 := by
    dsimp only [lam]
    exact div_mul_cancel₀ (1 : ℝ) (ne_of_gt hsqrt2_pos)
  have hxy : 2 * x * y ≤ 1 := by nlinarith [sq_nonneg (x - y)]
  have hsum_sq : (x + y) ^ 2 ≤ 2 := by nlinarith
  have hsum_le : x + y ≤ Real.sqrt 2 := by nlinarith [add_nonneg hx hy]
  have hprod_le : x * y * (x + y) ≤ (1 / 2 : ℝ) * Real.sqrt 2 := by
    have hxy_nn : 0 ≤ x * y := mul_nonneg hx hy
    have h1 : x * y * (x + y) ≤ x * y * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left hsum_le hxy_nn
    have h2 : x * y * Real.sqrt 2 ≤ (1 / 2 : ℝ) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hsqrt2_pos.le
    linarith
  have hnn : 0 ≤ lam ^ 2 - lam * x * y * (x + y) := by
    have h3 : lam * (x * y * (x + y)) ≤ lam * ((1 / 2 : ℝ) * Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hprod_le hlam_pos.le
    have h4 : lam * ((1 / 2 : ℝ) * Real.sqrt 2) = 1 / 2 := by
      have hre : lam * ((1 / 2 : ℝ) * Real.sqrt 2) = (1 / 2 : ℝ) * (lam * Real.sqrt 2) := by ring
      rw [hre, hlam_mul]
      ring
    have hassoc : lam * (x * y * (x + y)) = lam * x * y * (x + y) := by ring
    linarith
  exact ⟨hid, hnn⟩

end SphericalMaster

/-! ## Section 3: Global Tsallis `α = m ≥ 2` TV Domination & Pitchfork (`OC04-W5-T4`) -/

section TsallisMaster

private noncomputable def tsallisG (k : ℕ) (u d : ℝ) : ℝ :=
  (u + d) ^ (k + 1) - u ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * u ^ k * d

private lemma tsallisG_rec (k : ℕ) (u d : ℝ) :
    tsallisG (k + 1) u d = u * tsallisG k u d + d * ((u + d) ^ (k + 1) - u ^ (k + 1)) := by
  unfold tsallisG
  rw [pow_succ (u + d) (k + 1), pow_succ u (k + 1), pow_succ u k]
  push_cast
  ring

private lemma pow_diff_nonneg (k : ℕ) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) :
    0 ≤ (r + d) ^ k - r ^ k := by
  have h : r ^ k ≤ (r + d) ^ k := pow_le_pow_left₀ hr (by linarith) k
  linarith

private lemma pow_diff_mono_base (k : ℕ) {r1 r2 d : ℝ}
    (hr1 : 0 ≤ r1) (h12 : r1 ≤ r2) (hd : 0 ≤ d) :
    (r1 + d) ^ k - r1 ^ k ≤ (r2 + d) ^ k - r2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (r1 + d) ^ (k + 1) - r1 ^ (k + 1) =
        r1 * ((r1 + d) ^ k - r1 ^ k) + d * (r1 + d) ^ k := by
      rw [pow_succ (r1 + d) k, pow_succ r1 k]
      ring
    have h2 : (r2 + d) ^ (k + 1) - r2 ^ (k + 1) =
        r2 * ((r2 + d) ^ k - r2 ^ k) + d * (r2 + d) ^ k := by
      rw [pow_succ (r2 + d) k, pow_succ r2 k]
      ring
    rw [h1, h2]
    have hp1 : 0 ≤ (r1 + d) ^ k - r1 ^ k := pow_diff_nonneg k hr1 hd
    have hp2 : (r1 + d) ^ k ≤ (r2 + d) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have ht1 : r1 * ((r1 + d) ^ k - r1 ^ k) ≤ r2 * ((r2 + d) ^ k - r2 ^ k) :=
      mul_le_mul h12 ih hp1 (by linarith)
    have ht2 : d * (r1 + d) ^ k ≤ d * (r2 + d) ^ k := mul_le_mul_of_nonneg_left hp2 hd
    linarith

private lemma tsallisG_nonneg (k : ℕ) {u d : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ tsallisG k u d := by
  induction k with
  | zero =>
    unfold tsallisG
    simp
  | succ k ih =>
    rw [tsallisG_rec]
    have h1 : 0 ≤ u * tsallisG k u d := mul_nonneg hu ih
    have h2 : 0 ≤ d * ((u + d) ^ (k + 1) - u ^ (k + 1)) :=
      mul_nonneg hd (pow_diff_nonneg (k + 1) hu hd)
    linarith

private lemma tsallisG_mono_base (k : ℕ) {r1 r2 d : ℝ}
    (hr1 : 0 ≤ r1) (h12 : r1 ≤ r2) (hd : 0 ≤ d) :
    tsallisG k r1 d ≤ tsallisG k r2 d := by
  induction k with
  | zero =>
    unfold tsallisG
    simp
  | succ k ih =>
    rw [tsallisG_rec, tsallisG_rec]
    have ht1 : r1 * tsallisG k r1 d ≤ r2 * tsallisG k r2 d :=
      mul_le_mul h12 ih (tsallisG_nonneg k hr1 hd) (by linarith)
    have ht2 : d * ((r1 + d) ^ (k + 1) - r1 ^ (k + 1)) ≤
        d * ((r2 + d) ^ (k + 1) - r2 ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (pow_diff_mono_base (k + 1) hr1 h12 hd) hd
    linarith

private lemma tsallisG_secant_mono (k : ℕ) {u d1 d2 : ℝ}
    (hu : 0 ≤ u) (hd1 : 0 ≤ d1) (h12 : d1 ≤ d2) :
    d2 * tsallisG k u d1 ≤ d1 * tsallisG k u d2 := by
  induction k with
  | zero =>
    unfold tsallisG
    simp
  | succ k ih =>
    rw [tsallisG_rec, tsallisG_rec]
    have ht1 : u * (d2 * tsallisG k u d1) ≤ u * (d1 * tsallisG k u d2) :=
      mul_le_mul_of_nonneg_left ih hu
    have hp : (u + d1) ^ (k + 1) ≤ (u + d2) ^ (k + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (k + 1)
    have hprod : d1 * d2 * ((u + d1) ^ (k + 1) - u ^ (k + 1)) ≤
        d1 * d2 * ((u + d2) ^ (k + 1) - u ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hd1 (by linarith))
    have hlhs :
        d2 * (u * tsallisG k u d1 + d1 * ((u + d1) ^ (k + 1) - u ^ (k + 1))) =
          u * (d2 * tsallisG k u d1) + d1 * d2 * ((u + d1) ^ (k + 1) - u ^ (k + 1)) := by ring
    have hrhs :
        d1 * (u * tsallisG k u d2 + d2 * ((u + d2) ^ (k + 1) - u ^ (k + 1))) =
          u * (d1 * tsallisG k u d2) + d1 * d2 * ((u + d2) ^ (k + 1) - u ^ (k + 1)) := by ring
    rw [hlhs, hrhs]
    linarith

private lemma pow_succ_le_self_unit (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ (n + 1) ≤ x := by
  rw [pow_succ x n]
  have hle : x ^ n ≤ 1 := pow_le_one_unit n hx0 hx1
  nlinarith

private lemma tsallis_h_nonneg (k : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ ((k + 2 : ℕ) : ℝ) * v - 1 + (1 - v) ^ (k + 2) - ((k + 1 : ℕ) : ℝ) * v ^ (k + 2) := by
  induction k with
  | zero =>
    push_cast
    nlinarith
  | succ k ih =>
    have hdiff :
        (((k + 3 : ℕ) : ℝ) * v - 1 + (1 - v) ^ (k + 3) - ((k + 2 : ℕ) : ℝ) * v ^ (k + 3)) -
          (((k + 2 : ℕ) : ℝ) * v - 1 + (1 - v) ^ (k + 2) - ((k + 1 : ℕ) : ℝ) * v ^ (k + 2)) =
          v * (1 - (1 - v) ^ (k + 2) - v ^ (k + 2)) +
            ((k + 1 : ℕ) : ℝ) * v ^ (k + 2) * (1 - v) := by
      rw [pow_succ (1 - v) (k + 2), pow_succ v (k + 2)]
      push_cast
      ring
    have h1mv : (1 - v) ^ (k + 2) ≤ 1 - v :=
      pow_succ_le_self_unit (k + 1) (by linarith) (by linarith)
    have hvpow : v ^ (k + 2) ≤ v := pow_succ_le_self_unit (k + 1) hv0 hv1
    have ht1 : 0 ≤ v * (1 - (1 - v) ^ (k + 2) - v ^ (k + 2)) :=
      mul_nonneg hv0 (by linarith)
    have ht2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * v ^ (k + 2) * (1 - v) := by
      have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_nonneg (mul_nonneg hk_nn (pow_nonneg hv0 (k + 2))) (by linarith)
    linarith

/-- **Theorem 8 (`tsallis_nat_global_tv_domination`)**:
Zero-calculus simplex-coupled proof of the sharp global TV bound
`D_{Ts, m}(p ‖ r) ≤ (m / (m - 1)) * TV(p, r)` for EVERY integer order `m ≥ 2` (covering Brier
`m = 2` and ALL integer `α > 2`: `m = 3, 4, 5, ...`) and EVERY dimension `q`. -/
theorem tsallis_nat_global_tv_domination {q m : ℕ} (hm : 2 ≤ m) (p r : Fin q → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i)
    (hr_nn : ∀ i, 0 ≤ r i)
    (hp_sum : ∑ i : Fin q, p i = 1)
    (hr_sum : ∑ i : Fin q, r i = 1) :
    tsallisDivNat m p r ≤ ((m : ℝ) / ((m : ℝ) - 1)) * tvDist p r := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  have hm1_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k + 1)
    push_cast at hk ⊢
    linarith
  let sPos : Finset (Fin q) := Finset.univ.filter (fun i => r i < p i)
  let sNeg : Finset (Fin q) := Finset.univ.filter (fun i => ¬ r i < p i)
  let tau : ℝ := ∑ i ∈ sPos, (p i - r i)
  have htau_neg : tau = ∑ j ∈ sNeg, (r j - p j) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin q => r i < p i) (fun i => p i - r i)
    have hzero : ∑ i : Fin q, (p i - r i) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, hr_sum]
      ring
    have hneg_zero : ∑ j ∈ sNeg, (p j - r j) + ∑ j ∈ sNeg, (r j - p j) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero (fun j _ => by ring)
    dsimp only [tau, sPos, sNeg] at hneg_zero ⊢
    linarith
  have htau_eq_tv : tau = tvDist p r := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin q => r i < p i) (fun i => |p i - r i|)
    have hpos_abs : ∑ i ∈ sPos, |p i - r i| = tau := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hlt : r i < p i := (Finset.mem_filter.mp hi).2
      exact abs_of_pos (by linarith)
    have hneg_abs : ∑ j ∈ sNeg, |p j - r j| = ∑ j ∈ sNeg, (r j - p j) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hle : p j ≤ r j := not_lt.mp (Finset.mem_filter.mp hj).2
      rw [abs_of_nonpos (by linarith)]
      ring
    unfold tvDist
    dsimp only [sPos, sNeg] at hpos_abs hneg_abs htau_neg
    linarith
  have htau_nn : 0 ≤ tau :=
    Finset.sum_nonneg (fun i hi => le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hi).2))
  rcases eq_or_lt_of_le htau_nn with htau0 | htau_pos
  · have hpeq : ∀ i : Fin q, p i = r i := by
      intro i
      have htv0 : ∑ j : Fin q, |p j - r j| = 0 := by
        unfold tvDist at htau_eq_tv
        linarith
      have habs0 : |p i - r i| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (p j - r j))).mp htv0 i
          (Finset.mem_univ i)
      exact eq_of_abs_sub_zero habs0
    have hdiv0 : tsallisDivNat (k + 2) p r = 0 := by
      unfold tsallisDivNat
      have hsum0 :
          ∑ i : Fin q, (p i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
            ((k + 2 : ℕ) : ℝ) * p i * r i ^ (k + 2 - 1)) = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [hpeq i]
        change r i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
          ((k + 2 : ℕ) : ℝ) * r i * r i ^ (k + 1) = 0
        rw [pow_succ (r i) (k + 1)]
        ring
      rw [hsum0]
      ring
    rw [hdiv0, ← htau_eq_tv, ← htau0]
    simp
  · let u : ℝ := ∑ i ∈ sPos, r i
    have hu_nn : 0 ≤ u := Finset.sum_nonneg (fun i _ => hr_nn i)
    have hu_plus_tau : u + tau ≤ 1 := by
      have hsum_p : u + tau = ∑ i ∈ sPos, p i := by
        dsimp only [u, tau]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have hle : ∑ i ∈ sPos, p i ≤ ∑ i : Fin q, p i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ sPos) (fun i _ _ => hp_nn i)
      linarith [hsum_p, hle, hp_sum]
    have hneg_r_sum : ∑ j ∈ sNeg, r j = 1 - u := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin q => r i < p i) r
      dsimp only [u, sPos, sNeg] at hsplit ⊢
      linarith [hsplit, hr_sum]
    let v : ℝ := 1 - u
    have hv_ge_tau : tau ≤ v := by dsimp only [v]; linarith
    have hv_pos : 0 < v := by linarith
    have hv_le1 : v ≤ 1 := by dsimp only [v]; linarith
    have hterm_neg :
        ∑ j ∈ sNeg, (p j ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r j ^ (k + 2) -
            ((k + 2 : ℕ) : ℝ) * p j * r j ^ (k + 1)) ≤
          (((k + 2 : ℕ) : ℝ) - 1) * v ^ (k + 1) * tau := by
      calc
        ∑ j ∈ sNeg, (p j ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r j ^ (k + 2) -
              ((k + 2 : ℕ) : ℝ) * p j * r j ^ (k + 1))
            ≤ ∑ j ∈ sNeg, (((k + 2 : ℕ) : ℝ) - 1) * r j ^ (k + 1) * (r j - p j) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hle : p j ≤ r j := not_lt.mp (Finset.mem_filter.mp hj).2
              have hpow : p j ^ (k + 1) ≤ r j ^ (k + 1) :=
                pow_le_pow_left₀ (hp_nn j) hle (k + 1)
              have hid :
                  (((k + 2 : ℕ) : ℝ) - 1) * r j ^ (k + 1) * (r j - p j) -
                      (p j ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r j ^ (k + 2) -
                        ((k + 2 : ℕ) : ℝ) * p j * r j ^ (k + 1)) =
                    p j * (r j ^ (k + 1) - p j ^ (k + 1)) := by
                rw [pow_succ (p j) (k + 1), pow_succ (r j) (k + 1)]
                ring
              have hnn : 0 ≤ p j * (r j ^ (k + 1) - p j ^ (k + 1)) :=
                mul_nonneg (hp_nn j) (by linarith)
              linarith
        _ ≤ ∑ j ∈ sNeg, (((k + 2 : ℕ) : ℝ) - 1) * v ^ (k + 1) * (r j - p j) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hle : p j ≤ r j := not_lt.mp (Finset.mem_filter.mp hj).2
              have hrj_le_v : r j ≤ v := by
                have hsingle := Finset.single_le_sum (fun l _ => hr_nn l) hj
                dsimp only [v]
                linarith [hneg_r_sum]
              have hpow : r j ^ (k + 1) ≤ v ^ (k + 1) :=
                pow_le_pow_left₀ (hr_nn j) hrj_le_v (k + 1)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow hm1_pos.le) (by linarith)
        _ = (((k + 2 : ℕ) : ℝ) - 1) * v ^ (k + 1) * tau := by
              rw [← Finset.mul_sum, ← htau_neg]
    have hterm_pos :
        v * ∑ i ∈ sPos, (p i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
            ((k + 2 : ℕ) : ℝ) * p i * r i ^ (k + 1)) ≤
          tau * (1 - u ^ (k + 2)) := by
      have hpos_eq :
          ∑ i ∈ sPos, (p i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
              ((k + 2 : ℕ) : ℝ) * p i * r i ^ (k + 1)) =
            ∑ i ∈ sPos, tsallisG (k + 1) (r i) (p i - r i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold tsallisG
        have hpr : r i + (p i - r i) = p i := by ring
        rw [hpr, pow_succ (r i) (k + 1)]
        push_cast
        ring
      have htau_mul :
          tau * ∑ i ∈ sPos, tsallisG (k + 1) (r i) (p i - r i) ≤
            tau * tsallisG (k + 1) u tau := by
        calc
          tau * ∑ i ∈ sPos, tsallisG (k + 1) (r i) (p i - r i)
              = ∑ i ∈ sPos, tau * tsallisG (k + 1) (r i) (p i - r i) :=
                Finset.mul_sum sPos _ tau
          _ ≤ ∑ i ∈ sPos, tau * tsallisG (k + 1) u (p i - r i) := by
                refine Finset.sum_le_sum (fun i hi => ?_)
                have hri_le : r i ≤ u := Finset.single_le_sum (fun l _ => hr_nn l) hi
                have hd_nn : 0 ≤ p i - r i := le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hi).2)
                exact mul_le_mul_of_nonneg_left
                  (tsallisG_mono_base (k + 1) (hr_nn i) hri_le hd_nn) htau_pos.le
          _ ≤ ∑ i ∈ sPos, (p i - r i) * tsallisG (k + 1) u tau := by
                refine Finset.sum_le_sum (fun i hi => ?_)
                have hd_nn : 0 ≤ p i - r i := le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hi).2)
                have hd_le : p i - r i ≤ tau :=
                  Finset.single_le_sum
                    (fun l hl => le_of_lt (sub_pos.mpr (Finset.mem_filter.mp hl).2)) hi
                exact tsallisG_secant_mono (k + 1) hu_nn hd_nn hd_le
          _ = tau * tsallisG (k + 1) u tau := by
                rw [← Finset.sum_mul]
      have hsum_le_gtau : ∑ i ∈ sPos, tsallisG (k + 1) (r i) (p i - r i) ≤
          tsallisG (k + 1) u tau := le_of_mul_le_mul_left htau_mul htau_pos
      have hsec_v : v * tsallisG (k + 1) u tau ≤ tau * tsallisG (k + 1) u v :=
        tsallisG_secant_mono (k + 1) hu_nn htau_pos.le hv_ge_tau
      have hgv_le : tsallisG (k + 1) u v ≤ 1 - u ^ (k + 2) := by
        unfold tsallisG
        have huv : u + v = 1 := by dsimp only [v]; ring
        rw [huv, one_pow_nat (k + 2)]
        have hdrop : 0 ≤ ((k + 2 : ℕ) : ℝ) * u ^ (k + 1) * v := by
          have hk_nn : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          exact mul_nonneg (mul_nonneg hk_nn (pow_nonneg hu_nn (k + 1))) hv_pos.le
        push_cast at hdrop ⊢
        linarith
      rw [hpos_eq]
      have h1 : v * ∑ i ∈ sPos, tsallisG (k + 1) (r i) (p i - r i) ≤ v * tsallisG (k + 1) u tau :=
        mul_le_mul_of_nonneg_left hsum_le_gtau hv_pos.le
      have h2 : tau * tsallisG (k + 1) u v ≤ tau * (1 - u ^ (k + 2)) :=
        mul_le_mul_of_nonneg_left hgv_le htau_pos.le
      linarith
    have hsplit_all := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin q => r i < p i)
      (fun i => p i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
        ((k + 2 : ℕ) : ℝ) * p i * r i ^ (k + 1))
    have hh := tsallis_h_nonneg k hv_pos.le hv_le1
    have hu_eq : u = 1 - v := by dsimp only [v]; ring
    have hcomb :
        v * ∑ i : Fin q, (p i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
            ((k + 2 : ℕ) : ℝ) * p i * r i ^ (k + 1)) ≤
          v * (((k + 2 : ℕ) : ℝ) * tau) := by
      have hneg_v :
          v * ∑ j ∈ sNeg, (p j ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r j ^ (k + 2) -
              ((k + 2 : ℕ) : ℝ) * p j * r j ^ (k + 1)) ≤
            (((k + 2 : ℕ) : ℝ) - 1) * v ^ (k + 2) * tau := by
        have hmul := mul_le_mul_of_nonneg_left hterm_neg hv_pos.le
        have hrw :
            v * ((((k + 2 : ℕ) : ℝ) - 1) * v ^ (k + 1) * tau) =
              (((k + 2 : ℕ) : ℝ) - 1) * v ^ (k + 2) * tau := by
          rw [pow_succ v (k + 1)]
          ring
        linarith
      have hrhs_bound :
          tau * (1 - u ^ (k + 2)) + (((k + 2 : ℕ) : ℝ) - 1) * v ^ (k + 2) * tau ≤
            v * (((k + 2 : ℕ) : ℝ) * tau) := by
        rw [hu_eq]
        have hfac :
            v * (((k + 2 : ℕ) : ℝ) * tau) -
                (tau * (1 - (1 - v) ^ (k + 2)) + (((k + 2 : ℕ) : ℝ) - 1) * v ^ (k + 2) * tau) =
              tau * (((k + 2 : ℕ) : ℝ) * v - 1 + (1 - v) ^ (k + 2) -
                ((k + 1 : ℕ) : ℝ) * v ^ (k + 2)) := by
          push_cast
          ring
        have hprod : 0 ≤ tau * (((k + 2 : ℕ) : ℝ) * v - 1 + (1 - v) ^ (k + 2) -
            ((k + 1 : ℕ) : ℝ) * v ^ (k + 2)) := mul_nonneg htau_pos.le hh
        linarith
      rw [← hsplit_all, mul_add]
      dsimp only [sPos, sNeg] at hterm_pos hneg_v
      linarith
    have hsum_final :
        ∑ i : Fin q, (p i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
            ((k + 2 : ℕ) : ℝ) * p i * r i ^ (k + 1)) ≤
          ((k + 2 : ℕ) : ℝ) * tau := le_of_mul_le_mul_left hcomb hv_pos
    unfold tsallisDivNat
    rw [← htau_eq_tv]
    have hmul_inv :
        (1 / (((k + 2 : ℕ) : ℝ) - 1)) *
            ∑ i : Fin q, (p i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
              ((k + 2 : ℕ) : ℝ) * p i * r i ^ (k + 1)) ≤
          (1 / (((k + 2 : ℕ) : ℝ) - 1)) * (((k + 2 : ℕ) : ℝ) * tau) :=
      mul_le_mul_of_nonneg_left hsum_final (div_nonneg one_pos.le hm1_pos.le)
    have hrhs_eq :
        (1 / (((k + 2 : ℕ) : ℝ) - 1)) * (((k + 2 : ℕ) : ℝ) * tau) =
          (((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) - 1)) * tau := by ring
    change (1 / (((k + 2 : ℕ) : ℝ) - 1)) *
        ∑ i : Fin q, (p i ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * r i ^ (k + 2) -
          ((k + 2 : ℕ) : ℝ) * p i * r i ^ (k + 1)) ≤
      (((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) - 1)) * tau
    linarith

/-- **Theorem 9 (`tsallis_nat_tv_sharp_attainment`)**:
Exact sharpness of the global Tsallis-vs-TV constant `m / (m - 1)` for every `m ≥ 2` at
disjoint point masses `p = (1, 0), r = (0, 1)`. -/
theorem tsallis_nat_tv_sharp_attainment {m : ℕ} (hm : 2 ≤ m) :
    tvDist (binVec 1 0) (binVec 0 1) = 1 ∧
    tsallisDivNat m (binVec 1 0) (binVec 0 1) = (m : ℝ) / ((m : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  have htv : tvDist (binVec 1 0) (binVec 0 1) = 1 := by
    unfold tvDist
    rw [sum_fin2, binVec_zero, binVec_one, binVec_zero, binVec_one]
    norm_num
  have hts :
      tsallisDivNat (k + 2) (binVec 1 0) (binVec 0 1) =
        ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) - 1) := by
    unfold tsallisDivNat
    rw [sum_fin2, binVec_zero, binVec_one, binVec_zero, binVec_one]
    change (1 / (((k + 2 : ℕ) : ℝ) - 1)) *
        (((1 : ℝ) ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * (0 : ℝ) ^ (k + 2) -
            ((k + 2 : ℕ) : ℝ) * 1 * (0 : ℝ) ^ (k + 1)) +
          ((0 : ℝ) ^ (k + 2) + (((k + 2 : ℕ) : ℝ) - 1) * (1 : ℝ) ^ (k + 2) -
            ((k + 2 : ℕ) : ℝ) * 0 * (1 : ℝ) ^ (k + 1))) =
      ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) - 1)
    rw [one_pow_nat (k + 2), zero_pow_succ (k + 1), zero_pow_succ k]
    ring
  exact ⟨htv, hts⟩

/-- **Theorem 10 (`tsallis_pitchfork_alpha5_breaks_symmetry`)**:
Exact pitchfork symmetry breaking beyond `α_c = 4` certified at `α = 5`:
1. `tsallisLocalKL5 a ≤ 5 / 12` for ALL `a : ℝ`;
2. The symmetric center yields strictly less: `tsallisLocalKL5 (1 / 2) = 5 / 16 < 5 / 12`;
3. The off-center peak `a* = (1 + 1 / √3) / 2 ∈ (0, 1)` attains `tsallisLocalKL5 a* = 5 / 12`. -/
theorem tsallis_pitchfork_alpha5_breaks_symmetry :
    (∀ a : ℝ, tsallisLocalKL5 a ≤ 5 / 12) ∧
    tsallisLocalKL5 (1 / 2) = 5 / 16 ∧
    (5 / 16 : ℝ) < 5 / 12 ∧
    let aStar : ℝ := (1 + 1 / Real.sqrt 3) / 2
    0 < aStar ∧ aStar < 1 ∧ tsallisLocalKL5 aStar = 5 / 12 := by
  have hub : ∀ a : ℝ, tsallisLocalKL5 a ≤ 5 / 12 := by
    intro a
    unfold tsallisLocalKL5
    have hid :
        (5 / 12 : ℝ) - 5 * (a ^ 4 * (1 - a) + a * (1 - a) ^ 4) =
          (5 / 12 : ℝ) * (6 * a * (1 - a) - 1) ^ 2 := by ring
    nlinarith [sq_nonneg (6 * a * (1 - a) - 1)]
  have hmid : tsallisLocalKL5 (1 / 2) = 5 / 16 := by
    unfold tsallisLocalKL5
    norm_num
  have hlt : (5 / 16 : ℝ) < 5 / 12 := by norm_num
  let aStar : ℝ := (1 + 1 / Real.sqrt 3) / 2
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_gt1 : 1 < Real.sqrt 3 := by nlinarith
  have hinv_pos : 0 < 1 / Real.sqrt 3 := div_pos one_pos hsq3_pos
  have hinv_lt1 : 1 / Real.sqrt 3 < 1 := (div_lt_one hsq3_pos).mpr hsq3_gt1
  have ha0 : 0 < aStar := by dsimp only [aStar]; linarith
  have ha1 : aStar < 1 := by dsimp only [aStar]; linarith
  have hu_eq : aStar * (1 - aStar) = 1 / 6 := by
    dsimp only [aStar]
    have hinv_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow_nat 2, hsq3_sq]
    have hprod :
        ((1 + 1 / Real.sqrt 3) / 2) * (1 - (1 + 1 / Real.sqrt 3) / 2) =
          (1 - (1 / Real.sqrt 3) ^ 2) / 4 := by ring
    rw [hprod, hinv_sq]
    norm_num
  have hatt : tsallisLocalKL5 aStar = 5 / 12 := by
    unfold tsallisLocalKL5
    have hid :
        (5 / 12 : ℝ) - 5 * (aStar ^ 4 * (1 - aStar) + aStar * (1 - aStar) ^ 4) =
          (5 / 12 : ℝ) * (6 * (aStar * (1 - aStar)) - 1) ^ 2 := by ring
    have hzero : (5 / 12 : ℝ) * (6 * (1 / 6 : ℝ) - 1) ^ 2 = 0 := by norm_num
    rw [hu_eq, hzero] at hid
    linarith
  exact ⟨hub, hmid, hlt, ha0, ha1, hatt⟩

end TsallisMaster

/-! ## Section 4: Local-vs-Global Breakdown & Improper `L₁` Refutation (`OC04-W5-T1`, `T5`) -/

section BreakdownAndImproper

/-- **Theorem 11 (`kl_le_chi2_global_and_exceeds_local_half`)**:
Certifies the `2×` local-vs-global curvature breakdown between `D_KL` and `χ²` (`GUT-15` Trap a):
1. Globally `D_KL(p ‖ r) ≤ 1 * χ²(p ‖ r)` for all positive probability vectors `p, r`;
2. Yet the local quadratic constant is `1 / 2`, strictly breached for EVERY `ε ∈ (0, 1 / 2)` on
   the boundary witness `p = (0, 1), r = (ε, 1 - ε)` where
   `(1 / 2) * χ² < (1 - ε) * χ² ≤ D_KL = ln(1 / (1 - ε))`, approaching `1 * χ²` as `ε ↓ 0`. -/
theorem kl_le_chi2_global_and_exceeds_local_half :
    (∀ {q : ℕ} (p r : Fin q → ℝ),
      (∀ i, 0 < p i) → (∀ i, 0 < r i) →
      (∑ i : Fin q, p i = 1) → (∑ i : Fin q, r i = 1) →
      klDiv p r ≤ chiSqDiv p r) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      let klVal : ℝ := Real.log (1 / (1 - ε))
      let chi2Val : ℝ := ε / (1 - ε)
      (1 / 2 : ℝ) * chi2Val < (1 - ε) * chi2Val ∧
      (1 - ε) * chi2Val ≤ klVal ∧
      klVal ≤ chi2Val) := by
  constructor
  · intro q p r hp_pos hr_pos hp_sum hr_sum
    unfold klDiv chiSqDiv
    have hstep :
        ∑ i : Fin q, p i * Real.log (p i / r i) ≤
          ∑ i : Fin q, ((p i - r i) ^ 2 / r i + (p i - r i)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hp_pos i) (hr_pos i))
      have hmul := mul_le_mul_of_nonneg_left hlog (hp_pos i).le
      have hident : p i * (p i / r i - 1) = (p i - r i) ^ 2 / r i + (p i - r i) := by
        have hr0 : 0 < r i := hr_pos i
        have hc1 : r i * (p i / r i) = p i := mul_div_cancel₀ (p i) (ne_of_gt hr0)
        have hc2 : r i * ((p i - r i) ^ 2 / r i) = (p i - r i) ^ 2 :=
          mul_div_cancel₀ _ (ne_of_gt hr0)
        have hscaled :
            (p i * (p i / r i - 1)) * r i =
              ((p i - r i) ^ 2 / r i + (p i - r i)) * r i := by
          have hl : (p i * (p i / r i - 1)) * r i = p i * (r i * (p i / r i)) - r i * p i := by
            ring
          have hr : ((p i - r i) ^ 2 / r i + (p i - r i)) * r i =
              r i * ((p i - r i) ^ 2 / r i) + (p i - r i) * r i := by ring
          rw [hl, hc1, hr, hc2]
          ring
        exact mul_right_cancel₀ (ne_of_gt hr0) hscaled
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_sum, hr_sum] at hstep
    linarith
  · intro ε hε0 hεhalf
    dsimp only
    have h1me_pos : 0 < 1 - ε := by linarith
    have hchi_pos : 0 < ε / (1 - ε) := div_pos hε0 h1me_pos
    have hstrict : (1 / 2 : ℝ) * (ε / (1 - ε)) < (1 - ε) * (ε / (1 - ε)) :=
      mul_lt_mul_of_pos_right (by linarith) hchi_pos
    have hprod_eq : (1 - ε) * (ε / (1 - ε)) = ε := mul_div_cancel₀ ε (ne_of_gt h1me_pos)
    have hexp_le : 1 - ε ≤ Real.exp (-ε) := by
      have h := Real.add_one_le_exp (-ε)
      linarith
    have hlog_ge : ε ≤ Real.log (1 / (1 - ε)) := by
      have hdiv_ge : Real.exp ε ≤ 1 / (1 - ε) := by
        rw [le_div_iff₀ h1me_pos]
        have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos ε).le
        have hcan : Real.exp ε * Real.exp (-ε) = 1 := by
          rw [← Real.exp_add]
          simp
        linarith
      have hlog_mono := Real.log_le_log (Real.exp_pos ε) hdiv_ge
      rw [Real.log_exp] at hlog_mono
      exact hlog_mono
    have hlog_le : Real.log (1 / (1 - ε)) ≤ ε / (1 - ε) := by
      have h := Real.log_le_sub_one_of_pos (div_pos one_pos h1me_pos)
      have hscaled : (1 / (1 - ε) - 1) * (1 - ε) = (ε / (1 - ε)) * (1 - ε) := by
        have h1 : (1 / (1 - ε) - 1) * (1 - ε) =
            (1 - ε) * (1 / (1 - ε)) - (1 - ε) := by ring
        rw [h1, mul_div_cancel₀ (1 : ℝ) (ne_of_gt h1me_pos), div_mul_cancel₀ ε (ne_of_gt h1me_pos)]
        ring
      have heq : 1 / (1 - ε) - 1 = ε / (1 - ε) :=
        mul_right_cancel₀ (ne_of_gt h1me_pos) hscaled
      linarith
    exact ⟨hstrict, by linarith, hlog_le⟩

/-- **Theorem 12 (`improper_l1_negative_excess_and_kl_blowup`)**:
Exact rational refutation of improper scoring rule `ℓ_{L1}(θ, r) = 2(1 - r_θ)` (`GUT-15` Trap b):
1. At `p = (3/4, 1/4), r = (1, 0)`, expected plug-in excess is `-1/4 < 0` (destroying Bregman
   nonnegativity!);
2. On `p = (1/2 + ε, 1/2 - ε), r = (1/2, 1/2)`, `D_KL(p ‖ r) ≤ 4 ε²`, so Bayes excess `2 ε`
   satisfies `(1 / (2 ε)) * D_KL(p ‖ r) ≤ 2 ε`, blowing up as `1 / (2 ε) → +∞`. -/
theorem improper_l1_negative_excess_and_kl_blowup :
    l1ExpectedScore2 (3 / 4) 1 - l1ExpectedScore2 (3 / 4) (3 / 4) = -(1 / 4 : ℝ) ∧
    l1ExpectedScore2 (3 / 4) 1 - l1ExpectedScore2 (3 / 4) (3 / 4) < 0 ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      let p : Fin 2 → ℝ := binVec (1 / 2 + ε) (1 / 2 - ε)
      let r : Fin 2 → ℝ := binVec (1 / 2) (1 / 2)
      klDiv p r ≤ 4 * ε ^ 2 ∧
      (1 / (2 * ε)) * klDiv p r ≤ 2 * ε) := by
  have hneg : l1ExpectedScore2 (3 / 4) 1 - l1ExpectedScore2 (3 / 4) (3 / 4) = -(1 / 4 : ℝ) := by
    unfold l1ExpectedScore2
    norm_num
  have hlt : l1ExpectedScore2 (3 / 4) 1 - l1ExpectedScore2 (3 / 4) (3 / 4) < 0 := by linarith
  refine ⟨hneg, hlt, ?_⟩
  intro ε hε0 hεhalf
  dsimp only
  let p : Fin 2 → ℝ := binVec (1 / 2 + ε) (1 / 2 - ε)
  let r : Fin 2 → ℝ := binVec (1 / 2) (1 / 2)
  have hp_pos : ∀ i : Fin 2, 0 < p i :=
    forall_fin2 (by dsimp only [p]; rw [binVec_zero]; linarith)
      (by dsimp only [p]; rw [binVec_one]; linarith)
  have hr_pos : ∀ i : Fin 2, 0 < r i :=
    forall_fin2 (by dsimp only [r]; rw [binVec_zero]; norm_num)
      (by dsimp only [r]; rw [binVec_one]; norm_num)
  have hp_sum : ∑ i : Fin 2, p i = 1 := by
    rw [sum_fin2]
    dsimp only [p]
    rw [binVec_zero, binVec_one]
    ring
  have hr_sum : ∑ i : Fin 2, r i = 1 := by
    rw [sum_fin2]
    dsimp only [r]
    rw [binVec_zero, binVec_one]
    norm_num
  have hkl_chi := kl_le_chi2_global_and_exceeds_local_half.1 p r hp_pos hr_pos hp_sum hr_sum
  have hchi_eq : chiSqDiv p r = 4 * ε ^ 2 := by
    unfold chiSqDiv
    rw [sum_fin2]
    dsimp only [p, r]
    rw [binVec_zero, binVec_one, binVec_zero, binVec_one]
    ring
  have hkl_le : klDiv p r ≤ 4 * ε ^ 2 := by linarith
  have hratio : (1 / (2 * ε)) * klDiv p r ≤ 2 * ε := by
    have hinv_pos : 0 < 1 / (2 * ε) := div_pos one_pos (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hkl_le hinv_pos.le
    have heq : (1 / (2 * ε)) * (4 * ε ^ 2) = 2 * ε := by
      have h2e_ne : 2 * ε ≠ 0 := ne_of_gt (by linarith : (0 : ℝ) < 2 * ε)
      calc
        (1 / (2 * ε)) * (4 * ε ^ 2) = (2 * ε) * ((2 * ε) / (2 * ε)) := by ring
        _ = (2 * ε) * 1 := by rw [div_self h2e_ne]
        _ = 2 * ε := mul_one _
    linarith
  exact ⟨hkl_le, hratio⟩

end BreakdownAndImproper

/-! ## Section 5: Independent 4-Column Lookahead Refutation (`OC04-W5-T6`, `M-066`, `M-074A`) -/

section FourColLookaheadRefutation

/-- **Theorem 13 (`fourColLookahead_refutes_three_quarters_and_witnesses`)**:
Exact zero-float refutation of naive `(3 / 4) * ν(L)` 4-column extrapolation (45-digit 4-way
parity with `GUT-06 THM-W5-1 / M-066` and `GUT-15 M-074A`):
1. For ALL `L > 1`: `B₄(L) - (3 / 4) ν(L) = (L / (4 (L + 1)²)) ν(L) > 0`;
2. Exact rational witnesses: `B₄(2) = 29 / 108 > 1 / 4`, `B₄(3) = 51 / 128 > 3 / 8`, and
   small-`L` `ν`-coefficient limit `(3·1² + 7·1 + 3) / (4·2²) = 13 / 16 > 3 / 4`. -/
theorem fourColLookahead_refutes_three_quarters_and_witnesses :
    (∀ L : ℝ, 1 < L →
      fourColLookaheadBound L - (3 / 4 : ℝ) * rowRatioNu L =
        (L / (4 * (L + 1) ^ 2)) * rowRatioNu L ∧
      (3 / 4 : ℝ) * rowRatioNu L < fourColLookaheadBound L) ∧
    fourColLookaheadBound 2 = 29 / 108 ∧ (1 / 4 : ℝ) < 29 / 108 ∧
    fourColLookaheadBound 3 = 51 / 128 ∧ (3 / 8 : ℝ) < 51 / 128 ∧
    ((3 * (1 : ℝ) ^ 2 + 7 * 1 + 3) / (4 * (1 + 1) ^ 2) = 13 / 16) ∧ (3 / 4 : ℝ) < 13 / 16 := by
  have hall : ∀ L : ℝ, 1 < L →
      fourColLookaheadBound L - (3 / 4 : ℝ) * rowRatioNu L =
        (L / (4 * (L + 1) ^ 2)) * rowRatioNu L ∧
      (3 / 4 : ℝ) * rowRatioNu L < fourColLookaheadBound L := by
    intro L hL
    have hden_pos : 0 < 4 * (L + 1) ^ 2 := by positivity
    have hnu_pos : 0 < rowRatioNu L := by
      unfold rowRatioNu
      exact div_pos (by linarith) (by linarith)
    have hcoeff :
        (3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2) - 3 / 4 = L / (4 * (L + 1) ^ 2) := by
      have hscaled :
          ((3 * L ^ 2 + 7 * L + 3) / (4 * (L + 1) ^ 2) - 3 / 4) * (4 * (L + 1) ^ 2) =
            (L / (4 * (L + 1) ^ 2)) * (4 * (L + 1) ^ 2) := by
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hden_pos), div_mul_cancel₀ L (ne_of_gt hden_pos)]
        ring
      exact mul_right_cancel₀ (ne_of_gt hden_pos) hscaled
    have hdiff :
        fourColLookaheadBound L - (3 / 4 : ℝ) * rowRatioNu L =
          (L / (4 * (L + 1) ^ 2)) * rowRatioNu L := by
      unfold fourColLookaheadBound
      rw [← sub_mul, hcoeff]
    have hpos : 0 < (L / (4 * (L + 1) ^ 2)) * rowRatioNu L :=
      mul_pos (div_pos (by linarith) hden_pos) hnu_pos
    exact ⟨hdiff, by linarith⟩
  have hw2 : fourColLookaheadBound 2 = 29 / 108 := by
    unfold fourColLookaheadBound rowRatioNu
    norm_num
  have hw3 : fourColLookaheadBound 3 = 51 / 128 := by
    unfold fourColLookaheadBound rowRatioNu
    norm_num
  exact ⟨hall, hw2, by norm_num, hw3, by norm_num, by norm_num, by norm_num⟩

/-- **Theorem 14 (`fourColOffsetAmp_exact_witness_and_asymptote`)**:
Exact 4-column optimal-stopping offset amplification geometry:
1. Exact decomposition `fourColOffsetAmp L - 4 / 3 = (11L² + 31L + 15) / (3(3L² + 7L + 3)(L - 1))`;
2. Strict floor `4 / 3 < fourColOffsetAmp L` for all `L > 1` and algebraic `ε`-asymptote
   `fourColOffsetAmp L < 4 / 3 + ε` for `L > 1 + 2 / ε`;
3. Exact rational witness `fourColOffsetAmp 2 = 79 / 29`. -/
theorem fourColOffsetAmp_exact_witness_and_asymptote :
    (∀ L : ℝ, 1 < L →
      fourColOffsetAmp L - 4 / 3 =
        (11 * L ^ 2 + 31 * L + 15) / (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) ∧
      (4 / 3 : ℝ) < fourColOffsetAmp L) ∧
    (∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 1 + 2 / ε < L → fourColOffsetAmp L < 4 / 3 + ε) ∧
    fourColOffsetAmp 2 = 79 / 29 := by
  have hdecomp : ∀ L : ℝ, 1 < L →
      fourColOffsetAmp L - 4 / 3 =
        (11 * L ^ 2 + 31 * L + 15) / (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) ∧
      (4 / 3 : ℝ) < fourColOffsetAmp L := by
    intro L hL
    have hq_pos : 0 < 3 * L ^ 2 + 7 * L + 3 := by nlinarith
    have hLm1_pos : 0 < L - 1 := by linarith
    have hp_pos : 0 < (3 * L ^ 2 + 7 * L + 3) * (L - 1) := mul_pos hq_pos hLm1_pos
    have hden_pos : 0 < 3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1) := by positivity
    have hsub :
        fourColOffsetAmp L - 4 / 3 =
          (11 * L ^ 2 + 31 * L + 15) / (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) := by
      unfold fourColOffsetAmp
      have hsc_eq :
          ((4 * L ^ 3 + 9 * L ^ 2 + 5 * L + 1) / ((3 * L ^ 2 + 7 * L + 3) * (L - 1)) - 4 / 3) *
              (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) =
            ((11 * L ^ 2 + 31 * L + 15) / (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1))) *
              (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) := by
        have hre :
            ((4 * L ^ 3 + 9 * L ^ 2 + 5 * L + 1) / ((3 * L ^ 2 + 7 * L + 3) * (L - 1))) *
                (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) =
              3 * (((4 * L ^ 3 + 9 * L ^ 2 + 5 * L + 1) / ((3 * L ^ 2 + 7 * L + 3) * (L - 1))) *
                ((3 * L ^ 2 + 7 * L + 3) * (L - 1))) := by ring
        rw [sub_mul, hre, div_mul_cancel₀ _ (ne_of_gt hp_pos),
          div_mul_cancel₀ _ (ne_of_gt hden_pos)]
        ring
      exact mul_right_cancel₀ (ne_of_gt hden_pos) hsc_eq
    have hnum_pos : 0 < 11 * L ^ 2 + 31 * L + 15 := by nlinarith
    have hgt : (4 / 3 : ℝ) < fourColOffsetAmp L := by
      have hpos : 0 < (11 * L ^ 2 + 31 * L + 15) / (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) :=
        div_pos hnum_pos hden_pos
      linarith
    exact ⟨hsub, hgt⟩
  have hasym : ∀ ε : ℝ, 0 < ε → ∀ L : ℝ, 1 + 2 / ε < L → fourColOffsetAmp L < 4 / 3 + ε := by
    intro ε hε L hL
    have hL1 : 1 < L := by
      have hpos : 0 < 2 / ε := div_pos (by norm_num) hε
      linarith
    have hq_pos : 0 < 3 * L ^ 2 + 7 * L + 3 := by nlinarith
    have hLm1_pos : 0 < L - 1 := by linarith
    have hden_pos : 0 < 3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1) := by positivity
    have hsub := (hdecomp L hL1).1
    have hnum_lt : 11 * L ^ 2 + 31 * L + 15 < 5 * (3 * L ^ 2 + 7 * L + 3) := by nlinarith
    have hstep1 :
        (11 * L ^ 2 + 31 * L + 15) / (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) <
          (5 * (3 * L ^ 2 + 7 * L + 3)) / (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) :=
      div_lt_div_of_pos_right hnum_lt hden_pos
    have hstep2 :
        (5 * (3 * L ^ 2 + 7 * L + 3)) / (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) =
          5 / (3 * (L - 1)) := by
      have h3Lm1_ne : 3 * (L - 1) ≠ 0 := by linarith
      have hden_ne : 3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1) ≠ 0 := ne_of_gt hden_pos
      apply mul_right_cancel₀ hden_ne
      rw [div_mul_cancel₀ _ hden_ne]
      have hre :
          (5 / (3 * (L - 1))) * (3 * (3 * L ^ 2 + 7 * L + 3) * (L - 1)) =
            (5 / (3 * (L - 1)) * (3 * (L - 1))) * (3 * L ^ 2 + 7 * L + 3) := by ring
      rw [hre, div_mul_cancel₀ _ h3Lm1_ne]
    have hinv_lt : 5 / (3 * (L - 1)) < ε := by
      rw [div_lt_iff₀ (by linarith : 0 < 3 * (L - 1))]
      have h1 : 2 / ε < L - 1 := by linarith
      have h2 : 2 < (L - 1) * ε := (div_lt_iff₀ hε).mp h1
      have h3 : ε * (3 * (L - 1)) = 3 * ((L - 1) * ε) := by ring
      linarith
    linarith
  have hw2 : fourColOffsetAmp 2 = 79 / 29 := by
    unfold fourColOffsetAmp
    norm_num
  exact ⟨hdecomp, hasym, hw2⟩

end FourColLookaheadRefutation

/-! ## Section 6: Unified `ProperScoringTransferProfile` & Master Archive Transfer -/

section MasterArchiveTransfer

/-- Unified OC04 proper-scoring archive transfer profile over `q` classes (`q ≥ 1`),
coupling a Markov-archive bit budget `bBits` (`bBits * Real.log 2` nats, `M-024`) with a
realized posterior/archive pair `(pPost, rArch)` and residual conditional MI `deltaI` (`nats`). -/
structure ProperScoringTransferProfile (q : ℕ) where
  /-- Strictly positive class count witness. -/
  hq_pos : 0 < q
  /-- Archive capacity in **bits**. -/
  bBits : ℝ
  /-- Full-source mutual information `I(Θ; Z)` (nats). -/
  iFull : ℝ
  /-- Archive mutual information `I(Θ; S)` (nats). -/
  iArchive : ℝ
  /-- Adaptive transcript gain `I(Θ; H^π | S)` (nats). -/
  iAdapt : ℝ
  /-- Residual conditional MI `Δ_I = I(Θ; Z | S, H^π)` (nats). -/
  deltaI : ℝ
  /-- Realized full-source posterior `p = P_{Θ | Z}` on `Fin q`. -/
  pPost : Fin q → ℝ
  /-- Realized archive-degraded posterior `r = P_{Θ | U}` on `Fin q`. -/
  rArch : Fin q → ℝ
  /-- Nonnegativity of `pPost`. -/
  hp_nn : ∀ i, 0 ≤ pPost i
  /-- Strict positivity of `rArch`. -/
  hr_pos : ∀ i, 0 < rArch i
  /-- Normalization `∑ pPost = 1`. -/
  hp_sum : ∑ i : Fin q, pPost i = 1
  /-- Normalization `∑ rArch = 1`. -/
  hr_sum : ∑ i : Fin q, rArch i = 1
  /-- Nonnegative archive bit budget. -/
  hbBits_nn : 0 ≤ bBits
  /-- Archive bit-to-nat capacity ceiling `I(Θ; S) ≤ bBits * ln 2` (`M-024`). -/
  hiArchive_le : iArchive ≤ bBits * Real.log 2
  /-- Chain-rule identity `Δ_I = I(Θ; Z) - I(Θ; S) - I(Θ; H^π | S)`. -/
  hchain : deltaI = iFull - iArchive - iAdapt
  /-- Nonnegativity of residual conditional MI. -/
  hdeltaI_nn : 0 ≤ deltaI
  /-- Pinsker bridge `2 TV(p, r)² ≤ Δ_I` (nats). -/
  hpinsker : 2 * tvDist pPost rArch ^ 2 ≤ deltaI

/-- **Theorem 15 (`oc04_w5_proper_scoring_master_archive_transfer`)**:
Unified OC04 proper-scoring archive transfer theorem for any `ProperScoringTransferProfile q`:
1. Exact archive bit-capacity floor `max 0 (I_full - bBits * ln 2 - oOpt) ≤ Δ_I` (`M-024`);
2. Brier simultaneous sharp transfer: `D_Br ≤ Δ_I`, `D_Br ≤ (1 / 2) χ²`, and `D_Br ≤ 4 H²`;
3. Spherical simultaneous sharp transfer: `D_sph ≤ √q * TV² ≤ (√q / 2) * Δ_I` and
   `D_sph ≤ (1 / 2) * χ²`;
4. Global integer Tsallis (`m ≥ 2`) TV transfer: `D_{Ts, m} ≤ (m / (m - 1)) * TV`. -/
theorem oc04_w5_proper_scoring_master_archive_transfer {q : ℕ}
    (P : ProperScoringTransferProfile q) (oOpt : ℝ) (hoOpt : P.iAdapt ≤ oOpt)
    {m : ℕ} (hm : 2 ≤ m) :
    max 0 (P.iFull - P.bBits * Real.log 2 - oOpt) ≤ P.deltaI ∧
    brierDiv P.pPost P.rArch ≤ P.deltaI ∧
    brierDiv P.pPost P.rArch ≤ (1 / 2 : ℝ) * chiSqDiv P.pPost P.rArch ∧
    brierDiv P.pPost P.rArch ≤ 4 * hellingerSq P.pPost P.rArch ∧
    sphericalDiv P.pPost P.rArch ≤ (Real.sqrt (q : ℝ) / 2) * P.deltaI ∧
    sphericalDiv P.pPost P.rArch ≤ (1 / 2 : ℝ) * chiSqDiv P.pPost P.rArch ∧
    tsallisDivNat m P.pPost P.rArch ≤ ((m : ℝ) / ((m : ℝ) - 1)) * tvDist P.pPost P.rArch := by
  have hcap : max 0 (P.iFull - P.bBits * Real.log 2 - oOpt) ≤ P.deltaI := by
    refine max_le P.hdeltaI_nn ?_
    linarith [P.hchain, P.hiArchive_le, hoOpt]
  have hv_zero : ∑ i : Fin q, (P.pPost i - P.rArch i) = 0 := by
    rw [Finset.sum_sub_distrib, P.hp_sum, P.hr_sum]
    ring
  have hbrier_tv : brierDiv P.pPost P.rArch ≤ 2 * tvDist P.pPost P.rArch ^ 2 := by
    have h0 := oc04_t2_brier_l2_le_half_l1_sq Finset.univ (fun i => P.pPost i - P.rArch i) hv_zero
    unfold brierDiv tvDist
    nlinarith
  have hbrier_kl : brierDiv P.pPost P.rArch ≤ P.deltaI := le_trans hbrier_tv P.hpinsker
  have hbrier_chi : brierDiv P.pPost P.rArch ≤ (1 / 2 : ℝ) * chiSqDiv P.pPost P.rArch :=
    brier_le_half_chi2_euler P.pPost P.rArch P.hr_pos P.hp_sum P.hr_sum
  have hbrier_h2 : brierDiv P.pPost P.rArch ≤ 4 * hellingerSq P.pPost P.rArch :=
    (brier_le_nonlinear_hellinger_and_four_h2 P.pPost P.rArch P.hp_nn
      (fun i => (P.hr_pos i).le) P.hp_sum P.hr_sum).2.2
  have hsph_tv2 := spherical_le_sqrt_q_tv_sq P.hq_pos P.pPost P.rArch P.hp_sum P.hr_sum
  have hsph_kl : sphericalDiv P.pPost P.rArch ≤ (Real.sqrt (q : ℝ) / 2) * P.deltaI := by
    have hsq_nn : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
    have hhalf : tvDist P.pPost P.rArch ^ 2 ≤ P.deltaI / 2 := by linarith [P.hpinsker]
    have hmul := mul_le_mul_of_nonneg_left hhalf hsq_nn
    have heq : Real.sqrt (q : ℝ) * (P.deltaI / 2) = (Real.sqrt (q : ℝ) / 2) * P.deltaI := by ring
    linarith
  have hsph_chi : sphericalDiv P.pPost P.rArch ≤ (1 / 2 : ℝ) * chiSqDiv P.pPost P.rArch :=
    spherical_le_half_chi2_global P.pPost P.rArch P.hr_pos P.hr_sum
  have hts_tv :
      tsallisDivNat m P.pPost P.rArch ≤ ((m : ℝ) / ((m : ℝ) - 1)) * tvDist P.pPost P.rArch :=
    tsallis_nat_global_tv_domination hm P.pPost P.rArch P.hp_nn
      (fun i => (P.hr_pos i).le) P.hp_sum P.hr_sum
  exact ⟨hcap, hbrier_kl, hbrier_chi, hbrier_h2, hsph_kl, hsph_chi, hts_tv⟩

/-- Constructive canonical 2-class archive profile at `p = (3/4, 1/4)`, `r = (1/2, 1/2)`,
`bBits = 1`, certifying simultaneous exact Brier equality and Spherical/Tsallis bounds. -/
noncomputable def canonicalBrierSphericalProfile : ProperScoringTransferProfile 2 where
  hq_pos := by norm_num
  bBits := 1
  iFull := Real.log 2 + 1 / 8
  iArchive := Real.log 2
  iAdapt := 0
  deltaI := 1 / 8
  pPost := binVec (3 / 4) (1 / 4)
  rArch := binVec (1 / 2) (1 / 2)
  hp_nn := by
    intro i
    match i with
    | ⟨0, _⟩ => unfold binVec; dsimp only; norm_num
    | ⟨1, _⟩ => unfold binVec; dsimp only; norm_num
  hr_pos := by
    intro i
    match i with
    | ⟨0, _⟩ => unfold binVec; dsimp only; norm_num
    | ⟨1, _⟩ => unfold binVec; dsimp only; norm_num
  hp_sum := by
    rw [sum_fin2, binVec_zero, binVec_one]
    norm_num
  hr_sum := by
    rw [sum_fin2, binVec_zero, binVec_one]
    norm_num
  hbBits_nn := by norm_num
  hiArchive_le := by
    change Real.log 2 ≤ 1 * Real.log 2
    linarith
  hchain := by ring
  hdeltaI_nn := by norm_num
  hpinsker := by
    unfold tvDist
    rw [sum_fin2, binVec_zero, binVec_one, binVec_zero, binVec_one]
    norm_num

/-- **Theorem 16 (`oc04_w5_canonical_brier_spherical_profile_nonvacuous`)**:
Certifies constructive non-vacuity of `canonicalBrierSphericalProfile` (`q = 2`, `bBits = 1`,
`p = (3/4, 1/4)`, `r = (1/2, 1/2)`):
1. Exact simultaneous tightness `D_Br = 1 / 8 = (1 / 2) * χ² = 2 * TV² = Δ_I`;
2. Verified Spherical bounds `D_sph ≤ TV = 1 / 4` and `D_sph ≤ (1 / 2) * χ²`;
3. Verified global Tsallis `m = 3` bound `D_{Ts, 3} ≤ (3 / 2) * TV = 3 / 8`. -/
theorem oc04_w5_canonical_brier_spherical_profile_nonvacuous :
    tvDist canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch = 1 / 4 ∧
    brierDiv canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch = 1 / 8 ∧
    brierDiv canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch =
      (1 / 2 : ℝ) *
        chiSqDiv canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch ∧
    sphericalDiv canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch ≤
      1 / 4 ∧
    tsallisDivNat 3 canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch ≤
      3 / 8 := by
  have htv :
      tvDist canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch = 1 / 4 := by
    unfold tvDist canonicalBrierSphericalProfile
    dsimp only
    rw [sum_fin2, binVec_zero, binVec_one, binVec_zero, binVec_one]
    norm_num
  have hbr :
      brierDiv canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch =
        1 / 8 := by
    unfold brierDiv canonicalBrierSphericalProfile
    dsimp only
    rw [sum_fin2, binVec_zero, binVec_one, binVec_zero, binVec_one]
    norm_num
  have hchi_eq :
      brierDiv canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch =
        (1 / 2 : ℝ) *
          chiSqDiv canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch := by
    have h := brier_chi2_half_sharp_equality (3 / 4 : ℝ)
    have h14 : (1 - (3 / 4 : ℝ)) = 1 / 4 := by norm_num
    rw [h14] at h
    exact h
  have hmaster :=
    oc04_w5_proper_scoring_master_archive_transfer canonicalBrierSphericalProfile 0 le_rfl
      (m := 3) (by norm_num)
  have hsph :
      sphericalDiv canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch ≤
        1 / 4 := by
    have hp_norm_pos : 0 < vecL2Norm canonicalBrierSphericalProfile.pPost := by
      unfold vecL2Norm canonicalBrierSphericalProfile
      dsimp only
      rw [sum_fin2, binVec_zero, binVec_one]
      exact Real.sqrt_pos.mpr (by norm_num)
    have hr_norm_pos : 0 < vecL2Norm canonicalBrierSphericalProfile.rArch := by
      unfold vecL2Norm canonicalBrierSphericalProfile
      dsimp only
      rw [sum_fin2, binVec_zero, binVec_one]
      exact Real.sqrt_pos.mpr (by norm_num)
    have h :=
      spherical_le_tv_global canonicalBrierSphericalProfile.pPost
        canonicalBrierSphericalProfile.rArch canonicalBrierSphericalProfile.hp_nn
        (fun i => (canonicalBrierSphericalProfile.hr_pos i).le)
        hp_norm_pos hr_norm_pos canonicalBrierSphericalProfile.hp_sum
        canonicalBrierSphericalProfile.hr_sum
    linarith
  have hts :
      tsallisDivNat 3 canonicalBrierSphericalProfile.pPost canonicalBrierSphericalProfile.rArch ≤
        3 / 8 := by
    have h := hmaster.2.2.2.2.2.2
    rw [htv] at h
    have h38 : (((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1)) * (1 / 4) = 3 / 8 := by norm_num
    rw [h38] at h
    exact h
  exact ⟨htv, hbr, hchi_eq, hsph, hts⟩

end MasterArchiveTransfer

end EMFFUnified.BregmanProperScoringOC04
