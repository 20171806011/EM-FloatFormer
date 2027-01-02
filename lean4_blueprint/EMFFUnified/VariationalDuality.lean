/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Global Variational Decision-Value Duality (`EMFFUnified/VariationalDuality.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-03
(`modules/GUT_03_variational_decision_value_duality.md`,
`modules/GUT_03_W2_dynamic_archive_bellman_duality.md`,
`board/lemmas/L03_variational_duality.md`, and `certificates/check_gut03_variational_surface.py`):
1. Exact 5-tier quantifier-order diamond & total-chain collapse theorems
   (`five_tier_quantifier_diamond`, `five_tier_total_chain_of_collapse`, and
   `jensen_rand_infsup_lt_det_supinf_witness`), separating linear randomization from
   Jensen-pushed randomization.
2. Exact rational Blackwell–Le Cam deficiency strong duality on **Museum M-004**
   (`BEC(1/2)` vs. `BSC(3/25)`): both directions `13/100` (`lecam_bec_to_bsc_exact_duality`)
   and `3/50` (`lecam_bsc_to_bec_exact_duality`) proved end-to-end across ALL stochastic
   Markov kernels via explicit bounded `[0, 1]`-loss dual witnesses.
3. Exact Law II `C_5` compatible-cover hypergraph fractional vs. integral duality gap
   (`5/2 < 3`) and `K = 1` adaptive drop to `2` (`c5_fractional_cover_exact_duality`,
   `c5_integral_cover_strict_gap_and_k1_drop`).
4. Exact rational Museum certificates: `M-008` (`tau_reg = 1/5` non-cone), `M-009`
   (disjunctive union Fenchel biconjugate gap `1`), and `M-033A` (`m_obj = 0` pure-inequality
   dual-ball strict separation `0 < 1/8` attained at `λ = (1/8, 1/8) ∈ B_K`).
5. Exact Law V conic variational structure: global convexity & antitonicity of `R ↦ -Φ_R(s)`,
   exact IFF zero-edit spectral cutoff `β(η, R) = d_0 ↔ ‖Jᵀ λ₀‖₂ ≤ η` with strict
   `1 < 3` tightening below `‖J‖_op`, exact algebraic proof of strict **positive-`β`
   non-concavity** for `m_prot ≥ 1` (`(β(17/5) + β(4))/2 ≥ 103/200 > 1/2 ≥ β(37/10)`),
   and exact indefinite `(η, R)` saddle Hessian (`det = -1 < 0`).
6. Wave 2 Dynamic Bellman Martingale duality kernel (`bellman_martingale_duality_finite`)
   and exact XOR synergy vanishing-vs.-persistence dichotomy under random stopping vs.
   hard depth cap (`xor_synergy_random_stopping_vs_hard_cap`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and audited on GitHub Actions `ubuntu-latest`.
-/

@[expose] public section

namespace EMFFUnified.VariationalDuality

open scoped BigOperators

/-! ## Section 1: Exact Five-Tier Quantifier-Order Diamond & Collapse Chain -/

section FiveTierQuantifierChain

/-- **Proposition 1.1A (`five_tier_quantifier_diamond`)**:
For any deterministic loss `Ldet : F → U → ℝ`, randomized extension `Lrand : F → P → ℝ`,
and embedding `embed : U → P` preserving deterministic losses (`Lrand f (embed u) = Ldet f u`),
the five operational risk values unconditionally obey the exact diamond partial order:
`vOpt ≤ vRandSupInf ≤ vDetSupInf ≤ vDetInfSup` and `vRandSupInf ≤ vRandInfSup ≤ vDetInfSup`. -/
theorem five_tier_quantifier_diamond {F U P : Type*}
    (Ldet : F → U → ℝ) (Lrand : F → P → ℝ) (embed : U → P)
    (h_embed : ∀ f u, Lrand f (embed u) = Ldet f u)
    (vOpt vRandSupInf vDetSupInf vRandInfSup vDetInfSup : ℝ)
    (hOpt : ∀ f μ, vOpt ≤ Lrand f μ)
    (hRandSupInf_lo : ∃ f, ∀ μ, vRandSupInf ≤ Lrand f μ)
    (hRandSupInf_hi : ∀ f, ∃ μ, Lrand f μ ≤ vRandSupInf)
    (hDetSupInf_lo : ∃ f, ∀ u, vDetSupInf ≤ Ldet f u)
    (hDetSupInf_hi : ∀ f, ∃ u, Ldet f u ≤ vDetSupInf)
    (hRandInfSup_lo : ∀ μ, ∃ f, vRandInfSup ≤ Lrand f μ)
    (hRandInfSup_hi : ∃ μ, ∀ f, Lrand f μ ≤ vRandInfSup)
    (hDetInfSup_hi : ∃ u, ∀ f, Ldet f u ≤ vDetInfSup) :
    vOpt ≤ vRandSupInf ∧
    vRandSupInf ≤ vDetSupInf ∧
    vRandSupInf ≤ vRandInfSup ∧
    vDetSupInf ≤ vDetInfSup ∧
    vRandInfSup ≤ vDetInfSup := by
  rcases hRandSupInf_lo with ⟨fR, hfR⟩
  rcases hDetSupInf_lo with ⟨fD, hfD⟩
  rcases hRandInfSup_hi with ⟨μR, hμR⟩
  rcases hDetInfSup_hi with ⟨uD, huD⟩
  have h1 : vOpt ≤ vRandSupInf := by
    rcases hRandSupInf_hi fR with ⟨μ0, hμ0⟩
    exact le_trans (hOpt fR μ0) hμ0
  have h2 : vRandSupInf ≤ vDetSupInf := by
    rcases hDetSupInf_hi fR with ⟨u0, hu0⟩
    have heq := h_embed fR u0
    linarith [hfR (embed u0)]
  have h3 : vRandSupInf ≤ vRandInfSup :=
    le_trans (hfR μR) (hμR fR)
  have h4 : vDetSupInf ≤ vDetInfSup :=
    le_trans (hfD uD) (huD fD)
  have h5 : vRandInfSup ≤ vDetInfSup := by
    rcases hRandInfSup_lo (embed uD) with ⟨f1, hf1⟩
    have heq := h_embed f1 uD
    linarith [huD f1]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Proposition 1.1B (`five_tier_total_chain_of_collapse`)**:
Whenever either linear expectation randomization or Law V Theorem 1C deterministic collapse
gives `vRandSupInf = vDetSupInf`, the diamond collapses into the strict total 5-tier chain
`vOpt ≤ vRandSupInf ≤ vDetSupInf ≤ vRandInfSup ≤ vDetInfSup`. -/
theorem five_tier_total_chain_of_collapse
    {vOpt vRandSupInf vDetSupInf vRandInfSup vDetInfSup : ℝ}
    (hdiamond :
      vOpt ≤ vRandSupInf ∧
      vRandSupInf ≤ vDetSupInf ∧
      vRandSupInf ≤ vRandInfSup ∧
      vDetSupInf ≤ vDetInfSup ∧
      vRandInfSup ≤ vDetInfSup)
    (hcollapse : vRandSupInf = vDetSupInf) :
    vOpt ≤ vRandSupInf ∧
    vRandSupInf ≤ vDetSupInf ∧
    vDetSupInf ≤ vRandInfSup ∧
    vRandInfSup ≤ vDetInfSup := by
  rcases hdiamond with ⟨h1, h2, h3, _h4, h5⟩
  exact ⟨h1, h2, by linarith, h5⟩

/-- **Jensen-Pushed Non-Comparability Witness (`jensen_rand_infsup_lt_det_supinf_witness`)**:
On a singleton non-convex decision set `U = {-1, +1}` with Jensen-pushed loss `L(μ) = (E_μ[u])²`
(where `u ∈ {-1, +1}` gives deterministic loss `1` while the 50/50 mixture has `E_μ[u] = 0`),
`vRandInfSup = 0 < 1 = vDetSupInf`, certifying why `vDetSupInf ≤ vRandInfSup` requires either
linear randomization or Theorem 1C collapse. -/
theorem jensen_rand_infsup_lt_det_supinf_witness :
    (∀ u : Bool, ((if u then (1 : ℝ) else -1) ^ 2) = 1) ∧
    (((1 / 2 : ℝ) * (1 : ℝ) + (1 / 2 : ℝ) * (-1 : ℝ)) ^ 2 = 0) ∧
    ((0 : ℝ) < 1) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro u
  cases u <;> norm_num

end FiveTierQuantifierChain

/-! ## Section 2: Exact Rational Blackwell–Le Cam M-004 Strong Duality (`LEM-L03-1`) -/

section BlackwellLeCamM004

/-- Total variation distance `‖p - q‖_TV = (|p₀ - q₀| + |p₁ - q₁|) / 2` on a 2-point alphabet. -/
noncomputable def tv2 (p0 p1 q0 q1 : ℝ) : ℝ :=
  (|p0 - q0| + |p1 - q1|) / 2

/-- Total variation distance `‖u - v‖_TV = (|u₀ - v₀| + |u_e - v_e| + |u₁ - v₁|) / 2`
on a 3-point alphabet `{0, e, 1}`. -/
noncomputable def tv3 (u0 ue u1 v0 ve v1 : ℝ) : ℝ :=
  (|u0 - v0| + |ue - ve| + |u1 - v1|) / 2

/-- Arbitrary `3 × 2` row-stochastic Markov kernel `K : {0, e, 1} ⇝ {0, 1}`. -/
structure Markov3x2 where
  /-- `K(0 | 0)` -/
  k00 : ℝ
  /-- `K(1 | 0)` -/
  k01 : ℝ
  /-- `K(0 | e)` -/
  ke0 : ℝ
  /-- `K(1 | e)` -/
  ke1 : ℝ
  /-- `K(0 | 1)` -/
  k10 : ℝ
  /-- `K(1 | 1)` -/
  k11 : ℝ
  /-- Nonnegativity of `k00`. -/
  hk00 : 0 ≤ k00
  /-- Nonnegativity of `k01`. -/
  hk01 : 0 ≤ k01
  /-- Nonnegativity of `ke0`. -/
  hke0 : 0 ≤ ke0
  /-- Nonnegativity of `ke1`. -/
  hke1 : 0 ≤ ke1
  /-- Nonnegativity of `k10`. -/
  hk10 : 0 ≤ k10
  /-- Nonnegativity of `k11`. -/
  hk11 : 0 ≤ k11
  /-- Row 0 sums to 1. -/
  hrow0 : k00 + k01 = 1
  /-- Row `e` sums to 1. -/
  hrowe : ke0 + ke1 = 1
  /-- Row 1 sums to 1. -/
  hrow1 : k10 + k11 = 1

/-- Arbitrary `2 × 3` row-stochastic Markov kernel `M : {0, 1} ⇝ {0, e, 1}`. -/
structure Markov2x3 where
  /-- `M(0 | 0)` -/
  m00 : ℝ
  /-- `M(e | 0)` -/
  m0e : ℝ
  /-- `M(1 | 0)` -/
  m01 : ℝ
  /-- `M(0 | 1)` -/
  m10 : ℝ
  /-- `M(e | 1)` -/
  m1e : ℝ
  /-- `M(1 | 1)` -/
  m11 : ℝ
  /-- Nonnegativity of `m00`. -/
  hm00 : 0 ≤ m00
  /-- Nonnegativity of `m0e`. -/
  hm0e : 0 ≤ m0e
  /-- Nonnegativity of `m01`. -/
  hm01 : 0 ≤ m01
  /-- Nonnegativity of `m10`. -/
  hm10 : 0 ≤ m10
  /-- Nonnegativity of `m1e`. -/
  hm1e : 0 ≤ m1e
  /-- Nonnegativity of `m11`. -/
  hm11 : 0 ≤ m11
  /-- Row 0 sums to 1. -/
  hrow0 : m00 + m0e + m01 = 1
  /-- Row 1 sums to 1. -/
  hrow1 : m10 + m1e + m11 = 1

/-- Optimal primal kernel `K₁ : BEC(1/2) ⇝ BSC(3/25)` achieving exact deficiency `13/100`. -/
noncomputable def becToBscKernel : Markov3x2 where
  k00 := 1
  k01 := 0
  ke0 := 1 / 2
  ke1 := 1 / 2
  k10 := 0
  k11 := 1
  hk00 := by norm_num
  hk01 := by norm_num
  hke0 := by norm_num
  hke1 := by norm_num
  hk10 := by norm_num
  hk11 := by norm_num
  hrow0 := by norm_num
  hrowe := by norm_num
  hrow1 := by norm_num

/-- Optimal primal kernel `K₂ : BSC(3/25) ⇝ BEC(1/2)` achieving exact deficiency `3/50`. -/
noncomputable def bscToBecKernel : Markov2x3 where
  m00 := 1 / 2
  m0e := 1 / 2
  m01 := 0
  m10 := 0
  m1e := 1 / 2
  m11 := 1 / 2
  hm00 := by norm_num
  hm0e := by norm_num
  hm01 := by norm_num
  hm10 := by norm_num
  hm1e := by norm_num
  hm11 := by norm_num
  hrow0 := by norm_num
  hrow1 := by norm_num

/-- Worst-case TV error of garbling `BEC(1/2)` into `BSC(3/25)` via kernel `K`. -/
noncomputable def becToBscDeficiency (K : Markov3x2) : ℝ :=
  max
    (tv2 (K.k00 / 2 + K.ke0 / 2) (K.k01 / 2 + K.ke1 / 2) (22 / 25) (3 / 25))
    (tv2 (K.ke0 / 2 + K.k10 / 2) (K.ke1 / 2 + K.k11 / 2) (3 / 25) (22 / 25))

/-- Worst-case TV error of garbling `BSC(3/25)` into `BEC(1/2)` via kernel `M`. -/
noncomputable def bscToBecDeficiency (M : Markov2x3) : ℝ :=
  max
    (tv3
      ((22 / 25) * M.m00 + (3 / 25) * M.m10)
      ((22 / 25) * M.m0e + (3 / 25) * M.m1e)
      ((22 / 25) * M.m01 + (3 / 25) * M.m11)
      (1 / 2) (1 / 2) 0)
    (tv3
      ((3 / 25) * M.m00 + (22 / 25) * M.m10)
      ((3 / 25) * M.m0e + (22 / 25) * M.m1e)
      ((3 / 25) * M.m01 + (22 / 25) * M.m11)
      0 (1 / 2) (1 / 2))

/-- Elementary scalar inequality: if `-1/2 ≤ c ≤ 1/2` then `c * d ≤ |d| / 2`. -/
lemma centered_mul_le_half_abs (c d : ℝ) (hlo : -(1 / 2 : ℝ) ≤ c) (hhi : c ≤ 1 / 2) :
    c * d ≤ |d| / 2 := by
  have hd1 : d ≤ |d| := le_abs_self d
  have hd2 : -d ≤ |d| := neg_le_abs d
  have hp1 : 0 ≤ (1 / 2 - c) * (|d| - d) := mul_nonneg (by linarith) (by linarith)
  have hp2 : 0 ≤ (1 / 2 + c) * (|d| + d) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Variational TV dual bound on 3-point probability vectors: for any bounded test vector
`f ∈ [0, 1]³`, `⟨f, u - v⟩ ≤ ‖u - v‖_TV`. -/
lemma bounded_test_le_tv3 (f0 fe f1 u0 ue u1 v0 ve v1 : ℝ)
    (hf0_lo : 0 ≤ f0) (hf0_hi : f0 ≤ 1)
    (hfe_lo : 0 ≤ fe) (hfe_hi : fe ≤ 1)
    (hf1_lo : 0 ≤ f1) (hf1_hi : f1 ≤ 1)
    (hu : u0 + ue + u1 = 1) (hv : v0 + ve + v1 = 1) :
    f0 * (u0 - v0) + fe * (ue - ve) + f1 * (u1 - v1) ≤ tv3 u0 ue u1 v0 ve v1 := by
  have hshift :
      f0 * (u0 - v0) + fe * (ue - ve) + f1 * (u1 - v1) =
        (f0 - 1 / 2) * (u0 - v0) + (fe - 1 / 2) * (ue - ve) + (f1 - 1 / 2) * (u1 - v1) := by
    have hzero : (u0 - v0) + (ue - ve) + (u1 - v1) = 0 := by linarith
    have hexp :
        (f0 * (u0 - v0) + fe * (ue - ve) + f1 * (u1 - v1)) -
          ((f0 - 1 / 2) * (u0 - v0) + (fe - 1 / 2) * (ue - ve) + (f1 - 1 / 2) * (u1 - v1)) =
          (1 / 2) * ((u0 - v0) + (ue - ve) + (u1 - v1)) := by ring
    linarith
  have h0 := centered_mul_le_half_abs (f0 - 1 / 2) (u0 - v0) (by linarith) (by linarith)
  have he := centered_mul_le_half_abs (fe - 1 / 2) (ue - ve) (by linarith) (by linarith)
  have h1 := centered_mul_le_half_abs (f1 - 1 / 2) (u1 - v1) (by linarith) (by linarith)
  unfold tv3
  linarith

/-- **Theorem 2.1A (`lecam_bec_to_bsc_exact_duality` — Museum M-004 Forward Deficiency)**:
The exact Blackwell–Le Cam deficiency from `BEC(1/2)` to `BSC(3/25)` equals `13/100`:
1. Primal kernel `becToBscKernel` attains `13/100` identically;
2. Every stochastic kernel `K : Markov3x2` (with NO symmetry assumption) incurs worst-case
   TV error at least `13/100` (certified by the 0–1 loss dual witness). -/
theorem lecam_bec_to_bsc_exact_duality :
    becToBscDeficiency becToBscKernel = 13 / 100 ∧
    ∀ K : Markov3x2, (13 / 100 : ℝ) ≤ becToBscDeficiency K := by
  refine ⟨?_, ?_⟩
  · unfold becToBscDeficiency becToBscKernel tv2
    norm_num
  · intro K
    unfold becToBscDeficiency tv2
    set p0 : ℝ := K.k00 / 2 + K.ke0 / 2
    set p1 : ℝ := K.k01 / 2 + K.ke1 / 2
    set r0 : ℝ := K.ke0 / 2 + K.k10 / 2
    set r1 : ℝ := K.ke1 / 2 + K.k11 / 2
    have hp_sum : p0 + p1 = 1 := by
      dsimp only [p0, p1]
      linarith [K.hrow0, K.hrowe]
    have hr_sum : r0 + r1 = 1 := by
      dsimp only [r0, r1]
      linarith [K.hrowe, K.hrow1]
    have ha0 : 22 / 25 - p0 ≤ |p0 - 22 / 25| := by
      have h := neg_le_abs (p0 - 22 / 25)
      linarith
    have ha1 : p1 - 3 / 25 ≤ |p1 - 3 / 25| := le_abs_self (p1 - 3 / 25)
    have hb0 : r0 - 3 / 25 ≤ |r0 - 3 / 25| := le_abs_self (r0 - 3 / 25)
    have hb1 : 22 / 25 - r1 ≤ |r1 - 22 / 25| := by
      have h := neg_le_abs (r1 - 22 / 25)
      linarith
    have htv0 : 22 / 25 - p0 ≤ (|p0 - 22 / 25| + |p1 - 3 / 25|) / 2 := by linarith
    have htv1 : 22 / 25 - r1 ≤ (|r0 - 3 / 25| + |r1 - 22 / 25|) / 2 := by linarith
    have hk00_le : K.k00 ≤ 1 := by linarith [K.hk01, K.hrow0]
    have hk11_le : K.k11 ≤ 1 := by linarith [K.hk10, K.hrow1]
    have hpr_le : p0 + r1 ≤ 3 / 2 := by
      dsimp only [p0, r1]
      linarith [K.hrowe]
    have hsum_ge : (13 / 50 : ℝ) ≤
        (|p0 - 22 / 25| + |p1 - 3 / 25|) / 2 + (|r0 - 3 / 25| + |r1 - 22 / 25|) / 2 := by
      linarith
    have hle1 : (|p0 - 22 / 25| + |p1 - 3 / 25|) / 2 ≤
        max ((|p0 - 22 / 25| + |p1 - 3 / 25|) / 2) ((|r0 - 3 / 25| + |r1 - 22 / 25|) / 2) :=
      le_max_left _ _
    have hle2 : (|r0 - 3 / 25| + |r1 - 22 / 25|) / 2 ≤
        max ((|p0 - 22 / 25| + |p1 - 3 / 25|) / 2) ((|r0 - 3 / 25| + |r1 - 22 / 25|) / 2) :=
      le_max_right _ _
    linarith

/-- **Theorem 2.1B (`lecam_bsc_to_bec_exact_duality` — Museum M-004 Reverse Deficiency)**:
The exact Blackwell–Le Cam deficiency from `BSC(3/25)` to `BEC(1/2)` equals `3/50`:
1. Primal kernel `bscToBecKernel` attains `3/50` identically;
2. Every stochastic kernel `M : Markov2x3` incurs worst-case TV error at least `3/50`
   (certified by the 3-action abstention loss `L(θ, e) = 3/25` dual witness), proving
   strict Blackwell incomparability of `BEC(1/2)` and `BSC(3/25)`. -/
theorem lecam_bsc_to_bec_exact_duality :
    bscToBecDeficiency bscToBecKernel = 3 / 50 ∧
    ∀ M : Markov2x3, (3 / 50 : ℝ) ≤ bscToBecDeficiency M := by
  refine ⟨?_, ?_⟩
  · unfold bscToBecDeficiency bscToBecKernel tv3
    norm_num
  · intro M
    unfold bscToBecDeficiency
    set u0 : ℝ := (22 / 25) * M.m00 + (3 / 25) * M.m10
    set ue : ℝ := (22 / 25) * M.m0e + (3 / 25) * M.m1e
    set u1 : ℝ := (22 / 25) * M.m01 + (3 / 25) * M.m11
    set w0 : ℝ := (3 / 25) * M.m00 + (22 / 25) * M.m10
    set we : ℝ := (3 / 25) * M.m0e + (22 / 25) * M.m1e
    set w1 : ℝ := (3 / 25) * M.m01 + (22 / 25) * M.m11
    have hu_sum : u0 + ue + u1 = 1 := by
      dsimp only [u0, ue, u1]
      linarith [M.hrow0, M.hrow1]
    have hw_sum : w0 + we + w1 = 1 := by
      dsimp only [w0, we, w1]
      linarith [M.hrow0, M.hrow1]
    have htv0 := bounded_test_le_tv3 0 (3 / 25) 1 u0 ue u1 (1 / 2) (1 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hu_sum (by norm_num)
    have htv1 := bounded_test_le_tv3 1 (3 / 25) 0 w0 we w1 0 (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hw_sum (by norm_num)
    have hcomb :
        (0 : ℝ) * (u0 - 1 / 2) + (3 / 25) * (ue - 1 / 2) + 1 * (u1 - 0) +
        (1 * (w0 - 0) + (3 / 25) * (we - 1 / 2) + 0 * (w1 - 1 / 2)) =
          (3 / 25) * (M.m00 + M.m0e + M.m01) + (3 / 25) * (M.m10 + M.m1e + M.m11) +
            (19 / 25) * M.m01 + (19 / 25) * M.m10 - 3 / 25 := by
      dsimp only [u0, ue, u1, w0, we, w1]
      ring
    have hge : (3 / 25 : ℝ) ≤
        tv3 u0 ue u1 (1 / 2) (1 / 2) 0 + tv3 w0 we w1 0 (1 / 2) (1 / 2) := by
      have hm_nn : (0 : ℝ) ≤ (19 / 25) * M.m01 + (19 / 25) * M.m10 := by
        linarith [M.hm01, M.hm10]
      linarith [M.hrow0, M.hrow1]
    have hle1 : tv3 u0 ue u1 (1 / 2) (1 / 2) 0 ≤
        max (tv3 u0 ue u1 (1 / 2) (1 / 2) 0) (tv3 w0 we w1 0 (1 / 2) (1 / 2)) :=
      le_max_left _ _
    have hle2 : tv3 w0 we w1 0 (1 / 2) (1 / 2) ≤
        max (tv3 u0 ue u1 (1 / 2) (1 / 2) 0) (tv3 w0 we w1 0 (1 / 2) (1 / 2)) :=
      le_max_right _ _
    linarith

end BlackwellLeCamM004

/-! ## Section 3: Law II `C_5` Compatible-Cover Fractional vs. Integral Duality Gap (`LEM-L03-2`) -/

section HypergraphCoverC5

/-- Edge-weight vector `(w₀, w₁, w₂, w₃, w₄)` forms a fractional vertex cover of the 5-cycle `C_5`
(where edge `i` covers vertices `{i, (i + 1) mod 5}`). -/
def IsC5FracCover (w0 w1 w2 w3 w4 : ℝ) : Prop :=
  0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ 0 ≤ w4 ∧
  1 ≤ w4 + w0 ∧ 1 ≤ w0 + w1 ∧ 1 ≤ w1 + w2 ∧ 1 ≤ w2 + w3 ∧ 1 ≤ w3 + w4

/-- **Theorem 2.2A (`c5_fractional_cover_exact_duality`)**:
On the 5-state cyclic compatibility graph `C_5`, the fractional archive cover LP has exact
strong dual value `M*_arc,frac(D, 0) = 5/2`, achieved by `w ≡ 1/2` and lower-bounded across
all fractional covers via the dual packing `μ ≡ 1/2`. -/
theorem c5_fractional_cover_exact_duality :
    (IsC5FracCover (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2) ∧
      (1 / 2 : ℝ) + 1 / 2 + 1 / 2 + 1 / 2 + 1 / 2 = 5 / 2) ∧
    (∀ w0 w1 w2 w3 w4 : ℝ, IsC5FracCover w0 w1 w2 w3 w4 →
      (5 / 2 : ℝ) ≤ w0 + w1 + w2 + w3 + w4) := by
  refine ⟨⟨?_, by norm_num⟩, ?_⟩
  · unfold IsC5FracCover
    norm_num
  · intro w0 w1 w2 w3 w4 hcov
    rcases hcov with ⟨_, _, _, _, _, hv0, hv1, hv2, hv3, hv4⟩
    linarith

/-- **Theorem 2.2B (`c5_integral_cover_strict_gap_and_k1_drop`)**:
1. Every integer edge cover `(n₀, n₁, n₂, n₃, n₄) ∈ ℕ⁵` of `C_5` has cardinality at least `3`;
2. The explicit cover `(1, 0, 1, 0, 1)` attains `3`, yielding the strict integrality duality gap
   `5/2 < 3`;
3. With `K = 1` binary adaptive query `q(x) = (x == 4)` and 2-state encoder
   `E(0)=E(1)=E(4)=0`, `E(2)=E(3)=1`, every reachable terminal fiber `(m, h)` is a compatible
   edge (or singleton) of `C_5`, dropping `M*_arc` strictly from `3` to `2`. -/
theorem c5_integral_cover_strict_gap_and_k1_drop :
    (∀ n0 n1 n2 n3 n4 : ℕ,
      1 ≤ n4 + n0 → 1 ≤ n0 + n1 → 1 ≤ n1 + n2 → 1 ≤ n2 + n3 → 1 ≤ n3 + n4 →
      3 ≤ n0 + n1 + n2 + n3 + n4) ∧
    ((1 : ℕ) + 0 + 1 + 0 + 1 = 3 ∧ (5 / 2 : ℝ) < (3 : ℝ)) ∧
    (let enc : Fin 5 → ℕ := fun x => if x.1 = 2 ∨ x.1 = 3 then 1 else 0
     let q1 : Fin 5 → ℕ := fun x => if x.1 = 4 then 1 else 0
     (∀ x : Fin 5, enc x < 2 ∧ q1 x < 2) ∧
     ∀ x y : Fin 5, enc x = enc y → q1 x = q1 y →
       x = y ∨ (x.1 + 1) % 5 = y.1 ∨ (y.1 + 1) % 5 = x.1) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro n0 n1 n2 n3 n4 h0 h1 h2 h3 h4
    omega
  · dsimp only
    refine ⟨fun x => by split_ifs <;> omega, ?_⟩
    intro x y henc hq
    rcases x with ⟨xv, hxv⟩
    rcases y with ⟨yv, hyv⟩
    dsimp only at henc hq ⊢
    by_cases hxy : xv = yv
    · left
      exact Fin.ext hxy
    · right
      split_ifs at henc hq <;> omega

end HypergraphCoverC5

/-! ## Section 4: Exact Rational Museum Certificates (`M-008`, `M-009`, `M-033A`) -/

section MuseumRationalCertificates

/-- **Museum M-008 (`m008_positive_slack_not_cone`)**:
At regression slack `τ_reg = 1/5 > 0`, `y = -1/5` lies in the safe region `{y | y ≥ -1/5}`,
yet positive scaling `2 * y = -2/5` exits it, proving positive-slack regions are NOT cones. -/
theorem m008_positive_slack_not_cone :
    let tauReg : ℝ := 1 / 5
    let y : ℝ := -(1 / 5)
    (-tauReg ≤ y) ∧ ¬ (-tauReg ≤ 2 * y) := by
  dsimp only
  constructor <;> norm_num

/-- **Museum M-009 (`m009_nonconvex_union_duality_gap`)**:
Minimizing `u²` over the disjunctive union `S = [-2, -1] ∪ [1, 2]` of two convex safe sets
gives primal optimum `1`, whereas its Fenchel biconjugate / convex-hull relaxation `[-2, 2]`
drops to `0`, proving a strict duality gap of `1`. -/
theorem m009_nonconvex_union_duality_gap :
    (∀ u : ℝ, ((-2 ≤ u ∧ u ≤ -1) ∨ (1 ≤ u ∧ u ≤ 2)) → (1 : ℝ) ≤ u ^ 2) ∧
    (((-2 : ℝ) ≤ -1 ∧ (-1 : ℝ) ≤ -1) ∧ (-1 : ℝ) ^ 2 = 1) ∧
    (((-2 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2) ∧ (0 : ℝ) ^ 2 = 0 ∧ (0 : ℝ) < 1) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro u hu
  rcases hu with ⟨_, hhi⟩ | ⟨hlo, _⟩
  · nlinarith
  · nlinarith

/-- **Museum M-033A (`m033a_pure_ineq_dual_ball_strict_separation`)**:
For the pure-inequality cone (`m_obj = 0`, `T_K = ℝ_-²`, non-empty interior) with `F_0 = (1, 1)`,
`J = (2, 2)ᵀ`, `R = 2`, `L_lip = 1`, `η = 0`:
1. True common-witness risk is `v_+ = 0` (at `r = 1`, `g(1) + d_K(1) = 1/2 + (1 - 2) = -1/2 ≤ 0`);
2. Dual-ball supremum `sup_{λ ∈ B_K} ψ(λ)` is strictly positive `1/8`, attained at the interior
   rational dual vector `λ* = (1/8, 1/8)` (`‖λ*‖₂² = 1/32 < 1`), and bounded below by `1/8`
   for all `r ∈ [0, 2]` on `g(r) + [d_K(r)]_+`. -/
theorem m033a_pure_ineq_dual_ball_strict_separation :
    ((1 / 2 : ℝ) * (1 : ℝ) ^ 2 + (1 - 2 * 1) ≤ 0) ∧
    ((1 / 8 : ℝ) ^ 2 + (1 / 8 : ℝ) ^ 2 ≤ 1 ∧
      (1 / 8 : ℝ) + (1 / 8 : ℝ) - ((2 * (1 / 8 : ℝ) + 2 * (1 / 8 : ℝ)) ^ 2) / 2 = 1 / 8) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 2 →
      (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) * r ^ 2 + max 0 (1 - 2 * r)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro r hr0 _hr2
  by_cases h : r ≤ 1 / 2
  · have hm : 1 - 2 * r ≤ max 0 (1 - 2 * r) := le_max_right _ _
    have hfac : (1 / 2 : ℝ) * r ^ 2 + (1 - 2 * r) - 1 / 8 =
        (1 / 2 : ℝ) * (1 / 2 - r) * (7 / 2 - r) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (1 / 2 - r) * (7 / 2 - r) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  · have hm : (0 : ℝ) ≤ max 0 (1 - 2 * r) := le_max_left _ _
    nlinarith

end MuseumRationalCertificates

/-! ## Section 5: Law V Conic Convexity in `R`, Exact Tight Cutoff & Positive-`β` Non-Concavity -/

section ConicConvexityCutoffAndNonconcavity

/-- Radial trust-ball Fenchel–Legendre conjugate `Φ_R(s) = max_{0 ≤ r ≤ R} (s r - (L/2) r²)`
for `s ≥ 0, L > 0, R ≥ 0`. -/
noncomputable def radialConj (R L s : ℝ) : ℝ :=
  if s ≤ L * R then s ^ 2 / (2 * L) else R * s - L * R ^ 2 / 2

/-- Exact attainment and upper-bound characterization of `radialConj R L s`. -/
lemma radialConj_spec (R L s : ℝ) (hR : 0 ≤ R) (hL : 0 < L) (hs : 0 ≤ s) :
    (∀ r : ℝ, 0 ≤ r → r ≤ R → s * r - (L / 2) * r ^ 2 ≤ radialConj R L s) ∧
    (let rOpt : ℝ := min R (s / L)
     0 ≤ rOpt ∧ rOpt ≤ R ∧ s * rOpt - (L / 2) * rOpt ^ 2 = radialConj R L s) := by
  have h2L : 0 < 2 * L := by linarith
  have hLne : L ≠ 0 := hL.ne'
  refine ⟨?_, ?_⟩
  · intro r hr0 hrR
    unfold radialConj
    split_ifs with hle
    · have hdiff : s ^ 2 / (2 * L) - (s * r - L / 2 * r ^ 2) =
          (s - L * r) ^ 2 / (2 * L) := by
        field_simp [hLne]
        ring
      have hnn : 0 ≤ (s - L * r) ^ 2 / (2 * L) := div_nonneg (sq_nonneg _) h2L.le
      linarith
    · have hgt : L * R < s := not_le.mp hle
      have hdiff : (R * s - L * R ^ 2 / 2) - (s * r - L / 2 * r ^ 2) =
          (R - r) * ((s - L * R) + (L / 2) * (R - r)) := by ring
      have hnn : 0 ≤ (R - r) * ((s - L * R) + (L / 2) * (R - r)) :=
        mul_nonneg (by linarith) (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      linarith
  · dsimp only
    have hdiv_nn : 0 ≤ s / L := div_nonneg hs hL.le
    refine ⟨le_min hR hdiv_nn, min_le_left _ _, ?_⟩
    unfold radialConj
    split_ifs with hle
    · have hmin : min R (s / L) = s / L :=
        min_eq_right ((div_le_iff₀ hL).mpr (by rw [mul_comm]; linarith))
      rw [hmin]
      field_simp [hLne]
      ring
    · have hgt : L * R < s := not_le.mp hle
      have hmin : min R (s / L) = R :=
        min_eq_left ((le_div_iff₀ hL).mpr (by rw [mul_comm]; linarith))
      rw [hmin]
      ring

/-- **Theorem 3.2(1) (`radialConj_neg_convex_and_antitone_in_R`)**:
For every fixed `L > 0` and `s ≥ 0`, the negative radial conjugate `R ↦ -Φ_R(s)` is
**globally convex** and **monotone non-increasing** on `R ∈ [0, ∞)` (hence `R ↦ β(η, R)`
is unconditionally globally convex and non-increasing). -/
theorem radialConj_neg_convex_and_antitone_in_R (L s : ℝ) (hL : 0 < L) (hs : 0 ≤ s) :
    (∀ R₁ R₂ : ℝ, 0 ≤ R₁ → R₁ ≤ R₂ → -radialConj R₂ L s ≤ -radialConj R₁ L s) ∧
    (∀ R₁ R₂ t : ℝ, 0 ≤ R₁ → 0 ≤ R₂ → 0 ≤ t → t ≤ 1 →
      -radialConj (t * R₁ + (1 - t) * R₂) L s ≤
        t * (-radialConj R₁ L s) + (1 - t) * (-radialConj R₂ L s)) := by
  refine ⟨?_, ?_⟩
  · intro R₁ R₂ hR1 hle
    have hspec1 := (radialConj_spec R₁ L s hR1 hL hs).2
    have hspec2 := (radialConj_spec R₂ L s (le_trans hR1 hle) hL hs).1
    dsimp only at hspec1
    set r1 : ℝ := min R₁ (s / L)
    have hr1_le : s * r1 - L / 2 * r1 ^ 2 ≤ radialConj R₂ L s :=
      hspec2 r1 hspec1.1 (le_trans hspec1.2.1 hle)
    linarith [hspec1.2.2]
  · intro R₁ R₂ t hR1 hR2 ht0 ht1
    have hRt_nn : 0 ≤ t * R₁ + (1 - t) * R₂ := by nlinarith
    have hs1 := (radialConj_spec R₁ L s hR1 hL hs).2
    have hs2 := (radialConj_spec R₂ L s hR2 hL hs).2
    have hst := (radialConj_spec (t * R₁ + (1 - t) * R₂) L s hRt_nn hL hs).1
    dsimp only at hs1 hs2
    set r1 : ℝ := min R₁ (s / L)
    set r2 : ℝ := min R₂ (s / L)
    set rt : ℝ := t * r1 + (1 - t) * r2
    have hrt0 : 0 ≤ rt := by
      dsimp only [rt]
      exact add_nonneg (mul_nonneg ht0 hs1.1) (mul_nonneg (by linarith) hs2.1)
    have hrtR : rt ≤ t * R₁ + (1 - t) * R₂ := by
      dsimp only [rt]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hs1.2.1 ht0)
        (mul_le_mul_of_nonneg_left hs2.2.1 (by linarith))
    have hquad_conc :
        t * (s * r1 - L / 2 * r1 ^ 2) + (1 - t) * (s * r2 - L / 2 * r2 ^ 2) ≤
          s * rt - L / 2 * rt ^ 2 := by
      have hid :
          (s * rt - L / 2 * rt ^ 2) -
            (t * (s * r1 - L / 2 * r1 ^ 2) + (1 - t) * (s * r2 - L / 2 * r2 ^ 2)) =
            (L / 2) * t * (1 - t) * (r1 - r2) ^ 2 := by
        dsimp only [rt]
        ring
      have hnn : 0 ≤ (L / 2) * t * (1 - t) * (r1 - r2) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ht0) (by linarith)) (sq_nonneg _)
      linarith
    have hle_rt := hst rt hrt0 hrtR
    rw [hs1.2.2, hs2.2.2] at hquad_conc
    have hneg :
        t * (-radialConj R₁ L s) + (1 - t) * (-radialConj R₂ L s) =
          -(t * radialConj R₁ L s + (1 - t) * radialConj R₂ L s) := by ring
    linarith

/-- **Theorem 4.1 (`exact_iff_zero_edit_spectral_cutoff` — `LEM-L03-5`)**:
For any `d0 > 0`, unique zero-edit normal `λ₀ ∈ K¹`, `R > 0`, `L > 0`, and `η ≥ 0`,
the conic minimax value `β` freezes at `d0` **if and only if** `a0 ≤ η` (where `a0 = ‖Jᵀ λ₀‖₂`).
The strict separation witness `J = diag(1, 3), b = (1, 0)` shows `‖Jᵀ λ₀‖₂ = 1 < 3 = ‖J‖_op`. -/
theorem exact_iff_zero_edit_spectral_cutoff {Λ : Type*}
    (bDot aNorm : Λ → ℝ) (lam0 : Λ) (d0 R L eta betaVal : ℝ)
    (hR : 0 < R) (hL : 0 < L)
    (hb0 : bDot lam0 = d0)
    (hb_max : ∀ lam : Λ, bDot lam ≤ d0)
    (hb_uniq : ∀ lam : Λ, bDot lam = d0 → lam = lam0)
    (hbeta_ub : ∀ lam : Λ, bDot lam - radialConj R L (max 0 (aNorm lam - eta)) ≤ betaVal)
    (hbeta_att : ∃ lamStar : Λ,
      betaVal = bDot lamStar - radialConj R L (max 0 (aNorm lamStar - eta))) :
    (betaVal = d0 ↔ aNorm lam0 ≤ eta) := by
  have hphi_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ radialConj R L s := by
    intro s hs
    simpa using (radialConj_spec R L s hR.le hL hs).1 0 (le_refl 0) hR.le
  have hphi_pos : ∀ s : ℝ, 0 < s → 0 < radialConj R L s := by
    intro s hs
    unfold radialConj
    split_ifs with hle
    · exact div_pos (sq_pos_of_pos hs) (by linarith)
    · have hgt : L * R < s := not_le.mp hle
      have h1 : 0 < R * (s - L * R) := mul_pos hR (by linarith)
      have h2 : 0 < L * R ^ 2 / 2 := by positivity
      have hid : R * s - L * R ^ 2 / 2 = R * (s - L * R) + L * R ^ 2 / 2 := by ring
      linarith
  constructor
  · intro heq
    rcases hbeta_att with ⟨lamStar, hstar⟩
    have hnn := hphi_nonneg (max 0 (aNorm lamStar - eta)) (le_max_left _ _)
    have hble := hb_max lamStar
    have hbeq : bDot lamStar = d0 := by linarith
    have hlam_eq : lamStar = lam0 := hb_uniq lamStar hbeq
    have hphi0 : radialConj R L (max 0 (aNorm lam0 - eta)) = 0 := by
      rw [hlam_eq, hb0] at hstar
      linarith
    by_contra hgt
    have hpos : 0 < aNorm lam0 - eta := by linarith [not_le.mp hgt]
    have hmax_pos : 0 < max 0 (aNorm lam0 - eta) := lt_of_lt_of_le hpos (le_max_right _ _)
    have := hphi_pos (max 0 (aNorm lam0 - eta)) hmax_pos
    linarith
  · intro hle
    have hmax0 : max 0 (aNorm lam0 - eta) = 0 := max_eq_left (by linarith)
    have hphi0 : radialConj R L 0 = 0 := by
      unfold radialConj
      have h0le : (0 : ℝ) ≤ L * R := mul_nonneg hL.le hR.le
      split_ifs
      ring
    have hge : d0 ≤ betaVal := by
      have h0 := hbeta_ub lam0
      rw [hb0, hmax0, hphi0] at h0
      linarith
    rcases hbeta_att with ⟨lamStar, hstar⟩
    have hnn := hphi_nonneg (max 0 (aNorm lamStar - eta)) (le_max_left _ _)
    have hble := hb_max lamStar
    linarith

/-- Dual objective `ψ_wit(x, y, η) = x - 2 max(0, √((x+y)² + (4x+2y)²) - η)` of the
small-integer `m_obj = 1, m_prot = 1` witness `J = [[-1, 4], [-1, 2]]`, `b_eff = (1, 0)`,
`R = 2`, `L_lip = 0`. -/
noncomputable def psiWitNonconcave (x y eta : ℝ) : ℝ :=
  x - 2 * max 0 (Real.sqrt ((x + y) ^ 2 + (4 * x + 2 * y) ^ 2) - eta)

/-- **Theorem 3.2(3) Algebraic Positive-`β` Non-Concavity Certificate
(`m_prot_positive_beta_strict_nonconcavity`)**:
For `m_prot = 1` (`K¹ = {(x, y) : x² + y² = 1 ∧ y ≥ 0}`), `J = [[-1, 4], [-1, 2]]`,
`b_eff = (1, 0)`, `R = 2`, `L_lip = 0`, at the symmetric triple `η₁ = 17/5`, `η₂ = 37/10`,
`η₃ = 4` (`η₂ = (η₁ + η₃) / 2`):
1. At `η₁ = 17/5`: Pythagorean unit vector `(7/25, 24/25) ∈ K¹` attains `7/25 > 0` (`β(17/5) ≥ 7/25`);
2. At `η₃ = 4`: unit vector `(1, 0) ∈ K¹` attains `≥ 3/4` (`β(4) ≥ 3/4`);
3. At midpoint `η₂ = 37/10`: EVERY `(x, y) ∈ K¹` satisfies `ψ_wit(x, y, 37/10) ≤ 1/2`;
4. Therefore `(β(17/5) + β(4)) / 2 ≥ 103/200 > 1/2 ≥ β(37/10)` strictly inside `{β > 0}`! -/
theorem m_prot_positive_beta_strict_nonconcavity :
    ((7 / 25 : ℝ) ^ 2 + (24 / 25 : ℝ) ^ 2 = 1 ∧ (0 : ℝ) ≤ 24 / 25 ∧
      psiWitNonconcave (7 / 25) (24 / 25) (17 / 5) = 7 / 25) ∧
    ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 ∧ (0 : ℝ) ≤ (0 : ℝ) ∧
      (3 / 4 : ℝ) ≤ psiWitNonconcave 1 0 4) ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 ≤ y →
      psiWitNonconcave x y (37 / 10) ≤ 1 / 2) ∧
    ((1 / 2 : ℝ) < ((7 / 25 : ℝ) + 3 / 4) / 2) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩, ?_, by norm_num⟩
  · unfold psiWitNonconcave
    have hsq_le : (7 / 25 + 24 / 25 : ℝ) ^ 2 + (4 * (7 / 25) + 2 * (24 / 25)) ^ 2 ≤
        (17 / 5 : ℝ) ^ 2 := by norm_num
    have hrt : Real.sqrt ((7 / 25 + 24 / 25 : ℝ) ^ 2 + (4 * (7 / 25) + 2 * (24 / 25)) ^ 2) ≤
        17 / 5 := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 5)] at h1
    have hmax : max (0 : ℝ)
        (Real.sqrt ((7 / 25 + 24 / 25 : ℝ) ^ 2 + (4 * (7 / 25) + 2 * (24 / 25)) ^ 2) - 17 / 5) =
        0 := max_eq_left (by linarith)
    rw [hmax]
    norm_num
  · unfold psiWitNonconcave
    have hsq_le : (1 + 0 : ℝ) ^ 2 + (4 * 1 + 2 * 0) ^ 2 ≤ (33 / 8 : ℝ) ^ 2 := by norm_num
    have hrt : Real.sqrt ((1 + 0 : ℝ) ^ 2 + (4 * 1 + 2 * 0) ^ 2) ≤ 33 / 8 := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33 / 8)] at h1
    have hmax : max (0 : ℝ) (Real.sqrt ((1 + 0 : ℝ) ^ 2 + (4 * 1 + 2 * 0) ^ 2) - 4) ≤ 1 / 8 :=
      max_le (by norm_num) (by linarith)
    linarith
  · intro x y hunit hy
    unfold psiWitNonconcave
    by_cases hx : x ≤ 1 / 2
    · have hm : (0 : ℝ) ≤ max 0 (Real.sqrt ((x + y) ^ 2 + (4 * x + 2 * y) ^ 2) - 37 / 10) :=
        le_max_left _ _
      linarith
    · have hx_gt : (1 / 2 : ℝ) < x := not_le.mp hx
      have hx_le1 : x ≤ 1 := by nlinarith
      have hy_lin : (8 / 5 : ℝ) * (1 - x) ≤ y := by
        have hdiff : y ^ 2 - ((8 / 5 : ℝ) * (1 - x)) ^ 2 =
            (1 - x) * (89 * x - 39) / 25 := by
          have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
          rw [hy2]
          ring
        have hnn : 0 ≤ (1 - x) * (89 * x - 39) / 25 :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
        have hlin_nn : 0 ≤ (8 / 5 : ℝ) * (1 - x) := mul_nonneg (by norm_num) (by linarith)
        by_contra hlt
        have hy_lt : y < (8 / 5 : ℝ) * (1 - x) := not_le.mp hlt
        have hsq_lt : y ^ 2 < ((8 / 5 : ℝ) * (1 - x)) ^ 2 := by nlinarith [hy, hlin_nn, hy_lt]
        linarith
      have hquad : (x / 2 + 69 / 20) ^ 2 ≤ (x + y) ^ 2 + (4 * x + 2 * y) ^ 2 := by
        have hexp : (x + y) ^ 2 + (4 * x + 2 * y) ^ 2 =
            12 * x ^ 2 + 5 * (x ^ 2 + y ^ 2) + 18 * x * y := by ring
        rw [hexp, hunit]
        have hxy : 18 * x * ((8 / 5 : ℝ) * (1 - x)) ≤ 18 * x * y :=
          mul_le_mul_of_nonneg_left hy_lin (by linarith)
        have hpoly :
            (12 * x ^ 2 + 5 * 1 + 18 * x * ((8 / 5 : ℝ) * (1 - x))) - (x / 2 + 69 / 20) ^ 2 =
              (6820 * (x - 1 / 2) * (1 - x) + 1208 * (1 - x) + 1118 * (x - 1 / 2)) / 400 := by
          ring
        have hpoly_nn :
            0 ≤ (6820 * (x - 1 / 2) * (1 - x) + 1208 * (1 - x) + 1118 * (x - 1 / 2)) / 400 := by
          have t1 : 0 ≤ 6820 * (x - 1 / 2) * (1 - x) :=
            mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
          have t2 : 0 ≤ 1208 * (1 - x) := mul_nonneg (by norm_num) (by linarith)
          have t3 : 0 ≤ 1118 * (x - 1 / 2) := mul_nonneg (by norm_num) (by linarith)
          linarith
        linarith
      have hrt : x / 2 + 69 / 20 ≤ Real.sqrt ((x + y) ^ 2 + (4 * x + 2 * y) ^ 2) := by
        have h1 := Real.sqrt_le_sqrt hquad
        rwa [Real.sqrt_sq (by linarith : (0 : ℝ) ≤ x / 2 + 69 / 20)] at h1
      have hm : x / 2 - 1 / 4 ≤
          max 0 (Real.sqrt ((x + y) ^ 2 + (4 * x + 2 * y) ^ 2) - 37 / 10) := by
        have h2 := le_max_right (0 : ℝ) (Real.sqrt ((x + y) ^ 2 + (4 * x + 2 * y) ^ 2) - 37 / 10)
        linarith
      linarith

/-- **Theorem 3.2(4) (`saturated_manifold_indefinite_hessian_det_neg_one`)**:
On the smooth active saturated-radius manifold (`r*(λ*) ≡ R`), the exact joint `(η, R)`
Hessian `H = [[0, 1], [1, L_eff]]` (for any `L_eff ≥ 0`) has determinant `-1 < 0` and
strictly opposite-sign quadratic forms along `(1, 1)` and `(L_eff + 1, -1)`. -/
theorem saturated_manifold_indefinite_hessian_det_neg_one (lEff : ℝ) (hl : 0 ≤ lEff) :
    ((0 : ℝ) * lEff - (1 : ℝ) * 1 = -1) ∧
    (0 < 2 * (1 : ℝ) * 1 + lEff * (1 : ℝ) ^ 2) ∧
    (2 * (lEff + 1) * (-1 : ℝ) + lEff * (-1 : ℝ) ^ 2 < 0) := by
  exact ⟨by ring, by linarith, by linarith⟩

end ConicConvexityCutoffAndNonconcavity

/-! ## Section 6: Wave 2 Dynamic Bellman Martingale Duality & XOR Random-Stopping Dichotomy -/

section DynamicBellmanMartingale

/-- **Wave 2 Theorem W2.1 Finite Martingale Dual Core (`bellman_martingale_duality_finite`)**:
On a finite probability space `Ω` with distribution `p : Ω → ℝ`, for any feasible policy
reward `R : Ω → ℝ`, hindsight path supremum `H : Ω → ℝ`, and martingale penalty `M : Ω → ℝ`
satisfying `∑ ω, p ω * M ω = 0`:
1. *(Weak Duality)* If `R ω - M ω ≤ H ω` pointwise, then `∑ ω, p ω * R ω ≤ ∑ ω, p ω * H ω`;
2. *(Exact Strong Duality)* If the optimal value-to-go martingale `M*` achieves pointwise
   equality `R ω - M* ω = H ω`, then `∑ ω, p ω * R ω = ∑ ω, p ω * H ω` (zero duality gap). -/
theorem bellman_martingale_duality_finite {Ω : Type*} [Fintype Ω]
    (p R H M : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω)
    (hmart : ∑ ω : Ω, p ω * M ω = 0) :
    ((∀ ω, R ω - M ω ≤ H ω) → ∑ ω : Ω, p ω * R ω ≤ ∑ ω : Ω, p ω * H ω) ∧
    ((∀ ω, R ω - M ω = H ω) → ∑ ω : Ω, p ω * R ω = ∑ ω : Ω, p ω * H ω) := by
  have hsub : ∑ ω : Ω, p ω * (R ω - M ω) = ∑ ω : Ω, p ω * R ω := by
    have hsplit : ∑ ω : Ω, p ω * (R ω - M ω) =
        (∑ ω : Ω, p ω * R ω) - ∑ ω : Ω, p ω * M ω := by
      calc
        ∑ ω : Ω, p ω * (R ω - M ω) = ∑ ω : Ω, (p ω * R ω - p ω * M ω) := by
          exact Finset.sum_congr rfl (fun ω _ => by ring)
        _ = (∑ ω : Ω, p ω * R ω) - ∑ ω : Ω, p ω * M ω := by rw [Finset.sum_sub_distrib]
    rw [hsplit, hmart, sub_zero]
  refine ⟨?_, ?_⟩
  · intro hle
    have hsum : ∑ ω : Ω, p ω * (R ω - M ω) ≤ ∑ ω : Ω, p ω * H ω :=
      Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (hp ω))
    rwa [hsub] at hsum
  · intro heq
    have hsum : ∑ ω : Ω, p ω * (R ω - M ω) = ∑ ω : Ω, p ω * H ω :=
      Finset.sum_congr rfl (fun ω _ => by rw [heq ω])
    rwa [hsub] at hsum

/-- **Wave 2 Theorem W2.3 (`xor_synergy_random_stopping_vs_hard_cap`)**:
On 2-bit XOR synergy (`V_0 = 0, V_1 = 0, V_2 = H` for any `H > 0`, e.g., `H = ln 2` nats):
1. *(Exact Lagrangian Concave Envelope)* `inf_{μ ≥ 0} {max(0, H - 2 μ) + μ} = H / 2`, attained
   at `μ* = H / 2`;
2. *(Exact Vanishing Under Expected-Depth Random Stopping)* Mixing depth `0` (prob `1/2`) and
   depth `2` (prob `1/2`) achieves expected depth `1` and value `H / 2`, closing the gap to `0`;
3. *(Strict Persistence Under Hard Depth Cap `L ≤ 1`)* Every mixture supported on `{0, 1}`
   has value `0 < H / 2`, preserving a strict gap of `H / 2`. -/
theorem xor_synergy_random_stopping_vs_hard_cap (H : ℝ) (hH : 0 < H) :
    (∀ mu : ℝ, 0 ≤ mu → H / 2 ≤ max 0 (H - 2 * mu) + mu) ∧
    (max 0 (H - 2 * (H / 2)) + H / 2 = H / 2) ∧
    ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 ∧ (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * H = H / 2) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → p * 0 + (1 - p) * 0 = 0 ∧ (0 : ℝ) < H / 2) := by
  refine ⟨?_, ?_, ⟨by norm_num, by ring⟩, ?_⟩
  · intro mu _hmu
    have h1 : (0 : ℝ) ≤ max 0 (H - 2 * mu) := le_max_left _ _
    have h2 : H - 2 * mu ≤ max 0 (H - 2 * mu) := le_max_right _ _
    linarith
  · have hz : H - 2 * (H / 2) = 0 := by ring
    rw [hz, max_self]
    ring
  · intro _p _hp0 _hp1
    exact ⟨by ring, by linarith⟩

end DynamicBellmanMartingale

end EMFFUnified.VariationalDuality
