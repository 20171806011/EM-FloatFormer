/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.AxiomSlotTheoryB
public import EMFFUnified.TheoryBB4621Bridge
public import EMFFUnified.TransferXT2
public import EMFFUnified.StreamingXT3
public import EMFFUnified.DistributedXT4
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Theory B `B4621` Specialization of the EM-FloatFormer Transfer Trilogy
(`EMFFUnified/TransferTrilogyB4621.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization of GUT-10 Wave 4
(`modules/GUT_10_W4_transfer_trilogy_b4621_specialization.md`,
`board/lemmas/L10_w4_b4621_trilogy.md`,
`certificates/check_gut10_w4_b4621_trilogy.py` -> `gut10_w4_b4621_trilogy_cert.json`),
citing Theory B `B4621` strictly as branch `research/theory-b-saved-checkpoints`,
folder `20270102-pause`, commit `cba27bd` (`B4562–B4621`).

- **Zero Custom `axiom`s & Zero Refactoring to `AxiomSlotTheoryB`**:
  `THM-XT2-SLOTB`, `THM-XT3-SLOTB`, and `THM-XT4-SLOTB` remain strictly parameterized by
  `(slot : AxiomSlotTheoryB)` (`CONDITIONAL_ON_THEORY_B`), honoring `M-059A/B` (`delta_0 > 0`
  and unequal-cost scope breaks) and `M-026`. Unconditionally closed `B4615–B4621` 3-column
  equal-cost stopping enters strictly via the parallel companion `StoppingEqualCostSlot3Col`.
- **Section 0**: Elementary first-principles Taylor bracket `70 / 101 < Real.log 2 < 61 / 88`
  proved solely from verified green `Mathlib` derivative primitives (`Real.hasDerivAt_exp`).
- **Section 1**: `B4615` monotonicity, exact `L_row = 7` legacy-`1/2` phase crossing
  (`b4615_two_thirds_crossing_at_seven`), and MI-vs.-net-value bridge with exact `L = 2`
  ratio `19 / 6 > 3` (`b4615_mi_deficit_upper_bound_and_L2_ratio`).
- **Section 2**: `THM-XT2-B4621-3COL` (`XT2B4621StoppingConfig`, `thm_xt2_b4621_3col_coupling`,
  `thm_xt2_b4621_legacy_half_sign_reversal`, `thm_xt2_b4621_slotB_boundary_preserved`).
- **Section 3**: `COR-XT3-UNLOCK-B4621` Cayley/Möbius inversion on interior `0 < nu_max < 1`,
  `M-045B` saturation guards, strict rank-1 bottleneck `L_max^{rank1} < L_max^{full}`, and
  canonical Pauli-cone separation `2 < L_max^{rank1} < 3 < 6 < L_max^{full} < 7`.
- **Section 4**: `COR-XT4-COOP-UNLOCK-B4621` exact `1 / ln 2` fronthaul bit surcharge and
  sharp `0.5771 bits` (`(5770/10000, 5772/10000)`) & `0.19235 bits/node` threshold bounds.
- **Section 5**: Collinear (`B4582`) vs. average-orthogonal (`B4602`) bifurcation and all
  3/3 non-vacuous Removal Tests (`RT-B4621-1`, `RT-B4621-2`, `RT-B4621-3`).

All information quantities are strictly in **nats** (`Real.log`); fronthaul rates are in
**bits** via `Real.log 2` (`M-024`). Zero `sorry`, zero `admit`, zero `native_decide`, zero
`opaque`, zero custom axioms, zero `field_simp`, zero `try`, zero single-goal `<;> ring`.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and `#print axioms` audited on GitHub Actions.
-/

@[expose] public section

namespace EMFFUnified.TransferTrilogyB4621

open EMFFUnified.TheoryB
open EMFFUnified.TheoryBB4621
open EMFFUnified.TransferXT2
open EMFFUnified.StreamingXT3
open EMFFUnified.DistributedXT4

/-! ## Section 0: First-Principles Tight Rational Bracket for `Real.log 2` -/

section AnalyticLogTwo

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ u : ℝ, g u = f u) (hd : f' = g') :
    HasDerivAt g g' x := by
  have heq : g = f := funext hfg
  subst heq
  subst hd
  exact h

private lemma nonneg_of_hasDerivAt_nonneg_on {f f' : ℝ → ℝ} {a : ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf' : ∀ x : ℝ, 0 ≤ x → x ≤ a → 0 ≤ f' x)
    {x : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) : 0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Icc 0 x) := fun y _ =>
    (hderiv y).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := fun y _ =>
    (hderiv y).differentiableAt.differentiableWithinAt
  have hnn : ∀ y ∈ interior (Set.Icc 0 x), 0 ≤ deriv f y := fun y hy => by
    rw [(hderiv y).deriv]
    have hyIcc := interior_subset hy
    exact hf' y hyIcc.1 (le_trans hyIcc.2 hxa)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff hnn
  have hle := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  rwa [hf0] at hle

private lemma exp_ge_taylor2_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := nonneg_of_hasDerivAt_nonneg_on (a := x)
    (f := fun t => Real.exp t - (1 + t + (1 / 2 : ℝ) * t ^ 2))
    (f' := fun t => Real.exp t - (1 + t))
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_exp t).sub
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))))
      (fun _ => rfl)
      (by norm_num; ring))
    (fun t _ _ => by linarith only [Real.add_one_le_exp t]) hx (le_refl x)
  linarith only [h]

private lemma exp_ge_taylor3_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := nonneg_of_hasDerivAt_nonneg_on (a := x)
    (f := fun t => Real.exp t - (1 + t + (1 / 2 : ℝ) * t ^ 2 + (1 / 6 : ℝ) * t ^ 3))
    (f' := fun t => Real.exp t - (1 + t + t ^ 2 / 2))
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_exp t).sub
        ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
          ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))))
      (fun _ => rfl)
      (by norm_num; ring))
    (fun t ht _ => by linarith only [exp_ge_taylor2_nonneg ht]) hx (le_refl x)
  linarith only [h]

private lemma exp_le_ten_ninths_tenth {x : ℝ} (hx1 : x ≤ 1 / 10) :
    Real.exp x ≤ 10 / 9 := by
  have hneg : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have h910 : (9 / 10 : ℝ) ≤ Real.exp (-x) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h910 (Real.exp_pos x).le
  have hcancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hcancel] at hmul
  linarith

private lemma exp_le_lin_tenth {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10) :
    Real.exp x ≤ 1 + (10 / 9 : ℝ) * x := by
  have h := nonneg_of_hasDerivAt_nonneg_on (a := 1 / 10)
    (f := fun t => (1 + (10 / 9 : ℝ) * t) - Real.exp t)
    (f' := fun t => (10 / 9 : ℝ) - Real.exp t)
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (10 / 9 : ℝ))).sub
        (Real.hasDerivAt_exp t))
      (fun _ => rfl)
      (by norm_num))
    (fun t _ ht1 => by linarith only [exp_le_ten_ninths_tenth ht1]) hx0 hx1
  linarith only [h]

private lemma exp_le_quad_tenth {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10) :
    Real.exp x ≤ 1 + x + (5 / 9 : ℝ) * x ^ 2 := by
  have h := nonneg_of_hasDerivAt_nonneg_on (a := 1 / 10)
    (f := fun t => (1 + t + (5 / 9 : ℝ) * t ^ 2) - Real.exp t)
    (f' := fun t => (1 + (10 / 9 : ℝ) * t) - Real.exp t)
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).const_mul (5 / 9 : ℝ))).sub (Real.hasDerivAt_exp t))
      (fun _ => rfl)
      (by norm_num; ring))
    (fun t ht0 ht1 => by linarith only [exp_le_lin_tenth ht0 ht1]) hx0 hx1
  linarith only [h]

private lemma exp_le_cube_tenth {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10) :
    Real.exp x ≤ 1 + x + (1 / 2 : ℝ) * x ^ 2 + (5 / 27 : ℝ) * x ^ 3 := by
  have h := nonneg_of_hasDerivAt_nonneg_on (a := 1 / 10)
    (f := fun t => (1 + t + (1 / 2 : ℝ) * t ^ 2 + (5 / 27 : ℝ) * t ^ 3) - Real.exp t)
    (f' := fun t => (1 + t + (5 / 9 : ℝ) * t ^ 2) - Real.exp t)
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 3 t).const_mul (5 / 27 : ℝ))).sub (Real.hasDerivAt_exp t))
      (fun _ => rfl)
      (by norm_num; ring))
    (fun t ht0 ht1 => by linarith only [exp_le_quad_tenth ht0 ht1]) hx0 hx1
  linarith only [h]

private lemma exp_le_quart_tenth {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10) :
    Real.exp x ≤
      1 + x + (1 / 2 : ℝ) * x ^ 2 + (1 / 6 : ℝ) * x ^ 3 + (5 / 108 : ℝ) * x ^ 4 := by
  have h := nonneg_of_hasDerivAt_nonneg_on (a := 1 / 10)
    (f := fun t =>
      (1 + t + (1 / 2 : ℝ) * t ^ 2 + (1 / 6 : ℝ) * t ^ 3 + (5 / 108 : ℝ) * t ^ 4) -
        Real.exp t)
    (f' := fun t =>
      (1 + t + (1 / 2 : ℝ) * t ^ 2 + (5 / 27 : ℝ) * t ^ 3) - Real.exp t)
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      ((((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
        ((hasDerivAt_pow 4 t).const_mul (5 / 108 : ℝ))).sub (Real.hasDerivAt_exp t))
      (fun _ => rfl)
      (by norm_num; ring))
    (fun t ht0 ht1 => by linarith only [exp_le_cube_tenth ht0 ht1]) hx0 hx1
  linarith only [h]

/-- **Theorem 1 (`log_two_tight_rational_bracket`)**:
First-principles tight rational bracket `70 / 101 < Real.log 2 < 61 / 88`
(`0.693069... < ln 2 < 0.693181...`) proved via eighth-angle Taylor bounds on `Real.exp`. -/
theorem log_two_tight_rational_bracket :
    (70 / 101 : ℝ) < Real.log 2 ∧ Real.log 2 < (61 / 88 : ℝ) := by
  have hlo : (70 / 101 : ℝ) < Real.log 2 := by
    set u : ℝ := 35 / 404
    have hu0 : 0 ≤ u := by dsimp only [u]; norm_num
    have hu1 : u ≤ 1 / 10 := by dsimp only [u]; norm_num
    have hq := exp_le_quart_tenth hu0 hu1
    have hpow := pow_le_pow_left₀ (Real.exp_pos u).le hq 8
    have h8 : Real.exp u ^ 8 = Real.exp (70 / 101 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [u]
      norm_num
    rw [h8] at hpow
    have hnum :
        (1 + u + (1 / 2 : ℝ) * u ^ 2 + (1 / 6 : ℝ) * u ^ 3 + (5 / 108 : ℝ) * u ^ 4) ^ 8 < 2 := by
      dsimp only [u]
      norm_num
    have hexp_lt : Real.exp (70 / 101 : ℝ) < 2 := lt_of_le_of_lt hpow hnum
    have hlog := Real.log_lt_log (Real.exp_pos (70 / 101 : ℝ)) hexp_lt
    rwa [Real.log_exp] at hlog
  have hhi : Real.log 2 < (61 / 88 : ℝ) := by
    set v : ℝ := 61 / 704
    have hv0 : 0 ≤ v := by dsimp only [v]; norm_num
    have h3 := exp_ge_taylor3_nonneg hv0
    have hpoly_nn : 0 ≤ 1 + v + v ^ 2 / 2 + v ^ 3 / 6 := by
      dsimp only [v]
      norm_num
    have hpow := pow_le_pow_left₀ hpoly_nn h3 8
    have h8 : Real.exp v ^ 8 = Real.exp (61 / 88 : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [v]
      norm_num
    rw [h8] at hpow
    have hnum : (2 : ℝ) < (1 + v + v ^ 2 / 2 + v ^ 3 / 6) ^ 8 := by
      dsimp only [v]
      norm_num
    have hexp_gt : (2 : ℝ) < Real.exp (61 / 88 : ℝ) := lt_of_lt_of_le hnum hpow
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hexp_gt
    rwa [Real.log_exp] at hlog
  exact ⟨hlo, hhi⟩

end AnalyticLogTwo

/-! ## Section 1: `B4615–B4621` `L_row = 7` Phase Crossing & MI-vs.-Net-Value Bridge -/

section B4615PhaseCrossing

/-- **Theorem 2 (`b4615_rowRatioNu_bounds_and_strictMono`)**:
For `1 < L₁ < L₂`, the row-ratio contraction parameter `nu(L) = (L - 1) / (L + 1)` obeys
`0 < nu(L₁) < nu(L₂) < 1`. -/
theorem b4615_rowRatioNu_bounds_and_strictMono {l₁ l₂ : ℝ} (hl₁ : 1 < l₁) (h12 : l₁ < l₂) :
    0 < rowRatioNu l₁ ∧ rowRatioNu l₁ < rowRatioNu l₂ ∧ rowRatioNu l₂ < 1 := by
  have h1p : 0 < l₁ + 1 := by linarith
  have h2p : 0 < l₂ + 1 := by linarith
  unfold rowRatioNu
  have hpos : 0 < (l₁ - 1) / (l₁ + 1) := div_pos (by linarith) h1p
  have hlt1 : (l₂ - 1) / (l₂ + 1) < 1 := (div_lt_one h2p).mpr (by linarith)
  have hmono : (l₁ - 1) / (l₁ + 1) < (l₂ - 1) / (l₂ + 1) := by
    rw [div_lt_div_iff₀ h1p h2p]
    nlinarith
  exact ⟨hpos, hmono, hlt1⟩

/-- **Theorem 3 (`b4615_two_thirds_crossing_at_seven`)**:
Exact sign-reversal characterization of `B4615`'s sharp `(2 / 3) * nu(L)` coefficient against
the legacy uncalibrated `1 / 2` bound at the exact rational crossing `L_row = 7`:
- `L < 7 ↔ (2 / 3) * nu(L) < 1 / 2` (`B4615` strictly tighter, preventing false freezes);
- `L = 7 ↔ (2 / 3) * nu(L) = 1 / 2` (exact crossing);
- `7 < L ↔ 1 / 2 < (2 / 3) * nu(L)` (legacy `1 / 2` becomes strictly unsafe!). -/
theorem b4615_two_thirds_crossing_at_seven (L : ℝ) (hL : 1 < L) :
    ((2 / 3 : ℝ) * rowRatioNu L < 1 / 2 ↔ L < 7) ∧
    ((2 / 3 : ℝ) * rowRatioNu L = 1 / 2 ↔ L = 7) ∧
    ((1 / 2 : ℝ) < (2 / 3 : ℝ) * rowRatioNu L ↔ 7 < L) := by
  have hLp1 : 0 < L + 1 := by linarith
  have hden : 0 < 3 * (L + 1) := by linarith
  have hrew : (2 / 3 : ℝ) * rowRatioNu L = (2 * (L - 1)) / (3 * (L + 1)) := by
    unfold rowRatioNu
    have hmul : ((2 / 3 : ℝ) * ((L - 1) / (L + 1))) * (3 * (L + 1)) = 2 * (L - 1) := by
      calc
        ((2 / 3 : ℝ) * ((L - 1) / (L + 1))) * (3 * (L + 1))
            = 2 * (((L - 1) / (L + 1)) * (L + 1)) := by ring
        _ = 2 * (L - 1) := by rw [div_mul_cancel₀ (L - 1) hLp1.ne']
    exact ((div_eq_iff hden.ne').mpr hmul.symm).symm
  rw [hrew]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hlt
      have h1 := (div_lt_iff₀ hden).mp hlt
      linarith
    · intro hlt
      exact (div_lt_iff₀ hden).mpr (by linarith)
  · constructor
    · intro heq
      have h1 := (div_eq_iff hden.ne').mp heq
      linarith
    · intro heq
      exact (div_eq_iff hden.ne').mpr (by linarith)
  · constructor
    · intro hlt
      have h1 := (lt_div_iff₀ hden).mp hlt
      linarith
    · intro hlt
      exact (lt_div_iff₀ hden).mpr (by linarith)

/-- **Theorem 4 (`b4615_mi_deficit_upper_bound_and_L2_ratio`)**:
Exact MI-vs.-net-value stopping bridge for any `(S : StoppingEqualCostSlot3Col)`:
1. Raw mutual-information deficit satisfies
   `I* - I_g ≤ (2 / 3) * nu(L) * H + tau * (EN* - EN_g)`;
2. Under cost-matched stopping (`EN* ≤ EN_g`), the pure `(2 / 3) * nu(L) * H` bound holds;
3. At `L = 2`, the `B4615` Sec. 12009 sparse-trigger divergence ratio equals exactly
   `19 / 6 > 3`. -/
theorem b4615_mi_deficit_upper_bound_and_L2_ratio (S : StoppingEqualCostSlot3Col) :
    (S.iStar - S.iGreedy ≤
      (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull + S.tau * (S.eNStar - S.eNGreedy)) ∧
    (S.eNStar ≤ S.eNGreedy → S.iStar - S.iGreedy ≤ (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull) ∧
    ((3 * (2 : ℝ) ^ 2 + 3 * 2 + 1) / (2 * ((2 : ℝ) ^ 2 - 1)) = 19 / 6 ∧
      (3 : ℝ) < (19 / 6 : ℝ)) := by
  have hmain := b4615_stopping_offset_and_oc04_transfer S
  dsimp only at hmain
  have hbridge := hmain.1
  have hgap := S.hb4615_gap.2
  refine ⟨by linarith, ?_, by norm_num⟩
  intro hle
  have hnonpos : S.tau * (S.eNStar - S.eNGreedy) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos S.htau_nn (sub_nonpos.mpr hle)
  linarith

end B4615PhaseCrossing

/-! ## Section 2: `THM-XT2-B4621-3COL` & Strict `AxiomSlotTheoryB` Preservation -/

section THMXT2B4621

/-- Coupled static five-law configuration pairing an `XT2Budget` (retaining
`slot : AxiomSlotTheoryB` untouched for general fixed-budget / `delta_0 > 0` regimes) with the
parallel unconditional `StoppingEqualCostSlot3Col` companion record (`delta_0 = 0`). -/
structure XT2B4621StoppingConfig where
  /-- Underlying five-law static budget (retaining `base.slot : AxiomSlotTheoryB`). -/
  base : XT2Budget
  /-- Parallel unconditional `B4615–B4621` 3-column equal-cost stopping witness (`delta_0 = 0`). -/
  stop3 : StoppingEqualCostSlot3Col
  /-- Non-Law-IV residual deficit `Δ_I^{base} = Δ_II + Δ_III ≥ 0` (`nats`). -/
  deltaIBase : ℝ
  /-- Link between `deltaIBase` and the underlying Laws II+III deficits. -/
  hdeltaIBase_eq : deltaIBase = base.deltaII + base.deltaIII
  /-- Realized Law IV MI deficit obeys the stopping MI difference `base.deltaIV ≤ I* - I_g`. -/
  hdeltaIV_le_stopMI : base.deltaIV ≤ stop3.iStar - stop3.iGreedy

/-- Upper bound on raw MI deficit under `StoppingEqualCostSlot3Col` (`nats`), retaining the
mandatory positive cost-reconciliation offset `max 0 (tau * (EN* - EN_g))`. -/
noncomputable def deltaIVB4621Stopping (S : StoppingEqualCostSlot3Col) : ℝ :=
  (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull + max 0 (S.tau * (S.eNStar - S.eNGreedy))

/-- Coupled Jacobian uncertainty radius specialized to `StoppingEqualCostSlot3Col`. -/
noncomputable def etaEffB4621Stopping (C : XT2B4621StoppingConfig) : ℝ :=
  C.base.eta0 + epsNoncompactJac C.base.gauge +
    etaInfo C.base.aObs (C.deltaIBase + deltaIVB4621Stopping C.stop3) C.base.zetaFail

/-- **Theorem 5 (`thm_xt2_b4621_3col_coupling`)**:
Unconditional `B4615–B4621` specialization of `THM-XT2` onto `StoppingEqualCostSlot3Col`:
1. `0 ≤ deltaIVB4621Stopping C.stop3`;
2. `etaEff C.base ≤ etaEffB4621Stopping C`;
3. For any active safety-cone polar witness set `Lam`, full-rank and rank-`r` minimax risks obey
   `betaRisk (etaEff C.base) ≤ betaRisk (etaEffB4621Stopping C)` and
   `betaRisk (etaEffB4621Stopping C) ≤ betaRankRisk (etaEffB4621Stopping C)`. -/
theorem thm_xt2_b4621_3col_coupling {Λ : Type*} (C : XT2B4621StoppingConfig)
    (Lam : Finset Λ) (hLam : Lam.Nonempty)
    (projTerm dualNormFull dualNormRankR : Λ → ℝ)
    (hkyfan : ∀ lam ∈ Lam, dualNormRankR lam ≤ dualNormFull lam) :
    0 ≤ deltaIVB4621Stopping C.stop3 ∧
    etaEff C.base ≤ etaEffB4621Stopping C ∧
    betaRisk Lam hLam projTerm dualNormFull C.base.rBall C.base.lLip
      (deltaF0 C.base) (etaEff C.base) ≤
      betaRisk Lam hLam projTerm dualNormFull C.base.rBall C.base.lLip
        (deltaF0 C.base) (etaEffB4621Stopping C) ∧
    betaRisk Lam hLam projTerm dualNormFull C.base.rBall C.base.lLip
      (deltaF0 C.base) (etaEffB4621Stopping C) ≤
      betaRankRisk Lam hLam projTerm dualNormRankR C.base.rBall C.base.lLip
        (deltaF0 C.base) (etaEffB4621Stopping C) := by
  have hnu_pos : 0 < rowRatioNu C.stop3.lRat := by
    unfold rowRatioNu
    exact div_pos (by linarith [C.stop3.hlRat_gt1]) (by linarith [C.stop3.hlRat_gt1])
  have htax_nn : 0 ≤ (2 / 3 : ℝ) * rowRatioNu C.stop3.lRat * C.stop3.hFull :=
    mul_nonneg (mul_nonneg (by norm_num) hnu_pos.le) C.stop3.hhFull_nn
  have hdIV_nn : 0 ≤ deltaIVB4621Stopping C.stop3 := by
    unfold deltaIVB4621Stopping
    linarith [le_max_left (0 : ℝ) (C.stop3.tau * (C.stop3.eNStar - C.stop3.eNGreedy))]
  have hmi_ub := (b4615_mi_deficit_upper_bound_and_L2_ratio C.stop3).1
  have hdelta_le : C.base.deltaIV ≤ deltaIVB4621Stopping C.stop3 := by
    unfold deltaIVB4621Stopping
    have hmax := le_max_right (0 : ℝ) (C.stop3.tau * (C.stop3.eNStar - C.stop3.eNGreedy))
    linarith [C.hdeltaIV_le_stopMI]
  have h2z : 0 < 2 * C.base.zetaFail := by linarith [C.base.hzeta_pos]
  have heta_le : etaEff C.base ≤ etaEffB4621Stopping C := by
    unfold etaEff etaEffB4621Stopping etaInfo deltaIGreedy
    rw [C.hdeltaIBase_eq]
    have hdiv :
        (C.base.deltaII + C.base.deltaIII + C.base.deltaIV) / (2 * C.base.zetaFail) ≤
          (C.base.deltaII + C.base.deltaIII + deltaIVB4621Stopping C.stop3) /
            (2 * C.base.zetaFail) :=
      div_le_div_of_nonneg_right (by linarith) h2z.le
    have hsq := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) C.base.haObs_nn
    linarith
  have hmono := xt2_beta_mono Lam hLam projTerm dualNormFull dualNormRankR
    C.base.rBall C.base.lLip (deltaF0 C.base) (deltaF0 C.base)
    (etaEff C.base) (etaEffB4621Stopping C) C.base.hrBall_nn C.base.hlLip_pos
    (le_refl _) heta_le hkyfan
  exact ⟨hdIV_nn, heta_le, hmono.1, hmono.2⟩

/-- **Theorem 6 (`thm_xt2_b4621_legacy_half_sign_reversal`)**:
Under cost-matched 3-column stopping (`EN* ≤ EN_g`, `H > 0`, `A_obs > 0`), comparing
`etaEffB4621Stopping C` against the uncalibrated legacy `1 / 2 * H` bound exhibits an exact
strict sign reversal across `L_row = 7`:
1. `L_row < 7`: `etaEffB4621Stopping C < etaEff_legacy_half` (`B4615` strictly tighter);
2. `L_row = 7`: `etaEffB4621Stopping C = etaEff_legacy_half` (exact crossing);
3. `7 < L_row`: `etaEff_legacy_half < etaEffB4621Stopping C` (legacy `1 / 2` strictly unsafe). -/
theorem thm_xt2_b4621_legacy_half_sign_reversal (C : XT2B4621StoppingConfig)
    (hcostMatch : C.stop3.eNStar ≤ C.stop3.eNGreedy)
    (hH_pos : 0 < C.stop3.hFull) (ha_pos : 0 < C.base.aObs) :
    let etaLegacy : ℝ :=
      C.base.eta0 + epsNoncompactJac C.base.gauge +
        etaInfo C.base.aObs (C.deltaIBase + (1 / 2 : ℝ) * C.stop3.hFull) C.base.zetaFail
    (C.stop3.lRat < 7 → etaEffB4621Stopping C < etaLegacy) ∧
    (C.stop3.lRat = 7 → etaEffB4621Stopping C = etaLegacy) ∧
    (7 < C.stop3.lRat → etaLegacy < etaEffB4621Stopping C) := by
  intro etaLegacy
  have hbase_nn : 0 ≤ C.deltaIBase := by
    rw [C.hdeltaIBase_eq]
    linarith [C.base.hdeltaII_nn, C.base.hdeltaIII_nn]
  have h2z : 0 < 2 * C.base.zetaFail := by linarith [C.base.hzeta_pos]
  have hoff_zero : max 0 (C.stop3.tau * (C.stop3.eNStar - C.stop3.eNGreedy)) = 0 :=
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos C.stop3.htau_nn (sub_nonpos.mpr hcostMatch))
  have hdIV_eq :
      deltaIVB4621Stopping C.stop3 = (2 / 3 : ℝ) * rowRatioNu C.stop3.lRat * C.stop3.hFull := by
    unfold deltaIVB4621Stopping
    rw [hoff_zero, add_zero]
  have hcross := b4615_two_thirds_crossing_at_seven C.stop3.lRat C.stop3.hlRat_gt1
  have hnu_pos : 0 < rowRatioNu C.stop3.lRat := by
    unfold rowRatioNu
    exact div_pos (by linarith [C.stop3.hlRat_gt1]) (by linarith [C.stop3.hlRat_gt1])
  refine ⟨?_, ?_, ?_⟩
  · intro hlt7
    have hc : (2 / 3 : ℝ) * rowRatioNu C.stop3.lRat < 1 / 2 := hcross.1.mpr hlt7
    have hdlt :
        C.deltaIBase + deltaIVB4621Stopping C.stop3 <
          C.deltaIBase + (1 / 2 : ℝ) * C.stop3.hFull := by
      rw [hdIV_eq]
      have hm := mul_lt_mul_of_pos_right hc hH_pos
      linarith
    have hdiv_lt :
        (C.deltaIBase + deltaIVB4621Stopping C.stop3) / (2 * C.base.zetaFail) <
          (C.deltaIBase + (1 / 2 : ℝ) * C.stop3.hFull) / (2 * C.base.zetaFail) :=
      div_lt_div_of_pos_right hdlt h2z
    have harg_nn : 0 ≤ (C.deltaIBase + deltaIVB4621Stopping C.stop3) / (2 * C.base.zetaFail) := by
      rw [hdIV_eq]
      have htax_nn : 0 ≤ (2 / 3 : ℝ) * rowRatioNu C.stop3.lRat * C.stop3.hFull :=
        mul_nonneg (mul_nonneg (by norm_num) hnu_pos.le) hH_pos.le
      exact div_nonneg (by linarith) h2z.le
    have hsq := Real.sqrt_lt_sqrt harg_nn hdiv_lt
    have hmul := mul_lt_mul_of_pos_left hsq ha_pos
    unfold etaEffB4621Stopping etaInfo
    dsimp only [etaLegacy]
    unfold etaInfo
    linarith
  · intro heq7
    have hc : (2 / 3 : ℝ) * rowRatioNu C.stop3.lRat = 1 / 2 := hcross.2.1.mpr heq7
    unfold etaEffB4621Stopping
    dsimp only [etaLegacy]
    rw [hdIV_eq, hc]
  · intro hgt7
    have hc : (1 / 2 : ℝ) < (2 / 3 : ℝ) * rowRatioNu C.stop3.lRat := hcross.2.2.mpr hgt7
    have hdlt :
        C.deltaIBase + (1 / 2 : ℝ) * C.stop3.hFull <
          C.deltaIBase + deltaIVB4621Stopping C.stop3 := by
      rw [hdIV_eq]
      have hm := mul_lt_mul_of_pos_right hc hH_pos
      linarith
    have hdiv_lt :
        (C.deltaIBase + (1 / 2 : ℝ) * C.stop3.hFull) / (2 * C.base.zetaFail) <
          (C.deltaIBase + deltaIVB4621Stopping C.stop3) / (2 * C.base.zetaFail) :=
      div_lt_div_of_pos_right hdlt h2z
    have harg_nn : 0 ≤ (C.deltaIBase + (1 / 2 : ℝ) * C.stop3.hFull) / (2 * C.base.zetaFail) :=
      div_nonneg (by linarith) h2z.le
    have hsq := Real.sqrt_lt_sqrt harg_nn hdiv_lt
    have hmul := mul_lt_mul_of_pos_left hsq ha_pos
    unfold etaEffB4621Stopping etaInfo
    dsimp only [etaLegacy]
    unfold etaInfo
    linarith

/-- **Theorem 7 (`thm_xt2_b4621_slotB_boundary_preserved`)**:
Explicitly proves that `TheoryBB4621RegimePartition` composes with `XT2Budget` without
mutating `AxiomSlotTheoryB`: `THM-XT2-SLOTB` retains its conditional `deltaIVCrit` channel
(`CONDITIONAL_ON_THEORY_B`) in parallel with `StoppingEqualCostSlot3Col` (`M-059` guard). -/
theorem thm_xt2_b4621_slotB_boundary_preserved (B : XT2Budget) (P : TheoryBB4621RegimePartition)
    (hslot : B.slot = P.slot)
    (huncond : B.deltaIV ≤ deltaIVUncond B.slot B.oOpt B.delta0)
    (hcrit : B.deltaIV ≤ deltaIVCrit B.slot B.oOpt B.delta0) :
    (etaEff B ≤ B.eta0 + epsNoncompactJac B.gauge +
      etaInfo B.aObs (B.deltaII + B.deltaIII + deltaIVCrit P.slot B.oOpt B.delta0) B.zetaFail) ∧
    (0 ≤ P.stopping3.jStar - P.stopping3.jGreedy ∧
      P.stopping3.jStar - P.stopping3.jGreedy ≤
        (2 / 3 : ℝ) * rowRatioNu P.stopping3.lRat * P.stopping3.hFull) ∧
    (P.collinearP0 < 1 / 16 ∧ 0 < P.orthoCk) := by
  have hslot_bd := xt2_law4_slot_upper_bounds B huncond hcrit
  rw [hslot] at hslot_bd
  exact ⟨hslot_bd.2, P.stopping3.hb4615_gap, P.hcollinear_lt, P.hortho_pos⟩

end THMXT2B4621

/-! ## Section 3: `COR-XT3-UNLOCK-B4621` Cayley Inversion, `M-045B` & Rank-1 Bottleneck -/

section CORXT3UnlockB4621

/-- Maximal admissible row-ratio contraction parameter `nu_max^{unlock}` for `COR-XT3-UNLOCK`. -/
noncomputable def nuMaxUnlock (deltaICrit deltaIBase tauOff h3Col : ℝ) : ℝ :=
  3 * (deltaICrit - deltaIBase - tauOff) / (2 * h3Col)

/-- Cayley/Möbius inversion `L_max^{unlock}(nu_max) = (1 + nu_max) / (1 - nu_max)` on `(0, 1)`. -/
noncomputable def lMaxUnlock (nuMax : ℝ) : ℝ :=
  (1 + nuMax) / (1 - nuMax)

/-- **Theorem 8 (`cor_xt3_unlock_b4621_cayley_iff`)**:
On the interior domain `0 < nuMax < 1`, Cayley/Möbius inversion is an exact IFF for every `L > 1`:
`rowRatioNu L < nuMax ↔ L < lMaxUnlock nuMax`, with `1 < lMaxUnlock nuMax`. -/
theorem cor_xt3_unlock_b4621_cayley_iff {L nuMax : ℝ}
    (hL : 1 < L) (hnu0 : 0 < nuMax) (hnu1 : nuMax < 1) :
    (rowRatioNu L < nuMax ↔ L < lMaxUnlock nuMax) ∧ 1 < lMaxUnlock nuMax := by
  have hLp1 : 0 < L + 1 := by linarith
  have h1mn : 0 < 1 - nuMax := by linarith
  have hlgt1 : 1 < lMaxUnlock nuMax := by
    unfold lMaxUnlock
    exact (one_lt_div h1mn).mpr (by linarith)
  have hiff : rowRatioNu L < nuMax ↔ L < lMaxUnlock nuMax := by
    unfold rowRatioNu lMaxUnlock
    rw [div_lt_iff₀ hLp1, lt_div_iff₀ h1mn]
    have hmul1 : nuMax * (L + 1) = nuMax * L + nuMax := by ring
    have hmul2 : L * (1 - nuMax) = L - nuMax * L := by ring
    rw [hmul1, hmul2]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  exact ⟨hiff, hlgt1⟩

/-- **Theorem 9 (`cor_xt3_unlock_b4621_saturation_guards`)**:
`M-045B` boundary saturation hygiene outside the interior `(0, 1)` domain:
1. If `nuMax ≤ 0`, then `nuMax < rowRatioNu L` for EVERY `L > 1` (unconditional Phase-I lockout);
2. If `1 ≤ nuMax`, then `rowRatioNu L < nuMax` for EVERY finite `L > 1` (unconditional unlock). -/
theorem cor_xt3_unlock_b4621_saturation_guards {L nuMax : ℝ} (hL : 1 < L) :
    (nuMax ≤ 0 → nuMax < rowRatioNu L) ∧
    (1 ≤ nuMax → rowRatioNu L < nuMax) := by
  have hLp1 : 0 < L + 1 := by linarith
  have hnu_pos : 0 < rowRatioNu L := by
    unfold rowRatioNu
    exact div_pos (by linarith) hLp1
  have hnu_lt1 : rowRatioNu L < 1 := by
    unfold rowRatioNu
    exact (div_lt_one hLp1).mpr (by linarith)
  exact ⟨fun h0 => lt_of_le_of_lt h0 hnu_pos, fun h1 => lt_of_lt_of_le hnu_lt1 h1⟩

/-- **Theorem 10 (`cor_xt3_unlock_b4621_rank1_strict_bottleneck`)**:
For any `StreamingStepBudget` with `η_base < η_crit^{(r)} < η_crit`, rank-`r` LoRA imposes a
strictly tighter maximal row-ratio unlocking ceiling than full-rank editing:
`nuMax_r < nuMax_full` and (on interior `(0, 1)`) `lMaxUnlock nuMax_r < lMaxUnlock nuMax_full`. -/
theorem cor_xt3_unlock_b4621_rank1_strict_bottleneck (S : StreamingStepBudget)
    (deltaIBase tauOff h3Col : ℝ)
    (hH : 0 < h3Col)
    (hbase_r : etaBaseAnch S < S.etaCritRankR)
    (hr_lt : S.etaCritRankR < S.etaCritExact)
    (hnu_r0 : 0 < nuMaxUnlock
      ((2 * S.zetaStep / S.aObs ^ 2) * (S.etaCritRankR - etaBaseAnch S) ^ 2)
      deltaIBase tauOff h3Col)
    (hnu_f1 : nuMaxUnlock
      ((2 * S.zetaStep / S.aObs ^ 2) * (S.etaCritExact - etaBaseAnch S) ^ 2)
      deltaIBase tauOff h3Col < 1) :
    let dICritR := (2 * S.zetaStep / S.aObs ^ 2) * (S.etaCritRankR - etaBaseAnch S) ^ 2
    let dICritF := (2 * S.zetaStep / S.aObs ^ 2) * (S.etaCritExact - etaBaseAnch S) ^ 2
    nuMaxUnlock dICritR deltaIBase tauOff h3Col <
      nuMaxUnlock dICritF deltaIBase tauOff h3Col ∧
    (1 : ℝ) < lMaxUnlock (nuMaxUnlock dICritR deltaIBase tauOff h3Col) ∧
    lMaxUnlock (nuMaxUnlock dICritR deltaIBase tauOff h3Col) <
      lMaxUnlock (nuMaxUnlock dICritF deltaIBase tauOff h3Col) := by
  intro dICritR dICritF
  have hscale_pos : 0 < 2 * S.zetaStep / S.aObs ^ 2 :=
    div_pos (by linarith [S.hzeta_pos]) (sq_pos_of_pos S.haObs_pos)
  have hsq_lt : (S.etaCritRankR - etaBaseAnch S) ^ 2 < (S.etaCritExact - etaBaseAnch S) ^ 2 := by
    nlinarith
  have hdI_lt : dICritR < dICritF := mul_lt_mul_of_pos_left hsq_lt hscale_pos
  have h2H : 0 < 2 * h3Col := by linarith
  have hnu_lt :
      nuMaxUnlock dICritR deltaIBase tauOff h3Col <
        nuMaxUnlock dICritF deltaIBase tauOff h3Col := by
    unfold nuMaxUnlock
    exact div_lt_div_of_pos_right (by linarith) h2H
  set nr := nuMaxUnlock dICritR deltaIBase tauOff h3Col
  set nf := nuMaxUnlock dICritF deltaIBase tauOff h3Col
  have hnr0 : 0 < nr := hnu_r0
  have hnf1 : nf < 1 := hnu_f1
  have h1mr : 0 < 1 - nr := by linarith
  have h1mf : 0 < 1 - nf := by linarith
  have hlr_gt1 : (1 : ℝ) < lMaxUnlock nr := by
    unfold lMaxUnlock
    exact (one_lt_div h1mr).mpr (by linarith [hnr0])
  have hl_lt : lMaxUnlock nr < lMaxUnlock nf := by
    unfold lMaxUnlock
    rw [div_lt_div_iff₀ h1mr h1mf]
    nlinarith
  exact ⟨hnu_lt, hlr_gt1, hl_lt⟩

/-- **Theorem 11 (`cor_xt3_unlock_b4621_canonical_witness_separation`)**:
Exact certified separation on the canonical Pauli active safety cone
(`eta_crit^{rank1} = 19 / √146`, `eta_crit^{full} = √(265 / 73)`, `eta_base = 1/4`,
`zeta = 1/4`, `A_obs = 1`, `Δ_I^{base} = 1/5`, `H = 12/5`, `τ_off = 0`):
`2 < L_max^{unlock,rank1} < 3 < 6 < L_max^{unlock,full} < 7`. -/
theorem cor_xt3_unlock_b4621_canonical_witness_separation :
    let etaR1 : ℝ := 19 / Real.sqrt 146
    let etaFull : ℝ := Real.sqrt (265 / 73)
    let nuR1 : ℝ := nuMaxUnlock ((1 / 2 : ℝ) * (etaR1 - 1 / 4) ^ 2) (1 / 5) 0 (12 / 5)
    let nuFull : ℝ := nuMaxUnlock ((1 / 2 : ℝ) * (etaFull - 1 / 4) ^ 2) (1 / 5) 0 (12 / 5)
    (2 : ℝ) < lMaxUnlock nuR1 ∧ lMaxUnlock nuR1 < 3 ∧
    (6 : ℝ) < lMaxUnlock nuFull ∧ lMaxUnlock nuFull < 7 := by
  intro etaR1 etaFull nuR1 nuFull
  have hs146_pos : 0 < Real.sqrt 146 := Real.sqrt_pos.mpr (by norm_num)
  have hs146_sq : Real.sqrt 146 ^ 2 = 146 := Real.sq_sqrt (by norm_num)
  have hetaR1_sq : etaR1 ^ 2 = 361 / 146 := by
    dsimp only [etaR1]
    rw [div_pow, hs146_sq]
    norm_num
  have hetaR1_pos : 0 < etaR1 := div_pos (by norm_num) hs146_pos
  have hetaR1_lo : (157 / 100 : ℝ) < etaR1 := by
    by_contra h
    have hle : etaR1 ≤ 157 / 100 := not_lt.mp h
    have hsq : etaR1 ^ 2 ≤ (157 / 100 : ℝ) ^ 2 := by nlinarith
    rw [hetaR1_sq] at hsq
    norm_num at hsq
  have hetaR1_hi : etaR1 < (158 / 100 : ℝ) := by
    by_contra h
    have hge : (158 / 100 : ℝ) ≤ etaR1 := not_lt.mp h
    have hsq : (158 / 100 : ℝ) ^ 2 ≤ etaR1 ^ 2 := by nlinarith
    rw [hetaR1_sq] at hsq
    norm_num at hsq
  have hetaF_sq : etaFull ^ 2 = 265 / 73 := Real.sq_sqrt (by norm_num)
  have hetaF_pos : 0 < etaFull := Real.sqrt_pos.mpr (by norm_num)
  have hetaF_lo : (190 / 100 : ℝ) < etaFull := by
    by_contra h
    have hle : etaFull ≤ 190 / 100 := not_lt.mp h
    have hsq : etaFull ^ 2 ≤ (190 / 100 : ℝ) ^ 2 := by nlinarith
    rw [hetaF_sq] at hsq
    norm_num at hsq
  have hetaF_hi : etaFull < (191 / 100 : ℝ) := by
    by_contra h
    have hge : (191 / 100 : ℝ) ≤ etaFull := not_lt.mp h
    have hsq : (191 / 100 : ℝ) ^ 2 ≤ etaFull ^ 2 := by nlinarith
    rw [hetaF_sq] at hsq
    norm_num at hsq
  have hnuR1_lo : (4 / 10 : ℝ) < nuR1 := by
    dsimp only [nuR1]
    unfold nuMaxUnlock
    have hsq : ((157 / 100 : ℝ) - 1 / 4) ^ 2 < (etaR1 - 1 / 4) ^ 2 := by nlinarith
    norm_num at hsq
    have hden : 2 * (12 / 5 : ℝ) = 24 / 5 := by norm_num
    rw [hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 24 / 5)]
    linarith
  have hnuR1_hi : nuR1 < (1 / 2 : ℝ) := by
    dsimp only [nuR1]
    unfold nuMaxUnlock
    have hsq : (etaR1 - 1 / 4) ^ 2 < ((158 / 100 : ℝ) - 1 / 4) ^ 2 := by nlinarith
    norm_num at hsq
    have hden : 2 * (12 / 5 : ℝ) = 24 / 5 := by norm_num
    rw [hden, div_lt_iff₀ (by norm_num : (0 : ℝ) < 24 / 5)]
    linarith
  have hnuF_lo : (72 / 100 : ℝ) < nuFull := by
    dsimp only [nuFull]
    unfold nuMaxUnlock
    have hsq : ((190 / 100 : ℝ) - 1 / 4) ^ 2 < (etaFull - 1 / 4) ^ 2 := by nlinarith
    norm_num at hsq
    have hden : 2 * (12 / 5 : ℝ) = 24 / 5 := by norm_num
    rw [hden, lt_div_iff₀ (by norm_num : (0 : ℝ) < 24 / 5)]
    linarith
  have hnuF_hi : nuFull < (3 / 4 : ℝ) := by
    dsimp only [nuFull]
    unfold nuMaxUnlock
    have hsq : (etaFull - 1 / 4) ^ 2 < ((191 / 100 : ℝ) - 1 / 4) ^ 2 := by nlinarith
    norm_num at hsq
    have hden : 2 * (12 / 5 : ℝ) = 24 / 5 := by norm_num
    rw [hden, div_lt_iff₀ (by norm_num : (0 : ℝ) < 24 / 5)]
    linarith
  have h1mr : 0 < 1 - nuR1 := by linarith
  have h1mf : 0 < 1 - nuFull := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lMaxUnlock
    exact (lt_div_iff₀ h1mr).mpr (by linarith)
  · unfold lMaxUnlock
    exact (div_lt_iff₀ h1mr).mpr (by linarith)
  · unfold lMaxUnlock
    exact (lt_div_iff₀ h1mf).mpr (by linarith)
  · unfold lMaxUnlock
    exact (div_lt_iff₀ h1mf).mpr (by linarith)

end CORXT3UnlockB4621

/-! ## Section 4: `COR-XT4-COOP-UNLOCK-B4621` Fronthaul Bit Surcharge & `0.5771 bits` Bounds -/

section CORXT4CoopB4621

/-- Exact `B4615` distributed fronthaul bit surcharge (`bits`, converted via `Real.log 2`). -/
noncomputable def deltaBLinkB4615 (lRat hCoop tauOff : ℝ) : ℝ :=
  ((2 / 3 : ℝ) * rowRatioNu lRat * hCoop + tauOff) / Real.log 2

/-- **Theorem 12 (`cor_xt4_coop_unlock_b4621_fronthaul_surcharge`)**:
In a `DistributedNetworkBudget` `D` whose Law IV deficit absorbs the `B4615` 3-column tax
`(2 / 3) * nu(L) * H + tauOff` (`nats`), strict cooperative unlocking
(`etaEffCoop D < D.etaCritCoop`) forces total fronthaul capacity `D.bLinkTot` (`bits`) to
strictly exceed `bLinkTotStar + deltaBLinkB4615` (and `bPerNode` the per-node sum). -/
theorem cor_xt4_coop_unlock_b4621_fronthaul_surcharge
    (D : DistributedNetworkBudget) (S : StoppingEqualCostSlot3Col) (tauOff bPerNode : ℝ)
    (hsym : D.bLinkTot = D.nNodes * bPerNode)
    (htax : (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull + tauOff ≤ D.deltaIVGreedy)
    (hunlock : etaEffCoop D < D.etaCritCoop) :
    bLinkTotStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) +
        deltaBLinkB4615 S.lRat S.hFull tauOff < D.bLinkTot ∧
    (bLinkTotStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) +
        deltaBLinkB4615 S.lRat S.hFull tauOff) / D.nNodes < bPerNode := by
  have hdecomp := xt4_info_balance_and_fronthaul_floor D
  have hdI_nn : 0 ≤ D.iTot - iFusedCoop D := by
    change 0 ≤ deltaICoop D
    exact le_trans (le_max_left _ _) hdecomp.2.2.2
  unfold etaEffCoop deltaICoop at hunlock
  have hiff := (xt4_coop_phase_unlocking_iff D.haObs_pos D.hzeta_pos hdI_nn
    (etaCrit := D.etaCritCoop) (etaBase := etaBaseCoop D)).mp hunlock
  have hcap_nats :
      iUnlockCoopStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) +
          ((2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull + tauOff) <
        D.bLinkTot * Real.log 2 := by
    have hfused : iFusedCoop D = D.iDistOpt - D.deltaIIIPeel - D.deltaIVGreedy := rfl
    linarith [hiff.2, D.hiDist_le_cent, D.hiCent_le_cap, D.hdeltaIII_nn, htax, hfused]
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hB_lt :
      bLinkTotStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) +
          deltaBLinkB4615 S.lRat S.hFull tauOff < D.bLinkTot := by
    unfold bLinkTotStar deltaBLinkB4615
    rw [← add_div, div_lt_iff₀ hln2]
    exact hcap_nats
  have hb_lt :
      (bLinkTotStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) +
          deltaBLinkB4615 S.lRat S.hFull tauOff) / D.nNodes < bPerNode := by
    rw [div_lt_iff₀ D.hnNodes_pos, mul_comm bPerNode D.nNodes]
    linarith [hB_lt, hsym]
  exact ⟨hB_lt, hb_lt⟩

/-- **Theorem 13 (`cor_xt4_coop_unlock_b4621_sharp_05771_bounds`)**:
Exact sharp `0.5771 bits` total surcharge and `0.19235 bits/node` per-node surcharge bounds at
the canonical `K = 3, L_row = 3, H_coop = 6 / 5 nats` cooperative witness:
- `deltaBLinkB4615 3 (6 / 5) 0 = (2 / 5) / Real.log 2`;
- `5770 / 10000 < deltaBLinkB4615 3 (6 / 5) 0 < 5772 / 10000`;
- `1923 / 10000 < deltaBLinkB4615 3 (6 / 5) 0 / 3 < 1924 / 10000`. -/
theorem cor_xt4_coop_unlock_b4621_sharp_05771_bounds :
    deltaBLinkB4615 3 (6 / 5) 0 = (2 / 5 : ℝ) / Real.log 2 ∧
    ((5770 / 10000 : ℝ) < deltaBLinkB4615 3 (6 / 5) 0 ∧
      deltaBLinkB4615 3 (6 / 5) 0 < (5772 / 10000 : ℝ)) ∧
    ((1923 / 10000 : ℝ) < deltaBLinkB4615 3 (6 / 5) 0 / 3 ∧
      deltaBLinkB4615 3 (6 / 5) 0 / 3 < (1924 / 10000 : ℝ)) := by
  have heq : deltaBLinkB4615 3 (6 / 5) 0 = (2 / 5 : ℝ) / Real.log 2 := by
    unfold deltaBLinkB4615 rowRatioNu
    have hnum : (2 / 3 : ℝ) * ((3 - 1) / (3 + 1)) * (6 / 5) + 0 = 2 / 5 := by norm_num
    rw [hnum]
  have hln := log_two_tight_rational_bracket
  have hln_pos : 0 < Real.log 2 := lt_trans (by norm_num) hln.1
  have hlo : (5770 / 10000 : ℝ) < (2 / 5 : ℝ) / Real.log 2 := by
    rw [lt_div_iff₀ hln_pos]
    linarith [hln.2]
  have hhi : (2 / 5 : ℝ) / Real.log 2 < (5772 / 10000 : ℝ) := by
    rw [div_lt_iff₀ hln_pos]
    linarith [hln.1]
  have hplo : (1923 / 10000 : ℝ) < ((2 / 5 : ℝ) / Real.log 2) / 3 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hphi : ((2 / 5 : ℝ) / Real.log 2) / 3 < (1924 / 10000 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith
  rw [heq]
  exact ⟨rfl, ⟨hlo, hhi⟩, ⟨hplo, hphi⟩⟩

end CORXT4CoopB4621

/-! ## Section 5: Collinear vs. Average-Orthogonal Bifurcation & Removal Tests `RT-B4621-1..3` -/

section RemovalTestsB4621

/-- **Theorem 14 (`rt_b4621_1_drop_tax_strict_underestimation`)**:
Removal Test `RT-B4621-1`: dropping `B4615`'s `(2 / 3) * nu(L) * H` tax strictly decreases
`etaEff` for every `L > 1, H > 0, A_obs > 0, ζ > 0`, and whenever the true system is frozen
(`eta_crit ≤ eta_true`) while the dropped estimate crosses below (`eta_dropped < eta_crit`),
dropping `B4615` triggers catastrophic **false unlocking** (`dualFaceRisk_dropped < d_0 + δ_{F_0}
= dualFaceRisk_true`). -/
theorem rt_b4621_1_drop_tax_strict_underestimation
    {etaBase aObs zeta dBase lRat h3Col rBall lLip d0 dF0 etaCrit : ℝ}
    (ha : 0 < aObs) (hz : 0 < zeta) (hdBase : 0 ≤ dBase)
    (hL : 1 < lRat) (hH : 0 < h3Col)
    (hr : 0 < rBall) (hLip : 0 < lLip) (hd0 : 0 < d0) (hdF0 : 0 ≤ dF0)
    (hdrop_lt : etaBase + aObs * Real.sqrt (dBase / (2 * zeta)) < etaCrit)
    (htrue_ge : etaCrit ≤ etaBase +
      aObs * Real.sqrt ((dBase + (2 / 3 : ℝ) * rowRatioNu lRat * h3Col) / (2 * zeta))) :
    let etaDropped := etaBase + aObs * Real.sqrt (dBase / (2 * zeta))
    let etaTrue :=
      etaBase + aObs * Real.sqrt ((dBase + (2 / 3 : ℝ) * rowRatioNu lRat * h3Col) / (2 * zeta))
    etaDropped < etaTrue ∧
    dualFaceRisk rBall lLip dF0 etaDropped d0 etaCrit <
      dualFaceRisk rBall lLip dF0 etaTrue d0 etaCrit ∧
    dualFaceRisk rBall lLip dF0 etaTrue d0 etaCrit = d0 + dF0 := by
  intro etaDropped etaTrue
  have hdrop_lt' : etaDropped < etaCrit := hdrop_lt
  have htrue_ge' : etaCrit ≤ etaTrue := htrue_ge
  have h2z : 0 < 2 * zeta := by linarith
  have hnu_pos : 0 < rowRatioNu lRat := by
    unfold rowRatioNu
    exact div_pos (by linarith) (by linarith)
  have htax_pos : 0 < (2 / 3 : ℝ) * rowRatioNu lRat * h3Col :=
    mul_pos (mul_pos (by norm_num) hnu_pos) hH
  have hdiv_lt :
      dBase / (2 * zeta) < (dBase + (2 / 3 : ℝ) * rowRatioNu lRat * h3Col) / (2 * zeta) :=
    div_lt_div_of_pos_right (by linarith) h2z
  have hsq := Real.sqrt_lt_sqrt (div_nonneg hdBase h2z.le) hdiv_lt
  have hmul := mul_lt_mul_of_pos_left hsq ha
  have heta_lt : etaDropped < etaTrue := by
    dsimp only [etaDropped, etaTrue]
    linarith
  have htrue_eq : dualFaceRisk rBall lLip dF0 etaTrue d0 etaCrit = d0 + dF0 := by
    unfold dualFaceRisk
    rw [radialConjugate_eq_zero_of_nonpos hr.le (by linarith [htrue_ge'])]
    rw [max_eq_right (by linarith)]
    ring
  have hphi_pos : 0 < radialConjugate rBall lLip (etaCrit - etaDropped) :=
    radialConjugate_pos_of_pos hr hLip (sub_pos.mpr hdrop_lt')
  have hdrop_lt_risk : dualFaceRisk rBall lLip dF0 etaDropped d0 etaCrit < d0 + dF0 := by
    unfold dualFaceRisk
    exact max_lt (by linarith) (by linarith)
  exact ⟨heta_lt, by linarith, htrue_eq⟩

/-- **Theorem 15 (`rt_b4621_2_collinear_vs_avg_ortho_bifurcation`)**:
Removal Test `RT-B4621-2`: combining `B4582`'s 50-flow zero-comparison-loss collinear 4-read
witness (`M-055`) with `B4593/B4602/B4603`'s average-orthogonal `C_4 = 1 / (192 √3) > 0` proves
strict coefficient bifurcation `gamma_collin^{B4582} < 7 / 48 < 7 / 48 + C_4 / (3 b_norm)`.
Hence misapplying the average-orthogonal bound to a collinear 4-read table strictly underestimates
both leading Law IV deficit `Δ_IV` and active-interior Law V risk `dualFaceRisk` for every
`O > 0, R_dep > 0, b_norm > 0`. -/
theorem rt_b4621_2_collinear_vs_avg_ortho_bifurcation
    {oOpt rDep bNorm dBase etaBase aObs zeta rBall lLip d0 dF0 etaCrit : ℝ}
    (ho : 0 < oOpt) (hrDep : 0 < rDep) (hb : 0 < bNorm)
    (ha : 0 < aObs) (hz : 0 < zeta) (hr : 0 < rBall) (hLip : 0 < lLip)
    (hdOrtho_nn : 0 ≤ dBase +
      oOpt * ((Real.sqrt 3 / 2) * Real.sqrt rDep -
        (7 / 48 + avgOrthoCk 4 / (3 * bNorm)) * rDep))
    (hactive : etaBase +
      aObs * Real.sqrt ((dBase +
        oOpt * ((Real.sqrt 3 / 2) * Real.sqrt rDep -
          ((1 / 8 : ℝ) + ((892467660708780479435734963 : ℝ) /
            14564731518965627337940263480) / 3) * rDep)) / (2 * zeta)) < etaCrit)
    (hpos_risk : 0 < d0 + dF0 -
      radialConjugate rBall lLip (etaCrit - (etaBase +
        aObs * Real.sqrt ((dBase +
          oOpt * ((Real.sqrt 3 / 2) * Real.sqrt rDep -
            (7 / 48 + avgOrthoCk 4 / (3 * bNorm)) * rDep)) / (2 * zeta))))) :
    let gammaCollin : ℝ :=
      (1 / 8 : ℝ) + ((892467660708780479435734963 : ℝ) / 14564731518965627337940263480) / 3
    let gammaOrtho : ℝ := 7 / 48 + avgOrthoCk 4 / (3 * bNorm)
    let dIVCollin := oOpt * ((Real.sqrt 3 / 2) * Real.sqrt rDep - gammaCollin * rDep)
    let dIVOrtho := oOpt * ((Real.sqrt 3 / 2) * Real.sqrt rDep - gammaOrtho * rDep)
    let etaCollin := etaBase + aObs * Real.sqrt ((dBase + dIVCollin) / (2 * zeta))
    let etaOrtho := etaBase + aObs * Real.sqrt ((dBase + dIVOrtho) / (2 * zeta))
    gammaCollin < 7 / 48 ∧
    (7 / 48 : ℝ) < gammaOrtho ∧
    dIVOrtho < dIVCollin ∧
    etaOrtho < etaCollin ∧
    dualFaceRisk rBall lLip dF0 etaOrtho d0 etaCrit <
      dualFaceRisk rBall lLip dF0 etaCollin d0 etaCrit := by
  intro gammaCollin gammaOrtho dIVCollin dIVOrtho etaCollin etaOrtho
  have hdOrtho_nn' : 0 ≤ dBase + dIVOrtho := hdOrtho_nn
  have hactive' : etaCollin < etaCrit := hactive
  have hpos_risk' : 0 < d0 + dF0 - radialConjugate rBall lLip (etaCrit - etaOrtho) := hpos_risk
  have hcol_lt : gammaCollin < 7 / 48 := by
    dsimp only [gammaCollin]
    norm_num
  have hC4 := b4593_b4603_avg_orthogonal_ck_closed_form 4 (by norm_num)
  dsimp only at hC4
  have hC4_pos : 0 < avgOrthoCk 4 := hC4.2.1
  have hbonus_pos : 0 < avgOrthoCk 4 / (3 * bNorm) := div_pos hC4_pos (by linarith)
  have hortho_gt : (7 / 48 : ℝ) < gammaOrtho := by
    dsimp only [gammaOrtho]
    linarith
  have hgam_lt : gammaCollin < gammaOrtho := lt_trans hcol_lt hortho_gt
  have hdIV_lt : dIVOrtho < dIVCollin := by
    dsimp only [dIVOrtho, dIVCollin]
    have hmul_r : gammaCollin * rDep < gammaOrtho * rDep := mul_lt_mul_of_pos_right hgam_lt hrDep
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_left hmul_r (Real.sqrt 3 / 2 * Real.sqrt rDep)) ho
  have h2z : 0 < 2 * zeta := by linarith
  have hdiv_lt : (dBase + dIVOrtho) / (2 * zeta) < (dBase + dIVCollin) / (2 * zeta) :=
    div_lt_div_of_pos_right (by linarith) h2z
  have hsq := Real.sqrt_lt_sqrt (div_nonneg hdOrtho_nn' h2z.le) hdiv_lt
  have heta_lt : etaOrtho < etaCollin := by
    dsimp only [etaOrtho, etaCollin]
    have hm := mul_lt_mul_of_pos_left hsq ha
    linarith
  have hphi_lt :
      radialConjugate rBall lLip (etaCrit - etaCollin) <
        radialConjugate rBall lLip (etaCrit - etaOrtho) :=
    radialConjugate_strictMono hr hLip (by linarith [hactive']) (by linarith)
  have hrisk_lt :
      dualFaceRisk rBall lLip dF0 etaOrtho d0 etaCrit <
        dualFaceRisk rBall lLip dF0 etaCollin d0 etaCrit := by
    unfold dualFaceRisk
    rw [max_eq_right hpos_risk'.le]
    have hpos_col : 0 < d0 + dF0 - radialConjugate rBall lLip (etaCrit - etaCollin) := by
      linarith [hpos_risk', hphi_lt]
    rw [max_eq_right hpos_col.le]
    linarith
  exact ⟨hcol_lt, hortho_gt, hdIV_lt, heta_lt, hrisk_lt⟩

/-- **Theorem 16 (`rt_b4621_3_bidirectional_calibration_separation`)**:
Removal Test `RT-B4621-3` (bidirectional calibration necessity):
1. *(Part a — Cost-Reconciliation Omission)*: On any `StoppingEqualCostSlot3Col` with `tau > 0`
   and `EN_g < EN*`, dropping `+tau * (EN* - EN_g)` strictly underestimates MI deficit and `etaEff`;
   when `eta_dropped < eta_crit ≤ eta_true`, this causes strict false unlocking;
2. *(Part b — Uncalibrated Legacy `1 / 2` False Freeze & Sign Reversal)*: At `L = 2`
   (`(2/3) nu(2) = 2/9 < 1/2`), replacing `B4615` with legacy `1 / 2` triggers strict false
   Phase-I freeze when `eta_B4615 < eta_crit ≤ eta_legacy`, whereas at `L = 10`
   (`(2/3) nu(10) = 6/11 > 1/2`) legacy `1 / 2` strictly underestimates `B4615`. -/
theorem rt_b4621_3_bidirectional_calibration_separation
    (S : StoppingEqualCostSlot3Col)
    {etaBase aObs zeta dBase h3Col rBall lLip d0 dF0 etaCrit : ℝ}
    (ha : 0 < aObs) (hz : 0 < zeta) (hdBase : 0 ≤ dBase) (hH : 0 < h3Col)
    (hr : 0 < rBall) (hLip : 0 < lLip) (hd0 : 0 < d0) (hdF0 : 0 ≤ dF0)
    (htau_pos : 0 < S.tau) (hN_lt : S.eNGreedy < S.eNStar)
    (hJ_nn : 0 ≤ S.jStar - S.jGreedy)
    (hPartA_drop :
      etaBase + aObs * Real.sqrt ((dBase + (S.jStar - S.jGreedy)) / (2 * zeta)) < etaCrit)
    (hPartA_true : etaCrit ≤ etaBase +
      aObs * Real.sqrt ((dBase + (S.iStar - S.iGreedy)) / (2 * zeta)))
    (hPartB_b4615 :
      etaBase + aObs * Real.sqrt ((dBase + (2 / 9 : ℝ) * h3Col) / (2 * zeta)) < etaCrit)
    (hPartB_leg : etaCrit ≤ etaBase +
      aObs * Real.sqrt ((dBase + (1 / 2 : ℝ) * h3Col) / (2 * zeta))) :
    let etaDropA := etaBase + aObs * Real.sqrt ((dBase + (S.jStar - S.jGreedy)) / (2 * zeta))
    let etaTrueA := etaBase + aObs * Real.sqrt ((dBase + (S.iStar - S.iGreedy)) / (2 * zeta))
    let etaB4615L2 := etaBase + aObs * Real.sqrt ((dBase + (2 / 9 : ℝ) * h3Col) / (2 * zeta))
    let etaLeg := etaBase + aObs * Real.sqrt ((dBase + (1 / 2 : ℝ) * h3Col) / (2 * zeta))
    (etaDropA < etaTrueA ∧
      dualFaceRisk rBall lLip dF0 etaDropA d0 etaCrit <
        dualFaceRisk rBall lLip dF0 etaTrueA d0 etaCrit) ∧
    (etaB4615L2 < etaLeg ∧
      dualFaceRisk rBall lLip dF0 etaB4615L2 d0 etaCrit <
        dualFaceRisk rBall lLip dF0 etaLeg d0 etaCrit ∧
      dualFaceRisk rBall lLip dF0 etaLeg d0 etaCrit = d0 + dF0) ∧
    ((2 / 3 : ℝ) * rowRatioNu 2 = 2 / 9 ∧
      (2 / 3 : ℝ) * rowRatioNu 10 = 6 / 11 ∧
      (1 / 2 : ℝ) < (6 / 11 : ℝ)) := by
  intro etaDropA etaTrueA etaB4615L2 etaLeg
  have hA_drop : etaDropA < etaCrit := hPartA_drop
  have hA_true : etaCrit ≤ etaTrueA := hPartA_true
  have hB_b4615 : etaB4615L2 < etaCrit := hPartB_b4615
  have hB_leg : etaCrit ≤ etaLeg := hPartB_leg
  have h2z : 0 < 2 * zeta := by linarith
  have hmain := b4615_stopping_offset_and_oc04_transfer S
  dsimp only at hmain
  have hJ_lt_I := hmain.2.1 htau_pos hN_lt
  have hetaA_lt : etaDropA < etaTrueA := by
    dsimp only [etaDropA, etaTrueA]
    have hdiv := div_lt_div_of_pos_right (by linarith : dBase + (S.jStar - S.jGreedy) <
      dBase + (S.iStar - S.iGreedy)) h2z
    have hsq := Real.sqrt_lt_sqrt (div_nonneg (by linarith) h2z.le) hdiv
    have hm := mul_lt_mul_of_pos_left hsq ha
    linarith
  have htrueA_eq : dualFaceRisk rBall lLip dF0 etaTrueA d0 etaCrit = d0 + dF0 := by
    unfold dualFaceRisk
    rw [radialConjugate_eq_zero_of_nonpos hr.le (by linarith [hA_true])]
    rw [max_eq_right (by linarith)]
    ring
  have hdropA_lt : dualFaceRisk rBall lLip dF0 etaDropA d0 etaCrit < d0 + dF0 := by
    have hp := radialConjugate_pos_of_pos hr hLip (sub_pos.mpr hA_drop)
    unfold dualFaceRisk
    exact max_lt (by linarith) (by linarith)
  have hetaB_lt : etaB4615L2 < etaLeg := by
    dsimp only [etaB4615L2, etaLeg]
    have hdiv := div_lt_div_of_pos_right
      (by linarith : dBase + (2 / 9 : ℝ) * h3Col < dBase + (1 / 2 : ℝ) * h3Col) h2z
    have hsq := Real.sqrt_lt_sqrt (div_nonneg (by linarith) h2z.le) hdiv
    have hm := mul_lt_mul_of_pos_left hsq ha
    linarith
  have hleg_eq : dualFaceRisk rBall lLip dF0 etaLeg d0 etaCrit = d0 + dF0 := by
    unfold dualFaceRisk
    rw [radialConjugate_eq_zero_of_nonpos hr.le (by linarith [hB_leg])]
    rw [max_eq_right (by linarith)]
    ring
  have hb4615_lt : dualFaceRisk rBall lLip dF0 etaB4615L2 d0 etaCrit < d0 + dF0 := by
    have hp := radialConjugate_pos_of_pos hr hLip (sub_pos.mpr hB_b4615)
    unfold dualFaceRisk
    exact max_lt (by linarith) (by linarith)
  have hrat :
      (2 / 3 : ℝ) * rowRatioNu 2 = 2 / 9 ∧
      (2 / 3 : ℝ) * rowRatioNu 10 = 6 / 11 ∧
      (1 / 2 : ℝ) < (6 / 11 : ℝ) := by
    unfold rowRatioNu
    norm_num
  exact ⟨⟨hetaA_lt, by linarith⟩, ⟨hetaB_lt, by linarith, hleg_eq⟩, hrat⟩

end RemovalTestsB4621

end EMFFUnified.TransferTrilogyB4621
