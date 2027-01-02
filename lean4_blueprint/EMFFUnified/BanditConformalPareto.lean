/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import EMFFUnified.StreamingConformalACI
public import EMFFUnified.TheoryBB4621Bridge

/-!
# Bandit-Feedback IPW-ACI, Dual-Gate Pareto Impossibility & `B4621` Stopping Bridge
(`EMFFUnified/BanditConformalPareto.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-11 Wave 4
(`modules/GUT_11_W4_bandit_conformal_and_b4621_stopping.md`,
`board/lemmas/L11_w4_bandit_conformal.md`, and
`certificates/check_gut11_w4_bandit_conformal.py`, `GUT-15 CLEARED`, `6/6 PASS`):

1. **Section 1 (`THM-XT-CAL-BANDIT`, Museum `M-062B` / `M-063`):**
   - `BanditACISpec` extending `DelayedACISpec` with positivity floor `p_min ∈ (0, 1]`;
   - Exact IPW unbiasedness, binary variance `e^2 (1 - p) / p`, and `1/p_min`-free upper bound
     `D = e (1 - o / p) ≤ 1` (`bandit_ipw_unbiased_and_variance_exact`);
   - Exact deterministic delayed-feedback IPW-ACI telescoping bound
     (`bandit_ipw_delayed_finite_horizon_safety`);
   - Exact `γ`-invariant `1/p_min` thaw-amplification law `1 / (p_min * α_tgt) - 1`
     (`bandit_ipw_thaw_amplification_symmetry`);
   - One-sided Bennett–Freedman exponential kernel `lam^2 / 4 ≤ exp(lam) - 1 - lam` and
     self-normalized rearrangement (`bandit_freedman_self_normalized_rearrangement`);
   - Museum `M-063` zero-propensity blind spot (`m063_zero_propensity_silent_pass_blind_spot`)
     and `M-062B` / `M-063` IPW clipping bias (`m062b_m063_ipw_clipping_irreversible_bias`).
2. **Section 2 (`THM-XT-CAL-PARETO`, Museum `M-064`):**
   - `ParetoDualGateSpec` consumed by all Section 2 theorems;
   - Exact distribution-free TV impossibility frontier `1 - d_TV ≤ idFpr + bgFpr` (`9/10` floor,
     `pareto_tv_impossibility_frontier`);
   - Dual-Gate disjunction known-class floor (`pareto_dual_gate_disjunction_known_floor`);
   - Sharp bounded-density `W_1` lower bound & exact equality witness `81/200`
     (`pareto_bounded_density_w1_sharp_witness`);
   - Museum `M-064` squared-Mahalanobis `x^2`-folding symmetry, Jensen convexity, tail doubling,
     and `BUG-V6-1` rational brackets (`m064_squared_mahalanobis_folding_convexity`).
3. **Section 3 (`THM-XT-CAL-B4621` Bridge with `StoppingEqualCostSlot3Col`):**
   - Cost-explicit information deficit `I* - I_g ≤ (2/3) nu(L) H + tau (EN* - EN_g)`
     (`b4621_stopping_to_conformal_info_deficit`);
   - Law V `M-026` Markov-on-`TV^2` radius transfer & exact `L = 4, H = 1/2 -> 1` anchor
     (`b4621_stopping_law5_radius_transfer`);
   - Non-circular `B4621` + Bandit IPW-ACI budget (`b4621_conformal_bandit_joint_budget`);
   - Zero-float `L ∈ {2, 3, 4, 10}` rational anchors (`b4621_canonical_3col_rational_anchors`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms
(`lean4_blueprint_decl`; NOT tagged `KERNEL_VERIFIED_*` until cloud CI green).
-/

@[expose] public section

namespace EMFFUnified.BanditConformalPareto

open scoped BigOperators
open EMFFUnified.StreamingConformalACI
open EMFFUnified.TheoryBB4621

/-! ## Section 1: Bandit / Partial-Feedback Delayed IPW-ACI & Museum `M-062B` / `M-063` -/

section BanditIPWACI

/-- **Bandit / Partial-Feedback Delayed IPW-ACI Specification (`BanditACISpec`)**:
Extends `DelayedACISpec` with a strictly positive observability propensity floor
`p_min ∈ (0, 1]` enforcing sequential-ignorability positivity across all frames (including
silent pass-through frames). -/
structure BanditACISpec where
  /-- Underlying upper-projected delayed-feedback ACI parameters (`α_max < 1`). -/
  base : DelayedACISpec
  /-- Minimum label-audit propensity `p_min ∈ (0, 1]`. -/
  pMin : ℝ
  /-- Strict positivity `0 < p_min` blocking the `M-063` silent-pass blind spot. -/
  hpMin_pos : 0 < pMin
  /-- Probability upper bound `p_min ≤ 1`. -/
  hpMin_le_one : pMin ≤ 1

/-- One-sided Bennett–Freedman exponential kernel `ψ(λ) = exp(λ) - 1 - λ`. -/
noncomputable def freedmanPsi (lam : ℝ) : ℝ :=
  Real.exp lam - 1 - lam

/-- **Theorem 1 (`bandit_ipw_unbiased_and_variance_exact`)** (`THM-XT-CAL-BANDIT` Moment Algebra):
For any audit propensity `p ∈ (0, 1]`, indicator/bounded loss `e ∈ [0, 1]`, and `o ≥ 0`:
1. Exact unbiasedness of the IPW estimator: `p * (e / p) + (1 - p) * 0 = e`;
2. Exact binary variance identity: `p * (e - e / p)^2 + (1 - p) * e^2 = e^2 * ((1 - p) / p)`;
3. Nonnegativity of variance multiplier `0 ≤ (1 - p) / p`;
4. `1/p_min`-free one-sided upper tail bound on the martingale difference: `e * (1 - o / p) ≤ 1`. -/
theorem bandit_ipw_unbiased_and_variance_exact (p e o : ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (ho : 0 ≤ o) :
    p * (e / p) + (1 - p) * 0 = e ∧
    p * (e - e / p) ^ 2 + (1 - p) * e ^ 2 = e ^ 2 * ((1 - p) / p) ∧
    0 ≤ (1 - p) / p ∧
    e * (1 - o / p) ≤ 1 := by
  have hpe : p * (e / p) = e := mul_div_cancel₀ e hp0.ne'
  have hunb : p * (e / p) + (1 - p) * 0 = e := by
    rw [hpe]
    ring
  have hvar : p * (e - e / p) ^ 2 + (1 - p) * e ^ 2 = e ^ 2 * ((1 - p) / p) := by
    apply mul_right_cancel₀ hp0.ne'
    have h1 : (p * (e - e / p) ^ 2 + (1 - p) * e ^ 2) * p =
        (p * e - p * (e / p)) ^ 2 + (1 - p) * p * e ^ 2 := by
      ring
    have h2 : (e ^ 2 * ((1 - p) / p)) * p = e ^ 2 * (((1 - p) / p) * p) := by
      ring
    rw [h1, hpe, h2, div_mul_cancel₀ (1 - p) hp0.ne']
    ring
  have hmult_nn : 0 ≤ (1 - p) / p := div_nonneg (by linarith) hp0.le
  have hop_nn : 0 ≤ o / p := div_nonneg ho hp0.le
  have htail : e * (1 - o / p) ≤ 1 := by
    have hle_e : e * (1 - o / p) ≤ e := mul_le_of_le_one_right he0 (by linarith)
    linarith
  exact ⟨hunb, hvar, hmult_nn, htail⟩

/-- **Theorem 2 (`bandit_ipw_delayed_finite_horizon_safety`)** (`THM-XT-CAL-BANDIT` Part 1):
Exact deterministic adversarial finite-horizon IPW telescoping bound for Upper-Projected Delayed
IPW-ACI (`d_lag ≥ 0`, `p_min ∈ (0, 1]`): whenever `α d_lag = α_1`, `ipwErr s ≤ 1 / p_min`, and the
emergency-shutdown floor `-((d_lag + 1) * γ * (1 / p_min - α_tgt)) ≤ α T` holds,
`∑_{s < T} ipwErr s ≤ T * α_tgt + α_1 / γ + (2 d_lag + 1) * (1 / p_min - α_tgt)`. -/
theorem bandit_ipw_delayed_finite_horizon_safety (spec : BanditACISpec)
    (α ipwErr : ℕ → ℝ) (T : ℕ) (hT : spec.base.dLag ≤ T)
    (hinit : α spec.base.dLag = spec.base.alpha1)
    (hproj : ∀ t, spec.base.dLag ≤ t →
      α (t + 1) ≤ α t + spec.base.gamma * (spec.base.alphaTgt - ipwErr (t - spec.base.dLag)))
    (herr_le : ∀ s, ipwErr s ≤ 1 / spec.pMin)
    (hfloor : -(((spec.base.dLag : ℝ) + 1) * spec.base.gamma *
      (1 / spec.pMin - spec.base.alphaTgt)) ≤ α T) :
    ∑ s ∈ Finset.range T, ipwErr s ≤
      (T : ℝ) * spec.base.alphaTgt + spec.base.alpha1 / spec.base.gamma +
        (2 * (spec.base.dLag : ℝ) + 1) * (1 / spec.pMin - spec.base.alphaTgt) := by
  set m : ℕ := T - spec.base.dLag
  have hT_eq : m + spec.base.dLag = T := Nat.sub_add_cancel hT
  have hT_eq2 : spec.base.dLag + m = T := by
    rw [Nat.add_comm]
    exact hT_eq
  have htele : spec.base.gamma * (∑ s ∈ Finset.range m, (ipwErr s - spec.base.alphaTgt)) ≤
      spec.base.alpha1 - α T := by
    have h1 := aci_projected_telescoping_sum spec.base α ipwErr hproj m
    rw [hinit, hT_eq2] at h1
    exact h1
  have hpart1 : ∑ s ∈ Finset.range m, (ipwErr s - spec.base.alphaTgt) ≤
      spec.base.alpha1 / spec.base.gamma +
        ((spec.base.dLag : ℝ) + 1) * (1 / spec.pMin - spec.base.alphaTgt) := by
    have hdiv : ∑ s ∈ Finset.range m, (ipwErr s - spec.base.alphaTgt) ≤
        (spec.base.alpha1 - α T) / spec.base.gamma :=
      (le_div_iff₀ spec.base.hgamma_pos).mpr (by rw [mul_comm]; exact htele)
    have hsub : (spec.base.alpha1 - α T) / spec.base.gamma ≤
        spec.base.alpha1 / spec.base.gamma +
          ((spec.base.dLag : ℝ) + 1) * (1 / spec.pMin - spec.base.alphaTgt) := by
      rw [div_le_iff₀ spec.base.hgamma_pos]
      have hmul_a1 : (spec.base.alpha1 / spec.base.gamma) * spec.base.gamma = spec.base.alpha1 :=
        div_mul_cancel₀ spec.base.alpha1 spec.base.hgamma_pos.ne'
      have hdist :
          (spec.base.alpha1 / spec.base.gamma +
              ((spec.base.dLag : ℝ) + 1) * (1 / spec.pMin - spec.base.alphaTgt)) *
            spec.base.gamma =
            (spec.base.alpha1 / spec.base.gamma) * spec.base.gamma +
              ((spec.base.dLag : ℝ) + 1) * spec.base.gamma *
                (1 / spec.pMin - spec.base.alphaTgt) := by
        ring
      rw [hdist, hmul_a1]
      linarith
    exact le_trans hdiv hsub
  have hpart2 : ∑ j ∈ Finset.range spec.base.dLag, (ipwErr (m + j) - spec.base.alphaTgt) ≤
      (spec.base.dLag : ℝ) * (1 / spec.pMin - spec.base.alphaTgt) := by
    calc
      ∑ j ∈ Finset.range spec.base.dLag, (ipwErr (m + j) - spec.base.alphaTgt)
          ≤ ∑ _j ∈ Finset.range spec.base.dLag, (1 / spec.pMin - spec.base.alphaTgt) :=
            Finset.sum_le_sum (fun j _ => by linarith [herr_le (m + j)])
      _ = (spec.base.dLag : ℝ) * (1 / spec.pMin - spec.base.alphaTgt) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsplit :
      ∑ s ∈ Finset.range T, (ipwErr s - spec.base.alphaTgt) =
        (∑ s ∈ Finset.range m, (ipwErr s - spec.base.alphaTgt)) +
          (∑ j ∈ Finset.range spec.base.dLag, (ipwErr (m + j) - spec.base.alphaTgt)) := by
    rw [← hT_eq]
    exact Finset.sum_range_add (fun s => ipwErr s - spec.base.alphaTgt) m spec.base.dLag
  have hsum_diff :
      ∑ s ∈ Finset.range T, (ipwErr s - spec.base.alphaTgt) =
        (∑ s ∈ Finset.range T, ipwErr s) - (T : ℝ) * spec.base.alphaTgt := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcomb :
      ((spec.base.dLag : ℝ) + 1) * (1 / spec.pMin - spec.base.alphaTgt) +
          (spec.base.dLag : ℝ) * (1 / spec.pMin - spec.base.alphaTgt) =
        (2 * (spec.base.dLag : ℝ) + 1) * (1 / spec.pMin - spec.base.alphaTgt) := by
    ring
  linarith

/-- **Theorem 3 (`bandit_ipw_thaw_amplification_symmetry`)** (`THM-XT-CAL-BANDIT` Part 2):
Exact `γ`-invariant `1 / p_min` thaw-amplification law:
1. `(γ (1 / p_min - α_tgt)) / (γ α_tgt) = 1 / (p_min * α_tgt) - 1` (independent of `γ > 0`);
2. Recovering from an audit-propensity `p_min` shutdown takes `k` safe `ABSTAIN` steps **iff**
   `1 / (p_min * α_tgt) - 1 ≤ k` (`τ_thaw^IPW = ⌈1 / (p_min * α_tgt)⌉ - 1`);
3. Concrete `v6.0` anchors at `α_tgt = 1/20`: `p_min = 1/10 ↦ 199` (`> 10 * 19`) and
   `p_min = 1/20 ↦ 399` (`= 21 * 19`). -/
theorem bandit_ipw_thaw_amplification_symmetry (spec : BanditACISpec) (k : ℕ) :
    (spec.base.gamma * (1 / spec.pMin - spec.base.alphaTgt)) /
        (spec.base.gamma * spec.base.alphaTgt) =
      1 / (spec.pMin * spec.base.alphaTgt) - 1 ∧
    (0 ≤ -(spec.base.gamma * (1 / spec.pMin - spec.base.alphaTgt)) +
        (k : ℝ) * (spec.base.gamma * spec.base.alphaTgt) ↔
      1 / (spec.pMin * spec.base.alphaTgt) - 1 ≤ (k : ℝ)) ∧
    ((1 / ((1 / 10 : ℚ) * (1 / 20)) - 1 = 199) ∧
      (10 * (19 : ℚ) < 199) ∧
      (1 / ((1 / 20 : ℚ) * (1 / 20)) - 1 = 399) ∧
      ((399 : ℚ) = 21 * 19)) := by
  have hp : 0 < spec.pMin := spec.hpMin_pos
  have ha : 0 < spec.base.alphaTgt := spec.base.halphaTgt_pos
  have hga : 0 < spec.base.gamma * spec.base.alphaTgt := mul_pos spec.base.hgamma_pos ha
  have hpa : 0 < spec.pMin * spec.base.alphaTgt := mul_pos hp ha
  have hpa_inv : (1 / (spec.pMin * spec.base.alphaTgt)) * spec.base.alphaTgt = 1 / spec.pMin := by
    symm
    rw [div_eq_iff hp.ne']
    have hrew : (1 / (spec.pMin * spec.base.alphaTgt)) * spec.base.alphaTgt * spec.pMin =
        (1 / (spec.pMin * spec.base.alphaTgt)) * (spec.pMin * spec.base.alphaTgt) := by
      ring
    rw [hrew, one_div_mul_cancel hpa.ne']
  have hratio :
      (spec.base.gamma * (1 / spec.pMin - spec.base.alphaTgt)) /
          (spec.base.gamma * spec.base.alphaTgt) =
        1 / (spec.pMin * spec.base.alphaTgt) - 1 := by
    rw [div_eq_iff hga.ne']
    calc
      spec.base.gamma * (1 / spec.pMin - spec.base.alphaTgt)
          = spec.base.gamma * ((1 / (spec.pMin * spec.base.alphaTgt)) * spec.base.alphaTgt) -
              spec.base.gamma * spec.base.alphaTgt := by
            rw [hpa_inv]
            ring
      _ = (1 / (spec.pMin * spec.base.alphaTgt) - 1) * (spec.base.gamma * spec.base.alphaTgt) := by
            ring
  have hiff :
      0 ≤ -(spec.base.gamma * (1 / spec.pMin - spec.base.alphaTgt)) +
          (k : ℝ) * (spec.base.gamma * spec.base.alphaTgt) ↔
        1 / (spec.pMin * spec.base.alphaTgt) - 1 ≤ (k : ℝ) := by
    constructor
    · intro hge
      have hmul : spec.base.gamma * (1 / spec.pMin - spec.base.alphaTgt) ≤
          (k : ℝ) * (spec.base.gamma * spec.base.alphaTgt) := by
        linarith
      have hdiv := (div_le_iff₀ hga).mpr hmul
      rw [hratio] at hdiv
      exact hdiv
    · intro hk
      rw [← hratio] at hk
      have hmul := (div_le_iff₀ hga).mp hk
      linarith
  exact ⟨hratio, hiff, by norm_num⟩

/-- **Theorem 4 (`bandit_freedman_self_normalized_rearrangement`)** (`THM-XT-CAL-BANDIT` Part 3):
Exact Bennett–Freedman exponential concentration algebra:
1. For every `lam > 0`, `lam^2 / 4 ≤ freedmanPsi lam` and `0 < freedmanPsi lam` (proved purely
   from `Real.add_one_le_exp` and `Real.exp_add` without calculus);
2. Self-normalized supermartingale rearrangement: whenever `eta ∈ [0, 1)`, `sumIpw ≤ T * uIpw`,
   and `sumErr - sumIpw ≤ eta * sumErr + logInvDelta / lam`, then
   `sumErr ≤ (T * uIpw + logInvDelta / lam) / (1 - eta)`. -/
theorem bandit_freedman_self_normalized_rearrangement
    (lam eta sumErr sumIpw tReal uIpw logInvDelta : ℝ)
    (hlam : 0 < lam) (heta_nn : 0 ≤ eta) (heta_lt1 : eta < 1)
    (hipw : sumIpw ≤ tReal * uIpw)
    (hmg : sumErr - sumIpw ≤ eta * sumErr + logInvDelta / lam) :
    lam ^ 2 / 4 ≤ freedmanPsi lam ∧
    0 < freedmanPsi lam ∧
    0 < 1 - eta ∧
    1 - eta ≤ 1 ∧
    sumErr ≤ (tReal * uIpw + logInvDelta / lam) / (1 - eta) := by
  have hhalf_nn : 0 ≤ 1 + lam / 2 := by linarith
  have hexp_half : 1 + lam / 2 ≤ Real.exp (lam / 2) := by
    have h := Real.add_one_le_exp (lam / 2)
    linarith
  have hexp_sq : (1 + lam / 2) * (1 + lam / 2) ≤ Real.exp (lam / 2) * Real.exp (lam / 2) :=
    mul_le_mul hexp_half hexp_half hhalf_nn (Real.exp_pos (lam / 2)).le
  have hexp_full : Real.exp (lam / 2) * Real.exp (lam / 2) = Real.exp lam := by
    rw [← Real.exp_add]
    have hadd : lam / 2 + lam / 2 = lam := by ring
    rw [hadd]
  have hsq_exp : (1 + lam / 2) * (1 + lam / 2) = 1 + lam + lam ^ 2 / 4 := by ring
  have hpsi_lb : lam ^ 2 / 4 ≤ freedmanPsi lam := by
    unfold freedmanPsi
    linarith
  have hlam_sq_pos : 0 < lam ^ 2 / 4 := by positivity
  have hpsi_pos : 0 < freedmanPsi lam := by linarith
  have h1me : 0 < 1 - eta := by linarith
  have h1me_le1 : 1 - eta ≤ 1 := by linarith
  have hrearr : sumErr ≤ (tReal * uIpw + logInvDelta / lam) / (1 - eta) := by
    rw [le_div_iff₀ h1me]
    have hmul : sumErr * (1 - eta) = sumErr - eta * sumErr := by ring
    linarith
  exact ⟨hpsi_lb, hpsi_pos, h1me, h1me_le1, hrearr⟩

/-- **Theorem 5 (`m063_zero_propensity_silent_pass_blind_spot`)** (Museum `M-063` Part A):
Under flagging-only labeling (`p_obs = 0` on silent pass-through frames, forcing `ipwErr ≡ 0`),
upper-projected ACI started at `α₁ > 0` remains strictly positive forever (`α₁ ≤ α t`), reports
exact zero observed error sum (`0`), yet suffers `100%` true failure (`T` out of `T`) — and a
`1%` silent audit rate still leaves `> 73%` zero-detection escape over a `30`-frame burst. -/
theorem m063_zero_propensity_silent_pass_blind_spot (spec : BanditACISpec)
    (α : ℕ → ℝ) (T : ℕ) (hinit_pos : 0 < spec.base.alpha1)
    (h0 : α 0 = spec.base.alpha1)
    (hstep : ∀ t, α (t + 1) =
      min spec.base.alphaMax (α t + spec.base.gamma * spec.base.alphaTgt)) :
    (∀ t, spec.base.alpha1 ≤ α t ∧ 0 < α t) ∧
    (∑ _s ∈ Finset.range T, (0 : ℝ)) = 0 ∧
    (∑ _s ∈ Finset.range T, (1 : ℝ)) = (T : ℝ) ∧
    ((73 / 100 : ℚ) < (99 / 100 : ℚ) ^ 30) := by
  have hpos_step : 0 < spec.base.gamma * spec.base.alphaTgt :=
    mul_pos spec.base.hgamma_pos spec.base.halphaTgt_pos
  have hall : ∀ t, spec.base.alpha1 ≤ α t ∧ 0 < α t := by
    intro t
    induction t with
    | zero =>
        rw [h0]
        exact ⟨le_rfl, hinit_pos⟩
    | succ n ih =>
        rw [hstep n]
        have hle : spec.base.alpha1 ≤
            min spec.base.alphaMax (α n + spec.base.gamma * spec.base.alphaTgt) :=
          le_min spec.base.halpha1_le_max (by linarith [ih.1])
        exact ⟨hle, by linarith⟩
  have hsum0 : (∑ _s ∈ Finset.range T, (0 : ℝ)) = 0 := by
    rw [Finset.sum_const, smul_zero]
  have hsum1 : (∑ _s ∈ Finset.range T, (1 : ℝ)) = (T : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ⟨hall, hsum0, hsum1, by norm_num⟩

/-- **Theorem 6 (`m062b_m063_ipw_clipping_irreversible_bias`)** (Museum `M-062B` / `M-063` Part B):
For any audit propensity `p_min > 0` and clipping cap `0 < M_clip < 1 / p_min`:
1. The attenuation factor satisfies `0 < p_min * M_clip < 1`;
2. Every positive true error `err > 0` incurs strictly negative downward bias
   `p_min * M_clip * err < err`;
3. The effective steady-state true selective failure ceiling strictly inflates above `α_tgt`:
   `α_tgt < α_tgt / (p_min * M_clip)`;
4. Concrete `v6.0` anchors at `p_min = 1/10, α_tgt = 1/20`: `M_clip = 5 ↦ 1/10` (`2x` risk!)
   and `M_clip = 2 ↦ 1/4` (`5x` risk!). -/
theorem m062b_m063_ipw_clipping_irreversible_bias (pMin mClip αTgt err : ℝ)
    (hp0 : 0 < pMin) (hm0 : 0 < mClip) (hclip : mClip < 1 / pMin)
    (hα0 : 0 < αTgt) (herr : 0 < err) :
    0 < pMin * mClip ∧
    pMin * mClip < 1 ∧
    pMin * mClip * err < err ∧
    αTgt < αTgt / (pMin * mClip) ∧
    (((1 / 20 : ℚ) / ((1 / 10) * 5) = 1 / 10) ∧
      ((1 / 20 : ℚ) / ((1 / 10) * 2) = 1 / 4)) := by
  have hpm_pos : 0 < pMin * mClip := mul_pos hp0 hm0
  have hpm_lt1 : pMin * mClip < 1 := by
    have h1 := (lt_div_iff₀ hp0).mp hclip
    linarith [mul_comm mClip pMin]
  have hbias : pMin * mClip * err < err := by
    have h1 := mul_lt_mul_of_pos_right hpm_lt1 herr
    linarith
  have hinflate : αTgt < αTgt / (pMin * mClip) := by
    rw [lt_div_iff₀ hpm_pos]
    have h1 := mul_lt_mul_of_pos_left hpm_lt1 hα0
    linarith
  exact ⟨hpm_pos, hpm_lt1, hbias, hinflate, by norm_num⟩

end BanditIPWACI

/-! ## Section 2: Dual-Gate SS-QPC Pareto Impossibility Frontier & Museum `M-064` -/

section ParetoImpossibility

/-- **Dual-Gate SS-QPC Pareto Feasibility Specification (`ParetoDualGateSpec`)**:
Encapsulates known-class miss cap `β_max`, background false-acceptance cap `α_bg`,
total variation `d_TV(P_known, Q_0) ∈ [0, 1]`, and 1D score density ceiling `M_f > 0`. -/
structure ParetoDualGateSpec where
  /-- Target known-class false-rejection cap `β_max ∈ (0, 1)`. -/
  betaMax : ℝ
  /-- Target background false-acceptance cap `α_bg ∈ (0, 1)`. -/
  alphaBg : ℝ
  /-- Total variation distance `d_TV(P_known, Q_0) ∈ [0, 1]`. -/
  dTv : ℝ
  /-- Bounded 1D Lebesgue score density ceiling `M_f > 0`. -/
  mF : ℝ
  /-- Positivity `0 < β_max`. -/
  hbeta_pos : 0 < betaMax
  /-- Positivity `0 < α_bg`. -/
  halpha_pos : 0 < alphaBg
  /-- Nonnegativity `0 ≤ d_TV`. -/
  hdTv_nn : 0 ≤ dTv
  /-- Upper bound `d_TV ≤ 1`. -/
  hdTv_le1 : dTv ≤ 1
  /-- Strict positivity `0 < M_f`. -/
  hmF_pos : 0 < mF

/-- **Theorem 7 (`pareto_tv_impossibility_frontier`)** (`THM-XT-CAL-PARETO` Part 1):
For any measurable rejection test `R` obeying `(1 - bgFpr) - idFpr ≤ P.dTv`:
1. Exact distribution-free TV Pareto lower bound: `1 - P.dTv ≤ idFpr + bgFpr`;
2. Impossibility theorem: whenever `P.dTv < 1 - P.betaMax - P.alphaBg`, NO test can achieve
   `idFpr ≤ P.betaMax ∧ bgFpr ≤ P.alphaBg` simultaneously;
3. Concrete `v6.0` floor at `β_max = α_bg = 1/20`: `d_TV ≥ 9/10`. -/
theorem pareto_tv_impossibility_frontier (P : ParetoDualGateSpec) (idFpr bgFpr : ℝ)
    (htv : (1 - bgFpr) - idFpr ≤ P.dTv) :
    1 - P.dTv ≤ idFpr + bgFpr ∧
    (P.dTv < 1 - P.betaMax - P.alphaBg → ¬ (idFpr ≤ P.betaMax ∧ bgFpr ≤ P.alphaBg)) ∧
    ((1 : ℚ) - 1 / 20 - 1 / 20 = 9 / 10) := by
  refine ⟨by linarith, ?_, by norm_num⟩
  intro himp hfeas
  linarith [hfeas.1, hfeas.2]

/-- **Theorem 8 (`pareto_dual_gate_disjunction_known_floor`)** (`THM-XT-CAL-PARETO` Disjunction):
For any Dual-Gate disjunction `R = R_A1 ∪ R_A2` where Gate A2 controls `bgFprA2 ≤ P.alphaBg`
and obeys `(1 - bgFprA2) - pKnownA2 ≤ P.dTv` with `pKnownA2 ≤ idFpr` and `0 ≤ idFpr`,
the total known-class miss suffers the unavoidable floor `max 0 (1 - P.alphaBg - P.dTv) ≤ idFpr`. -/
theorem pareto_dual_gate_disjunction_known_floor (P : ParetoDualGateSpec)
    (idFpr pKnownA2 bgFprA2 : ℝ)
    (hid_nn : 0 ≤ idFpr)
    (hsub : pKnownA2 ≤ idFpr)
    (htv : (1 - bgFprA2) - pKnownA2 ≤ P.dTv)
    (hbg : bgFprA2 ≤ P.alphaBg) :
    max 0 (1 - P.alphaBg - P.dTv) ≤ idFpr := by
  exact max_le hid_nn (by linarith)

/-- **Theorem 9 (`pareto_bounded_density_w1_sharp_witness`)** (`THM-XT-CAL-PARETO` Part 2):
Exact bounded-density Wasserstein-1 separation kernel `d_TV^2 / M_f`:
1. `0 ≤ P.dTv ^ 2 / P.mF`;
2. The adjacent density-cap witness (`Unif[-δ/M_f, 0]` vs `Unif[0, δ/M_f]` of mass `δ`) attains
   `W_1 = δ * (δ / (2 M_f) - (-δ / (2 M_f))) = δ^2 / M_f` identically;
3. At `M_f = 2, δ = 9/10`, `W_1 = 81 / 200` strictly dominates the unbounded-density point-mass
   counterexample `1 / 10^6`. -/
theorem pareto_bounded_density_w1_sharp_witness (P : ParetoDualGateSpec) :
    0 ≤ P.dTv ^ 2 / P.mF ∧
    P.dTv * (P.dTv / (2 * P.mF) - -(P.dTv / (2 * P.mF))) = P.dTv ^ 2 / P.mF ∧
    (((9 / 10 : ℚ) ^ 2 / 2 = 81 / 200) ∧
      ((1 / 1000000 : ℚ) < 81 / 200)) := by
  have hm_pos : 0 < P.mF := P.hmF_pos
  have h2m_pos : 0 < 2 * P.mF := by linarith
  have hnn : 0 ≤ P.dTv ^ 2 / P.mF := div_nonneg (sq_nonneg P.dTv) hm_pos.le
  have hident :
      P.dTv * (P.dTv / (2 * P.mF) - -(P.dTv / (2 * P.mF))) = P.dTv ^ 2 / P.mF := by
    apply mul_right_cancel₀ hm_pos.ne'
    have h1 :
        P.dTv * (P.dTv / (2 * P.mF) - -(P.dTv / (2 * P.mF))) * P.mF =
          P.dTv * ((P.dTv / (2 * P.mF)) * (2 * P.mF)) := by
      ring
    rw [h1, div_mul_cancel₀ P.dTv h2m_pos.ne', div_mul_cancel₀ (P.dTv ^ 2) hm_pos.ne']
    ring
  exact ⟨hnn, hident, by norm_num⟩

/-- **Theorem 10 (`m064_squared_mahalanobis_folding_convexity`)** (Museum `M-064` / `BUG-V6-1`):
Exact mathematical mechanism of squared-Mahalanobis folding `x ↦ x^2`:
1. Sign-folding symmetry `(-x)^2 = x^2` and exact Jensen convexity gap
   `(x^2 + y^2) / 2 - ((x + y) / 2)^2 = ((x - y) / 2)^2 ≥ 0`;
2. Exact two-tailed exceedance equivalence for every `τ ≥ 0`:
   `τ < x^2 ↔ Real.sqrt τ < x ∨ x < -Real.sqrt τ`;
3. Exact symmetric tail doubling: when `pNegTail = pPosTail > 0`, folded exceedance doubles
   `pNegTail + pPosTail = 2 * pPosTail > pPosTail`;
4. Concrete `BUG-V6-1` (`μ_bg = 2.2`) rational brackets: `d_TV ≈ 7287/10000 < 9/10`,
   `ID + BG ≥ 2713/10000 > 1/10`, and folded `5613/10000 > (193/100) * (2894/10000)`. -/
theorem m064_squared_mahalanobis_folding_convexity (x y τ pPosTail pNegTail : ℝ)
    (hτ : 0 ≤ τ) (hsym : pNegTail = pPosTail) (hpos : 0 < pPosTail) :
    (-x) ^ 2 = x ^ 2 ∧
    ((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2 ∧
    (x ^ 2 + y ^ 2) / 2 - ((x + y) / 2) ^ 2 = ((x - y) / 2) ^ 2 ∧
    (τ < x ^ 2 ↔ Real.sqrt τ < x ∨ x < -Real.sqrt τ) ∧
    (pNegTail + pPosTail = 2 * pPosTail ∧ pPosTail < pNegTail + pPosTail) ∧
    (((7287 / 10000 : ℚ) < 9 / 10) ∧
      ((1 : ℚ) - 7287 / 10000 = 2713 / 10000) ∧
      ((1 / 10 : ℚ) < 2713 / 10000) ∧
      ((193 / 100 : ℚ) * (2894 / 10000) < 5613 / 10000)) := by
  have hgap : (x ^ 2 + y ^ 2) / 2 - ((x + y) / 2) ^ 2 = ((x - y) / 2) ^ 2 := by ring
  have hgap_nn : 0 ≤ ((x - y) / 2) ^ 2 := sq_nonneg ((x - y) / 2)
  have hjensen : ((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2 := by linarith
  have hs_nn : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hs_sq : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ
  have hiff : τ < x ^ 2 ↔ Real.sqrt τ < x ∨ x < -Real.sqrt τ := by
    constructor
    · intro hlt
      by_contra hnot
      have h1 : x ≤ Real.sqrt τ := le_of_not_gt (fun h => hnot (Or.inl h))
      have h2 : -Real.sqrt τ ≤ x := le_of_not_gt (fun h => hnot (Or.inr h))
      rcases le_or_gt 0 x with hx_nn | hx_neg
      · have hsq : x * x ≤ Real.sqrt τ * Real.sqrt τ := mul_le_mul h1 h1 hx_nn hs_nn
        have hrew1 : x * x = x ^ 2 := by ring
        have hrew2 : Real.sqrt τ * Real.sqrt τ = (Real.sqrt τ) ^ 2 := by ring
        linarith
      · have hneg_nn : 0 ≤ -x := by linarith
        have hneg_le : -x ≤ Real.sqrt τ := by linarith
        have hsq : (-x) * (-x) ≤ Real.sqrt τ * Real.sqrt τ :=
          mul_le_mul hneg_le hneg_le hneg_nn hs_nn
        have hrew1 : (-x) * (-x) = x ^ 2 := by ring
        have hrew2 : Real.sqrt τ * Real.sqrt τ = (Real.sqrt τ) ^ 2 := by ring
        linarith
    · rintro (hgt | hlt)
      · have hsq1 : Real.sqrt τ * Real.sqrt τ ≤ Real.sqrt τ * x :=
          mul_le_mul_of_nonneg_left hgt.le hs_nn
        have hsq2 : Real.sqrt τ * x < x * x :=
          mul_lt_mul_of_pos_right hgt (by linarith)
        have hrew1 : x * x = x ^ 2 := by ring
        have hrew2 : Real.sqrt τ * Real.sqrt τ = (Real.sqrt τ) ^ 2 := by ring
        linarith
      · have hgt_neg : Real.sqrt τ < -x := by linarith
        have hsq1 : Real.sqrt τ * Real.sqrt τ ≤ Real.sqrt τ * (-x) :=
          mul_le_mul_of_nonneg_left hgt_neg.le hs_nn
        have hsq2 : Real.sqrt τ * (-x) < (-x) * (-x) :=
          mul_lt_mul_of_pos_right hgt_neg (by linarith)
        have hrew1 : (-x) * (-x) = x ^ 2 := by ring
        have hrew2 : Real.sqrt τ * Real.sqrt τ = (Real.sqrt τ) ^ 2 := by ring
        linarith
  exact ⟨by ring, hjensen, hgap, hiff, ⟨by linarith, by linarith⟩, by norm_num⟩

end ParetoImpossibility

/-! ## Section 3: Active Conformal Bridge with `TheoryBB4621.StoppingEqualCostSlot3Col` -/

section TheoryBB4621ConformalBridge

/-- Cost-explicit 3-probe greedy stopping information-deficit ceiling:
`Δ_stop(S) = (2/3) * nu(L) * H + tau * max 0 (EN* - EN_g)`. -/
noncomputable def b4621StopDeficitUB (S : StoppingEqualCostSlot3Col) : ℝ :=
  (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull + S.tau * max 0 (S.eNStar - S.eNGreedy)

/-- **Theorem 11 (`b4621_stopping_to_conformal_info_deficit`)** (`THM-XT-CAL-B4621` Part 1):
For any closed 3-column equal-cost stopping instance `S : StoppingEqualCostSlot3Col`:
1. Exact cost-explicit information deficit:
   `S.iStar - S.iGreedy ≤ (2/3) * rowRatioNu S.lRat * S.hFull + S.tau * (S.eNStar - S.eNGreedy)`;
2. Matched-cost / non-excess read specialization (`S.eNStar ≤ S.eNGreedy`):
   `S.iStar - S.iGreedy ≤ (2/3) * rowRatioNu S.lRat * S.hFull`;
3. Nonnegative upper envelope `max 0 (S.iStar - S.iGreedy) ≤ b4621StopDeficitUB S`. -/
theorem b4621_stopping_to_conformal_info_deficit (S : StoppingEqualCostSlot3Col) :
    S.iStar - S.iGreedy ≤
      (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull + S.tau * (S.eNStar - S.eNGreedy) ∧
    (S.eNStar ≤ S.eNGreedy →
      S.iStar - S.iGreedy ≤ (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull) ∧
    max 0 (S.iStar - S.iGreedy) ≤ b4621StopDeficitUB S := by
  have hnu_pos : 0 < rowRatioNu S.lRat := by
    unfold rowRatioNu
    exact div_pos (by linarith [S.hlRat_gt1]) (by linarith [S.hlRat_gt1])
  have hgap : S.jStar - S.jGreedy ≤ (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull := S.hb4615_gap.2
  have hoffset : S.iStar - S.iGreedy =
      (S.jStar - S.jGreedy) + S.tau * (S.eNStar - S.eNGreedy) := by
    linarith [S.hnet_star, S.hnet_greedy]
  have hmain : S.iStar - S.iGreedy ≤
      (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull + S.tau * (S.eNStar - S.eNGreedy) := by
    linarith
  have hmatch : S.eNStar ≤ S.eNGreedy →
      S.iStar - S.iGreedy ≤ (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull := by
    intro hle
    have hnonpos : S.tau * (S.eNStar - S.eNGreedy) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos S.htau_nn (by linarith)
    linarith
  have hub_nn : 0 ≤ b4621StopDeficitUB S := by
    unfold b4621StopDeficitUB
    have h1 : 0 ≤ (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull := by
      have h23 : (0 : ℝ) ≤ 2 / 3 := by norm_num
      exact mul_nonneg (mul_nonneg h23 hnu_pos.le) S.hhFull_nn
    have h2 : 0 ≤ S.tau * max 0 (S.eNStar - S.eNGreedy) :=
      mul_nonneg S.htau_nn (le_max_left _ _)
    linarith
  have hub_ge : S.iStar - S.iGreedy ≤ b4621StopDeficitUB S := by
    unfold b4621StopDeficitUB
    have hle_max : S.tau * (S.eNStar - S.eNGreedy) ≤ S.tau * max 0 (S.eNStar - S.eNGreedy) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) S.htau_nn
    linarith
  exact ⟨hmain, hmatch, max_le hub_nn hub_ge⟩

/-- **Theorem 12 (`b4621_stopping_law5_radius_transfer`)** (`THM-XT-CAL-B4621` Part 2):
Monotone transfer of the `B4615–B4621` 3-probe greedy stopping deficit into the Law V `M-026`
Markov-on-`TV^2` Jacobian uncertainty radius `aObs * √(Δ / (2 ζ))`, plus the exact rational
coupling anchor at `L = 4, H = 1/2, ζ = 1/10, A_obs = 1` (`nu = 3/5`, `Δ_stop = 1/5`, `η = 1`). -/
theorem b4621_stopping_law5_radius_transfer (S : StoppingEqualCostSlot3Col)
    (aObs ζ : ℝ) (ha : 0 ≤ aObs) (hζ : 0 < ζ) :
    aObs * Real.sqrt (max 0 (S.iStar - S.iGreedy) / (2 * ζ)) ≤
      aObs * Real.sqrt (b4621StopDeficitUB S / (2 * ζ)) ∧
    (rowRatioNu 4 = 3 / 5 ∧
      (2 / 3 : ℝ) * rowRatioNu 4 * (1 / 2) = 1 / 5 ∧
      Real.sqrt ((1 / 5 : ℝ) / (2 * (1 / 10))) = 1) := by
  have hdef := (b4621_stopping_to_conformal_info_deficit S).2.2
  have h2ζ : 0 < 2 * ζ := by linarith
  have hdiv : max 0 (S.iStar - S.iGreedy) / (2 * ζ) ≤ b4621StopDeficitUB S / (2 * ζ) :=
    div_le_div_of_nonneg_right hdef h2ζ.le
  have hrad :
      aObs * Real.sqrt (max 0 (S.iStar - S.iGreedy) / (2 * ζ)) ≤
        aObs * Real.sqrt (b4621StopDeficitUB S / (2 * ζ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) ha
  have hnu4 : rowRatioNu 4 = 3 / 5 := by
    unfold rowRatioNu
    norm_num
  have hdi : (2 / 3 : ℝ) * rowRatioNu 4 * (1 / 2) = 1 / 5 := by
    rw [hnu4]
    norm_num
  have hsqrt1 : Real.sqrt ((1 / 5 : ℝ) / (2 * (1 / 10))) = 1 := by
    have hone : (1 / 5 : ℝ) / (2 * (1 / 10)) = 1 := by norm_num
    rw [hone, Real.sqrt_one]
  exact ⟨hrad, ⟨hnu4, hdi, hsqrt1⟩⟩

/-- **Theorem 13 (`b4621_conformal_bandit_joint_budget`)** (`THM-XT-CAL-B4621` Part 3):
Non-circular joint composition of a closed 3-probe equal-cost stopping record
`S : StoppingEqualCostSlot3Col` with a Bandit Delayed IPW-ACI controller `spec : BanditACISpec`:
1. `rowRatioNu S.lRat ∈ (0, 1)` and `S.jStar - S.jGreedy ≤ (2/3) * rowRatioNu S.lRat * S.hFull`;
2. Positive audit propensity floor `1 ≤ 1 / spec.pMin`;
3. Simultaneous validity of the finite-horizon delayed IPW-ACI selective safety cap and the
   `γ`-invariant `1 / p_min` thaw-amplification threshold. -/
theorem b4621_conformal_bandit_joint_budget
    (S : StoppingEqualCostSlot3Col) (spec : BanditACISpec)
    (α ipwErr : ℕ → ℝ) (T k : ℕ) (hT : spec.base.dLag ≤ T)
    (hinit : α spec.base.dLag = spec.base.alpha1)
    (hproj : ∀ t, spec.base.dLag ≤ t →
      α (t + 1) ≤ α t + spec.base.gamma * (spec.base.alphaTgt - ipwErr (t - spec.base.dLag)))
    (herr_le : ∀ s, ipwErr s ≤ 1 / spec.pMin)
    (hfloor : -(((spec.base.dLag : ℝ) + 1) * spec.base.gamma *
      (1 / spec.pMin - spec.base.alphaTgt)) ≤ α T) :
    (0 < rowRatioNu S.lRat ∧ rowRatioNu S.lRat < 1) ∧
    S.jStar - S.jGreedy ≤ (2 / 3 : ℝ) * rowRatioNu S.lRat * S.hFull ∧
    1 ≤ 1 / spec.pMin ∧
    (∑ s ∈ Finset.range T, ipwErr s ≤
      (T : ℝ) * spec.base.alphaTgt + spec.base.alpha1 / spec.base.gamma +
        (2 * (spec.base.dLag : ℝ) + 1) * (1 / spec.pMin - spec.base.alphaTgt)) ∧
    (0 ≤ -(spec.base.gamma * (1 / spec.pMin - spec.base.alphaTgt)) +
        (k : ℝ) * (spec.base.gamma * spec.base.alphaTgt) ↔
      1 / (spec.pMin * spec.base.alphaTgt) - 1 ≤ (k : ℝ)) := by
  have hLp1 : 0 < S.lRat + 1 := by linarith [S.hlRat_gt1]
  have hnu_pos : 0 < rowRatioNu S.lRat := by
    unfold rowRatioNu
    exact div_pos (by linarith [S.hlRat_gt1]) hLp1
  have hnu_lt1 : rowRatioNu S.lRat < 1 := by
    unfold rowRatioNu
    rw [div_lt_one hLp1]
    linarith
  have hinv_ge1 : 1 ≤ 1 / spec.pMin := (one_le_div spec.hpMin_pos).mpr spec.hpMin_le_one
  have hbandit := bandit_ipw_delayed_finite_horizon_safety spec α ipwErr T hT hinit hproj
    herr_le hfloor
  have hthaw := (bandit_ipw_thaw_amplification_symmetry spec k).2.1
  exact ⟨⟨hnu_pos, hnu_lt1⟩, S.hb4615_gap.2, hinv_ge1, hbandit, hthaw⟩

/-- **Theorem 14 (`b4621_canonical_3col_rational_anchors`)**:
Zero-float rational verification of canonical `B4615–B4621` row-ratio constants across
`L ∈ {2, 3, 4, 10}`, confirming exact `2/3 * nu(L)` values `2/9 < 1/3 < 2/5 < 6/11 < 2/3`
and strict phase transition across `1/e ≈ 0.3679` between `L = 3` (`1/3 < 3678/10000`) and
`L = 4` (`3679/10000 < 2/5`). -/
theorem b4621_canonical_3col_rational_anchors :
    let nu2 : ℚ := (2 - 1) / (2 + 1)
    let nu3 : ℚ := (3 - 1) / (3 + 1)
    let nu4 : ℚ := (4 - 1) / (4 + 1)
    let nu10 : ℚ := (10 - 1) / (10 + 1)
    nu2 = 1 / 3 ∧
    nu3 = 1 / 2 ∧
    nu4 = 3 / 5 ∧
    nu10 = 9 / 11 ∧
    (2 / 3 : ℚ) * nu2 = 2 / 9 ∧
    (2 / 3 : ℚ) * nu3 = 1 / 3 ∧
    (2 / 3 : ℚ) * nu4 = 2 / 5 ∧
    (2 / 3 : ℚ) * nu10 = 6 / 11 ∧
    (2 / 9 : ℚ) < 1 / 3 ∧
    (1 / 3 : ℚ) < 3678 / 10000 ∧
    (3679 / 10000 : ℚ) < 2 / 5 ∧
    (2 / 5 : ℚ) < 6 / 11 ∧
    (6 / 11 : ℚ) < 2 / 3 := by
  dsimp only
  norm_num

end TheoryBB4621ConformalBridge

end EMFFUnified.BanditConformalPareto
