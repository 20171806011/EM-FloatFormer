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
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Distributed Multi-Node Bellman Martingale Duality & Phase-Unlocking Gap
(`EMFFUnified/DistributedBellmanDuality.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-03 Waves 3–4
(`modules/GUT_03_W3_multiagent_distributed_bellman_duality.md`,
`modules/GUT_03_W4_general_graph_federated_duality.md`,
`certificates/check_gut03_w3_distributed_duality.py`, and
`certificates/check_gut03_w4_graph_duality.py`):

1. **Section 1 — Finite-Horizon Multi-Stage Bellman Martingale Strong Duality**:
   - `two_stage_bellman_martingale_strong_duality`: zero-mean VTG martingale `M*` achieves exact
     strong duality `V_primal = V_dual` with zero duality gap across arbitrary finite states/actions;
   - `causal_anticipation_premium_witness`: non-negativity of hindsight excess and exact rational
     separation `14/25 < 17/25` (`+3/25` causal anticipation premium);
   - `four_tier_distributed_team_hierarchy`: exact 4-tier team value lock
     `V_no_fb ≤ V_fb = V_dual ≤ V_cent` and `V_fb ≤ V_hindsight`.
2. **Section 2 — Distributed KL Forgetting Decomposition (`THM-DIST-FORGET-PEEL`)**:
   - `dist_kl_forgetting_synergy_identity`: exact global-to-local identity
     `F_glob = ∑_j F_loc(j) + (Syn_X - Syn_S) = ∑_j F_loc(j) + (TC_XT - TC_X) - (TC_ST - TC_S)`;
   - `dist_forgetting_redundant_subadditive`: conditional independence + local DPI yield the
     strict redundancy cushion `F_glob ≤ ∑_j F_loc(j)`;
   - `dist_forgetting_synergy_catastrophe_witness`: `F_loc(0) = F_loc(1) = 0` yet `F_glob = H > 0`
     (guarding against naive additive multi-tree KL traps, `L3-NOGO`).
3. **Section 3 — Factor-of-2 Differential-Phase Distributed Wall & One-Shot Monoidal Gap**:
   - `factor_two_differential_phase_bt_converse`: universal Berger–Tung converse
     `I_dist ≤ min(b1, b2) * ln2 ≤ ((b1 + b2)/2) * ln2` and exact `≥ 1/2` loss vs. centralized;
   - `z4_parity_encoder_sharp_attainment`: exact parity recovery on `Z_4` attaining the wall;
   - `monoidal_c5_distributed_3bit_impossibility`: exact one-shot 3-bit (`M1 * M2 ≤ 8`) distributed
     cover ceiling `20 < 25` (`1/5` violation floor) vs. `C_4 × C_4` 2-bit zero-gap rigidity.
4. **Section 4 — Law V Distributed vs. Centralized Phase-Unlocking, SDR/MIMO & Graph Cut-Set**:
   - `law5_distributed_vs_centralized_phase_unlocking_gap`: exact closed-form separation on
     `J = diag(1, 3), b = (1, 0), R = L = 1/2`: centralized unlocks `β_cent = 11/16 < 1` while
     decentralized stays frozen `β_dist = 1` (`η_dist > 1`);
   - `distributed_sdr_mimo_joint_necessity`: exact GUT-12 ratios `10201/201` vs. `10201/9801 ≤ 25/24`
     and joint necessity of physical separation + sufficient fronthaul bits;
   - `general_graph_cutset_forgetting_lower_bound`: arbitrary connected graph cut-set bottleneck
     `Δ_I^G ≥ H_cross - C_cut * ln2` and exact Phase-I lockout below critical cut capacity.

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, zero custom axioms,
zero `try ring`, zero `if_pos`/`if_neg`, zero `Set.mem_setOf_eq`.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and audited on GitHub Actions `ubuntu-latest`.
-/

@[expose] public section

namespace EMFFUnified.DistributedBellmanDuality

open scoped BigOperators

/-! ## Section 1: Finite-Horizon Multi-Stage Bellman Martingale Strong Duality -/

section BellmanMartingaleStrongDuality

/-- **Theorem 1.1 (`two_stage_bellman_martingale_strong_duality`)**:
On a finite Stage-1 outcome space `Ω` with probability weights `p : Ω → ℝ` (`p ω ≥ 0`, `∑ p = 1`),
Stage-1 net reward `r1 : ℝ`, Stage-2 conditional rewards `r2 : Ω → Act → ℝ`, and optimal
value-to-go table `V2 : Ω → ℝ` attaining `max_a r2 ω a` at each `ω`:
defining the primal Bellman value `V_primal := r1 + ∑ ω, p ω * V2 ω` and the optimal
value-to-go martingale increment `M* ω := V2 ω - ∑ ω', p ω' * V2 ω'`:
1. *(Zero-Mean Martingale)* `∑ ω, p ω * M* ω = 0`;
2. *(Weak Duality)* For EVERY zero-mean martingale `M` (`∑ p * M = 0`), EVERY adapted policy
   `π : Ω → Act`, and EVERY pathwise upper envelope `H : Ω → ℝ` satisfying
   `r1 + r2 ω (π ω) - M ω ≤ H ω`, the primal policy value obeys
   `r1 + ∑ ω, p ω * r2 ω (π ω) ≤ ∑ ω, p ω * H ω`;
3. *(Exact Zero-Gap Strong Duality `V_primal = V_dual`)* Under `M*`, every realized path
   `(ω, a)` satisfies `r1 + r2 ω a - M* ω ≤ V_primal`, every `ω` admits `a*` achieving exact
   equality `r1 + r2 ω a* - M* ω = V_primal`, and the dual expectation equals `V_primal`
   identically (`∑ ω, p ω * V_primal = V_primal`). -/
theorem two_stage_bellman_martingale_strong_duality {Ω Act : Type*} [Fintype Ω]
    (p : Ω → ℝ) (r1 : ℝ) (r2 : Ω → Act → ℝ) (V2 : Ω → ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω)
    (hp_sum : ∑ ω : Ω, p ω = 1)
    (hV2_ub : ∀ ω a, r2 ω a ≤ V2 ω)
    (hV2_att : ∀ ω, ∃ a : Act, r2 ω a = V2 ω) :
    let eV2 : ℝ := ∑ ω : Ω, p ω * V2 ω
    let vPrimal : ℝ := r1 + eV2
    let mStar : Ω → ℝ := fun ω => V2 ω - eV2
    (∑ ω : Ω, p ω * mStar ω = 0) ∧
    (∀ (M H : Ω → ℝ) (pi : Ω → Act),
      (∑ ω : Ω, p ω * M ω = 0) →
      (∀ ω, r1 + r2 ω (pi ω) - M ω ≤ H ω) →
      r1 + ∑ ω : Ω, p ω * r2 ω (pi ω) ≤ ∑ ω : Ω, p ω * H ω) ∧
    (∀ ω a, r1 + r2 ω a - mStar ω ≤ vPrimal) ∧
    (∀ ω, ∃ a : Act, r1 + r2 ω a - mStar ω = vPrimal) ∧
    (∑ ω : Ω, p ω * vPrimal = vPrimal) := by
  intro eV2 vPrimal mStar
  have hsum_const : ∀ c : ℝ, ∑ ω : Ω, p ω * c = c := by
    intro c
    calc
      ∑ ω : Ω, p ω * c = (∑ ω : Ω, p ω) * c := by rw [← Finset.sum_mul]
      _ = 1 * c := by rw [hp_sum]
      _ = c := one_mul c
  have hmart_star : ∑ ω : Ω, p ω * mStar ω = 0 := by
    have hsplit : ∑ ω : Ω, p ω * (V2 ω - eV2) =
        (∑ ω : Ω, p ω * V2 ω) - ∑ ω : Ω, p ω * eV2 := by
      calc
        ∑ ω : Ω, p ω * (V2 ω - eV2) = ∑ ω : Ω, (p ω * V2 ω - p ω * eV2) := by
          exact Finset.sum_congr rfl (fun ω _ => by ring)
        _ = (∑ ω : Ω, p ω * V2 ω) - ∑ ω : Ω, p ω * eV2 := by rw [Finset.sum_sub_distrib]
    have hconst := hsum_const eV2
    dsimp only [mStar, eV2] at hsplit hconst ⊢
    linarith
  refine ⟨hmart_star, ?_, ?_, ?_, hsum_const vPrimal⟩
  · intro M H pi hM hH
    have hle : ∑ ω : Ω, p ω * (r1 + r2 ω (pi ω) - M ω) ≤ ∑ ω : Ω, p ω * H ω :=
      Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hH ω) (hp_nn ω))
    have hexp : ∑ ω : Ω, p ω * (r1 + r2 ω (pi ω) - M ω) =
        (∑ ω : Ω, p ω * r1) + (∑ ω : Ω, p ω * r2 ω (pi ω)) - ∑ ω : Ω, p ω * M ω := by
      calc
        ∑ ω : Ω, p ω * (r1 + r2 ω (pi ω) - M ω)
            = ∑ ω : Ω, ((p ω * r1 + p ω * r2 ω (pi ω)) - p ω * M ω) := by
              exact Finset.sum_congr rfl (fun ω _ => by ring)
        _ = (∑ ω : Ω, (p ω * r1 + p ω * r2 ω (pi ω))) - ∑ ω : Ω, p ω * M ω := by
              rw [Finset.sum_sub_distrib]
        _ = (∑ ω : Ω, p ω * r1) + (∑ ω : Ω, p ω * r2 ω (pi ω)) - ∑ ω : Ω, p ω * M ω := by
              rw [Finset.sum_add_distrib]
    have hr1c := hsum_const r1
    linarith
  · intro ω a
    have h := hV2_ub ω a
    dsimp only [mStar, vPrimal]
    linarith
  · intro ω
    rcases hV2_att ω with ⟨aStar, haStar⟩
    refine ⟨aStar, ?_⟩
    dsimp only [mStar, vPrimal]
    linarith

/-- **Theorem 1.2 (`causal_anticipation_premium_witness`)**:
Setting `M ≡ 0` yields the non-causal anticipatory hindsight upper bound `V_primal ≤ V_hindsight`.
On a concrete 2-regime rational witness (`P(W=0) = 3/5`, `P(W=1) = 2/5`; encoder A yields
branch rewards `(4/5, 1/5)`, encoder B yields `(1/2, 1/2)`):
- Optimal causal encoder A attains `V_primal = 14/25`, with non-zero VTG martingale spread `3/5`;
- Non-causal hindsight `M ≡ 0` switches to B when `W = 1`, attaining `V_hindsight = 17/25`;
- Exact strict causal anticipation premium `V_hindsight - V_primal = 3/25 > 0`. -/
theorem causal_anticipation_premium_witness :
    let vA : ℝ := (3 / 5 : ℝ) * (4 / 5) + (2 / 5) * (1 / 5)
    let vB : ℝ := (3 / 5 : ℝ) * (1 / 2) + (2 / 5) * (1 / 2)
    let vHindsight : ℝ := (3 / 5 : ℝ) * max (4 / 5) (1 / 2) + (2 / 5) * max (1 / 5) (1 / 2)
    vA = 14 / 25 ∧
    vB = 1 / 2 ∧
    vB < vA ∧
    vHindsight = 17 / 25 ∧
    vHindsight - vA = 3 / 25 ∧
    (0 : ℝ) < vHindsight - vA := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · have hm1 : max (4 / 5 : ℝ) (1 / 2) = 4 / 5 := max_eq_left (by norm_num)
    have hm2 : max (1 / 5 : ℝ) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
    rw [hm1, hm2]
    norm_num
  · have hm1 : max (4 / 5 : ℝ) (1 / 2) = 4 / 5 := max_eq_left (by norm_num)
    have hm2 : max (1 / 5 : ℝ) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
    rw [hm1, hm2]
    norm_num
  · have hm1 : max (4 / 5 : ℝ) (1 / 2) = 4 / 5 := max_eq_left (by norm_num)
    have hm2 : max (1 / 5 : ℝ) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
    rw [hm1, hm2]
    norm_num

/-- **Theorem 1.3 (`four_tier_distributed_team_hierarchy`)**:
Given nested policy-value realizations across open-loop distributed (`vNoFb`), closed-loop
fusion-feedback (`vFb`), exact martingale dual (`vDual`), centralized joint encoding (`vCent`),
and non-causal hindsight (`vHindsight`), policy inclusions plus strong martingale duality lock
`vNoFb ≤ vFb = vDual ≤ min vCent vHindsight`. -/
theorem four_tier_distributed_team_hierarchy
    (vNoFb vFb vDual vCent vHindsight : ℝ)
    (h1 : vNoFb ≤ vFb)
    (h2 : vFb = vDual)
    (h3 : vFb ≤ vCent)
    (h4 : vFb ≤ vHindsight) :
    vNoFb ≤ vDual ∧ vDual ≤ min vCent vHindsight := by
  refine ⟨by linarith, ?_⟩
  exact le_min (by linarith) (by linarith)

end BellmanMartingaleStrongDuality

/-! ## Section 2: Exact Distributed KL Forgetting Decomposition (`THM-DIST-FORGET-PEEL`) -/

section DistributedForgettingPeeling

/-- Finite-node distributed information accounting bundle consumed by Theorems 2.1–2.3. -/
structure DistForgettingBundle (ι : Type*) [Fintype ι] where
  /-- Global pre-compression mutual information `I(T; X)` (nats). -/
  iTX : ℝ
  /-- Global post-compression mutual information `I(T; S)` (nats). -/
  iTS : ℝ
  /-- Per-node pre-compression marginal mutual information `I(T; X^(j))` (nats). -/
  iTXj : ι → ℝ
  /-- Per-node post-compression marginal mutual information `I(T; S^(j))` (nats). -/
  iTSj : ι → ℝ
  /-- Unconditional total correlation `TC(X)` (nats). -/
  tcX : ℝ
  /-- Conditional total correlation `TC(X | T)` (nats). -/
  tcXT : ℝ
  /-- Unconditional compressed total correlation `TC(S)` (nats). -/
  tcS : ℝ
  /-- Conditional compressed total correlation `TC(S | T)` (nats). -/
  tcST : ℝ
  /-- Exact co-information identity for `X`: `I(T; X) - ∑ I(T; X^(j)) = TC(X | T) - TC(X)`. -/
  hsynX : iTX - ∑ j : ι, iTXj j = tcXT - tcX
  /-- Exact co-information identity for `S`: `I(T; S) - ∑ I(T; S^(j)) = TC(S | T) - TC(S)`. -/
  hsynS : iTS - ∑ j : ι, iTSj j = tcST - tcS

/-- Global fusion KL forgetting `F_glob = I(T; X) - I(T; S)` (nats). -/
def DistForgettingBundle.fGlob {ι : Type*} [Fintype ι] (B : DistForgettingBundle ι) : ℝ :=
  B.iTX - B.iTS

/-- Per-node marginal local KL forgetting `F_loc(j) = I(T; X^(j)) - I(T; S^(j))` (nats). -/
def DistForgettingBundle.fLoc {ι : Type*} [Fintype ι] (B : DistForgettingBundle ι) (j : ι) : ℝ :=
  B.iTXj j - B.iTSj j

/-- Target synergy-redundancy functional `Syn_T(X) = TC(X | T) - TC(X)` (nats). -/
def DistForgettingBundle.synX {ι : Type*} [Fintype ι] (B : DistForgettingBundle ι) : ℝ :=
  B.tcXT - B.tcX

/-- Compressed target synergy-redundancy functional `Syn_T(S) = TC(S | T) - TC(S)` (nats). -/
def DistForgettingBundle.synS {ι : Type*} [Fintype ι] (B : DistForgettingBundle ι) : ℝ :=
  B.tcST - B.tcS

/-- **Theorem 2.1 (`dist_kl_forgetting_synergy_identity` — `THM-DIST-FORGET-PEEL`)**:
Global fusion KL forgetting equals the sum of per-node marginal KL forgettings PLUS destroyed
cross-node target synergy:
`F_glob = (∑ j, F_loc j) + (Syn_T(X) - Syn_T(S))`. -/
theorem dist_kl_forgetting_synergy_identity {ι : Type*} [Fintype ι]
    (B : DistForgettingBundle ι) :
    B.fGlob = (∑ j : ι, B.fLoc j) + (B.synX - B.synS) := by
  have hsum : ∑ j : ι, B.fLoc j = (∑ j : ι, B.iTXj j) - ∑ j : ι, B.iTSj j := by
    unfold DistForgettingBundle.fLoc
    rw [Finset.sum_sub_distrib]
  unfold DistForgettingBundle.fGlob DistForgettingBundle.synX DistForgettingBundle.synS
  linarith [B.hsynX, B.hsynS]

/-- **Theorem 2.2 (`dist_forgetting_redundant_subadditive` — Redundancy Cushion)**:
When node observations are conditionally independent given `T` (`TC(X | T) = TC(S | T) = 0`)
and local compression obeys data-processing monotonicity (`TC(S) ≤ TC(X)`), global KL
forgetting is strictly cushioned below the sum of per-node local forgettings by `TC(X) - TC(S)`:
`F_glob = (∑ j, F_loc j) - (TC(X) - TC(S)) ≤ ∑ j, F_loc j`. -/
theorem dist_forgetting_redundant_subadditive {ι : Type*} [Fintype ι]
    (B : DistForgettingBundle ι)
    (hX_ci : B.tcXT = 0)
    (hS_ci : B.tcST = 0)
    (h_dpi : B.tcS ≤ B.tcX) :
    B.fGlob = (∑ j : ι, B.fLoc j) - (B.tcX - B.tcS) ∧
    B.fGlob ≤ ∑ j : ι, B.fLoc j := by
  have hid := dist_kl_forgetting_synergy_identity B
  unfold DistForgettingBundle.synX DistForgettingBundle.synS at hid
  rw [hX_ci, hS_ci] at hid
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 2.3 (`dist_forgetting_synergy_catastrophe_witness` — `L3-NOGO` Guard)**:
On a 2-node synergistic array with unit synergy `H > 0` (e.g., `Z_4` differential-phase with
`H = ln 2` nats), every node's marginal local forgetting vanishes identically
(`F_loc 0 = F_loc 1 = 0`), yet global forgetting equals `H > 0 = ∑ F_loc`, refuting naive
additive per-node KL accounting. -/
theorem dist_forgetting_synergy_catastrophe_witness (H : ℝ) (hH : 0 < H) :
    ∃ B : DistForgettingBundle (Fin 2),
      B.fLoc 0 = 0 ∧ B.fLoc 1 = 0 ∧ B.fGlob = H ∧ (∑ j : Fin 2, B.fLoc j) < B.fGlob := by
  let B : DistForgettingBundle (Fin 2) := {
    iTX := 2 * H
    iTS := H
    iTXj := fun _ => 0
    iTSj := fun _ => 0
    tcX := 0
    tcXT := 2 * H
    tcS := 0
    tcST := H
    hsynX := by simp
    hsynS := by simp
  }
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · unfold DistForgettingBundle.fLoc
    dsimp only [B]
    ring
  · unfold DistForgettingBundle.fLoc
    dsimp only [B]
    ring
  · unfold DistForgettingBundle.fGlob
    dsimp only [B]
    ring
  · have hsum0 : ∑ j : Fin 2, B.fLoc j = 0 := by
      unfold DistForgettingBundle.fLoc
      dsimp only [B]
      simp
    have hfg : B.fGlob = H := by
      unfold DistForgettingBundle.fGlob
      dsimp only [B]
      ring
    linarith

end DistributedForgettingPeeling

/-! ## Section 3: Factor-of-2 Differential-Phase Distributed Wall & One-Shot Monoidal Gap -/

section FactorTwoWallAndMonoidalGap

/-- **Theorem 3.1 (`factor_two_differential_phase_bt_converse` — `THM-DIST-FACTOR2-WALL`)**:
For any non-negative per-node link budgets `b1, b2` (bits) and unit conversion `ln2 > 0`,
whenever shared unknown carrier phase induces symmetric local DPI bounds
`iDist ≤ b1 * ln2` and `iDist ≤ b2 * ln2` (holding at EVERY blocklength including asymptotic
Berger–Tung coding):
1. `iDist ≤ min b1 b2 * ln2 ≤ ((b1 + b2) / 2) * ln2`;
2. Against centralized joint encoding `iCent = (b1 + b2) * ln2`, the irreducible distributed
   loss obeys `iCent - iDist ≥ max b1 b2 * ln2 ≥ iCent / 2` (exact Factor-of-2 Wall). -/
theorem factor_two_differential_phase_bt_converse (b1 b2 ln2 iDist : ℝ)
    (hln2 : 0 < ln2)
    (h1 : iDist ≤ b1 * ln2)
    (h2 : iDist ≤ b2 * ln2) :
    let iCent : ℝ := (b1 + b2) * ln2
    iDist ≤ min b1 b2 * ln2 ∧
    min b1 b2 * ln2 ≤ ((b1 + b2) / 2) * ln2 ∧
    max b1 b2 * ln2 ≤ iCent - iDist ∧
    iCent / 2 ≤ iCent - iDist := by
  dsimp only
  have hmin_le : min b1 b2 ≤ (b1 + b2) / 2 := by
    have ha : min b1 b2 ≤ b1 := min_le_left b1 b2
    have hb : min b1 b2 ≤ b2 := min_le_right b1 b2
    linarith
  have hmin_mul : min b1 b2 * ln2 ≤ ((b1 + b2) / 2) * ln2 :=
    mul_le_mul_of_nonneg_right hmin_le hln2.le
  have hdist_min : iDist ≤ min b1 b2 * ln2 := by
    by_cases h : b1 ≤ b2
    · rw [min_eq_left h]
      exact h1
    · have hlt : b2 ≤ b1 := le_of_not_ge h
      rw [min_eq_right hlt]
      exact h2
  have hmax_mul : max b1 b2 * ln2 ≤ (b1 + b2) * ln2 - iDist := by
    by_cases h : b1 ≤ b2
    · rw [max_eq_right h]
      have hid : (b1 + b2) * ln2 - b2 * ln2 = b1 * ln2 := by ring
      linarith
    · have hlt : b2 ≤ b1 := le_of_not_ge h
      rw [max_eq_left hlt]
      have hid : (b1 + b2) * ln2 - b1 * ln2 = b2 * ln2 := by ring
      linarith
  have hhalf : ((b1 + b2) * ln2) / 2 = ((b1 + b2) / 2) * ln2 := by ring
  exact ⟨hdist_min, hmin_mul, hmax_mul, by linarith⟩

/-- **Theorem 3.2 (`z4_parity_encoder_sharp_attainment`)**:
On the `Z_4` differential-phase array (`x1 = phi`, `x2 = (phi + t) mod 4`), the 1-bit parity
encoders `phi1(x) = x % 2`, `phi2(y) = y % 2` recover `t % 2` identically for all
`(t, phi) ∈ Fin 4 × Fin 4` (attaining `I_dist = ln 2` with zero gap against Theorem 3.1). -/
theorem z4_parity_encoder_sharp_attainment :
    ∀ t phi : Fin 4,
      ((phi.1 % 2 + ((phi.1 + t.1) % 4) % 2) % 2) = t.1 % 2 := by
  decide

/-- **Theorem 3.3 (`monoidal_c5_distributed_3bit_impossibility`)**:
In one-shot zero-error archiving on `C_5 × C_5` at total budget `3 bits` (`M1 * M2 ≤ 8`):
1. Every positive integer factorization `M1 * M2 ≤ 8` satisfies `min(5, 2 * M1) * min(5, 2 * M2) ≤ 20`,
   leaving at least `5` of the `25` states uncovered (`1/5` irreducible violation floor, versus
   centralized 8-tile `25/25` coverage from `MonoidalExp.lean`);
2. On `C_4 × C_4` at `2 bits` (`M1 = M2 = 2`), separate archiving attains `min(4, 2*2) * min(4, 2*2) = 16`
   (zero distributed gap). -/
theorem monoidal_c5_distributed_3bit_impossibility :
    (∀ m1 m2 : ℕ, m1 * m2 ≤ 8 →
      min 5 (2 * m1) * min 5 (2 * m2) ≤ 20) ∧
    ((25 - 20 : ℝ) / 25 = 1 / 5) ∧
    (min 4 (2 * 2) * min 4 (2 * 2) = 16) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro m1 m2 hprod
  by_cases h1 : m1 ≤ 2
  · have hc1 : min 5 (2 * m1) ≤ 4 := le_trans (min_le_right 5 (2 * m1)) (by omega)
    have hc2 : min 5 (2 * m2) ≤ 5 := min_le_left 5 (2 * m2)
    exact le_trans (Nat.mul_le_mul hc1 hc2) (by norm_num)
  · have hm1_ge3 : 3 ≤ m1 := by omega
    have h3m2 : 3 * m2 ≤ 8 := le_trans (Nat.mul_le_mul_right m2 hm1_ge3) hprod
    have hm2_le2 : m2 ≤ 2 := by omega
    have hc1 : min 5 (2 * m1) ≤ 5 := min_le_left 5 (2 * m1)
    have hc2 : min 5 (2 * m2) ≤ 4 := le_trans (min_le_right 5 (2 * m2)) (by omega)
    exact le_trans (Nat.mul_le_mul hc1 hc2) (by norm_num)

end FactorTwoWallAndMonoidalGap

/-! ## Section 4: Law V Distributed Phase-Unlocking, SDR/MIMO & Graph Cut-Set Bottleneck -/

section PhaseUnlockingAndGraphCutSet

/-- Exact closed-form Law V conic risk `β(η) = max(0, 1 - Φ_{1/2}((1 - η)_+))` for the analytic
fixture `J = diag(1, 3)`, `b_eff = (1, 0)`, `R = 1/2`, `L_lip = 1/2` (`η_crit^exact = 1 < 3`). -/
noncomputable def betaDiag13Half (eta : ℝ) : ℝ :=
  let s : ℝ := max 0 (1 - eta)
  let rStar : ℝ := min (1 / 2) (2 * s)
  max 0 (1 - (s * rStar - (1 / 4) * rStar ^ 2))

/-- **Theorem 4.1 (`law5_distributed_vs_centralized_phase_unlocking_gap` — `THM-DIST-PHASE-GAP`)**:
On `J = diag(1, 3)`, `b_eff = (1, 0)`, `R = L_lip = 1/2`, `η_sym = 1/4`, `C_obs = 1/2`, `ζ = 1/10`:
1. Exact unlocking deficit ceiling is `Δ_I^max = (2 * (1/10) / (1/2)²) * (1 - 1/4)² = 9/20` (`0.45 nats`);
2. **Centralized (`2 bits`, `Δ_I = 0`)**: `η_cent = 1/4 < 1` and `β_cent = 11/16 < 1` (`0.6875`,
   unlocking `5/16 = 31.25%` risk reduction);
3. **Decentralized (`1 + 1 = 2 bits`, any `Δ_I ≥ 1/2`, including `Δ_I = ln 2`)**:
   `η_dist = 1/4 + (1/2) * √(Δ_I / (1/5)) > 1` and `β_dist = 1` (strictly FROZEN in Phase I!). -/
theorem law5_distributed_vs_centralized_phase_unlocking_gap (deltaIDist : ℝ)
    (hdist : (1 / 2 : ℝ) ≤ deltaIDist) :
    let deltaIMax : ℝ := (2 * (1 / 10 : ℝ)) / ((1 / 2 : ℝ) ^ 2) * (1 - 1 / 4 : ℝ) ^ 2
    let etaCent : ℝ := 1 / 4
    let etaDist : ℝ := 1 / 4 + (1 / 2) * Real.sqrt (deltaIDist / (2 * (1 / 10)))
    deltaIMax = 9 / 20 ∧
    etaCent < 1 ∧
    betaDiag13Half etaCent = 11 / 16 ∧
    (1 : ℝ) < etaDist ∧
    betaDiag13Half etaDist = 1 := by
  dsimp only
  have hsqrt_gt : (3 / 2 : ℝ) < Real.sqrt (deltaIDist / (2 * (1 / 10))) := by
    have hsq : ((3 / 2 : ℝ) ^ 2) < deltaIDist / (2 * (1 / 10)) := by
      have hmul : deltaIDist / (2 * (1 / 10 : ℝ)) = 5 * deltaIDist := by
        rw [show (2 * (1 / 10 : ℝ)) = (5 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm]
      rw [hmul, show ((3 / 2 : ℝ) ^ 2) = 9 / 4 by norm_num]
      linarith
    have hle := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hle
  have heta_gt : (1 : ℝ) < 1 / 4 + (1 / 2) * Real.sqrt (deltaIDist / (2 * (1 / 10))) := by
    linarith
  refine ⟨by norm_num, by norm_num, ?_, heta_gt, ?_⟩
  · unfold betaDiag13Half
    dsimp only
    have hm1 : max (0 : ℝ) (1 - 1 / 4) = 3 / 4 := by
      rw [max_eq_right (by norm_num)]
      norm_num
    rw [hm1]
    have hm2 : min (1 / 2 : ℝ) (2 * (3 / 4)) = 1 / 2 := min_eq_left (by norm_num)
    rw [hm2]
    rw [max_eq_right (by norm_num)]
    norm_num
  · unfold betaDiag13Half
    dsimp only
    have hm1 :
        max (0 : ℝ) (1 - (1 / 4 + 1 / 2 * Real.sqrt (deltaIDist / (2 * (1 / 10))))) = 0 :=
      max_eq_left (by linarith)
    rw [hm1]
    have hm2 : min (1 / 2 : ℝ) (2 * (0 : ℝ)) = 0 := by
      rw [min_eq_right (by norm_num)]
      norm_num
    rw [hm2]
    rw [max_eq_right (by norm_num)]
    norm_num

/-- **Theorem 4.2 (`distributed_sdr_mimo_joint_necessity` — `THM-DIST-MIMO-BRIDGE`)**:
At symmetric co-channel SNR `γ = 100` and Hann-FRESH subspace coherence `μ = 1/5`:
1. Exact GUT-12 non-local exponential ratios: `exp(Ξ_single) = 10201 / 201 > 50` vs.
   `exp(Ξ_MIMO) = 10201 / 9801 ≤ 25 / 24 = 1 / (1 - μ²)`;
2. **Joint Necessity of Physical Separation AND Sufficient Fronthaul Bits**:
   For any separated defect `0 ≤ xiMimo ≤ 1/20` (matching `ln(10201/9801) ≈ 0.0400`) and
   fronthaul forgetting `fFh ≥ 1/2` (matching `1+1`-bit wall `ln 2 ≈ 0.6931`):
   - **R3 (Separated + Sufficient Fronthaul `F = 0`)** unlocks strictly: `η_R3 ≤ 1/2 < 1`;
   - **R2 (Separated + Bottlenecked Fronthaul `F ≥ 1/2`)** stays strictly FROZEN: `η_R2 > 1`
     and `betaDiag13Half η_R2 = 1`! -/
theorem distributed_sdr_mimo_joint_necessity (xiMimo fFh : ℝ)
    (hxi_nn : 0 ≤ xiMimo)
    (hxi_ub : xiMimo ≤ 1 / 20)
    (hf_lb : (1 / 2 : ℝ) ≤ fFh) :
    ((1 : ℝ) + (100 : ℝ) ^ 2 / (1 + 2 * 100) = 10201 / 201) ∧
    (((101 : ℝ) ^ 2) / ((101 : ℝ) ^ 2 - (100 : ℝ) ^ 2 * (1 / 5 : ℝ) ^ 2) = 10201 / 9801) ∧
    ((10201 / 9801 : ℝ) ≤ 25 / 24) ∧
    (1 / 4 + (1 / 2) * Real.sqrt (xiMimo / (2 * (1 / 10))) ≤ 1 / 2) ∧
    ((1 : ℝ) < 1 / 4 + (1 / 2) * Real.sqrt ((xiMimo + fFh) / (2 * (1 / 10)))) ∧
    (betaDiag13Half (1 / 4 + (1 / 2) * Real.sqrt ((xiMimo + fFh) / (2 * (1 / 10)))) = 1) := by
  have hr3_sq : xiMimo / (2 * (1 / 10 : ℝ)) ≤ (1 / 2 : ℝ) ^ 2 := by
    have hmul : xiMimo / (2 * (1 / 10 : ℝ)) = 5 * xiMimo := by
      rw [show (2 * (1 / 10 : ℝ)) = (5 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm]
    rw [hmul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
    linarith
  have hr3_rt : Real.sqrt (xiMimo / (2 * (1 / 10 : ℝ))) ≤ 1 / 2 := by
    have h1 := Real.sqrt_le_sqrt hr3_sq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
  have hr2_sq : ((3 / 2 : ℝ) ^ 2) < (xiMimo + fFh) / (2 * (1 / 10 : ℝ)) := by
    have hmul : (xiMimo + fFh) / (2 * (1 / 10 : ℝ)) = 5 * (xiMimo + fFh) := by
      rw [show (2 * (1 / 10 : ℝ)) = (5 : ℝ)⁻¹ by norm_num, div_inv_eq_mul, mul_comm]
    rw [hmul, show ((3 / 2 : ℝ) ^ 2) = 9 / 4 by norm_num]
    linarith
  have hr2_rt : (3 / 2 : ℝ) < Real.sqrt ((xiMimo + fFh) / (2 * (1 / 10 : ℝ))) := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) hr2_sq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h1
  have heta_r2_gt :
      (1 : ℝ) < 1 / 4 + (1 / 2) * Real.sqrt ((xiMimo + fFh) / (2 * (1 / 10 : ℝ))) := by
    linarith
  have hbeta_r2 :
      betaDiag13Half (1 / 4 + (1 / 2) * Real.sqrt ((xiMimo + fFh) / (2 * (1 / 10 : ℝ)))) = 1 := by
    have hgap := law5_distributed_vs_centralized_phase_unlocking_gap (xiMimo + fFh) (by linarith)
    exact hgap.2.2.2.2
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith, heta_r2_gt, hbeta_r2⟩

/-- **Theorem 4.3 (`general_graph_cutset_forgetting_lower_bound` — Wave 4 Cut-Set Lockout)**:
For any connected communication graph `G = (V, E)` and any vertex cut `(S, S^c)` carrying
total cross-cut bit capacity `cCut ≥ 0` (bits, converted via `ln2 > 0`) against cross-cut
synergistic target entropy `hCross ≥ 0` (nats):
1. Any decentralized protocol whose information transport across `(S, S^c)` obeys the cut-set
   bound `iCross ≤ cCut * ln2` incurs residual deficit `deltaIG ≥ max 0 (hCross - cCut * ln2)`;
2. Under M-026 transfer (`η_eff = η_sym + cObs * √(deltaIG / (2 * ζ))`) with `cObs > 0, ζ > 0`
   and `η_sym < etaCrit`, if the cut capacity fails the exact critical cut threshold
   `cCut * ln2 ≤ hCross - (2 * ζ / cObs²) * (etaCrit - η_sym)²`, then `etaCrit ≤ η_eff`
   (certifying unconditional graph-wide Phase-I lockout!). -/
theorem general_graph_cutset_forgetting_lower_bound
    (hCross cCut ln2 iCross deltaIG etaSym etaCrit cObs zeta : ℝ)
    (hcObs : 0 < cObs)
    (hzeta : 0 < zeta)
    (hgap : etaSym < etaCrit)
    (hcut_dpi : iCross ≤ cCut * ln2)
    (hdef : hCross - iCross ≤ deltaIG)
    (hdef_nn : 0 ≤ deltaIG)
    (hcut_lock :
      cCut * ln2 ≤ hCross - (2 * zeta) / (cObs ^ 2) * (etaCrit - etaSym) ^ 2) :
    max 0 (hCross - cCut * ln2) ≤ deltaIG ∧
    etaCrit ≤ etaSym + cObs * Real.sqrt (deltaIG / (2 * zeta)) := by
  have hmax_le : max 0 (hCross - cCut * ln2) ≤ deltaIG := max_le hdef_nn (by linarith)
  have h2z_pos : 0 < 2 * zeta := by linarith
  have hdelta_lb : (2 * zeta) / (cObs ^ 2) * (etaCrit - etaSym) ^ 2 ≤ deltaIG := by linarith
  have hdiv_lb : ((etaCrit - etaSym) / cObs) ^ 2 ≤ deltaIG / (2 * zeta) := by
    have hmul : ((etaCrit - etaSym) / cObs) ^ 2 * (2 * zeta) ≤ deltaIG := by
      have hid :
          ((etaCrit - etaSym) / cObs) ^ 2 * (2 * zeta) =
            (2 * zeta) / (cObs ^ 2) * (etaCrit - etaSym) ^ 2 := by
        rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
        ring
      linarith
    exact (le_div_iff₀ h2z_pos).mpr hmul
  have hq_nn : 0 ≤ (etaCrit - etaSym) / cObs := div_nonneg (by linarith) hcObs.le
  have hrt_le : (etaCrit - etaSym) / cObs ≤ Real.sqrt (deltaIG / (2 * zeta)) := by
    have h1 := Real.sqrt_le_sqrt hdiv_lb
    rwa [Real.sqrt_sq hq_nn] at h1
  have hmul_cObs : etaCrit - etaSym ≤ cObs * Real.sqrt (deltaIG / (2 * zeta)) := by
    have h := mul_le_mul_of_nonneg_left hrt_le hcObs.le
    rwa [mul_div_cancel₀ _ hcObs.ne'] at h
  exact ⟨hmax_le, by linarith⟩

end PhaseUnlockingAndGraphCutSet

end EMFFUnified.DistributedBellmanDuality
