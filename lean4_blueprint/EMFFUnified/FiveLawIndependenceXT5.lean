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
public import EMFFUnified.TransferTrilogyB4621
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Theorem XT-5-INDEP: Full Model-Theoretic Logical Independence & 5×5 Directed Cascade Matrix
(`EMFFUnified/FiveLawIndependenceXT5.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization of GUT-10 Wave 5
(`modules/GUT_10_W5_five_law_necessity_removal_matrix.md`,
`board/lemmas/L10_w5_five_law_necessity_matrix.md`,
`certificates/check_gut10_w5_removal_matrix.py` -> `certificates/gut10_w5_cert.json`),
citing Theory B `B4621` strictly as branch `research/theory-b-saved-checkpoints`,
folder `20270102-pause`, commit `cba27bd` (`B4562–B4621`).

- **Zero Custom `axiom`s & Zero Refactoring to `AxiomSlotTheoryB`**:
  Preserves `CONDITIONAL_ON_THEORY_B` strictly on general `THM-XT2/XT3/XT4-SLOTB` branches
  while certifying unconditional model-theoretic independence of Laws I–V.
- **Section 1 (`LawId`, `FiveLawInstance`, Pauli Cone Brackets)**:
  Constructive five-law model record and exact Pauli active safety-cone cutoff brackets
  (`xt5_pauli_cone_cutoff_brackets`, `xt5_m010_nuclear_rank1_exact_gap`).
- **Section 2 (5 Zero-Slack Independence Models `M_{-1}..M_{-5}` & `THM-XT5-INDEP`)**:
  Explicit models `modelMinus1`..`modelMinus5` where ALL FOUR other laws hold with identically
  zero slack while omitting the 5th law strictly underestimates Law V risk
  (`xt5_indep_model_minus1_law1`..`xt5_indep_model_minus5_law5`, and master universal theorem
  `thm_xt5_five_law_full_logical_independence`).
- **Section 3 (`5×5` Directed Cascade Graph & Strong Connectivity)**:
  Exact rational/logarithmic margin proofs for ALL 20 directed off-diagonal edges `i → j`
  (`xt5_cascade_row1_all_positive`..`xt5_cascade_row5_all_positive`), monotone risk propagation
  (`xt5_cascade_edge_propagates_to_risk`), complete strong connectivity of diameter 1
  (`xt5_directed_cascade_graph_strongly_connected`), and explicit Hamiltonian feedback 5-cycle
  `L1 → L2 → L3 → L4 → L5 → L1` (`xt5_cascade_hamiltonian_five_cycle`).

All information quantities are strictly in **nats** (`Real.log`); bit capacities convert via
exact `Real.log 2` (`M-024`). Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`,
zero custom axioms, zero `field_simp`, zero `try`, zero single-goal `<;> ring`.
**Epistemic Notice**: Cloud-CI blueprint draft (`lean4_blueprint_decl`); NOT tagged
`KERNEL_VERIFIED_*` until compiled and `#print axioms` audited on GitHub Actions.
-/

@[expose] public section

namespace EMFFUnified.FiveLawIndependenceXT5

open EMFFUnified.TheoryB
open EMFFUnified.TheoryBB4621
open EMFFUnified.TransferXT2
open EMFFUnified.TransferTrilogyB4621

/-! ## Section 1: Five-Law Model Record & Exact Pauli Active-Cone Cutoff Brackets -/

/-- Enumeration of the five EM-FloatFormer unified laws (Laws I–V). -/
inductive LawId where
  /-- Law I: Symmetry, gauge quotient, circular quantization & noncompact window. -/
  | L1
  /-- Law II: Finite archive bit capacity `b ln 2` & minimum compatible cover. -/
  | L2
  /-- Law III: Adaptive conditional-TC peeling conservation. -/
  | L3
  /-- Law IV: Greedy acquisition suboptimality & `B4621` stopping/collinear geometry. -/
  | L4
  /-- Law V: Deterministic conic saddle collapse & low-rank LoRA feasibility. -/
  | L5

/-- Explicit five-law instance isolating all five quantitative degradation channels alongside
the active safety-cone Law V parameters (`R`, `L_lip`, `d_0`, `η_crit^{full}`, `η_crit^{(r)}`). -/
structure FiveLawInstance where
  /-- Intrinsic sensing floor `η_0 ≥ 0`. -/
  eta0 : ℝ
  /-- Law I Jacobian-field gauge/window/quantization modulus `ε_{Law I} ≥ 0`. -/
  epsLaw1 : ℝ
  /-- Law I zeroth-order baseline drift `δ_{F_0, Law I} ≥ 0`. -/
  deltaF0Law1 : ℝ
  /-- Law II finite archive bit-capacity deficit `Δ_II ≥ 0` (`nats`). -/
  deltaII : ℝ
  /-- Law III adaptive peeling / loop-TC residual `Δ_III ≥ 0` (`nats`). -/
  deltaIII : ℝ
  /-- Law IV greedy acquisition suboptimality deficit `Δ_IV ≥ 0` (`nats`). -/
  deltaIV : ℝ
  /-- Positive observation Jacobian Lipschitz constant `A_obs > 0`. -/
  aObs : ℝ
  /-- `M-026` failure-tolerance parameter `ζ > 0`. -/
  zetaFail : ℝ
  /-- Law V perturbation ball radius `R > 0`. -/
  rBall : ℝ
  /-- Law V `C^{1,1}` curvature constant `L_lip > 0`. -/
  lLip : ℝ
  /-- Active safety-cone baseline distance `d_0 > 0`. -/
  d0 : ℝ
  /-- Full-rank Stage A spectral cutoff `η_crit^{full} > 0`. -/
  etaCritFull : ℝ
  /-- Low-rank LoRA Stage A Ky Fan cutoff `η_crit^{(r)} ≤ η_crit^{full}`. -/
  etaCritRankR : ℝ
  /-- Nonnegativity of `eta0`. -/
  heta0_nn : 0 ≤ eta0
  /-- Nonnegativity of `epsLaw1`. -/
  heps1_nn : 0 ≤ epsLaw1
  /-- Nonnegativity of `deltaF0Law1`. -/
  hdF0_nn : 0 ≤ deltaF0Law1
  /-- Nonnegativity of `deltaII`. -/
  hdII_nn : 0 ≤ deltaII
  /-- Nonnegativity of `deltaIII`. -/
  hdIII_nn : 0 ≤ deltaIII
  /-- Nonnegativity of `deltaIV`. -/
  hdIV_nn : 0 ≤ deltaIV
  /-- Strict positivity of `aObs`. -/
  haObs_pos : 0 < aObs
  /-- Strict positivity of `zetaFail`. -/
  hzeta_pos : 0 < zetaFail
  /-- Strict positivity of `rBall`. -/
  hrBall_pos : 0 < rBall
  /-- Strict positivity of `lLip`. -/
  hlLip_pos : 0 < lLip
  /-- Strict positivity of `d0`. -/
  hd0_pos : 0 < d0
  /-- Strict positivity of `etaCritFull`. -/
  hetaCritF_pos : 0 < etaCritFull
  /-- Eckart–Young–Mirsky rank cutoff dominance `η_crit^{(r)} ≤ η_crit^{full}`. -/
  hetaCritR_le : etaCritRankR ≤ etaCritFull

/-- Total information deficit `Δ_I = Δ_II + Δ_III + Δ_IV` (`nats`). -/
noncomputable def fiveLawDeltaI (M : FiveLawInstance) : ℝ :=
  M.deltaII + M.deltaIII + M.deltaIV

/-- Full five-law coupled uncertainty radius `η_eff` (`M-026` Pinsker-Markov scaling). -/
noncomputable def fiveLawEtaEff (M : FiveLawInstance) : ℝ :=
  M.eta0 + M.epsLaw1 + M.aObs * Real.sqrt (fiveLawDeltaI M / (2 * M.zetaFail))

/-- Exact zero-slack predicate stating that Law `k` contributes identically zero error/truncation
in instance `M`. -/
def lawZeroSlack (k : LawId) (M : FiveLawInstance) : Prop :=
  match k with
  | .L1 => M.epsLaw1 = 0 ∧ M.deltaF0Law1 = 0
  | .L2 => M.deltaII = 0
  | .L3 => M.deltaIII = 0
  | .L4 => M.deltaIV = 0
  | .L5 => M.etaCritRankR = M.etaCritFull

/-- Predicate that ALL FOUR laws distinct from `omitted` hold with identically zero slack. -/
def otherFourLawsZeroSlack (omitted : LawId) (M : FiveLawInstance) : Prop :=
  ∀ k : LawId, k ≠ omitted → lawZeroSlack k M

/-- True worst-case Law V supporting-face risk under all five laws (evaluated at `η_crit^{(r)}`
when testing Law V low-rank feasibility, and at `η_crit^{full}` for Laws I–IV). -/
noncomputable def fiveLawRiskTrue (omitted : LawId) (M : FiveLawInstance) : ℝ :=
  match omitted with
  | .L5 => dualFaceRisk M.rBall M.lLip M.deltaF0Law1 (fiveLawEtaEff M) M.d0 M.etaCritRankR
  | _ => dualFaceRisk M.rBall M.lLip M.deltaF0Law1 (fiveLawEtaEff M) M.d0 M.etaCritFull

/-- Naive 4-law predicted risk obtained by deleting Law `omitted` from `M`. -/
noncomputable def fiveLawRiskDropped (omitted : LawId) (M : FiveLawInstance) : ℝ :=
  match omitted with
  | .L1 =>
      let etaDrop := M.eta0 + M.aObs * Real.sqrt (fiveLawDeltaI M / (2 * M.zetaFail))
      dualFaceRisk M.rBall M.lLip 0 etaDrop M.d0 M.etaCritFull
  | .L2 =>
      let etaDrop :=
        M.eta0 + M.epsLaw1 + M.aObs * Real.sqrt ((M.deltaIII + M.deltaIV) / (2 * M.zetaFail))
      dualFaceRisk M.rBall M.lLip M.deltaF0Law1 etaDrop M.d0 M.etaCritFull
  | .L3 =>
      let etaDrop :=
        M.eta0 + M.epsLaw1 + M.aObs * Real.sqrt ((M.deltaII + M.deltaIV) / (2 * M.zetaFail))
      dualFaceRisk M.rBall M.lLip M.deltaF0Law1 etaDrop M.d0 M.etaCritFull
  | .L4 =>
      let etaDrop :=
        M.eta0 + M.epsLaw1 + M.aObs * Real.sqrt ((M.deltaII + M.deltaIII) / (2 * M.zetaFail))
      dualFaceRisk M.rBall M.lLip M.deltaF0Law1 etaDrop M.d0 M.etaCritFull
  | .L5 =>
      dualFaceRisk M.rBall M.lLip M.deltaF0Law1 (fiveLawEtaEff M) M.d0 M.etaCritFull

/-- **Theorem 1 (`xt5_pauli_cone_cutoff_brackets`)**:
Exact verified rational brackets for the canonical Pauli active safety cone `T_{K1}`:
- `2 < √73 / 4` (`d_0 = 2.136001...`);
- `157 / 100 < 19 / √146 < 158 / 100` (`η_crit^{rank1} = 1.572451...`);
- `190 / 100 < √(265 / 73) < 191 / 100` (`η_crit^{full} = 1.905292...`);
- Strict two-stage spectral separation `19 / √146 < 165 / 100 < √(265 / 73)`. -/
theorem xt5_pauli_cone_cutoff_brackets :
    ((2 : ℝ) < Real.sqrt 73 / 4) ∧
    ((157 / 100 : ℝ) < 19 / Real.sqrt 146 ∧ 19 / Real.sqrt 146 < (158 / 100 : ℝ)) ∧
    ((190 / 100 : ℝ) < Real.sqrt (265 / 73) ∧ Real.sqrt (265 / 73) < (191 / 100 : ℝ)) ∧
    (19 / Real.sqrt 146 < (165 / 100 : ℝ) ∧ (165 / 100 : ℝ) < Real.sqrt (265 / 73)) := by
  have hd0_sq : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hd0_pos : 0 < Real.sqrt 73 := Real.sqrt_pos.mpr (by norm_num)
  have hd0_gt2 : (2 : ℝ) < Real.sqrt 73 / 4 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    by_contra h
    have hle : Real.sqrt 73 ≤ 8 := by linarith [not_lt.mp h]
    have hsq : Real.sqrt 73 ^ 2 ≤ 8 ^ 2 := by nlinarith
    rw [hd0_sq] at hsq
    norm_num at hsq
  have hs146_pos : 0 < Real.sqrt 146 := Real.sqrt_pos.mpr (by norm_num)
  have hs146_sq : Real.sqrt 146 ^ 2 = 146 := Real.sq_sqrt (by norm_num)
  set etaR1 : ℝ := 19 / Real.sqrt 146
  have hetaR1_pos : 0 < etaR1 := div_pos (by norm_num) hs146_pos
  have hetaR1_sq : etaR1 ^ 2 = 361 / 146 := by
    dsimp only [etaR1]
    rw [div_pow, hs146_sq]
    norm_num
  have hr1_lo : (157 / 100 : ℝ) < etaR1 := by
    by_contra h
    have hle : etaR1 ≤ 157 / 100 := not_lt.mp h
    have hsq : etaR1 ^ 2 ≤ (157 / 100 : ℝ) ^ 2 := by nlinarith
    rw [hetaR1_sq] at hsq
    norm_num at hsq
  have hr1_hi : etaR1 < (158 / 100 : ℝ) := by
    by_contra h
    have hge : (158 / 100 : ℝ) ≤ etaR1 := not_lt.mp h
    have hsq : (158 / 100 : ℝ) ^ 2 ≤ etaR1 ^ 2 := by nlinarith
    rw [hetaR1_sq] at hsq
    norm_num at hsq
  set etaF : ℝ := Real.sqrt (265 / 73)
  have hetaF_pos : 0 < etaF := Real.sqrt_pos.mpr (by norm_num)
  have hetaF_sq : etaF ^ 2 = 265 / 73 := Real.sq_sqrt (by norm_num)
  have hf_lo : (190 / 100 : ℝ) < etaF := by
    by_contra h
    have hle : etaF ≤ 190 / 100 := not_lt.mp h
    have hsq : etaF ^ 2 ≤ (190 / 100 : ℝ) ^ 2 := by nlinarith
    rw [hetaF_sq] at hsq
    norm_num at hsq
  have hf_hi : etaF < (191 / 100 : ℝ) := by
    by_contra h
    have hge : (191 / 100 : ℝ) ≤ etaF := not_lt.mp h
    have hsq : (191 / 100 : ℝ) ^ 2 ≤ etaF ^ 2 := by nlinarith
    rw [hetaF_sq] at hsq
    norm_num at hsq
  exact ⟨hd0_gt2, ⟨hr1_lo, hr1_hi⟩, ⟨hf_lo, hf_hi⟩, ⟨by linarith, by linarith⟩⟩

/-- **Theorem 2 (`xt5_m010_nuclear_rank1_exact_gap`)**:
Exact rational enclosure of the `M-010` 3-level nuclear-vs.-rank-1 LoRA gap `2 - √2`:
`1 / 2 < 2 - √2 < 6 / 10` (`0.585786...`). -/
theorem xt5_m010_nuclear_rank1_exact_gap :
    (1 / 2 : ℝ) < 2 - Real.sqrt 2 ∧ 2 - Real.sqrt 2 < (6 / 10 : ℝ) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (14 / 10 : ℝ) < Real.sqrt 2 := by
    by_contra h
    have hle : Real.sqrt 2 ≤ 14 / 10 := not_lt.mp h
    have hsq : Real.sqrt 2 ^ 2 ≤ (14 / 10 : ℝ) ^ 2 := by nlinarith
    rw [hs2_sq] at hsq
    norm_num at hsq
  have hs2_hi : Real.sqrt 2 < (15 / 10 : ℝ) := by
    by_contra h
    have hge : (15 / 10 : ℝ) ≤ Real.sqrt 2 := not_lt.mp h
    have hsq : (15 / 10 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by nlinarith
    rw [hs2_sq] at hsq
    norm_num at hsq
  exact ⟨by linarith, by linarith⟩

/-! ## Section 2: Five Explicit Zero-Slack Independence Models `M_{-1}..M_{-5}` (`THM-XT5-INDEP`) -/

/-- Model `M_{-1}`: Pure Law I active (`M-027` window tail `1/50` + `U(1)→C_4` Haar `3π²/128` +
0th-order `δ_{F_0} = 1/10`), while Laws II, III, IV, V hold with identically zero slack. -/
noncomputable def modelMinus1 : FiveLawInstance where
  eta0 := 11 / 10
  epsLaw1 := 1 / 50 + (3 * Real.pi ^ 2) / 128
  deltaF0Law1 := 1 / 10
  deltaII := 0
  deltaIII := 0
  deltaIV := 0
  aObs := 1
  zetaFail := 1 / 4
  rBall := 2
  lLip := 1
  d0 := Real.sqrt 73 / 4
  etaCritFull := Real.sqrt (265 / 73)
  etaCritRankR := Real.sqrt (265 / 73)
  heta0_nn := by norm_num
  heps1_nn := by positivity
  hdF0_nn := by norm_num
  hdII_nn := by norm_num
  hdIII_nn := by norm_num
  hdIV_nn := by norm_num
  haObs_pos := by norm_num
  hzeta_pos := by norm_num
  hrBall_pos := by norm_num
  hlLip_pos := by norm_num
  hd0_pos := by
    have h := xt5_pauli_cone_cutoff_brackets.1
    linarith
  hetaCritF_pos := Real.sqrt_pos.mpr (by norm_num)
  hetaCritR_le := le_refl _

/-- Model `M_{-2}`: Pure Law II active (`H = 3 ln 2`, `b = 1 bit ⇒ Δ_II = 2 ln 2 nats`),
while Laws I, III, IV, V hold with identically zero slack. -/
noncomputable def modelMinus2 : FiveLawInstance where
  eta0 := 1 / 4
  epsLaw1 := 0
  deltaF0Law1 := 0
  deltaII := 2 * Real.log 2
  deltaIII := 0
  deltaIV := 0
  aObs := 1
  zetaFail := 1 / 4
  rBall := 2
  lLip := 1
  d0 := Real.sqrt 73 / 4
  etaCritFull := Real.sqrt (265 / 73)
  etaCritRankR := Real.sqrt (265 / 73)
  heta0_nn := by norm_num
  heps1_nn := by norm_num
  hdF0_nn := by norm_num
  hdII_nn := mul_nonneg (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  hdIII_nn := by norm_num
  hdIV_nn := by norm_num
  haObs_pos := by norm_num
  hzeta_pos := by norm_num
  hrBall_pos := by norm_num
  hlLip_pos := by norm_num
  hd0_pos := by
    have h := xt5_pauli_cone_cutoff_brackets.1
    linarith
  hetaCritF_pos := Real.sqrt_pos.mpr (by norm_num)
  hetaCritR_le := le_refl _

/-- Model `M_{-3}`: Pure Law III active (`M-030` XOR `ln 2` + `M-065` Ising `1 - ln 2` = `1 nat`),
while Laws I, II, IV, V hold with identically zero slack. -/
noncomputable def modelMinus3 : FiveLawInstance where
  eta0 := 1 / 2
  epsLaw1 := 0
  deltaF0Law1 := 0
  deltaII := 0
  deltaIII := Real.log 2 + (1 - Real.log 2)
  deltaIV := 0
  aObs := 1
  zetaFail := 1 / 4
  rBall := 2
  lLip := 1
  d0 := Real.sqrt 73 / 4
  etaCritFull := Real.sqrt (265 / 73)
  etaCritRankR := Real.sqrt (265 / 73)
  heta0_nn := by norm_num
  heps1_nn := by norm_num
  hdF0_nn := by norm_num
  hdII_nn := by norm_num
  hdIII_nn := by norm_num
  hdIV_nn := by norm_num
  haObs_pos := by norm_num
  hzeta_pos := by norm_num
  hrBall_pos := by norm_num
  hlLip_pos := by norm_num
  hd0_pos := by
    have h := xt5_pauli_cone_cutoff_brackets.1
    linarith
  hetaCritF_pos := Real.sqrt_pos.mpr (by norm_num)
  hetaCritR_le := le_refl _

/-- Model `M_{-4}`: Pure Law IV active (`B4615` sparse-trigger greedy deficit `Δ_IV = 3 / 2 nats`),
while Laws I, II, III, V hold with identically zero slack. -/
noncomputable def modelMinus4 : FiveLawInstance where
  eta0 := 1 / 4
  epsLaw1 := 0
  deltaF0Law1 := 0
  deltaII := 0
  deltaIII := 0
  deltaIV := 3 / 2
  aObs := 1
  zetaFail := 1 / 4
  rBall := 2
  lLip := 1
  d0 := Real.sqrt 73 / 4
  etaCritFull := Real.sqrt (265 / 73)
  etaCritRankR := Real.sqrt (265 / 73)
  heta0_nn := by norm_num
  heps1_nn := by norm_num
  hdF0_nn := by norm_num
  hdII_nn := by norm_num
  hdIII_nn := by norm_num
  hdIV_nn := by norm_num
  haObs_pos := by norm_num
  hzeta_pos := by norm_num
  hrBall_pos := by norm_num
  hlLip_pos := by norm_num
  hd0_pos := by
    have h := xt5_pauli_cone_cutoff_brackets.1
    linarith
  hetaCritF_pos := Real.sqrt_pos.mpr (by norm_num)
  hetaCritR_le := le_refl _

/-- Model `M_{-5}`: Pure Law V active (`Δ_I = 0`, `ε_{Law I} = 0`, `η_0 = 165 / 100`),
while ALL FOUR Laws I–IV hold with identically zero slack yet rank-1 LoRA is 100% frozen! -/
noncomputable def modelMinus5 : FiveLawInstance where
  eta0 := 165 / 100
  epsLaw1 := 0
  deltaF0Law1 := 0
  deltaII := 0
  deltaIII := 0
  deltaIV := 0
  aObs := 1
  zetaFail := 1 / 4
  rBall := 2
  lLip := 1
  d0 := Real.sqrt 73 / 4
  etaCritFull := Real.sqrt (265 / 73)
  etaCritRankR := 19 / Real.sqrt 146
  heta0_nn := by norm_num
  heps1_nn := by norm_num
  hdF0_nn := by norm_num
  hdII_nn := by norm_num
  hdIII_nn := by norm_num
  hdIV_nn := by norm_num
  haObs_pos := by norm_num
  hzeta_pos := by norm_num
  hrBall_pos := by norm_num
  hlLip_pos := by norm_num
  hd0_pos := by
    have h := xt5_pauli_cone_cutoff_brackets.1
    linarith
  hetaCritF_pos := Real.sqrt_pos.mpr (by norm_num)
  hetaCritR_le := by
    have hb := xt5_pauli_cone_cutoff_brackets.2.2.2
    linarith

private lemma radialConjugate_le_half_sq_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 2) :
    radialConjugate 2 1 s = s ^ 2 / 2 := by
  unfold radialConjugate optRadius
  rw [max_eq_right hs0, div_one, min_eq_right hs1]
  ring

/-- **Theorem 3 (`xt5_indep_model_minus1_law1`)**:
`modelMinus1` satisfies Laws II, III, IV, V with identically zero slack, yet omitting Law I
strictly underestimates worst-case Law V risk. -/
theorem xt5_indep_model_minus1_law1 :
    otherFourLawsZeroSlack .L1 modelMinus1 ∧
    fiveLawRiskDropped .L1 modelMinus1 < fiveLawRiskTrue .L1 modelMinus1 := by
  have hfour : otherFourLawsZeroSlack .L1 modelMinus1 := by
    intro k hk
    cases k with
    | L1 => exact absurd rfl hk
    | L2 => rfl
    | L3 => rfl
    | L4 => rfl
    | L5 => rfl
  have hb := xt5_pauli_cone_cutoff_brackets
  have hd0_gt2 : (2 : ℝ) < modelMinus1.d0 := hb.1
  have hf_lo : (190 / 100 : ℝ) < modelMinus1.etaCritFull := hb.2.2.1.1
  have hf_hi : modelMinus1.etaCritFull < (191 / 100 : ℝ) := hb.2.2.1.2
  have hdi0 : fiveLawDeltaI modelMinus1 = 0 := by
    unfold fiveLawDeltaI modelMinus1
    dsimp only
    norm_num
  have hetaDrop :
      modelMinus1.eta0 + modelMinus1.aObs *
        Real.sqrt (fiveLawDeltaI modelMinus1 / (2 * modelMinus1.zetaFail)) = 11 / 10 := by
    rw [hdi0]
    have h0 : modelMinus1.eta0 = 11 / 10 := rfl
    rw [h0, zero_div, Real.sqrt_zero, mul_zero, add_zero]
  have hetaTrue : fiveLawEtaEff modelMinus1 = 11 / 10 + modelMinus1.epsLaw1 := by
    unfold fiveLawEtaEff
    rw [hdi0]
    have h0 : modelMinus1.eta0 = 11 / 10 := rfl
    rw [h0, zero_div, Real.sqrt_zero, mul_zero, add_zero]
  have hphi_le :
      radialConjugate 2 1 (modelMinus1.etaCritFull - fiveLawEtaEff modelMinus1) ≤
        radialConjugate 2 1 (modelMinus1.etaCritFull - 11 / 10) := by
    apply radialConjugate_mono (by norm_num) (by norm_num)
    rw [hetaTrue]
    linarith [modelMinus1.heps1_nn]
  have hphi_drop_eq :
      radialConjugate 2 1 (modelMinus1.etaCritFull - 11 / 10) =
        (modelMinus1.etaCritFull - 11 / 10) ^ 2 / 2 :=
    radialConjugate_le_half_sq_unit (by linarith) (by linarith)
  have hphi_drop_lt : radialConjugate 2 1 (modelMinus1.etaCritFull - 11 / 10) < 1 := by
    rw [hphi_drop_eq]
    nlinarith
  have hdrop_pos :
      0 < modelMinus1.d0 + 0 - radialConjugate 2 1 (modelMinus1.etaCritFull - 11 / 10) := by
    linarith
  have htrue_pos :
      0 < modelMinus1.d0 + modelMinus1.deltaF0Law1 -
        radialConjugate 2 1 (modelMinus1.etaCritFull - fiveLawEtaEff modelMinus1) := by
    have hdF : modelMinus1.deltaF0Law1 = 1 / 10 := rfl
    linarith
  have hlt : fiveLawRiskDropped .L1 modelMinus1 < fiveLawRiskTrue .L1 modelMinus1 := by
    unfold fiveLawRiskDropped fiveLawRiskTrue
    dsimp only
    rw [hetaDrop]
    unfold dualFaceRisk
    change max 0 (modelMinus1.d0 + 0 - radialConjugate 2 1 (modelMinus1.etaCritFull - 11 / 10)) <
      max 0 (modelMinus1.d0 + modelMinus1.deltaF0Law1 -
        radialConjugate 2 1 (modelMinus1.etaCritFull - fiveLawEtaEff modelMinus1))
    rw [max_eq_right hdrop_pos.le, max_eq_right htrue_pos.le]
    have hdF : modelMinus1.deltaF0Law1 = 1 / 10 := rfl
    linarith
  exact ⟨hfour, hlt⟩

/-- **Theorem 4 (`xt5_indep_model_minus2_law2`)**:
`modelMinus2` satisfies Laws I, III, IV, V with identically zero slack, yet pure Law II archive
deficit `2 ln 2 nats` freezes the true system at `d_0` while 4-Law prediction falsely unlocks! -/
theorem xt5_indep_model_minus2_law2 :
    otherFourLawsZeroSlack .L2 modelMinus2 ∧
    fiveLawRiskDropped .L2 modelMinus2 < fiveLawRiskTrue .L2 modelMinus2 ∧
    fiveLawRiskTrue .L2 modelMinus2 = modelMinus2.d0 := by
  have hfour : otherFourLawsZeroSlack .L2 modelMinus2 := by
    intro k hk
    cases k with
    | L1 => exact ⟨rfl, rfl⟩
    | L2 => exact absurd rfl hk
    | L3 => rfl
    | L4 => rfl
    | L5 => rfl
  have hb := xt5_pauli_cone_cutoff_brackets
  have hln := log_two_tight_rational_bracket.1
  have hsqrt_gt : (166 / 100 : ℝ) < Real.sqrt (4 * Real.log 2) := by
    by_contra h
    have hle : Real.sqrt (4 * Real.log 2) ≤ 166 / 100 := not_lt.mp h
    have hnn : 0 ≤ Real.sqrt (4 * Real.log 2) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (4 * Real.log 2) ^ 2 ≤ (166 / 100 : ℝ) ^ 2 := by nlinarith
    have h4ln_nn : 0 ≤ 4 * Real.log 2 := by linarith
    rw [Real.sq_sqrt h4ln_nn] at hsq
    norm_num at hsq
    linarith
  have hetaTrue_eq : fiveLawEtaEff modelMinus2 = 1 / 4 + Real.sqrt (4 * Real.log 2) := by
    unfold fiveLawEtaEff fiveLawDeltaI modelMinus2
    dsimp only
    have harg : (2 * Real.log 2 + 0 + 0) / (2 * (1 / 4 : ℝ)) = 4 * Real.log 2 := by ring
    rw [harg]
    ring
  have htrue_ge : modelMinus2.etaCritFull ≤ fiveLawEtaEff modelMinus2 := by
    rw [hetaTrue_eq]
    have hf_hi : modelMinus2.etaCritFull < 191 / 100 := hb.2.2.1.2
    linarith
  have htrue_eq : fiveLawRiskTrue .L2 modelMinus2 = modelMinus2.d0 := by
    unfold fiveLawRiskTrue dualFaceRisk
    dsimp only
    rw [radialConjugate_eq_zero_of_nonpos modelMinus2.hrBall_pos.le (by linarith)]
    have hdF0 : modelMinus2.deltaF0Law1 = 0 := rfl
    rw [hdF0, add_zero, sub_zero, max_eq_right modelMinus2.hd0_pos.le]
  have hetaDrop_eq :
      modelMinus2.eta0 + modelMinus2.epsLaw1 +
        modelMinus2.aObs * Real.sqrt ((modelMinus2.deltaIII + modelMinus2.deltaIV) /
          (2 * modelMinus2.zetaFail)) = 1 / 4 := by
    have h0 : modelMinus2.eta0 = 1 / 4 := rfl
    have h1 : modelMinus2.epsLaw1 = 0 := rfl
    have h3 : modelMinus2.deltaIII = 0 := rfl
    have h4 : modelMinus2.deltaIV = 0 := rfl
    rw [h0, h1, h3, h4, add_zero, add_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero]
  have hphi_pos : 0 < radialConjugate modelMinus2.rBall modelMinus2.lLip
      (modelMinus2.etaCritFull - 1 / 4) := by
    have hf_lo : (190 / 100 : ℝ) < modelMinus2.etaCritFull := hb.2.2.1.1
    exact radialConjugate_pos_of_pos modelMinus2.hrBall_pos modelMinus2.hlLip_pos (by linarith)
  have hdrop_lt : fiveLawRiskDropped .L2 modelMinus2 < modelMinus2.d0 := by
    unfold fiveLawRiskDropped
    dsimp only
    rw [hetaDrop_eq]
    unfold dualFaceRisk
    have hdF0 : modelMinus2.deltaF0Law1 = 0 := rfl
    rw [hdF0, add_zero]
    exact max_lt modelMinus2.hd0_pos (by linarith)
  exact ⟨hfour, by linarith, htrue_eq⟩

/-- **Theorem 5 (`xt5_indep_model_minus3_law3`)**:
`modelMinus3` satisfies Laws I, II, IV, V with identically zero slack, yet pure Law III
`M-030 + M-065` synergy (`ln 2 + (1 - ln 2) = 1 nat`) freezes the true system at `d_0` while
4-Law prediction falsely unlocks! -/
theorem xt5_indep_model_minus3_law3 :
    otherFourLawsZeroSlack .L3 modelMinus3 ∧
    fiveLawRiskDropped .L3 modelMinus3 < fiveLawRiskTrue .L3 modelMinus3 ∧
    fiveLawRiskTrue .L3 modelMinus3 = modelMinus3.d0 := by
  have hfour : otherFourLawsZeroSlack .L3 modelMinus3 := by
    intro k hk
    cases k with
    | L1 => exact ⟨rfl, rfl⟩
    | L2 => rfl
    | L3 => exact absurd rfl hk
    | L4 => rfl
    | L5 => rfl
  have hb := xt5_pauli_cone_cutoff_brackets
  have hs2_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
    by_contra h
    have hle : Real.sqrt 2 ≤ 141 / 100 := not_lt.mp h
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hsq : Real.sqrt 2 ^ 2 ≤ (141 / 100 : ℝ) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  have hetaTrue_eq : fiveLawEtaEff modelMinus3 = 1 / 2 + Real.sqrt 2 := by
    unfold fiveLawEtaEff fiveLawDeltaI modelMinus3
    dsimp only
    have harg : (0 + (Real.log 2 + (1 - Real.log 2)) + 0) / (2 * (1 / 4 : ℝ)) = 2 := by ring
    rw [harg]
    ring
  have htrue_ge : modelMinus3.etaCritFull ≤ fiveLawEtaEff modelMinus3 := by
    rw [hetaTrue_eq]
    have hf_hi : modelMinus3.etaCritFull < 191 / 100 := hb.2.2.1.2
    linarith
  have htrue_eq : fiveLawRiskTrue .L3 modelMinus3 = modelMinus3.d0 := by
    unfold fiveLawRiskTrue dualFaceRisk
    dsimp only
    rw [radialConjugate_eq_zero_of_nonpos modelMinus3.hrBall_pos.le (by linarith)]
    have hdF0 : modelMinus3.deltaF0Law1 = 0 := rfl
    rw [hdF0, add_zero, sub_zero, max_eq_right modelMinus3.hd0_pos.le]
  have hetaDrop_eq :
      modelMinus3.eta0 + modelMinus3.epsLaw1 +
        modelMinus3.aObs * Real.sqrt ((modelMinus3.deltaII + modelMinus3.deltaIV) /
          (2 * modelMinus3.zetaFail)) = 1 / 2 := by
    have h0 : modelMinus3.eta0 = 1 / 2 := rfl
    have h1 : modelMinus3.epsLaw1 = 0 := rfl
    have h2 : modelMinus3.deltaII = 0 := rfl
    have h4 : modelMinus3.deltaIV = 0 := rfl
    rw [h0, h1, h2, h4, add_zero, add_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero]
  have hphi_pos : 0 < radialConjugate modelMinus3.rBall modelMinus3.lLip
      (modelMinus3.etaCritFull - 1 / 2) := by
    have hf_lo : (190 / 100 : ℝ) < modelMinus3.etaCritFull := hb.2.2.1.1
    exact radialConjugate_pos_of_pos modelMinus3.hrBall_pos modelMinus3.hlLip_pos (by linarith)
  have hdrop_lt : fiveLawRiskDropped .L3 modelMinus3 < modelMinus3.d0 := by
    unfold fiveLawRiskDropped
    dsimp only
    rw [hetaDrop_eq]
    unfold dualFaceRisk
    have hdF0 : modelMinus3.deltaF0Law1 = 0 := rfl
    rw [hdF0, add_zero]
    exact max_lt modelMinus3.hd0_pos (by linarith)
  exact ⟨hfour, by linarith, htrue_eq⟩

/-- **Theorem 6 (`xt5_indep_model_minus4_law4`)**:
`modelMinus4` satisfies Laws I, II, III, V with identically zero slack, yet pure Law IV greedy
deficit (`3 / 2 nats`) freezes the true system at `d_0` while 4-Law prediction falsely unlocks! -/
theorem xt5_indep_model_minus4_law4 :
    otherFourLawsZeroSlack .L4 modelMinus4 ∧
    fiveLawRiskDropped .L4 modelMinus4 < fiveLawRiskTrue .L4 modelMinus4 ∧
    fiveLawRiskTrue .L4 modelMinus4 = modelMinus4.d0 := by
  have hfour : otherFourLawsZeroSlack .L4 modelMinus4 := by
    intro k hk
    cases k with
    | L1 => exact ⟨rfl, rfl⟩
    | L2 => rfl
    | L3 => rfl
    | L4 => exact absurd rfl hk
    | L5 => rfl
  have hb := xt5_pauli_cone_cutoff_brackets
  have hs3_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by
    by_contra h
    have hle : Real.sqrt 3 ≤ 173 / 100 := not_lt.mp h
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
    have hsq : Real.sqrt 3 ^ 2 ≤ (173 / 100 : ℝ) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    norm_num at hsq
  have hetaTrue_eq : fiveLawEtaEff modelMinus4 = 1 / 4 + Real.sqrt 3 := by
    unfold fiveLawEtaEff fiveLawDeltaI modelMinus4
    dsimp only
    have harg : (0 + 0 + (3 / 2 : ℝ)) / (2 * (1 / 4 : ℝ)) = 3 := by ring
    rw [harg]
    ring
  have htrue_ge : modelMinus4.etaCritFull ≤ fiveLawEtaEff modelMinus4 := by
    rw [hetaTrue_eq]
    have hf_hi : modelMinus4.etaCritFull < 191 / 100 := hb.2.2.1.2
    linarith
  have htrue_eq : fiveLawRiskTrue .L4 modelMinus4 = modelMinus4.d0 := by
    unfold fiveLawRiskTrue dualFaceRisk
    dsimp only
    rw [radialConjugate_eq_zero_of_nonpos modelMinus4.hrBall_pos.le (by linarith)]
    have hdF0 : modelMinus4.deltaF0Law1 = 0 := rfl
    rw [hdF0, add_zero, sub_zero, max_eq_right modelMinus4.hd0_pos.le]
  have hetaDrop_eq :
      modelMinus4.eta0 + modelMinus4.epsLaw1 +
        modelMinus4.aObs * Real.sqrt ((modelMinus4.deltaII + modelMinus4.deltaIII) /
          (2 * modelMinus4.zetaFail)) = 1 / 4 := by
    have h0 : modelMinus4.eta0 = 1 / 4 := rfl
    have h1 : modelMinus4.epsLaw1 = 0 := rfl
    have h2 : modelMinus4.deltaII = 0 := rfl
    have h3 : modelMinus4.deltaIII = 0 := rfl
    rw [h0, h1, h2, h3, add_zero, add_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero]
  have hphi_pos : 0 < radialConjugate modelMinus4.rBall modelMinus4.lLip
      (modelMinus4.etaCritFull - 1 / 4) := by
    have hf_lo : (190 / 100 : ℝ) < modelMinus4.etaCritFull := hb.2.2.1.1
    exact radialConjugate_pos_of_pos modelMinus4.hrBall_pos modelMinus4.hlLip_pos (by linarith)
  have hdrop_lt : fiveLawRiskDropped .L4 modelMinus4 < modelMinus4.d0 := by
    unfold fiveLawRiskDropped
    dsimp only
    rw [hetaDrop_eq]
    unfold dualFaceRisk
    have hdF0 : modelMinus4.deltaF0Law1 = 0 := rfl
    rw [hdF0, add_zero]
    exact max_lt modelMinus4.hd0_pos (by linarith)
  exact ⟨hfour, by linarith, htrue_eq⟩

/-- **Theorem 7 (`xt5_indep_model_minus5_law5`)**:
`modelMinus5` satisfies ALL FOUR Laws I–IV with identically zero slack (`Δ_I = 0`, `ε_{Law I} = 0`),
yet Law V low-rank spectral cutoff freezes rank-1 LoRA at `d_0` while full-rank strictly unlocks! -/
theorem xt5_indep_model_minus5_law5 :
    otherFourLawsZeroSlack .L5 modelMinus5 ∧
    fiveLawDeltaI modelMinus5 = 0 ∧
    fiveLawRiskDropped .L5 modelMinus5 < fiveLawRiskTrue .L5 modelMinus5 ∧
    fiveLawRiskTrue .L5 modelMinus5 = modelMinus5.d0 := by
  have hfour : otherFourLawsZeroSlack .L5 modelMinus5 := by
    intro k hk
    cases k with
    | L1 => exact ⟨rfl, rfl⟩
    | L2 => rfl
    | L3 => rfl
    | L4 => rfl
    | L5 => exact absurd rfl hk
  have hdi0 : fiveLawDeltaI modelMinus5 = 0 := by
    unfold fiveLawDeltaI modelMinus5
    dsimp only
    norm_num
  have heta_eq : fiveLawEtaEff modelMinus5 = 165 / 100 := by
    unfold fiveLawEtaEff
    rw [hdi0]
    have h0 : modelMinus5.eta0 = 165 / 100 := rfl
    have h1 : modelMinus5.epsLaw1 = 0 := rfl
    rw [h0, h1, zero_div, Real.sqrt_zero, mul_zero, add_zero, add_zero]
  have hsep := xt5_pauli_cone_cutoff_brackets.2.2.2
  have hr1_le : modelMinus5.etaCritRankR ≤ fiveLawEtaEff modelMinus5 := by
    rw [heta_eq]
    exact hsep.1.le
  have htrue_eq : fiveLawRiskTrue .L5 modelMinus5 = modelMinus5.d0 := by
    unfold fiveLawRiskTrue dualFaceRisk
    rw [radialConjugate_eq_zero_of_nonpos modelMinus5.hrBall_pos.le (by linarith)]
    have hdF0 : modelMinus5.deltaF0Law1 = 0 := rfl
    rw [hdF0, add_zero, sub_zero, max_eq_right modelMinus5.hd0_pos.le]
  have hphi_pos : 0 < radialConjugate modelMinus5.rBall modelMinus5.lLip
      (modelMinus5.etaCritFull - fiveLawEtaEff modelMinus5) := by
    rw [heta_eq]
    have hfull : modelMinus5.etaCritFull = Real.sqrt (265 / 73) := rfl
    exact radialConjugate_pos_of_pos modelMinus5.hrBall_pos modelMinus5.hlLip_pos
      (by linarith [hsep.2, hfull])
  have hdrop_lt : fiveLawRiskDropped .L5 modelMinus5 < modelMinus5.d0 := by
    unfold fiveLawRiskDropped dualFaceRisk
    have hdF0 : modelMinus5.deltaF0Law1 = 0 := rfl
    rw [hdF0, add_zero]
    exact max_lt modelMinus5.hd0_pos (by linarith)
  exact ⟨hfour, hdi0, by linarith, htrue_eq⟩

/-- **Theorem 8 (`thm_xt5_five_law_full_logical_independence`)**:
Master Model-Theoretic Logical Independence Theorem (`THM-XT5-INDEP`):
For EVERY `omitted : LawId`, there exists an explicit finite model `M : FiveLawInstance`
satisfying ALL FOUR other laws with identically zero slack while strictly breaking any 4-Law
risk bound omitting `omitted`. Hence NO 4-Law subset logically implies the 5th Law! -/
theorem thm_xt5_five_law_full_logical_independence :
    ∀ omitted : LawId, ∃ M : FiveLawInstance,
      otherFourLawsZeroSlack omitted M ∧
      fiveLawRiskDropped omitted M < fiveLawRiskTrue omitted M := by
  intro omitted
  cases omitted with
  | L1 => exact ⟨modelMinus1, xt5_indep_model_minus1_law1⟩
  | L2 =>
      have h := xt5_indep_model_minus2_law2
      exact ⟨modelMinus2, h.1, h.2.1⟩
  | L3 =>
      have h := xt5_indep_model_minus3_law3
      exact ⟨modelMinus3, h.1, h.2.1⟩
  | L4 =>
      have h := xt5_indep_model_minus4_law4
      exact ⟨modelMinus4, h.1, h.2.1⟩
  | L5 =>
      have h := xt5_indep_model_minus5_law5
      exact ⟨modelMinus5, h.1, h.2.2.1⟩

/-! ## Section 3: `5×5` Directed Cross-Law Cascade Graph & Complete Strong Connectivity -/

/-- Exact certified quantitative cascade margin `cascadeMargin i j` for each ordered off-diagonal
pair `(i, j)` (`i ≠ j`), mirroring the 20 off-diagonal cells of `gut10_w5_cert.json`. -/
noncomputable def cascadeMargin (i j : LawId) : ℝ :=
  match i, j with
  | .L1, .L2 => Real.log (11 / 5)
  | .L1, .L3 => (9 / 16 : ℝ) * Real.log (9 / 8) + (7 / 16 : ℝ) * Real.log (7 / 8)
  | .L1, .L4 => 99 / 100
  | .L1, .L5 => Real.log 8
  | .L2, .L1 => 3 * (1 - Real.log 2)
  | .L2, .L3 => Real.log 2
  | .L2, .L4 => lMaxUnlock (42 / 100) - lMaxUnlock (20 / 100)
  | .L2, .L5 => (1 / 2 : ℝ) * Real.log (55 / 23)
  | .L3, .L1 => 1 / 10202
  | .L3, .L2 => Real.log (4 / 3)
  | .L3, .L4 =>
      (7 / 48 : ℝ) -
        ((1 / 8 : ℝ) + ((892467660708780479435734963 : ℝ) / 14564731518965627337940263480) / 3)
  | .L3, .L5 => 1 - 2 * Real.sqrt ((1 / 2000 : ℝ) * Real.log 2 / 2)
  | .L4, .L1 => (37 / 16 : ℝ) - 1
  | .L4, .L2 => deltaBLinkB4615 3 (6 / 5) 0
  | .L4, .L3 => 1476218 / 10 ^ 8
  | .L4, .L5 => (2 / 3 : ℝ) * rowRatioNu 10 - 1 / 2
  | .L5, .L1 => 11 / 3600 + 81 / 800
  | .L5, .L2 => ((1 / 2 : ℝ) * ((137 / 41 : ℝ) - (159 / 100 : ℝ) ^ 2)) / (3 * Real.log 2)
  | .L5, .L3 =>
      (1 / 2 : ℝ) * ((Real.sqrt (265 / 73) - 1 / 4) ^ 2 - (19 / Real.sqrt 146 - 1 / 4) ^ 2)
  | .L5, .L4 =>
      lMaxUnlock
        (nuMaxUnlock ((1 / 2 : ℝ) * (Real.sqrt (265 / 73) - 1 / 4) ^ 2) (1 / 5) 0 (12 / 5)) -
      lMaxUnlock
        (nuMaxUnlock ((1 / 2 : ℝ) * (19 / Real.sqrt 146 - 1 / 4) ^ 2) (1 / 5) 0 (12 / 5))
  | _, _ => 0

/-- Directed cascade edge `i → j` holds whenever `cascadeMargin i j > 0`. -/
def cascadeEdge (i j : LawId) : Prop :=
  0 < cascadeMargin i j

/-- **Theorem 9 (`xt5_cascade_row1_all_positive`)**:
Row I directed cascade positivity (`M-058` `ln(11/5)`, `M-034` shared-phase `δ_0 > 0`,
`M-059A` `99/100`, `M-047` `ln 8 > 2`). -/
theorem xt5_cascade_row1_all_positive :
    cascadeEdge .L1 .L2 ∧ cascadeEdge .L1 .L3 ∧
    cascadeEdge .L1 .L4 ∧ cascadeEdge .L1 .L5 ∧
    (2 : ℝ) < cascadeMargin .L1 .L5 := by
  have h12 : 0 < Real.log (11 / 5) := Real.log_pos (by norm_num)
  have h13 : 0 < (9 / 16 : ℝ) * Real.log (9 / 8) + (7 / 16 : ℝ) * Real.log (7 / 8) := by
    have hpow :
        Real.log ((9 / 8 : ℝ) ^ 9 * (7 / 8 : ℝ) ^ 7) =
          9 * Real.log (9 / 8) + 7 * Real.log (7 / 8) := by
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    have hgt1 : (1 : ℝ) < (9 / 8 : ℝ) ^ 9 * (7 / 8 : ℝ) ^ 7 := by norm_num
    have hlog_pos : 0 < 9 * Real.log (9 / 8) + 7 * Real.log (7 / 8) := by
      rw [← hpow]
      exact Real.log_pos hgt1
    linarith
  have h14 : (0 : ℝ) < 99 / 100 := by norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have hln := log_two_tight_rational_bracket.1
  have h15_gt2 : (2 : ℝ) < Real.log 8 := by
    rw [hlog8]
    linarith
  have h15 : (0 : ℝ) < Real.log 8 := by linarith
  exact ⟨h12, h13, h14, h15, h15_gt2⟩

/-- **Theorem 10 (`xt5_cascade_row2_all_positive`)**:
Row II directed cascade positivity (`M-024` `3(1 - ln 2) > 9/10`, `Z_4` wall `ln 2 > 70/101`,
archive eviction `L_max` drop `> 9/10`, `M-060B` `(1/2) ln(55/23) > 0`). -/
theorem xt5_cascade_row2_all_positive :
    cascadeEdge .L2 .L1 ∧ cascadeEdge .L2 .L3 ∧
    cascadeEdge .L2 .L4 ∧ cascadeEdge .L2 .L5 ∧
    (9 / 10 : ℝ) < cascadeMargin .L2 .L1 := by
  have hln := log_two_tight_rational_bracket
  have h21_gt : (9 / 10 : ℝ) < 3 * (1 - Real.log 2) := by linarith [hln.2]
  have h21 : (0 : ℝ) < 3 * (1 - Real.log 2) := by linarith
  have h23 : 0 < Real.log 2 := lt_trans (by norm_num) hln.1
  have h24 : 0 < lMaxUnlock (42 / 100) - lMaxUnlock (20 / 100) := by
    unfold lMaxUnlock
    norm_num
  have h25 : 0 < (1 / 2 : ℝ) * Real.log (55 / 23) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨h21, h23, h24, h25, h21_gt⟩

/-- **Theorem 11 (`xt5_cascade_row3_all_positive`)**:
Row III directed cascade positivity (`M-057` `1/10202 > 0`, `M-050` `ln(4/3) > 0`,
`M-055` `B4582` exact gap `> 4/10000`, `M-026` rare-branch drift margin `> 9/10`). -/
theorem xt5_cascade_row3_all_positive :
    cascadeEdge .L3 .L1 ∧ cascadeEdge .L3 .L2 ∧
    cascadeEdge .L3 .L4 ∧ cascadeEdge .L3 .L5 ∧
    (4 / 10000 : ℝ) < cascadeMargin .L3 .L4 := by
  have h31 : (0 : ℝ) < 1 / 10202 := by norm_num
  have h32 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have h34_gt : (4 / 10000 : ℝ) < cascadeMargin .L3 .L4 := by
    unfold cascadeMargin
    dsimp only
    norm_num
  have h34 : cascadeEdge .L3 .L4 := lt_trans (by norm_num) h34_gt
  have hln_hi := log_two_tight_rational_bracket.2
  have h35 : 0 < 1 - 2 * Real.sqrt ((1 / 2000 : ℝ) * Real.log 2 / 2) := by
    have harg_lt : (1 / 2000 : ℝ) * Real.log 2 / 2 < 1 / 400 := by linarith
    have hsq_lt : Real.sqrt ((1 / 2000 : ℝ) * Real.log 2 / 2) < 1 / 20 := by
      have hsq2 : Real.sqrt (1 / 400 : ℝ) = 1 / 20 := by
        have h400 : (1 / 400 : ℝ) = (1 / 20 : ℝ) ^ 2 := by norm_num
        rw [h400, Real.sqrt_sq (by norm_num)]
      rw [← hsq2]
      exact Real.sqrt_lt_sqrt (by linarith [log_two_tight_rational_bracket.1]) harg_lt
    linarith
  exact ⟨h31, h32, h34, h35, h34_gt⟩

/-- **Theorem 12 (`xt5_cascade_row4_all_positive`)**:
Row IV directed cascade positivity (`B4615 L=3` `37/16 - 1 > 1`, `0.5771 bits` surcharge
`> 5770/10000`, `M-041` `+1.476218%`, `L=10 > 7` exact `1/22 > 0`). -/
theorem xt5_cascade_row4_all_positive :
    cascadeEdge .L4 .L1 ∧ cascadeEdge .L4 .L2 ∧
    cascadeEdge .L4 .L3 ∧ cascadeEdge .L4 .L5 ∧
    (5770 / 10000 : ℝ) < cascadeMargin .L4 .L2 := by
  have h41 : (0 : ℝ) < (37 / 16 : ℝ) - 1 := by norm_num
  have h42_gt : (5770 / 10000 : ℝ) < deltaBLinkB4615 3 (6 / 5) 0 :=
    cor_xt4_coop_unlock_b4621_sharp_05771_bounds.2.1.1
  have h42 : (0 : ℝ) < deltaBLinkB4615 3 (6 / 5) 0 := lt_trans (by norm_num) h42_gt
  have h43 : (0 : ℝ) < 1476218 / 10 ^ 8 := by norm_num
  have h45 : 0 < (2 / 3 : ℝ) * rowRatioNu 10 - 1 / 2 := by
    unfold rowRatioNu
    norm_num
  exact ⟨h41, h42, h43, h45, h42_gt⟩

/-- **Theorem 13 (`xt5_cascade_row5_all_positive`)**:
Row V directed cascade positivity (`M-043+M-061` `11/3600 + 81/800 > 1/10`, Rank-1 cooperative
bit-rate tax `> 0`, Rank-1 peeling unlocking tax `> 0`, Rank-1 `L_max` tightening `> 3`). -/
theorem xt5_cascade_row5_all_positive :
    cascadeEdge .L5 .L1 ∧ cascadeEdge .L5 .L2 ∧
    cascadeEdge .L5 .L3 ∧ cascadeEdge .L5 .L4 ∧
    (3 : ℝ) < cascadeMargin .L5 .L4 := by
  have h51 : (0 : ℝ) < 11 / 3600 + 81 / 800 := by norm_num
  have hln_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_tight_rational_bracket.1
  have h52 : 0 < ((1 / 2 : ℝ) * ((137 / 41 : ℝ) - (159 / 100 : ℝ) ^ 2)) / (3 * Real.log 2) :=
    div_pos (by norm_num) (by linarith)
  have hb := xt5_pauli_cone_cutoff_brackets
  have h53 :
      0 < (1 / 2 : ℝ) *
        ((Real.sqrt (265 / 73) - 1 / 4) ^ 2 - (19 / Real.sqrt 146 - 1 / 4) ^ 2) := by
    have hlo : (190 / 100 : ℝ) < Real.sqrt (265 / 73) := hb.2.2.1.1
    have hhi : 19 / Real.sqrt 146 < (158 / 100 : ℝ) := hb.2.1.2
    have hpos_r1 : (157 / 100 : ℝ) < 19 / Real.sqrt 146 := hb.2.1.1
    nlinarith
  have hsep := cor_xt3_unlock_b4621_canonical_witness_separation
  dsimp only at hsep
  have h54_gt3 : (3 : ℝ) < cascadeMargin .L5 .L4 := by
    unfold cascadeMargin
    dsimp only
    linarith [hsep.2.1, hsep.2.2.1]
  have h54 : cascadeEdge .L5 .L4 := lt_trans (by norm_num) h54_gt3
  exact ⟨h51, h52, h53, h54, h54_gt3⟩

/-- **Theorem 14 (`xt5_cascade_edge_propagates_to_risk`)**:
Any strictly positive directed cascade margin `m = cascadeMargin i j > 0` entering `etaEff`
strictly increases `etaEff` and, whenever `eta_naive < eta_crit ≤ eta_true`, triggers
catastrophic false unlocking (`dualFaceRisk_naive < d_0 + δ_{F_0} = dualFaceRisk_true`). -/
theorem xt5_cascade_edge_propagates_to_risk {i j : LawId}
    {etaBase aObs zeta dBase rBall lLip d0 dF0 etaCrit : ℝ}
    (hedge : cascadeEdge i j)
    (ha : 0 < aObs) (hz : 0 < zeta) (hdBase : 0 ≤ dBase)
    (hr : 0 < rBall) (hLip : 0 < lLip) (hd0 : 0 < d0) (hdF0 : 0 ≤ dF0)
    (hnaive_lt : etaBase + aObs * Real.sqrt (dBase / (2 * zeta)) < etaCrit)
    (htrue_ge : etaCrit ≤ etaBase + aObs * Real.sqrt ((dBase + cascadeMargin i j) / (2 * zeta))) :
    let etaNaive := etaBase + aObs * Real.sqrt (dBase / (2 * zeta))
    let etaTrue := etaBase + aObs * Real.sqrt ((dBase + cascadeMargin i j) / (2 * zeta))
    etaNaive < etaTrue ∧
    dualFaceRisk rBall lLip dF0 etaNaive d0 etaCrit <
      dualFaceRisk rBall lLip dF0 etaTrue d0 etaCrit ∧
    dualFaceRisk rBall lLip dF0 etaTrue d0 etaCrit = d0 + dF0 := by
  intro etaNaive etaTrue
  have hnaive_lt' : etaNaive < etaCrit := hnaive_lt
  have htrue_ge' : etaCrit ≤ etaTrue := htrue_ge
  have hpos : 0 < cascadeMargin i j := hedge
  have h2z : 0 < 2 * zeta := by linarith
  have hdiv : dBase / (2 * zeta) < (dBase + cascadeMargin i j) / (2 * zeta) :=
    div_lt_div_of_pos_right (by linarith [hpos]) h2z
  have hsq := Real.sqrt_lt_sqrt (div_nonneg hdBase h2z.le) hdiv
  have heta_lt : etaNaive < etaTrue := by
    dsimp only [etaNaive, etaTrue]
    have hm := mul_lt_mul_of_pos_left hsq ha
    linarith
  have htrue_eq : dualFaceRisk rBall lLip dF0 etaTrue d0 etaCrit = d0 + dF0 := by
    unfold dualFaceRisk
    rw [radialConjugate_eq_zero_of_nonpos hr.le (by linarith [htrue_ge'])]
    rw [max_eq_right (by linarith)]
    ring
  have hphi_pos : 0 < radialConjugate rBall lLip (etaCrit - etaNaive) :=
    radialConjugate_pos_of_pos hr hLip (sub_pos.mpr hnaive_lt')
  have hnaive_risk : dualFaceRisk rBall lLip dF0 etaNaive d0 etaCrit < d0 + dF0 := by
    unfold dualFaceRisk
    exact max_lt (by linarith) (by linarith)
  exact ⟨heta_lt, by linarith, htrue_eq⟩

/-- **Theorem 15 (`xt5_directed_cascade_graph_strongly_connected`)**:
Complete Strong Connectivity of the `5×5` Directed Cascade Graph (Diameter = 1):
For EVERY ordered pair `i ≠ j` in `{L1, L2, L3, L4, L5}`, the directed cascade edge
`cascadeEdge i j` (`0 < cascadeMargin i j`) holds unconditionally! -/
theorem xt5_directed_cascade_graph_strongly_connected :
    ∀ i j : LawId, i ≠ j → cascadeEdge i j := by
  intro i j hne
  have r1 := xt5_cascade_row1_all_positive
  have r2 := xt5_cascade_row2_all_positive
  have r3 := xt5_cascade_row3_all_positive
  have r4 := xt5_cascade_row4_all_positive
  have r5 := xt5_cascade_row5_all_positive
  cases i <;> cases j
  · exact absurd rfl hne
  · exact r1.1
  · exact r1.2.1
  · exact r1.2.2.1
  · exact r1.2.2.2.1
  · exact r2.1
  · exact absurd rfl hne
  · exact r2.2.1
  · exact r2.2.2.1
  · exact r2.2.2.2.1
  · exact r3.1
  · exact r3.2.1
  · exact absurd rfl hne
  · exact r3.2.2.1
  · exact r3.2.2.2.1
  · exact r4.1
  · exact r4.2.1
  · exact r4.2.2.1
  · exact absurd rfl hne
  · exact r4.2.2.2.1
  · exact r5.1
  · exact r5.2.1
  · exact r5.2.2.1
  · exact r5.2.2.2.1
  · exact absurd rfl hne

/-- **Theorem 16 (`xt5_cascade_hamiltonian_five_cycle`)**:
Explicit Hamiltonian Feedback 5-Cycle `L1 → L2 → L3 → L4 → L5 → L1` across all five laws,
paired with untouched `AxiomSlotTheoryB` preservation (`CONDITIONAL_ON_THEORY_B` intact on
general fixed-budget Slot-B branches). -/
theorem xt5_cascade_hamiltonian_five_cycle (slot : AxiomSlotTheoryB)
    (oOpt gGreedy delta0 : ℝ) (ho : 0 ≤ oOpt) (hd0 : 0 ≤ delta0) :
    (cascadeEdge .L1 .L2 ∧ cascadeEdge .L2 .L3 ∧ cascadeEdge .L3 .L4 ∧
      cascadeEdge .L4 .L5 ∧ cascadeEdge .L5 .L1) ∧
    0 ≤ deltaIVUncond slot oOpt delta0 := by
  have hsc := xt5_directed_cascade_graph_strongly_connected
  have hD3 := theoryB_d3_xt2_deficit_transfer slot oOpt gGreedy delta0 ho hd0
  exact ⟨⟨hsc .L1 .L2 (by intro h; cases h), hsc .L2 .L3 (by intro h; cases h),
    hsc .L3 .L4 (by intro h; cases h), hsc .L4 .L5 (by intro h; cases h),
    hsc .L5 .L1 (by intro h; cases h)⟩, hD3.1.1⟩

end EMFFUnified.FiveLawIndependenceXT5
