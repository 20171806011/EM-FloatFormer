/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.TransferXT2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Theorem XT-3 Dynamic Multi-Step Streaming Five-Law Transfer (`EMFFUnified/StreamingXT3.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 extension of `EMFFUnified.TransferXT2`, aligned 1:1 with
GUT-10 Wave 2 (`modules/GUT_10_W2_theorem_xt3_streaming_dynamic_transfer.md`) and closing the
`CRIT-15-04` Lean parity guards (`M-036`, `M-037A`, active-cone baseline-drift shift):
1. `StreamingStepBudget`: multi-round interactive streaming budget under GUT-01 `DynamicExp`
   (`CE-DYN-1` / `CE-DYN-2`), GUT-03 dynamic archive-forgetting & Bellman duality, GUT-09
   Wave 2 multi-layer Depth-`L` Schur retraction drift, and `M-026` pathwise union allocation.
2. Exact streaming information balance (`xt3_info_conservation_and_t1_degeneration`) and exact
   `√T` pathwise uniform-allocation factor (`xt3_pathwise_uniform_budget_sqrt_factor`).
3. **Exact Necessary & Sufficient Phase-Unlocking Theorem** (`xt3_phase_unlocking_iff`),
   Irreversible Gauge/Drift Lockout (`xt3_irreversible_gauge_drift_lockout`), Law IV Greedy
   Unlocking Tax (`xt3_greedy_unlocking_tax`), and Law V Low-Rank LoRA Unlocking Tax
   (`xt3_lowrank_unlocking_tax`).
4. Unanchored vs. `θ₀`-Anchored domination (`xt3_unanchored_ge_anchored_and_risk_envelope`),
   Multi-Step Drift Catastrophe separation witness (`xt3_drift_catastrophe_witness`), monotone
   multi-round risk envelope (`xt3_multiround_risk_envelope_mono`), and all 3/3 Dynamic-Coupling
   Removal Tests (`xt3_dynamic_removal_tests`).
5. `CRIT-15-04` Lean parity companions (`cor_xt2_cal_m037a_and_m036_guards` and
   `active_safety_cone_baseline_drift_face_identity`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.StreamingXT3

open EMFFUnified.TransferXT2

/-! ## Section 1: Streaming Multi-Round Five-Law Budget & Exact Balance -/

/-- Round-`t` streaming budget coupling Laws I–V, `M-026` pathwise confidence `ζ_t`,
and GUT-09 Wave 2 multi-layer Schur retraction drift (`THM-B09-W2-CURV`). -/
structure StreamingStepBudget where
  /-- Intrinsic sensing uncertainty floor `η_0 ≥ 0`. -/
  eta0 : ℝ
  /-- Round-`t` Law I Jacobian-field gauge/hardware uncertainty `ε_{Law I, Jac}^{(t)} ≥ 0`. -/
  epsLaw1Jac : ℝ
  /-- Round-`t` Law I zeroth-order baseline gauge floor `δ_{F_0, Law I}^{(t)} ≥ 0`. -/
  deltaF0Law1 : ℝ
  /-- Positive Jacobian observation Lipschitz constant `A_obs > 0`. -/
  aObs : ℝ
  /-- Pathwise `M-026` confidence budget `ζ_t ∈ (0, 1]` with `∑ ζ_t ≤ ζ_tot`. -/
  zetaStep : ℝ
  /-- Prior round residual information deficit `Δ_I^{(t-1)} ≥ 0` (`nats`). -/
  deltaIPrev : ℝ
  /-- Signed Law II archive eviction / refinement term `Δ_evict^{(t)}` (`nats`). -/
  deltaEvict : ℝ
  /-- Nonnegative new-frame arrival deficit `Δ_arr^{(t)} ≥ 0` (`nats`). -/
  deltaArr : ℝ
  /-- Dynamic Bellman-optimal single-round information gain `O_opt^{(t)} ≥ 0` (`nats`). -/
  oOpt : ℝ
  /-- Law IV greedy suboptimality penalty `Δ_IV^{(t)} ∈ [0, O_opt^{(t)}]` (`nats`). -/
  deltaIV : ℝ
  /-- Global `C^{1,1}` curvature constant `L_lip > 0`. -/
  lLip : ℝ
  /-- Round-`t` trust-ball radius `R_t > 0`. -/
  rBall : ℝ
  /-- Accumulated unanchored edit norm `‖U_{t-1}‖_2 ≥ 0`. -/
  cumUNorm : ℝ
  /-- Accumulated GUT-09 multi-layer Schur retraction Jacobian drift `η_Schur^{(t-1)} ≥ 0`. -/
  etaSchurDrift : ℝ
  /-- Accumulated unanchored baseline output drift `δ_{F_0, drift}^{(t)} ≥ 0`. -/
  cumDeltaF0Drift : ℝ
  /-- Exact Stage A full-rank zero-edit spectral cutoff `‖J^T λ_0‖_2 > 0`. -/
  etaCritExact : ℝ
  /-- Exact Stage A rank-`r` LoRA Ky Fan cutoff `‖mat(J^T λ_0)‖_{(r),2} ∈ [0, ‖J^T λ_0‖_2]`. -/
  etaCritRankR : ℝ
  /-- Baseline distance to safety cone `d_0 = dist_2(F_0, T_K) > 0`. -/
  distZero : ℝ
  /-- Nonnegativity of `eta0`. -/
  heta0_nn : 0 ≤ eta0
  /-- Nonnegativity of `epsLaw1Jac`. -/
  hepsLaw1_nn : 0 ≤ epsLaw1Jac
  /-- Nonnegativity of `deltaF0Law1`. -/
  hdF0Law1_nn : 0 ≤ deltaF0Law1
  /-- Strict positivity of `aObs`. -/
  haObs_pos : 0 < aObs
  /-- Strict positivity of `zetaStep`. -/
  hzeta_pos : 0 < zetaStep
  /-- Upper bound `zetaStep ≤ 1`. -/
  hzeta_le : zetaStep ≤ 1
  /-- Nonnegativity of `deltaIPrev`. -/
  hdeltaIPrev_nn : 0 ≤ deltaIPrev
  /-- Nonnegativity of `deltaArr`. -/
  hdeltaArr_nn : 0 ≤ deltaArr
  /-- Nonnegativity of `oOpt`. -/
  hoOpt_nn : 0 ≤ oOpt
  /-- Nonnegativity of `deltaIV`. -/
  hdeltaIV_nn : 0 ≤ deltaIV
  /-- Greedy deficit cannot exceed optimal gain: `deltaIV ≤ oOpt`. -/
  hdeltaIV_le : deltaIV ≤ oOpt
  /-- Nonnegativity of post-zoom residual deficit `Δ_I^{(t)} ≥ 0`. -/
  hdeltaINext_nn : 0 ≤ deltaIPrev + deltaEvict + deltaArr - (oOpt - deltaIV)
  /-- Strict positivity of `lLip`. -/
  hlLip_pos : 0 < lLip
  /-- Strict positivity of `rBall`. -/
  hrBall_pos : 0 < rBall
  /-- Nonnegativity of `cumUNorm`. -/
  hcumU_nn : 0 ≤ cumUNorm
  /-- Nonnegativity of `etaSchurDrift`. -/
  hetaSchur_nn : 0 ≤ etaSchurDrift
  /-- Nonnegativity of `cumDeltaF0Drift`. -/
  hcumDF0_nn : 0 ≤ cumDeltaF0Drift
  /-- Strict positivity of `etaCritExact`. -/
  hetaCrit_pos : 0 < etaCritExact
  /-- Nonnegativity of `etaCritRankR`. -/
  hetaCritR_nn : 0 ≤ etaCritRankR
  /-- Eckart–Young–Mirsky rank cutoff ordering `η_crit^{(r)} ≤ η_crit`. -/
  hetaCritR_le : etaCritRankR ≤ etaCritExact
  /-- Strict positivity of `distZero`. -/
  hd0_pos : 0 < distZero

/-- Realized round-`t` active zoom gain `ΔI_zoom^{(t)} = O_opt^{(t)} - Δ_IV^{(t)}` (`nats`). -/
def deltaIZoom (S : StreamingStepBudget) : ℝ :=
  S.oOpt - S.deltaIV

/-- Round-`t` post-zoom residual information deficit `Δ_I^{(t)}` (`nats`). -/
def deltaINext (S : StreamingStepBudget) : ℝ :=
  S.deltaIPrev + S.deltaEvict + S.deltaArr - deltaIZoom S

/-- Non-information baseline uncertainty under `θ₀`-anchored Protocol A. -/
def etaBaseAnch (S : StreamingStepBudget) : ℝ :=
  S.eta0 + S.epsLaw1Jac

/-- Non-information baseline uncertainty under unanchored Protocol U (curvature + Schur drift). -/
def etaBaseUnanch (S : StreamingStepBudget) : ℝ :=
  etaBaseAnch S + S.lLip * S.cumUNorm + S.etaSchurDrift

/-- Effective Jacobian uncertainty radius `η_eff,anch^{(t)}` under `θ₀`-anchored Protocol A. -/
noncomputable def etaEffStreamAnch (S : StreamingStepBudget) : ℝ :=
  etaBaseAnch S + S.aObs * Real.sqrt (deltaINext S / (2 * S.zetaStep))

/-- Effective Jacobian uncertainty radius `η_eff,unanch^{(t)}` under unanchored Protocol U. -/
noncomputable def etaEffStreamUnanch (S : StreamingStepBudget) : ℝ :=
  etaBaseUnanch S + S.aObs * Real.sqrt (deltaINext S / (2 * S.zetaStep))

/-- Baseline output drift floor `δ_{F_0,anch}^{(t)}` under `θ₀`-anchored Protocol A. -/
def deltaF0StreamAnch (S : StreamingStepBudget) : ℝ :=
  S.deltaF0Law1

/-- Cumulative baseline output drift `δ_{F_0,unanch}^{(t)}` under unanchored Protocol U. -/
def deltaF0StreamUnanch (S : StreamingStepBudget) : ℝ :=
  S.deltaF0Law1 + S.cumDeltaF0Drift

/-- Exact closed-form active unlocking information threshold `ΔI_unlock*(η_crit)` (`nats`). -/
noncomputable def deltaIUnlockStar
    (dPrev dEvict dArr zetaStep aObs etaCrit etaBase : ℝ) : ℝ :=
  dPrev + dEvict + dArr - (2 * zetaStep / aObs ^ 2) * (etaCrit - etaBase) ^ 2

/-- **Theorem XT-3(A) Exact Streaming Balance & `T = 1` Degeneration
(`xt3_info_conservation_and_t1_degeneration`)**:
Under `CE-DYN-1` and `CE-DYN-2`, `ΔI_zoom ≥ 0`, `Δ_I^{(t)} ≥ 0`, exact conservation
`Δ_I^{(t)} + ΔI_zoom^{(t)} = Δ_I^{(t-1)} + Δ_evict^{(t)} + Δ_arr^{(t)}` holds identically,
and setting `Δ_evict = Δ_arr = 0` recovers the static `THM-XT2` greedy residual. -/
theorem xt3_info_conservation_and_t1_degeneration (S : StreamingStepBudget) :
    0 ≤ deltaIZoom S ∧
    0 ≤ deltaINext S ∧
    deltaINext S + deltaIZoom S = S.deltaIPrev + S.deltaEvict + S.deltaArr ∧
    (S.deltaEvict = 0 → S.deltaArr = 0 →
      deltaINext S = S.deltaIPrev - S.oOpt + S.deltaIV) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold deltaIZoom
    linarith [S.hdeltaIV_le]
  · unfold deltaINext deltaIZoom
    exact S.hdeltaINext_nn
  · unfold deltaINext deltaIZoom
    ring
  · intro hev harr
    unfold deltaINext deltaIZoom
    linarith

/-- **Pathwise `M-026` Uniform-Allocation `√T` Inflation (`xt3_pathwise_uniform_budget_sqrt_factor`)**:
Splitting global confidence budget `ζ_tot > 0` uniformly across `T` interactive rounds
(`ζ_t = ζ_tot / T`) multiplies the Pinsker-Markov sensing radius by the exact factor `√T`. -/
theorem xt3_pathwise_uniform_budget_sqrt_factor {dI zTot tReal : ℝ}
    (_hdI : 0 ≤ dI) (hz : 0 < zTot) (ht : 0 < tReal) :
    Real.sqrt (dI / (2 * (zTot / tReal))) =
      Real.sqrt tReal * Real.sqrt (dI / (2 * zTot)) := by
  have hden1 : 2 * (zTot / tReal) ≠ 0 := by positivity
  have hden2 : 2 * zTot ≠ 0 := by positivity
  have hrew : dI / (2 * (zTot / tReal)) = tReal * (dI / (2 * zTot)) := by
    rw [div_eq_iff hden1]
    calc
      dI = dI / (2 * zTot) * (2 * zTot) := (div_mul_cancel₀ dI hden2).symm
      _ = dI / (2 * zTot) * (2 * (zTot / tReal * tReal)) := by
        rw [div_mul_cancel₀ zTot ht.ne']
      _ = tReal * (dI / (2 * zTot)) * (2 * (zTot / tReal)) := by ring
  rw [hrew, Real.sqrt_mul ht.le]

/-! ## Section 2: Exact Necessary & Sufficient Phase-Unlocking Theorem (`COR-XT3-UNLOCK`) -/

/-- **Theorem XT-3(C) Exact Necessary & Sufficient Phase-Unlocking Criterion
(`xt3_phase_unlocking_iff`)**:
Given `A_obs > 0`, `ζ_1 > 0`, and nonnegative post-zoom deficit
`Δ_I^{(1)} = Δ_I^{(0)} + Δ_evict + Δ_arr - ΔI_zoom ≥ 0`, round-1 active sensing strictly unlocks
a frozen system (`η_eff^{(1)} < η_crit`) **if and only if** BOTH:
1. The non-information structural floor obeys `η_base < η_crit`; AND
2. Active information gain strictly exceeds `ΔI_unlock*(η_crit)` (`nats`). -/
theorem xt3_phase_unlocking_iff
    {dPrev dEvict dArr dZoom zetaStep aObs etaCrit etaBase : ℝ}
    (haObs : 0 < aObs) (hzeta : 0 < zetaStep)
    (hdNext_nn : 0 ≤ dPrev + dEvict + dArr - dZoom) :
    etaBase + aObs * Real.sqrt ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep)) < etaCrit ↔
      etaBase < etaCrit ∧
      deltaIUnlockStar dPrev dEvict dArr zetaStep aObs etaCrit etaBase < dZoom := by
  have h2z_pos : 0 < 2 * zetaStep := by linarith
  have ha2_pos : 0 < aObs ^ 2 := sq_pos_of_pos haObs
  constructor
  · intro hlt
    have hsq_nn : 0 ≤ Real.sqrt ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep)) :=
      Real.sqrt_nonneg _
    have hterm_nn :
        0 ≤ aObs * Real.sqrt ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep)) :=
      mul_nonneg haObs.le hsq_nn
    have hbase_lt : etaBase < etaCrit := by linarith
    have hterm_lt :
        aObs * Real.sqrt ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep)) < etaCrit - etaBase := by
      linarith
    have hsq_lt :
        (aObs * Real.sqrt ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep))) ^ 2 <
          (etaCrit - etaBase) ^ 2 := by
      nlinarith
    have harg_nn : 0 ≤ (dPrev + dEvict + dArr - dZoom) / (2 * zetaStep) :=
      div_nonneg hdNext_nn h2z_pos.le
    have hsq_eq :
        (aObs * Real.sqrt ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep))) ^ 2 =
          aObs ^ 2 * ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep)) := by
      rw [mul_pow, Real.sq_sqrt harg_nn]
    have hscale_pos : 0 < 2 * zetaStep / aObs ^ 2 := div_pos h2z_pos ha2_pos
    have hmul := mul_lt_mul_of_pos_left (lt_of_eq_of_lt hsq_eq.symm hsq_lt) hscale_pos
    have hlhs :
        2 * zetaStep / aObs ^ 2 *
            (aObs ^ 2 * ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep))) =
          dPrev + dEvict + dArr - dZoom := by
      rw [← mul_assoc, div_mul_cancel₀ (2 * zetaStep) ha2_pos.ne',
        mul_div_cancel₀ (dPrev + dEvict + dArr - dZoom) h2z_pos.ne']
    refine ⟨hbase_lt, ?_⟩
    unfold deltaIUnlockStar
    linarith
  · rintro ⟨hbase_lt, hgt⟩
    unfold deltaIUnlockStar at hgt
    have hrhs_eq :
        (2 * zetaStep / aObs ^ 2) * (etaCrit - etaBase) ^ 2 / (2 * zetaStep) =
          ((etaCrit - etaBase) / aObs) ^ 2 := by
      rw [div_pow, div_eq_iff h2z_pos.ne']
      have hmul_a :
          (2 * zetaStep / aObs ^ 2 * (etaCrit - etaBase) ^ 2) * aObs ^ 2 =
            ((etaCrit - etaBase) ^ 2 / aObs ^ 2 * (2 * zetaStep)) * aObs ^ 2 := by
        calc
          (2 * zetaStep / aObs ^ 2 * (etaCrit - etaBase) ^ 2) * aObs ^ 2
              = (2 * zetaStep / aObs ^ 2 * aObs ^ 2) * (etaCrit - etaBase) ^ 2 := by ring
          _ = 2 * zetaStep * (etaCrit - etaBase) ^ 2 := by
            rw [div_mul_cancel₀ (2 * zetaStep) ha2_pos.ne']
          _ = ((etaCrit - etaBase) ^ 2 / aObs ^ 2 * aObs ^ 2) * (2 * zetaStep) := by
            rw [div_mul_cancel₀ ((etaCrit - etaBase) ^ 2) ha2_pos.ne']
            ring
          _ = ((etaCrit - etaBase) ^ 2 / aObs ^ 2 * (2 * zetaStep)) * aObs ^ 2 := by ring
      exact mul_right_cancel₀ ha2_pos.ne' hmul_a
    have hlt_div :
        (dPrev + dEvict + dArr - dZoom) / (2 * zetaStep) < ((etaCrit - etaBase) / aObs) ^ 2 := by
      rw [← hrhs_eq]
      exact div_lt_div_of_pos_right (by linarith) h2z_pos
    have hsqrt_lt :
        Real.sqrt ((dPrev + dEvict + dArr - dZoom) / (2 * zetaStep)) <
          Real.sqrt (((etaCrit - etaBase) / aObs) ^ 2) :=
      Real.sqrt_lt_sqrt (div_nonneg hdNext_nn h2z_pos.le) hlt_div
    have hsub_nn : 0 ≤ (etaCrit - etaBase) / aObs :=
      div_nonneg (sub_nonneg.mpr hbase_lt.le) haObs.le
    rw [Real.sqrt_sq hsub_nn] at hsqrt_lt
    have hmul := mul_lt_mul_of_pos_left hsqrt_lt haObs
    have hcancel : aObs * ((etaCrit - etaBase) / aObs) = etaCrit - etaBase :=
      mul_div_cancel₀ (etaCrit - etaBase) haObs.ne'
    linarith

/-- **Irreversible Gauge/Drift Lockout (`xt3_irreversible_gauge_drift_lockout`)**:
Whenever non-information gauge or unanchored drift satisfies `η_crit ≤ η_base`, even zero residual
information deficit (`Δ_I = 0`) leaves `η_eff ≥ η_crit` and freezes the supporting-normal face
risk identically at `d_0 + δ_{F_0}`. -/
theorem xt3_irreversible_gauge_drift_lockout
    {dNext zetaStep aObs etaCrit etaBase rBall lLip d0 dF0 : ℝ}
    (haObs : 0 ≤ aObs) (hr : 0 ≤ rBall) (hd0 : 0 ≤ d0) (hdF0 : 0 ≤ dF0)
    (hlock : etaCrit ≤ etaBase) :
    etaCrit ≤ etaBase + aObs * Real.sqrt (dNext / (2 * zetaStep)) ∧
    dualFaceRisk rBall lLip dF0
        (etaBase + aObs * Real.sqrt (dNext / (2 * zetaStep))) d0 etaCrit =
      d0 + dF0 := by
  have hterm_nn : 0 ≤ aObs * Real.sqrt (dNext / (2 * zetaStep)) :=
    mul_nonneg haObs (Real.sqrt_nonneg _)
  have hge : etaCrit ≤ etaBase + aObs * Real.sqrt (dNext / (2 * zetaStep)) := by linarith
  refine ⟨hge, ?_⟩
  unfold dualFaceRisk
  have hnonpos : etaCrit - (etaBase + aObs * Real.sqrt (dNext / (2 * zetaStep))) ≤ 0 := by linarith
  rw [radialConjugate_eq_zero_of_nonpos hr hnonpos]
  have hsum_nn : 0 ≤ d0 + dF0 - 0 := by linarith
  rw [max_eq_right hsum_nn]
  ring

/-- **Law IV Greedy Unlocking Tax (`xt3_greedy_unlocking_tax`)**:
Under greedy active sensing `ΔI_zoom = O_opt - Δ_IV`, unlocking occurs iff `η_base < η_crit`
and optimal value strictly exceeds `ΔI_unlock*(η_crit) + Δ_IV` (`nats`). -/
theorem xt3_greedy_unlocking_tax (S : StreamingStepBudget) :
    etaEffStreamAnch S < S.etaCritExact ↔
      etaBaseAnch S < S.etaCritExact ∧
      deltaIUnlockStar S.deltaIPrev S.deltaEvict S.deltaArr S.zetaStep S.aObs
        S.etaCritExact (etaBaseAnch S) + S.deltaIV < S.oOpt := by
  unfold etaEffStreamAnch deltaINext deltaIZoom
  have hiff := xt3_phase_unlocking_iff S.haObs_pos S.hzeta_pos S.hdeltaINext_nn
    (etaCrit := S.etaCritExact) (etaBase := etaBaseAnch S)
  rw [hiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩

/-- **Law V Low-Rank LoRA Unlocking Tax (`xt3_lowrank_unlocking_tax`)**:
Whenever `η_base ≤ η_crit^{(r)} < η_crit`, rank-`r` LoRA editing requires strictly more active
information than full-rank editing by the exact quadratic surplus
`(2 ζ / A_obs^2) * ((η_crit - η_base)^2 - (η_crit^{(r)} - η_base)^2) > 0` (`nats`). -/
theorem xt3_lowrank_unlocking_tax
    {dPrev dEvict dArr zetaStep aObs etaCrit etaCritR etaBase : ℝ}
    (haObs : 0 < aObs) (hzeta : 0 < zetaStep)
    (hbase : etaBase ≤ etaCritR) (hlt : etaCritR < etaCrit) :
    deltaIUnlockStar dPrev dEvict dArr zetaStep aObs etaCritR etaBase -
        deltaIUnlockStar dPrev dEvict dArr zetaStep aObs etaCrit etaBase =
      (2 * zetaStep / aObs ^ 2) * ((etaCrit - etaBase) ^ 2 - (etaCritR - etaBase) ^ 2) ∧
    0 < deltaIUnlockStar dPrev dEvict dArr zetaStep aObs etaCritR etaBase -
        deltaIUnlockStar dPrev dEvict dArr zetaStep aObs etaCrit etaBase := by
  have hid :
      deltaIUnlockStar dPrev dEvict dArr zetaStep aObs etaCritR etaBase -
          deltaIUnlockStar dPrev dEvict dArr zetaStep aObs etaCrit etaBase =
        (2 * zetaStep / aObs ^ 2) * ((etaCrit - etaBase) ^ 2 - (etaCritR - etaBase) ^ 2) := by
    unfold deltaIUnlockStar
    ring
  have hscale : 0 < 2 * zetaStep / aObs ^ 2 := div_pos (by linarith) (sq_pos_of_pos haObs)
  have hsq_pos : 0 < (etaCrit - etaBase) ^ 2 - (etaCritR - etaBase) ^ 2 := by
    have hfac :
        (etaCrit - etaBase) ^ 2 - (etaCritR - etaBase) ^ 2 =
          (etaCrit - etaCritR) * ((etaCrit - etaBase) + (etaCritR - etaBase)) := by
      ring
    rw [hfac]
    exact mul_pos (by linarith) (by linarith)
  exact ⟨hid, by rw [hid]; exact mul_pos hscale hsq_pos⟩

/-! ## Section 3: Unanchored Drift Catastrophe vs. `θ₀`-Anchored Stability & Removal Tests -/

/-- **Unanchored vs. `θ₀`-Anchored Domination (`xt3_unanchored_ge_anchored_and_risk_envelope`)**:
At every round `t`, `θ₀`-anchored Protocol A dominates unanchored Protocol U in effective
Jacobian uncertainty, cumulative baseline drift, and supporting-normal worst-case face risk. -/
theorem xt3_unanchored_ge_anchored_and_risk_envelope (S : StreamingStepBudget)
    (projTerm dualNorm : ℝ) :
    etaEffStreamAnch S ≤ etaEffStreamUnanch S ∧
    deltaF0StreamAnch S ≤ deltaF0StreamUnanch S ∧
    dualFaceRisk S.rBall S.lLip (deltaF0StreamAnch S) (etaEffStreamAnch S) projTerm dualNorm ≤
      dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) (etaEffStreamUnanch S) projTerm dualNorm := by
  have heta : etaEffStreamAnch S ≤ etaEffStreamUnanch S := by
    unfold etaEffStreamAnch etaEffStreamUnanch etaBaseUnanch
    have hcurv : 0 ≤ S.lLip * S.cumUNorm := mul_nonneg S.hlLip_pos.le S.hcumU_nn
    linarith [S.hetaSchur_nn]
  have hdf0 : deltaF0StreamAnch S ≤ deltaF0StreamUnanch S := by
    unfold deltaF0StreamAnch deltaF0StreamUnanch
    linarith [S.hcumDF0_nn]
  have hphi :
      radialConjugate S.rBall S.lLip (dualNorm - etaEffStreamUnanch S) ≤
        radialConjugate S.rBall S.lLip (dualNorm - etaEffStreamAnch S) :=
    radialConjugate_mono S.hrBall_pos.le S.hlLip_pos (by linarith)
  have hface :
      dualFaceRisk S.rBall S.lLip (deltaF0StreamAnch S) (etaEffStreamAnch S) projTerm dualNorm ≤
        dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) (etaEffStreamUnanch S)
          projTerm dualNorm := by
    unfold dualFaceRisk
    exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
  exact ⟨heta, hdf0, hface⟩

/-- **Multi-Step Drift Catastrophe Separation Witness (`xt3_drift_catastrophe_witness`)**:
On the active-safety-cone multi-round trajectory, whenever anchored sensing stays strictly editable
(`η_anch < η_crit^{(r)} ≤ η_crit`) while unanchored curvature + Schur drift crosses the rank-`r`
cutoff at Round 2 (`η_crit^{(r)} ≤ η_u2 < η_crit`) and the full-rank cutoff at Round 3
(`η_crit ≤ η_u3`), unanchored Round 2 freezes rank-`r` risk at `d_0 + δ_2`, Round 3 freezes
full-rank risk at `d_0 + δ_3`, while anchored editing strictly reduces BOTH below `d_0 + δ_anch`. -/
theorem xt3_drift_catastrophe_witness
    {rBall lLip d0 dAnch dU2 dU3 etaAnch etaU2 etaU3 etaCritR etaCrit : ℝ}
    (hr : 0 < rBall) (hL : 0 < lLip) (hd0 : 0 < d0)
    (hdAnch : 0 ≤ dAnch) (hdU2 : dAnch ≤ dU2) (hdU3 : dU2 ≤ dU3)
    (h1 : etaAnch < etaCritR) (h2 : etaCritR ≤ etaU2)
    (h3 : etaU2 < etaCrit) (h4 : etaCrit ≤ etaU3) :
    dualFaceRisk rBall lLip dAnch etaAnch d0 etaCritR < d0 + dAnch ∧
    dualFaceRisk rBall lLip dAnch etaAnch d0 etaCrit < d0 + dAnch ∧
    dualFaceRisk rBall lLip dU2 etaU2 d0 etaCritR = d0 + dU2 ∧
    dualFaceRisk rBall lLip dU3 etaU3 d0 etaCrit = d0 + dU3 := by
  have hphi_r : 0 < radialConjugate rBall lLip (etaCritR - etaAnch) :=
    radialConjugate_pos_of_pos hr hL (sub_pos.mpr h1)
  have hphi_f : 0 < radialConjugate rBall lLip (etaCrit - etaAnch) :=
    radialConjugate_pos_of_pos hr hL (by linarith)
  have hanch_r : dualFaceRisk rBall lLip dAnch etaAnch d0 etaCritR < d0 + dAnch := by
    unfold dualFaceRisk
    exact max_lt (by linarith) (by linarith)
  have hanch_f : dualFaceRisk rBall lLip dAnch etaAnch d0 etaCrit < d0 + dAnch := by
    unfold dualFaceRisk
    exact max_lt (by linarith) (by linarith)
  have hu2_r : dualFaceRisk rBall lLip dU2 etaU2 d0 etaCritR = d0 + dU2 := by
    unfold dualFaceRisk
    rw [radialConjugate_eq_zero_of_nonpos hr.le (by linarith)]
    rw [max_eq_right (by linarith)]
    ring
  have hu3_f : dualFaceRisk rBall lLip dU3 etaU3 d0 etaCrit = d0 + dU3 := by
    unfold dualFaceRisk
    rw [radialConjugate_eq_zero_of_nonpos hr.le (by linarith)]
    rw [max_eq_right (by linarith)]
    ring
  exact ⟨hanch_r, hanch_f, hu2_r, hu3_f⟩

/-- **Monotone Multi-Round Minimax Risk Envelope (`xt3_multiround_risk_envelope_mono`)**:
Lifts `TransferXT2.xt2_beta_mono` across multi-round trajectories `(δ_{F_0}^{(t)}, η_eff^{(t)})`:
both full-rank `betaRisk` and rank-`r` `betaRankRisk` are jointly monotone nondecreasing along
any degrading trajectory, and rank-`r` risk always dominates full-rank risk. -/
theorem xt3_multiround_risk_envelope_mono {Λ : Type*} (Lam : Finset Λ) (hLam : Lam.Nonempty)
    (projTerm dualNormFull dualNormRankR : Λ → ℝ)
    (rBall lLip d1 d2 eta1 eta2 : ℝ)
    (hr : 0 ≤ rBall) (hL : 0 < lLip)
    (hd : d1 ≤ d2) (heta : eta1 ≤ eta2)
    (hkyfan : ∀ lam ∈ Lam, dualNormRankR lam ≤ dualNormFull lam) :
    betaRisk Lam hLam projTerm dualNormFull rBall lLip d1 eta1 ≤
      betaRisk Lam hLam projTerm dualNormFull rBall lLip d2 eta2 ∧
    betaRisk Lam hLam projTerm dualNormFull rBall lLip d2 eta2 ≤
      betaRankRisk Lam hLam projTerm dualNormRankR rBall lLip d2 eta2 :=
  xt2_beta_mono Lam hLam projTerm dualNormFull dualNormRankR rBall lLip d1 d2 eta1 eta2
    hr hL hd heta hkyfan

/-- **All 3/3 Dynamic-Coupling Removal Tests (`xt3_dynamic_removal_tests`)**:
In the strictly active positive-risk regime (`η_eff,unanch < η_crit`, face risk `> 0`), dropping
ANY of the three dynamic XT-3 mechanisms strictly underestimates the worst-case face risk:
1. **`DRT-1`:** Replacing pathwise `ζ_t` by a strictly larger unallocated budget `ζ_naive > ζ_t`
   when `Δ_I^{(t)} > 0`;
2. **`DRT-2`:** Dropping strictly positive unanchored drift `L_lip ‖U_{t-1}‖_2 + η_Schur > 0`;
3. **`DRT-3`:** Dropping strictly positive Law IV greedy unlocking penalty `Δ_IV > 0`. -/
theorem xt3_dynamic_removal_tests (S : StreamingStepBudget) (zetaNaive : ℝ)
    (hactive : etaEffStreamUnanch S < S.etaCritExact)
    (hpos_risk :
      0 < S.distZero + deltaF0StreamUnanch S -
        radialConjugate S.rBall S.lLip (S.etaCritExact - etaEffStreamUnanch S))
    (hdI_pos : 0 < deltaINext S)
    (hzeta_gt : S.zetaStep < zetaNaive)
    (hdrift_pos : 0 < S.lLip * S.cumUNorm + S.etaSchurDrift)
    (hdIV_pos : 0 < S.deltaIV)
    (hnoIV_nn : 0 ≤ S.deltaIPrev + S.deltaEvict + S.deltaArr - S.oOpt) :
    let etaNoDRT1 :=
      etaBaseUnanch S + S.aObs * Real.sqrt (deltaINext S / (2 * zetaNaive))
    let etaNoDRT2 := etaEffStreamAnch S
    let etaNoDRT3 :=
      etaBaseUnanch S + S.aObs * Real.sqrt ((S.deltaIPrev + S.deltaEvict + S.deltaArr - S.oOpt) / (2 * S.zetaStep))
    dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) etaNoDRT1 S.distZero S.etaCritExact <
      dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) (etaEffStreamUnanch S)
        S.distZero S.etaCritExact ∧
    dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) etaNoDRT2 S.distZero S.etaCritExact <
      dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) (etaEffStreamUnanch S)
        S.distZero S.etaCritExact ∧
    dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) etaNoDRT3 S.distZero S.etaCritExact <
      dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) (etaEffStreamUnanch S)
        S.distZero S.etaCritExact := by
  dsimp only
  have hstep : ∀ etaSub : ℝ, etaSub < etaEffStreamUnanch S →
      dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) etaSub S.distZero S.etaCritExact <
        dualFaceRisk S.rBall S.lLip (deltaF0StreamUnanch S) (etaEffStreamUnanch S)
          S.distZero S.etaCritExact := by
    intro etaSub hlt
    have hs1_nn : 0 ≤ S.etaCritExact - etaEffStreamUnanch S := sub_nonneg.mpr hactive.le
    have hphi_lt :
        radialConjugate S.rBall S.lLip (S.etaCritExact - etaEffStreamUnanch S) <
          radialConjugate S.rBall S.lLip (S.etaCritExact - etaSub) :=
      radialConjugate_strictMono S.hrBall_pos S.hlLip_pos hs1_nn (by linarith)
    unfold dualFaceRisk
    rw [max_eq_right hpos_risk.le]
    exact max_lt hpos_risk (by linarith)
  have h2z_pos : 0 < 2 * S.zetaStep := by linarith [S.hzeta_pos]
  have h2zn_pos : 0 < 2 * zetaNaive := by linarith [S.hzeta_pos]
  have hlt_drt1 :
      etaBaseUnanch S + S.aObs * Real.sqrt (deltaINext S / (2 * zetaNaive)) <
        etaEffStreamUnanch S := by
    unfold etaEffStreamUnanch
    have hdiv : deltaINext S / (2 * zetaNaive) < deltaINext S / (2 * S.zetaStep) :=
      div_lt_div_of_pos_left hdI_pos h2z_pos (by linarith)
    have hsq := Real.sqrt_lt_sqrt (div_nonneg hdI_pos.le h2zn_pos.le) hdiv
    have hmul := mul_lt_mul_of_pos_left hsq S.haObs_pos
    linarith
  have hlt_drt2 : etaEffStreamAnch S < etaEffStreamUnanch S := by
    unfold etaEffStreamAnch etaEffStreamUnanch etaBaseUnanch
    linarith
  have hlt_drt3 :
      etaBaseUnanch S + S.aObs *
          Real.sqrt ((S.deltaIPrev + S.deltaEvict + S.deltaArr - S.oOpt) / (2 * S.zetaStep)) <
        etaEffStreamUnanch S := by
    unfold etaEffStreamUnanch deltaINext deltaIZoom
    have hnum_lt :
        S.deltaIPrev + S.deltaEvict + S.deltaArr - S.oOpt <
          S.deltaIPrev + S.deltaEvict + S.deltaArr - (S.oOpt - S.deltaIV) := by
      linarith
    have hdiv :
        (S.deltaIPrev + S.deltaEvict + S.deltaArr - S.oOpt) / (2 * S.zetaStep) <
          (S.deltaIPrev + S.deltaEvict + S.deltaArr - (S.oOpt - S.deltaIV)) / (2 * S.zetaStep) :=
      div_lt_div_of_pos_right hnum_lt h2z_pos
    have hsq := Real.sqrt_lt_sqrt (div_nonneg hnoIV_nn h2z_pos.le) hdiv
    have hmul := mul_lt_mul_of_pos_left hsq S.haObs_pos
    linarith
  exact ⟨hstep _ hlt_drt1, hstep _ hlt_drt2, hstep _ hlt_drt3⟩

/-! ## Section 4: `CRIT-15-04` Lean Parity Companions (`M-036`, `M-037A`, Active-Cone Drift) -/

/-- **`CRIT-15-04` Parity (`cor_xt2_cal_m037a_and_m036_guards`)**:
Complements `TransferXT2.cor_xt2_cal_acyclic_safety` with the two binding `CRIT-15-04` guards:
1. **`M-037A` Bounded Score-Density Guard:** `lTV = mF * lS ≥ 0` bounds TV shift under `mF ≥ 0, lS ≥ 0`;
2. **`M-036` Conditional-on-Acting Ceiling:** At action rate `ρ_act ∈ (0, 1]`, conditional risk
   on acting obeys `ε_sel ≤ ε_sel / ρ_act`, and collapses to `≥ 1` whenever `ρ_act ≤ ε_sel`. -/
theorem cor_xt2_cal_m037a_and_m036_guards
    {mF lS deltaFCum epsSel rhoAct : ℝ}
    (hmF : 0 ≤ mF) (hlS : 0 ≤ lS) (hdF : 0 ≤ deltaFCum)
    (heps : 0 ≤ epsSel) (hrho_pos : 0 < rhoAct) (hrho_le : rhoAct ≤ 1) :
    0 ≤ (mF * lS) * deltaFCum ∧
    epsSel ≤ epsSel / rhoAct ∧
    (rhoAct ≤ epsSel → 1 ≤ epsSel / rhoAct) := by
  refine ⟨?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg hmF hlS) hdF
  · rw [le_div_iff₀ hrho_pos]
    nlinarith
  · intro hcol
    rw [le_div_iff₀ hrho_pos]
    linarith

/-- **Active-Cone Baseline-Drift Exact Face Identity (`active_safety_cone_baseline_drift_face_identity`)**:
Matches Module 5 of `gut10_w2_theorem_xt3_cert.json`:
1. In the positive-risk regime (`projTerm - Φ_R(d - η) > 0`), baseline drift `δ_{F_0} ≥ 0` adds
   identically to the supporting-normal face risk;
2. In the nominal zero-risk regime (`projTerm - Φ_R(d - η) < 0`), baseline drift strictly exceeding
   the safety margin `Φ_R(d - η) - projTerm` breaches the safety cone to exact positive risk. -/
theorem active_safety_cone_baseline_drift_face_identity
    {rBall lLip etaVal projTerm dualNorm deltaF0Val : ℝ}
    (hdF0 : 0 ≤ deltaF0Val) :
    (0 < projTerm - radialConjugate rBall lLip (dualNorm - etaVal) →
      dualFaceRisk rBall lLip deltaF0Val etaVal projTerm dualNorm =
        dualFaceRisk rBall lLip 0 etaVal projTerm dualNorm + deltaF0Val) ∧
    (radialConjugate rBall lLip (dualNorm - etaVal) - projTerm < deltaF0Val →
      0 < dualFaceRisk rBall lLip deltaF0Val etaVal projTerm dualNorm) := by
  constructor
  · intro hpos
    unfold dualFaceRisk
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro hbreach
    unfold dualFaceRisk
    exact lt_max_of_lt_right (by linarith)

end EMFFUnified.StreamingXT3
