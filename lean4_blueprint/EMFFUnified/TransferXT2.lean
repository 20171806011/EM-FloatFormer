/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.MasterObject
public import EMFFUnified.AxiomSlotTheoryB
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Theorem XT-2 Five-Law Coupled Master Transfer (`EMFFUnified/TransferXT2.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-10
(`modules/GUT_10_theorem_xt2_five_law_master.md`), GUT-02 (`THM-I-NC`), GUT-03
(exact projection-normal cutoff), GUT-04 (`M-023` / `M-026` / quantifier-order guards),
GUT-06 (`AxiomSlotTheoryB`), GUT-09 (rank-`r` LoRA barrier), and GUT-11 (`COR-XT2-CAL`):
1. Law I derivative-order separation (`NoncompactGaugeBudget`: 0th-order baseline shift
   `lTheta0` / `deltaF0` vs. 1st-order Jacobian-field drift `lThetaJac` / `epsNoncompactJac`),
   sign-corrected circular quantization (`M-023`), and noncompact bounded-window slice error.
2. Five-Law coupled effective budget `XT2Budget` parameterized explicitly by
   `slot : AxiomSlotTheoryB` (ZERO custom axioms!), exact 3-way information decomposition
   `deltaIGreedy = deltaII + deltaIII + deltaIV` (in `nats`, with `bBits * Real.log 2` bits
   conversion), and `M-026` Markov-on-`TV^2` tolerance `zetaFail ∈ (0, 1]`.
3. Exact closed-form radial conjugate `Phi_R(s) = max_{0 ≤ r ≤ R} (s r - (L_lip/2) r^2)`,
   full-rank minimax value `betaRisk`, and rank-`r` LoRA Ky Fan lower bound `betaRankRisk`
   under the exact non-swappable quantifier order `sup_F inf_u`.
4. Full monotonicity (`xt2_etaEff_mono`, `xt2_beta_mono`), Law IV `AxiomSlotTheoryB`
   unconditional vs. conditional bounds (`xt2_law4_slot_upper_bounds`), Stage A exact IFF
   risk-freeze cutoff (`xt2_exact_iff_cutoff`), Stage A/B rank-`r` & spectral Brouwer-collapse
   hierarchy (`xt2_rank_r_zero_edit_cutoff`), strict 5/5 Removal-Test non-vacuity
   (`xt2_five_law_removal_tests`), and acyclic 2-stage conformal composition
   (`cor_xt2_cal_acyclic_safety`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.TransferXT2

open EMFFUnified.MasterObject
open EMFFUnified.TheoryB

/-! ## Section 1: Law I Compact/Noncompact Gauge Budget & `M-023` Guard -/

/-- Compact `U(1) → C_M` Haar discretization modulus `(π^2 / (8 M^2)) * L_θ`. -/
noncomputable def epsHaar (mHaar : ℕ) (lTheta : ℝ) : ℝ :=
  (Real.pi ^ 2 / (8 * (mHaar : ℝ) ^ 2)) * lTheta

/-- Nonnegativity and monotonicity of `epsHaar` in `L_θ` and `1 / M`. -/
theorem epsHaar_nonneg_and_mono {m₁ m₂ : ℕ} {l₁ l₂ : ℝ}
    (hm₁ : 1 ≤ m₁) (hm12 : m₁ ≤ m₂) (hl₁ : 0 ≤ l₁) (hl12 : l₁ ≤ l₂) :
    0 ≤ epsHaar m₁ l₁ ∧ epsHaar m₂ l₁ ≤ epsHaar m₁ l₂ := by
  have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm12_r : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm12
  have hm2_pos : (0 : ℝ) < (m₂ : ℝ) := lt_of_lt_of_le hm1_pos hm12_r
  have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
  have hnn : 0 ≤ epsHaar m₁ l₁ := by
    unfold epsHaar
    positivity
  have hden : 8 * (m₁ : ℝ) ^ 2 ≤ 8 * (m₂ : ℝ) ^ 2 := by nlinarith
  have hden1_pos : 0 < 8 * (m₁ : ℝ) ^ 2 := by positivity
  have hfrac : Real.pi ^ 2 / (8 * (m₂ : ℝ) ^ 2) ≤ Real.pi ^ 2 / (8 * (m₁ : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hpi2 hden1_pos hden
  have hstep1 : epsHaar m₂ l₁ ≤ epsHaar m₁ l₁ :=
    mul_le_mul_of_nonneg_right hfrac hl₁
  have hstep2 : epsHaar m₁ l₁ ≤ epsHaar m₁ l₂ :=
    mul_le_mul_of_nonneg_left hl12 (by positivity)
  exact ⟨hnn, le_trans hstep1 hstep2⟩

/-- Law I compact + circular quantization + noncompact bounded-window gauge budget (`THM-I-NC`).
Strictly separates 0th-order baseline curvature `lTheta0` from 1st-order Jacobian-field
curvature `lThetaJac` (GUT-04 / `M-026`). -/
structure NoncompactGaugeBudget where
  /-- Compact cyclic subgroup order `M ≥ 1` (`U(1) → C_M`). -/
  mHaar : ℕ
  /-- Zeroth-order phase-orbit baseline curvature `L_{θ,0} ≥ 0`. -/
  lTheta0 : ℝ
  /-- First-order phase-orbit Jacobian-field curvature `L_{θ,Jac} ≥ 0`. -/
  lThetaJac : ℝ
  /-- Zeroth-order noncompact slice-Lipschitz modulus `L_{slice,0} ≥ 0`. -/
  lSlice0 : ℝ
  /-- First-order noncompact slice-Lipschitz modulus `L_{slice,Jac} ≥ 0`. -/
  lSliceJac : ℝ
  /-- Dimensionless noncompact bounded-window slice error `ε_slice ≥ 0` (GUT-02 `L02.2`). -/
  epsSlice : ℝ
  /-- Circular phase-quantizer bit budget `b_φ ≥ 1` (`bits`). -/
  bPhi : ℕ
  /-- Phase-quantization Jacobian sensitivity `A_φ ≥ 0`. -/
  aPhi : ℝ
  /-- AWGN coherence factor `ρ_AWGN ∈ [0, 1]`. -/
  rhoAwgn : ℝ
  /-- Compact grid positivity `M ≥ 1`. -/
  hmHaar : 1 ≤ mHaar
  /-- Nonnegativity of `lTheta0`. -/
  hlTheta0_nn : 0 ≤ lTheta0
  /-- Nonnegativity of `lThetaJac`. -/
  hlThetaJac_nn : 0 ≤ lThetaJac
  /-- Nonnegativity of `lSlice0`. -/
  hlSlice0_nn : 0 ≤ lSlice0
  /-- Nonnegativity of `lSliceJac`. -/
  hlSliceJac_nn : 0 ≤ lSliceJac
  /-- Nonnegativity of `epsSlice`. -/
  hepsSlice_nn : 0 ≤ epsSlice
  /-- Quantizer precision lower bound `b_φ ≥ 1`. -/
  hbPhi : 1 ≤ bPhi
  /-- Nonnegativity of `aPhi`. -/
  haPhi_nn : 0 ≤ aPhi
  /-- Nonnegativity of `rhoAwgn`. -/
  hrho_nn : 0 ≤ rhoAwgn
  /-- Upper bound `rhoAwgn ≤ 1`. -/
  hrho_le_one : rhoAwgn ≤ 1

/-- Exact cosine circular quantization floor `ρ_AWGN * (1 - sin(π 2^{-b_φ}) / (π 2^{-b_φ}))`
(strictly distinguished from geodesic half-variance per Museum `M-023`). -/
noncomputable def exactCosineQuantFloor (g : NoncompactGaugeBudget) : ℝ :=
  let step := Real.pi / (2 : ℝ) ^ g.bPhi
  g.rhoAwgn * (1 - Real.sin step / step)

/-- Exact geodesic half-variance floor `ρ_AWGN * (π^2 / 6) * 2^{-2 b_φ}` (distinct from
cosine distortion `exactCosineQuantFloor`, Museum `M-023`). -/
noncomputable def exactGeodesicHalfVarFloor (g : NoncompactGaugeBudget) : ℝ :=
  g.rhoAwgn * (Real.pi ^ 2 / 6) / ((2 : ℝ) ^ (2 * g.bPhi))

/-- **Museum `M-023` Sign-Correction Guard (`law1_m023_cosine_strictly_below_geodesic`)**:
For any positive angle `step > 0` where `sin(step) / step > 1 - step^2 / 6` (which holds for all
`step > 0`, in particular `step = π 2^{-b_φ}` for all `b_φ ≥ 1`) and `ρ_AWGN > 0`, the exact
cosine distortion `ρ_AWGN (1 - sin(step)/step)` is **strictly less** than the geodesic
half-variance `ρ_AWGN * step^2 / 6` — refuting the legacy reversed inequality `≥`. -/
theorem law1_m023_cosine_strictly_below_geodesic (rhoAwgn step : ℝ)
    (hrho : 0 < rhoAwgn) (hstep : 0 < step)
    (hsinc : 1 - step ^ 2 / 6 < Real.sin step / step) :
    rhoAwgn * (1 - Real.sin step / step) < rhoAwgn * (step ^ 2 / 6) := by
  have h1 : 1 - Real.sin step / step < step ^ 2 / 6 := by linarith
  have _ := hstep
  exact mul_lt_mul_of_pos_left h1 hrho

/-- Zeroth-order Law I baseline offset `ε_{Law I, 0} = (π^2 / (8 M^2)) L_{θ,0} + L_{slice,0} ε_slice`. -/
noncomputable def epsNoncompact0 (g : NoncompactGaugeBudget) : ℝ :=
  epsHaar g.mHaar g.lTheta0 + g.lSlice0 * g.epsSlice

/-- First-order Law I Jacobian-field uncertainty `ε_{Law I, Jac}` entering `η_eff`. -/
noncomputable def epsNoncompactJac (g : NoncompactGaugeBudget) : ℝ :=
  epsHaar g.mHaar g.lThetaJac +
    g.aPhi * Real.sqrt (2 * max 0 (exactCosineQuantFloor g)) +
    g.lSliceJac * g.epsSlice

lemma epsNoncompact0_nonneg (g : NoncompactGaugeBudget) : 0 ≤ epsNoncompact0 g := by
  unfold epsNoncompact0
  have h1 : 0 ≤ epsHaar g.mHaar g.lTheta0 :=
    (epsHaar_nonneg_and_mono g.hmHaar (le_refl _) g.hlTheta0_nn (le_refl _)).1
  have h2 : 0 ≤ g.lSlice0 * g.epsSlice := mul_nonneg g.hlSlice0_nn g.hepsSlice_nn
  linarith

lemma epsNoncompactJac_nonneg (g : NoncompactGaugeBudget) : 0 ≤ epsNoncompactJac g := by
  unfold epsNoncompactJac
  have h1 : 0 ≤ epsHaar g.mHaar g.lThetaJac :=
    (epsHaar_nonneg_and_mono g.hmHaar (le_refl _) g.hlThetaJac_nn (le_refl _)).1
  have h2 : 0 ≤ g.aPhi * Real.sqrt (2 * max 0 (exactCosineQuantFloor g)) :=
    mul_nonneg g.haPhi_nn (Real.sqrt_nonneg _)
  have h3 : 0 ≤ g.lSliceJac * g.epsSlice := mul_nonneg g.hlSliceJac_nn g.hepsSlice_nn
  linarith

/-! ## Section 2: Five-Law Coupled `XT2Budget` & Exact Radial Conjugate `Φ_R` -/

/-- Complete 5-Law coupled parameter bundle for **Theorem XT-2**, explicitly parameterized by
`slot : AxiomSlotTheoryB` (ZERO custom `axiom`s). Information deficits are in **nats**;
archive capacity `bBits` is in **bits** (converted via `bBits * Real.log 2`). -/
structure XT2Budget where
  /-- Explicit pluggable Law IV Theory B interface (`AxiomSlot_TheoryB`). -/
  slot : AxiomSlotTheoryB
  /-- Baseline first-order Jacobian uncertainty `η_0 ≥ 0`. -/
  eta0 : ℝ
  /-- Law I compact + circular quantization + noncompact gauge budget. -/
  gauge : NoncompactGaugeBudget
  /-- Law II finite archive bit budget `b_bits ≥ 0` (`bits`). -/
  bBits : ℝ
  /-- Law II archive overflow information deficit `Δ_II ≥ 0` (`nats`). -/
  deltaII : ℝ
  /-- Law III finite-depth adaptive peeling residual `Δ_III ≥ 0` (`nats`). -/
  deltaIII : ℝ
  /-- Law IV greedy acquisition suboptimality penalty `Δ_IV ≥ 0` (`nats`). -/
  deltaIV : ℝ
  /-- Optimal depth-`K` adaptive information gain `O_opt ≥ 0` (`nats`). -/
  oOpt : ℝ
  /-- Conditional total correlation slack `δ_0 ≥ 0` (`nats`). -/
  delta0 : ℝ
  /-- Observation Jacobian operator-norm diameter `A_obs ≥ 0`. -/
  aObs : ℝ
  /-- High-probability history failure tolerance `ζ ∈ (0, 1]` (`ζ = 1` for deterministic/uniform). -/
  zetaFail : ℝ
  /-- Law V trust-region edit ball radius `R ≥ 0`. -/
  rBall : ℝ
  /-- Law V second-order Lipschitz curvature `L_lip > 0`. -/
  lLip : ℝ
  /-- Law V full-rank Jacobian spectral norm `‖J‖_op`. -/
  opNormJ : ℝ
  /-- Law V rank-`r` induced spectral norm `‖J‖_{op,(r)}`. -/
  opNormRankR : ℝ
  /-- Stage A exact full-rank IFF risk-freeze cutoff `η_{crit}^{exact} = ‖Jᵀ λ_0‖_2` (GUT-03). -/
  etaCritExact : ℝ
  /-- Stage A exact rank-`r` LoRA cutoff `η_{crit}^{exact,(r)} = ‖mat(Jᵀ λ_0)‖_{(r),2}`. -/
  etaCritExactRankR : ℝ
  /-- Zero-edit baseline distance `dist_2(F_0, T_K) ≥ 0`. -/
  distZero : ℝ
  /-- Nonnegativity of `eta0`. -/
  heta0_nn : 0 ≤ eta0
  /-- Nonnegativity of `bBits`. -/
  hbBits_nn : 0 ≤ bBits
  /-- Nonnegativity of `deltaII`. -/
  hdeltaII_nn : 0 ≤ deltaII
  /-- Nonnegativity of `deltaIII`. -/
  hdeltaIII_nn : 0 ≤ deltaIII
  /-- Nonnegativity of `deltaIV`. -/
  hdeltaIV_nn : 0 ≤ deltaIV
  /-- Nonnegativity of `oOpt`. -/
  hoOpt_nn : 0 ≤ oOpt
  /-- Nonnegativity of `delta0`. -/
  hdelta0_nn : 0 ≤ delta0
  /-- Nonnegativity of `aObs`. -/
  haObs_nn : 0 ≤ aObs
  /-- Positivity of failure tolerance `ζ > 0`. -/
  hzeta_pos : 0 < zetaFail
  /-- Upper bound `ζ ≤ 1`. -/
  hzeta_le_one : zetaFail ≤ 1
  /-- Nonnegativity of `rBall`. -/
  hrBall_nn : 0 ≤ rBall
  /-- Positivity of second-order curvature `L_lip > 0`. -/
  hlLip_pos : 0 < lLip
  /-- Nonnegativity of `opNormRankR`. -/
  hopNormRankR_nn : 0 ≤ opNormRankR
  /-- Spectral hierarchy `‖J‖_{op,(r)} ≤ ‖J‖_op`. -/
  hopNormRankR_le : opNormRankR ≤ opNormJ
  /-- Nonnegativity of `etaCritExactRankR`. -/
  hetaCritRankR_nn : 0 ≤ etaCritExactRankR
  /-- Cutoff hierarchy `η_{crit}^{exact,(r)} ≤ η_{crit}^{exact}`. -/
  hetaCritRankR_le_exact : etaCritExactRankR ≤ etaCritExact
  /-- Cutoff hierarchy `η_{crit}^{exact,(r)} ≤ ‖J‖_{op,(r)}`. -/
  hetaCritRankR_le_opRankR : etaCritExactRankR ≤ opNormRankR
  /-- Cutoff hierarchy `η_{crit}^{exact} ≤ ‖J‖_op`. -/
  hetaCritExact_le_op : etaCritExact ≤ opNormJ
  /-- Nonnegativity of `distZero`. -/
  hdistZero_nn : 0 ≤ distZero

/-- Archive capacity converted to **nats** via explicit `ln 2` (`M-024` unit lock). -/
noncomputable def XT2Budget.bNats (B : XT2Budget) : ℝ :=
  B.bBits * Real.log 2

/-- Zeroth-order baseline shift `δ_{F_0} = ε_{Law I, 0}` (strictly separate from 1st-order `η_eff`). -/
noncomputable def deltaF0 (B : XT2Budget) : ℝ :=
  epsNoncompact0 B.gauge

/-- Exact 3-way additive post-greedy information deficit `Δ_I^{greedy} = Δ_II + Δ_III + Δ_IV` (nats). -/
def deltaIGreedy (B : XT2Budget) : ℝ :=
  B.deltaII + B.deltaIII + B.deltaIV

/-- Markov-on-`TV^2` Pinsker information-to-Jacobian uncertainty `A_obs √(Δ_I / (2 ζ))` (`M-026`). -/
noncomputable def etaInfo (aObs deltaI zetaFail : ℝ) : ℝ :=
  aObs * Real.sqrt (deltaI / (2 * zetaFail))

/-- **Five-Law Coupled Effective Jacobian Uncertainty `η_eff`** (`XT2-ETA`). -/
noncomputable def etaEff (B : XT2Budget) : ℝ :=
  B.eta0 + epsNoncompactJac B.gauge + etaInfo B.aObs (deltaIGreedy B) B.zetaFail

/-- Optimal soft-thresholding edit radius `r*(s) = min(R, max(0, s) / L_lip)`. -/
noncomputable def optRadius (rBall lLip s : ℝ) : ℝ :=
  min rBall (max 0 s / lLip)

/-- Exact closed-form radial trust-ball conjugate `Φ_R(s) = max_{0 ≤ ρ ≤ R} (s_+ ρ - (L/2) ρ^2)`. -/
noncomputable def radialConjugate (rBall lLip s : ℝ) : ℝ :=
  let r := optRadius rBall lLip s
  max 0 s * r - (lLip / 2) * r ^ 2

lemma radialConjugate_eq_zero_of_nonpos {rBall lLip s : ℝ}
    (hr : 0 ≤ rBall) (hs : s ≤ 0) :
    radialConjugate rBall lLip s = 0 := by
  unfold radialConjugate optRadius
  have hmax : max 0 s = 0 := max_eq_left hs
  rw [hmax, zero_div, min_eq_right hr]
  ring

lemma radialConjugate_nonneg {rBall lLip s : ℝ}
    (hr : 0 ≤ rBall) (hL : 0 < lLip) :
    0 ≤ radialConjugate rBall lLip s := by
  unfold radialConjugate optRadius
  set sp : ℝ := max 0 s
  have hsp : 0 ≤ sp := le_max_left 0 s
  set r : ℝ := min rBall (sp / lLip)
  have hr_nn : 0 ≤ r := le_min hr (div_nonneg hsp hL.le)
  have hr_le : r ≤ sp / lLip := min_le_right rBall (sp / lLip)
  have hLr : lLip * r ≤ sp := by
    have h1 := (le_div_iff₀ hL).mp hr_le
    rw [mul_comm]
    exact h1
  have h2 : (lLip / 2) * r ^ 2 ≤ sp * r := by
    calc
      (lLip / 2) * r ^ 2 ≤ lLip * r ^ 2 := by nlinarith [hL, sq_nonneg r]
      _ = (lLip * r) * r := by ring
      _ ≤ sp * r := mul_le_mul_of_nonneg_right hLr hr_nn
  linarith

/-- Variational maximality of `radialConjugate`: `s_+ ρ - (L_lip/2) ρ^2 ≤ Φ_R(s)` for all
`ρ ∈ [0, R]`. -/
theorem radialConjugate_ge_eval {rBall lLip s ρ : ℝ}
    (hL : 0 < lLip) (_hρ0 : 0 ≤ ρ) (hρR : ρ ≤ rBall) :
    max 0 s * ρ - (lLip / 2) * ρ ^ 2 ≤ radialConjugate rBall lLip s := by
  unfold radialConjugate optRadius
  set sp : ℝ := max 0 s
  rcases le_total (sp / lLip) rBall with hle | hge
  · rw [min_eq_right hle]
    have hmulL : lLip * (sp / lLip) = sp := mul_div_cancel₀ sp hL.ne'
    have hid :
        (sp * (sp / lLip) - (lLip / 2) * (sp / lLip) ^ 2) - (sp * ρ - (lLip / 2) * ρ ^ 2) =
          (lLip / 2) * (ρ - sp / lLip) ^ 2 := by
      have h1 : (lLip / 2) * (ρ - sp / lLip) ^ 2 =
          (lLip / 2) * ρ ^ 2 - (lLip * (sp / lLip)) * ρ + (lLip / 2) * (sp / lLip) ^ 2 := by ring
      have h2 : (lLip / 2) * (sp / lLip) ^ 2 =
          (1 / 2) * (lLip * (sp / lLip)) * (sp / lLip) := by ring
      rw [h1, h2, hmulL]
      ring
    have hnn : 0 ≤ (lLip / 2) * (ρ - sp / lLip) ^ 2 := by positivity
    linarith
  · rw [min_eq_left hge]
    have hsp_ge : lLip * rBall ≤ sp := by
      have h1 := (le_div_iff₀ hL).mp hge
      rw [mul_comm]
      exact h1
    have hid :
        (sp * rBall - (lLip / 2) * rBall ^ 2) - (sp * ρ - (lLip / 2) * ρ ^ 2) =
          (rBall - ρ) * (sp - (lLip / 2) * (rBall + ρ)) := by
      ring
    have hfac1 : 0 ≤ rBall - ρ := sub_nonneg.mpr hρR
    have hmul : (lLip / 2) * (rBall + ρ) ≤ lLip * rBall := by nlinarith [hL, hρR]
    have hfac2 : 0 ≤ sp - (lLip / 2) * (rBall + ρ) := by linarith
    have hprod : 0 ≤ (rBall - ρ) * (sp - (lLip / 2) * (rBall + ρ)) := mul_nonneg hfac1 hfac2
    linarith

/-- Monotonicity of `radialConjugate` in `s`. -/
theorem radialConjugate_mono {rBall lLip s₁ s₂ : ℝ}
    (hr : 0 ≤ rBall) (hL : 0 < lLip) (hs : s₁ ≤ s₂) :
    radialConjugate rBall lLip s₁ ≤ radialConjugate rBall lLip s₂ := by
  set r₁ : ℝ := optRadius rBall lLip s₁
  have hr₁_nn : 0 ≤ r₁ := le_min hr (div_nonneg (le_max_left 0 s₁) hL.le)
  have hr₁_le : r₁ ≤ rBall := min_le_left _ _
  have hmax : max 0 s₁ ≤ max 0 s₂ := max_le (le_max_left 0 s₂) (le_trans hs (le_max_right 0 s₂))
  have h1 : radialConjugate rBall lLip s₁ ≤ max 0 s₂ * r₁ - (lLip / 2) * r₁ ^ 2 := by
    change max 0 s₁ * r₁ - (lLip / 2) * r₁ ^ 2 ≤ max 0 s₂ * r₁ - (lLip / 2) * r₁ ^ 2
    have hmul : max 0 s₁ * r₁ ≤ max 0 s₂ * r₁ := mul_le_mul_of_nonneg_right hmax hr₁_nn
    linarith
  exact le_trans h1 (radialConjugate_ge_eval hL hr₁_nn hr₁_le)

/-- Strict positivity of `radialConjugate` whenever `R > 0`, `L_lip > 0`, and `s > 0`. -/
theorem radialConjugate_pos_of_pos {rBall lLip s : ℝ}
    (hr : 0 < rBall) (hL : 0 < lLip) (hs : 0 < s) :
    0 < radialConjugate rBall lLip s := by
  unfold radialConjugate optRadius
  rw [max_eq_right hs.le]
  set r : ℝ := min rBall (s / lLip)
  have hr_pos : 0 < r := lt_min hr (div_pos hs hL)
  have hr_le : r ≤ s / lLip := min_le_right _ _
  have hLr : lLip * r ≤ s := by
    have h1 := (le_div_iff₀ hL).mp hr_le
    rw [mul_comm]
    exact h1
  have hinner : 0 < s - (lLip / 2) * r := by nlinarith
  have hprod : 0 < r * (s - (lLip / 2) * r) := mul_pos hr_pos hinner
  have hid : s * r - (lLip / 2) * r ^ 2 = r * (s - (lLip / 2) * r) := by ring
  linarith

/-- Strict monotonicity of `radialConjugate` for `0 ≤ s₁ < s₂` when `R > 0, L_lip > 0`. -/
theorem radialConjugate_strictMono {rBall lLip s₁ s₂ : ℝ}
    (hr : 0 < rBall) (hL : 0 < lLip) (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    radialConjugate rBall lLip s₁ < radialConjugate rBall lLip s₂ := by
  rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
  · rw [radialConjugate_eq_zero_of_nonpos hr.le (le_refl 0)]
    exact radialConjugate_pos_of_pos hr hL hlt
  · set r₁ : ℝ := optRadius rBall lLip s₁
    have hr₁_pos : 0 < r₁ := by
      dsimp only [r₁, optRadius]
      rw [max_eq_right hs₁_pos.le]
      exact lt_min hr (div_pos hs₁_pos hL)
    have hr₁_le : r₁ ≤ rBall := min_le_left _ _
    have hs₂_pos : 0 < s₂ := lt_trans hs₁_pos hlt
    have hstrict :
        radialConjugate rBall lLip s₁ < max 0 s₂ * r₁ - (lLip / 2) * r₁ ^ 2 := by
      change max 0 s₁ * r₁ - (lLip / 2) * r₁ ^ 2 < max 0 s₂ * r₁ - (lLip / 2) * r₁ ^ 2
      rw [max_eq_right hs₁_pos.le, max_eq_right hs₂_pos.le]
      have hmul : s₁ * r₁ < s₂ * r₁ := mul_lt_mul_of_pos_right hlt hr₁_pos
      linarith
    exact lt_of_lt_of_le hstrict (radialConjugate_ge_eval hL hr₁_pos.le hr₁_le)

/-! ## Section 3: Minimax Risk Functionals `β` & `β^{(r)}` (Exact `sup_F inf_u` Order) -/

/-- Single supporting-normal dual face risk `max(0, ⟨λ, b_eff - F_0⟩ + δ_{F_0} - Φ_R(d - η))`. -/
noncomputable def dualFaceRisk (rBall lLip deltaF0Val etaVal projTerm dualNorm : ℝ) : ℝ :=
  max 0 (projTerm + deltaF0Val - radialConjugate rBall lLip (dualNorm - etaVal))

/-- Full-rank supporting-normal minimax value `β(δ_{F_0}, η)` over a finite polar-cone witness
set `Lam : Finset Λ` (under the exact Theorem 1C / XT-2 quantifier order `sup_F inf_u`). -/
noncomputable def betaRisk {Λ : Type*} (Lam : Finset Λ) (hLam : Lam.Nonempty)
    (projTerm dualNormFull : Λ → ℝ) (rBall lLip deltaF0Val etaVal : ℝ) : ℝ :=
  Lam.sup' hLam (fun lam =>
    dualFaceRisk rBall lLip deltaF0Val etaVal (projTerm lam) (dualNormFull lam))

/-- Rank-`r` LoRA Ky Fan `r`-Frobenius dual lower bound `β^{(r)}(δ_{F_0}, η)`. -/
noncomputable def betaRankRisk {Λ : Type*} (Lam : Finset Λ) (hLam : Lam.Nonempty)
    (projTerm dualNormRankR : Λ → ℝ) (rBall lLip deltaF0Val etaVal : ℝ) : ℝ :=
  Lam.sup' hLam (fun lam =>
    dualFaceRisk rBall lLip deltaF0Val etaVal (projTerm lam) (dualNormRankR lam))

lemma finset_sup'_lt_of_forall_lt {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (c : ℝ) (hlt : ∀ x ∈ s, f x < c) :
    s.sup' hs f < c := by
  rcases Finset.exists_max_image s f hs with ⟨x₀, hx₀, hmax⟩
  have hle : s.sup' hs f ≤ f x₀ := Finset.sup'_le hs f (fun x hx => hmax x hx)
  exact lt_of_le_of_lt hle (hlt x₀ hx₀)

/-! ## Section 4: Monotonicity, Law IV Slot Transfer & Two-Stage Spectral Cutoffs -/

/-- **Theorem XT-2 Monotonicity (`xt2_etaEff_mono`)**:
`etaEff` is nonnegative and monotone nondecreasing across every degradation channel
(`η_0`, Law I Jacobian uncertainty, `Δ_II`, `Δ_III`, `Δ_IV`, `A_obs`, `1 / ζ`). -/
theorem xt2_etaEff_mono (B₁ B₂ : XT2Budget)
    (heta0 : B₁.eta0 ≤ B₂.eta0)
    (hgauge : epsNoncompactJac B₁.gauge ≤ epsNoncompactJac B₂.gauge)
    (haObs : B₁.aObs ≤ B₂.aObs)
    (hdII : B₁.deltaII ≤ B₂.deltaII)
    (hdIII : B₁.deltaIII ≤ B₂.deltaIII)
    (hdIV : B₁.deltaIV ≤ B₂.deltaIV)
    (hzeta : B₂.zetaFail ≤ B₁.zetaFail) :
    0 ≤ etaEff B₁ ∧ etaEff B₁ ≤ etaEff B₂ := by
  have hd1_nn : 0 ≤ deltaIGreedy B₁ := by
    unfold deltaIGreedy
    linarith [B₁.hdeltaII_nn, B₁.hdeltaIII_nn, B₁.hdeltaIV_nn]
  have hd12 : deltaIGreedy B₁ ≤ deltaIGreedy B₂ := by
    unfold deltaIGreedy
    linarith
  have h2z2_pos : 0 < 2 * B₂.zetaFail := by linarith [B₂.hzeta_pos]
  have h2z1_pos : 0 < 2 * B₁.zetaFail := by linarith [B₁.hzeta_pos]
  have hdiv1 : deltaIGreedy B₁ / (2 * B₁.zetaFail) ≤ deltaIGreedy B₁ / (2 * B₂.zetaFail) :=
    div_le_div_of_nonneg_left hd1_nn h2z2_pos (by linarith)
  have hdiv2 : deltaIGreedy B₁ / (2 * B₂.zetaFail) ≤ deltaIGreedy B₂ / (2 * B₂.zetaFail) :=
    div_le_div_of_nonneg_right hd12 h2z2_pos.le
  have hsqrt : Real.sqrt (deltaIGreedy B₁ / (2 * B₁.zetaFail)) ≤
      Real.sqrt (deltaIGreedy B₂ / (2 * B₂.zetaFail)) :=
    Real.sqrt_le_sqrt (le_trans hdiv1 hdiv2)
  have hinfo1_nn : 0 ≤ etaInfo B₁.aObs (deltaIGreedy B₁) B₁.zetaFail :=
    mul_nonneg B₁.haObs_nn (Real.sqrt_nonneg _)
  have hinfo12 : etaInfo B₁.aObs (deltaIGreedy B₁) B₁.zetaFail ≤
      etaInfo B₂.aObs (deltaIGreedy B₂) B₂.zetaFail := by
    unfold etaInfo
    have hstep1 : B₁.aObs * Real.sqrt (deltaIGreedy B₁ / (2 * B₁.zetaFail)) ≤
        B₁.aObs * Real.sqrt (deltaIGreedy B₂ / (2 * B₂.zetaFail)) :=
      mul_le_mul_of_nonneg_left hsqrt B₁.haObs_nn
    have hstep2 : B₁.aObs * Real.sqrt (deltaIGreedy B₂ / (2 * B₂.zetaFail)) ≤
        B₂.aObs * Real.sqrt (deltaIGreedy B₂ / (2 * B₂.zetaFail)) :=
      mul_le_mul_of_nonneg_right haObs (Real.sqrt_nonneg (deltaIGreedy B₂ / (2 * B₂.zetaFail)))
    exact le_trans hstep1 hstep2
  have hnn : 0 ≤ etaEff B₁ := by
    unfold etaEff
    linarith [B₁.heta0_nn, epsNoncompactJac_nonneg B₁.gauge, hinfo1_nn]
  have hle : etaEff B₁ ≤ etaEff B₂ := by
    unfold etaEff
    linarith
  exact ⟨hnn, hle⟩

/-- **Law IV `AxiomSlotTheoryB` Substitution into `etaEff` (`xt2_law4_slot_upper_bounds`)**:
Connects `AxiomSlotTheoryB` Derived Theorem D3 directly into `etaEff`, cleanly separating:
1. Unconditional `Theory B-1780` upper bound (`deltaIVUncond`, NOT `CONDITIONAL_ON_THEORY_B`);
2. Critical `AxiomSlotTheoryB` upper bound (`deltaIVCrit`, `CONDITIONAL_ON_THEORY_B`). -/
theorem xt2_law4_slot_upper_bounds (B : XT2Budget)
    (huncond : B.deltaIV ≤ deltaIVUncond B.slot B.oOpt B.delta0)
    (hcrit : B.deltaIV ≤ deltaIVCrit B.slot B.oOpt B.delta0) :
    (etaEff B ≤ B.eta0 + epsNoncompactJac B.gauge +
      etaInfo B.aObs (B.deltaII + B.deltaIII + deltaIVUncond B.slot B.oOpt B.delta0) B.zetaFail) ∧
    (etaEff B ≤ B.eta0 + epsNoncompactJac B.gauge +
      etaInfo B.aObs (B.deltaII + B.deltaIII + deltaIVCrit B.slot B.oOpt B.delta0) B.zetaFail) := by
  have h2z : 0 < 2 * B.zetaFail := by linarith [B.hzeta_pos]
  refine ⟨?_, ?_⟩
  · unfold etaEff etaInfo deltaIGreedy
    have hdiv : (B.deltaII + B.deltaIII + B.deltaIV) / (2 * B.zetaFail) ≤
        (B.deltaII + B.deltaIII + deltaIVUncond B.slot B.oOpt B.delta0) / (2 * B.zetaFail) :=
      div_le_div_of_nonneg_right (by linarith) h2z.le
    have hsq := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) B.haObs_nn
    linarith
  · unfold etaEff etaInfo deltaIGreedy
    have hdiv : (B.deltaII + B.deltaIII + B.deltaIV) / (2 * B.zetaFail) ≤
        (B.deltaII + B.deltaIII + deltaIVCrit B.slot B.oOpt B.delta0) / (2 * B.zetaFail) :=
      div_le_div_of_nonneg_right (by linarith) h2z.le
    have hsq := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) B.haObs_nn
    linarith

/-- **Risk Monotonicity & Low-Rank Penalty Nonnegativity (`xt2_beta_mono`)**:
1. `betaRisk` is monotone nondecreasing in both `δ_{F_0}` and `η`;
2. Whenever `dualNormRankR lam ≤ dualNormFull lam` (Eckart–Young–Mirsky Ky Fan inequality),
   `betaRisk ≤ betaRankRisk` (proving `γ_rank^{low} = β^{(r)} - β ≥ 0`). -/
theorem xt2_beta_mono {Λ : Type*} (Lam : Finset Λ) (hLam : Lam.Nonempty)
    (projTerm dualNormFull dualNormRankR : Λ → ℝ)
    (rBall lLip d1 d2 eta1 eta2 : ℝ)
    (hr : 0 ≤ rBall) (hL : 0 < lLip)
    (hd : d1 ≤ d2) (heta : eta1 ≤ eta2)
    (hkyfan : ∀ lam ∈ Lam, dualNormRankR lam ≤ dualNormFull lam) :
    (betaRisk Lam hLam projTerm dualNormFull rBall lLip d1 eta1 ≤
      betaRisk Lam hLam projTerm dualNormFull rBall lLip d2 eta2) ∧
    (betaRisk Lam hLam projTerm dualNormFull rBall lLip d2 eta2 ≤
      betaRankRisk Lam hLam projTerm dualNormRankR rBall lLip d2 eta2) := by
  refine ⟨?_, ?_⟩
  · refine Finset.sup'_le hLam _ (fun lam hmem => ?_)
    have hphi : radialConjugate rBall lLip (dualNormFull lam - eta2) ≤
        radialConjugate rBall lLip (dualNormFull lam - eta1) :=
      radialConjugate_mono hr hL (by linarith)
    have hface : dualFaceRisk rBall lLip d1 eta1 (projTerm lam) (dualNormFull lam) ≤
        dualFaceRisk rBall lLip d2 eta2 (projTerm lam) (dualNormFull lam) := by
      unfold dualFaceRisk
      exact max_le (le_max_left 0 _) (le_trans (by linarith) (le_max_right 0 _))
    exact le_trans hface (Finset.le_sup' (f := fun l =>
      dualFaceRisk rBall lLip d2 eta2 (projTerm l) (dualNormFull l)) hmem)
  · refine Finset.sup'_le hLam _ (fun lam hmem => ?_)
    have hphi : radialConjugate rBall lLip (dualNormRankR lam - eta2) ≤
        radialConjugate rBall lLip (dualNormFull lam - eta2) :=
      radialConjugate_mono hr hL (by linarith [hkyfan lam hmem])
    have hface : dualFaceRisk rBall lLip d2 eta2 (projTerm lam) (dualNormFull lam) ≤
        dualFaceRisk rBall lLip d2 eta2 (projTerm lam) (dualNormRankR lam) := by
      unfold dualFaceRisk
      exact max_le (le_max_left 0 _) (le_trans (by linarith) (le_max_right 0 _))
    exact le_trans hface (Finset.le_sup' (f := fun l =>
      dualFaceRisk rBall lLip d2 eta2 (projTerm l) (dualNormRankR l)) hmem)

/-- **Stage A — Exact Necessary-and-Sufficient Risk-Freeze Cutoff (`xt2_exact_iff_cutoff`)**:
For `R > 0`, `L_lip > 0`, `distZero > 0`, and unique zero-edit normal `λ_0 ∈ Lam` attaining
`projTerm λ_0 = distZero` with dual norm `η_crit`:
`β(δ_{F_0}, η) = distZero + δ_{F_0}` **if and only if** `η_crit ≤ η` (GUT-03 Exact Cutoff). -/
theorem xt2_exact_iff_cutoff {Λ : Type*} (Lam : Finset Λ) (hLam : Lam.Nonempty)
    (projTerm dualNorm : Λ → ℝ) (lam0 : Λ) (hlam0 : lam0 ∈ Lam)
    (rBall lLip distZero deltaF0Val etaCrit etaVal : ℝ)
    (hr : 0 < rBall) (hL : 0 < lLip) (hdist : 0 < distZero) (hdF0 : 0 ≤ deltaF0Val)
    (hmax : ∀ lam ∈ Lam, projTerm lam ≤ distZero)
    (hlam0_proj : projTerm lam0 = distZero)
    (hlam0_norm : dualNorm lam0 = etaCrit)
    (huniq : ∀ lam ∈ Lam, projTerm lam < distZero ∨ dualNorm lam = etaCrit) :
    betaRisk Lam hLam projTerm dualNorm rBall lLip deltaF0Val etaVal = distZero + deltaF0Val ↔
      etaCrit ≤ etaVal := by
  have hpos_sum : 0 < distZero + deltaF0Val := by linarith
  constructor
  · intro heq
    by_contra hnot
    have hlt_eta : etaVal < etaCrit := lt_of_not_ge hnot
    have hstrict : betaRisk Lam hLam projTerm dualNorm rBall lLip deltaF0Val etaVal <
        distZero + deltaF0Val := by
      refine finset_sup'_lt_of_forall_lt Lam hLam _ _ (fun lam hmem => ?_)
      unfold dualFaceRisk
      rcases huniq lam hmem with hproj_lt | hnorm_eq
      · have hphi_nn : 0 ≤ radialConjugate rBall lLip (dualNorm lam - etaVal) :=
          radialConjugate_nonneg hr.le hL
        exact max_lt hpos_sum (by linarith)
      · have hphi_pos : 0 < radialConjugate rBall lLip (dualNorm lam - etaVal) := by
          rw [hnorm_eq]
          exact radialConjugate_pos_of_pos hr hL (sub_pos.mpr hlt_eta)
        have hp_le := hmax lam hmem
        exact max_lt hpos_sum (by linarith)
    linarith
  · intro hcut
    apply le_antisymm
    · refine Finset.sup'_le hLam _ (fun lam hmem => ?_)
      unfold dualFaceRisk
      have hphi_nn : 0 ≤ radialConjugate rBall lLip (dualNorm lam - etaVal) :=
        radialConjugate_nonneg hr.le hL
      have hp_le := hmax lam hmem
      exact max_le hpos_sum.le (by linarith)
    · have h0 := Finset.le_sup' (f := fun lam =>
        dualFaceRisk rBall lLip deltaF0Val etaVal (projTerm lam) (dualNorm lam)) hlam0
      have hphi0 : radialConjugate rBall lLip (dualNorm lam0 - etaVal) = 0 := by
        rw [hlam0_norm]
        exact radialConjugate_eq_zero_of_nonpos hr.le (sub_nonpos.mpr hcut)
      have hval0 : dualFaceRisk rBall lLip deltaF0Val etaVal (projTerm lam0) (dualNorm lam0) =
          distZero + deltaF0Val := by
        unfold dualFaceRisk
        rw [hlam0_proj, hphi0, sub_zero, max_eq_right hpos_sum.le]
      unfold betaRisk
      rw [← hval0]
      exact h0

/-- **Stage A/B — Rank-`r` LoRA Early Freeze & Complete Spectral Cutoff Chain
(`xt2_rank_r_zero_edit_cutoff`)**:
1. Certifies the complete ordered spectral cutoff chain
   `η_{crit}^{exact,(r)} ≤ η_{crit}^{exact} ≤ ‖J‖_op` and `η_{crit}^{exact,(r)} ≤ ‖J‖_{op,(r)} ≤ ‖J‖_op`;
2. Whenever `η_{crit}^{exact,(r)} ≤ η_eff`, rank-`r` risk `β^{(r)}` freezes identically at
   `distZero + δ_{F_0}`;
3. Whenever `‖J‖_op ≤ η_eff`, the Brouwer optimal edit radius `optRadius` collapses identically
   to `0` for every normal `λ` with `‖Jᵀ λ‖_2 ≤ ‖J‖_op`;
4. In the intermediate window `η_{crit}^{exact,(r)} ≤ η_eff < η_{crit}^{exact}` (`R > 0`,
   `distZero > 0`), rank-`r` LoRA is ALREADY frozen at `distZero + δ_{F_0}` while full-rank
   editing remains strictly active (`β < distZero + δ_{F_0}`). -/
theorem xt2_rank_r_zero_edit_cutoff {Λ : Type*} (B : XT2Budget)
    (Lam : Finset Λ) (hLam : Lam.Nonempty)
    (projTerm dualNormFull dualNormRankR : Λ → ℝ) (lam0 : Λ) (hlam0 : lam0 ∈ Lam)
    (hr : 0 < B.rBall) (hdist : 0 < B.distZero)
    (hmax : ∀ lam ∈ Lam, projTerm lam ≤ B.distZero)
    (hlam0_proj : projTerm lam0 = B.distZero)
    (hlam0_full : dualNormFull lam0 = B.etaCritExact)
    (hlam0_rank : dualNormRankR lam0 = B.etaCritExactRankR)
    (huniq_full : ∀ lam ∈ Lam, projTerm lam < B.distZero ∨ dualNormFull lam = B.etaCritExact)
    (huniq_rank : ∀ lam ∈ Lam, projTerm lam < B.distZero ∨ dualNormRankR lam = B.etaCritExactRankR) :
    (B.etaCritExactRankR ≤ B.etaCritExact ∧ B.etaCritExact ≤ B.opNormJ ∧
      B.etaCritExactRankR ≤ B.opNormRankR ∧ B.opNormRankR ≤ B.opNormJ) ∧
    (B.etaCritExactRankR ≤ etaEff B →
      betaRankRisk Lam hLam projTerm dualNormRankR B.rBall B.lLip (deltaF0 B) (etaEff B) =
        B.distZero + deltaF0 B) ∧
    (B.opNormJ ≤ etaEff B → ∀ d : ℝ, d ≤ B.opNormJ →
      optRadius B.rBall B.lLip (d - etaEff B) = 0) ∧
    (B.etaCritExactRankR ≤ etaEff B → etaEff B < B.etaCritExact →
      betaRankRisk Lam hLam projTerm dualNormRankR B.rBall B.lLip (deltaF0 B) (etaEff B) =
        B.distZero + deltaF0 B ∧
      betaRisk Lam hLam projTerm dualNormFull B.rBall B.lLip (deltaF0 B) (etaEff B) <
        B.distZero + deltaF0 B) := by
  have hdF0_nn : 0 ≤ deltaF0 B := epsNoncompact0_nonneg B.gauge
  have hiff_rank := xt2_exact_iff_cutoff Lam hLam projTerm dualNormRankR lam0 hlam0
    B.rBall B.lLip B.distZero (deltaF0 B) B.etaCritExactRankR (etaEff B)
    hr B.hlLip_pos hdist hdF0_nn hmax hlam0_proj hlam0_rank huniq_rank
  have hiff_full := xt2_exact_iff_cutoff Lam hLam projTerm dualNormFull lam0 hlam0
    B.rBall B.lLip B.distZero (deltaF0 B) B.etaCritExact (etaEff B)
    hr B.hlLip_pos hdist hdF0_nn hmax hlam0_proj hlam0_full huniq_full
  refine ⟨⟨B.hetaCritRankR_le_exact, B.hetaCritExact_le_op,
      B.hetaCritRankR_le_opRankR, B.hopNormRankR_le⟩,
    fun hcut => hiff_rank.mpr hcut, ?_, ?_⟩
  · intro hop d hd
    unfold optRadius
    have hnonpos : d - etaEff B ≤ 0 := by linarith
    rw [max_eq_left hnonpos, zero_div, min_eq_right hr.le]
  · intro hcut_rank hlt_full
    refine ⟨hiff_rank.mpr hcut_rank, ?_⟩
    have hle_full :
        betaRisk Lam hLam projTerm dualNormFull B.rBall B.lLip (deltaF0 B) (etaEff B) ≤
          B.distZero + deltaF0 B := by
      refine Finset.sup'_le hLam _ (fun lam hmem => ?_)
      unfold dualFaceRisk
      have hphi_nn := radialConjugate_nonneg hr.le B.hlLip_pos (s := dualNormFull lam - etaEff B)
      exact max_le (by linarith) (by linarith [hmax lam hmem])
    have hne : betaRisk Lam hLam projTerm dualNormFull B.rBall B.lLip (deltaF0 B) (etaEff B) ≠
        B.distZero + deltaF0 B := fun heq => (not_le_of_gt hlt_full) (hiff_full.mp heq)
    exact lt_of_le_of_ne hle_full hne

/-! ## Section 5: 5/5 Removal-Test Non-Vacuity & Acyclic `COR-XT2-CAL` -/

/-- **Theorem XT-2 Five-Law Removal-Test Strict Non-Vacuity (`xt2_five_law_removal_tests`)**:
In any active coupled experiment (`0 < R`, `0 < A_obs`, `0 < ε_{Law I, Jac}`, `0 < Δ_II`,
`0 < Δ_III`, `0 < Δ_IV`, `η_eff < η_{crit}^{exact}`, `η_{crit}^{exact,(r)} < η_{crit}^{exact}`,
and positive active residual `0 < distZero + δ_{F_0} - Φ_R(η_{crit}^{exact} - η_eff)`):
dropping ANY ONE of the 5 Laws strictly underestimates the true worst-case risk (`0 < gap`):
- **RT-1 (Drop Law I):** `ε_{Law I, Jac} ↦ 0` strictly underestimates `dualFaceRisk`;
- **RT-2 (Drop Law II):** `Δ_II ↦ 0` strictly underestimates `dualFaceRisk`;
- **RT-3 (Drop Law III):** `Δ_III ↦ 0` strictly underestimates `dualFaceRisk`;
- **RT-4 (Drop Law IV):** `Δ_IV ↦ 0` strictly underestimates `dualFaceRisk`;
- **RT-5 (Drop Law V Rank-`r`):** replacing `η_{crit}^{exact,(r)}` by full-rank `η_{crit}^{exact}`
  strictly underestimates rank-`r` `dualFaceRisk`. -/
theorem xt2_five_law_removal_tests (B : XT2Budget)
    (hr : 0 < B.rBall) (haObs : 0 < B.aObs)
    (hLawI : 0 < epsNoncompactJac B.gauge)
    (hLawII : 0 < B.deltaII) (hLawIII : 0 < B.deltaIII) (hLawIV : 0 < B.deltaIV)
    (hactive : etaEff B < B.etaCritExact)
    (hrank_gap : B.etaCritExactRankR < B.etaCritExact)
    (hpos_full : 0 < B.distZero + deltaF0 B -
      radialConjugate B.rBall B.lLip (B.etaCritExact - etaEff B)) :
    let d0 := deltaF0 B
    let etaFull := etaEff B
    let etaNoI := B.eta0 + etaInfo B.aObs (deltaIGreedy B) B.zetaFail
    let etaNoII := B.eta0 + epsNoncompactJac B.gauge +
      etaInfo B.aObs (B.deltaIII + B.deltaIV) B.zetaFail
    let etaNoIII := B.eta0 + epsNoncompactJac B.gauge +
      etaInfo B.aObs (B.deltaII + B.deltaIV) B.zetaFail
    let etaNoIV := B.eta0 + epsNoncompactJac B.gauge +
      etaInfo B.aObs (B.deltaII + B.deltaIII) B.zetaFail
    let riskFull := dualFaceRisk B.rBall B.lLip d0 etaFull B.distZero B.etaCritExact
    let riskRankR := dualFaceRisk B.rBall B.lLip d0 etaFull B.distZero B.etaCritExactRankR
    dualFaceRisk B.rBall B.lLip d0 etaNoI B.distZero B.etaCritExact < riskFull ∧
    dualFaceRisk B.rBall B.lLip d0 etaNoII B.distZero B.etaCritExact < riskFull ∧
    dualFaceRisk B.rBall B.lLip d0 etaNoIII B.distZero B.etaCritExact < riskFull ∧
    dualFaceRisk B.rBall B.lLip d0 etaNoIV B.distZero B.etaCritExact < riskFull ∧
    riskFull < riskRankR := by
  dsimp only
  have h2z : 0 < 2 * B.zetaFail := by linarith [B.hzeta_pos]
  have hstep : ∀ etaDrop : ℝ, etaDrop < etaEff B →
      dualFaceRisk B.rBall B.lLip (deltaF0 B) etaDrop B.distZero B.etaCritExact <
        dualFaceRisk B.rBall B.lLip (deltaF0 B) (etaEff B) B.distZero B.etaCritExact := by
    intro etaDrop hlt
    have hs1 : 0 ≤ B.etaCritExact - etaEff B := sub_nonneg.mpr hactive.le
    have hs12 : B.etaCritExact - etaEff B < B.etaCritExact - etaDrop := by linarith
    have hphi := radialConjugate_strictMono hr B.hlLip_pos hs1 hs12
    unfold dualFaceRisk
    rw [max_eq_right hpos_full.le]
    exact max_lt hpos_full (by linarith)
  have hlt_noI : B.eta0 + etaInfo B.aObs (deltaIGreedy B) B.zetaFail < etaEff B := by
    unfold etaEff
    linarith
  have hlt_info : ∀ dSub : ℝ, 0 ≤ dSub → dSub < deltaIGreedy B →
      B.eta0 + epsNoncompactJac B.gauge + etaInfo B.aObs dSub B.zetaFail < etaEff B := by
    intro dSub hdSub_nn hdSub_lt
    unfold etaEff etaInfo
    have hdiv : dSub / (2 * B.zetaFail) < deltaIGreedy B / (2 * B.zetaFail) :=
      div_lt_div_of_pos_right hdSub_lt h2z
    have hsq : Real.sqrt (dSub / (2 * B.zetaFail)) <
        Real.sqrt (deltaIGreedy B / (2 * B.zetaFail)) :=
      Real.sqrt_lt_sqrt (div_nonneg hdSub_nn h2z.le) hdiv
    have hmul := mul_lt_mul_of_pos_left hsq haObs
    linarith
  have hlt_noII := hlt_info (B.deltaIII + B.deltaIV)
    (by linarith [B.hdeltaIII_nn, B.hdeltaIV_nn])
    (by unfold deltaIGreedy; linarith [hLawII])
  have hlt_noIII := hlt_info (B.deltaII + B.deltaIV)
    (by linarith [B.hdeltaII_nn, B.hdeltaIV_nn])
    (by unfold deltaIGreedy; linarith [hLawIII])
  have hlt_noIV := hlt_info (B.deltaII + B.deltaIII)
    (by linarith [B.hdeltaII_nn, B.hdeltaIII_nn])
    (by unfold deltaIGreedy; linarith [hLawIV])
  refine ⟨hstep _ hlt_noI, hstep _ hlt_noII, hstep _ hlt_noIII, hstep _ hlt_noIV, ?_⟩
  have hphi_rank :
      radialConjugate B.rBall B.lLip (B.etaCritExactRankR - etaEff B) <
        radialConjugate B.rBall B.lLip (B.etaCritExact - etaEff B) := by
    rcases le_or_gt (B.etaCritExactRankR - etaEff B) 0 with hnonpos | hpos
    · rw [radialConjugate_eq_zero_of_nonpos hr.le hnonpos]
      exact radialConjugate_pos_of_pos hr B.hlLip_pos (sub_pos.mpr hactive)
    · exact radialConjugate_strictMono hr B.hlLip_pos hpos.le (by linarith)
  unfold dualFaceRisk
  have hpos_rank : 0 < B.distZero + deltaF0 B -
      radialConjugate B.rBall B.lLip (B.etaCritExactRankR - etaEff B) := by
    linarith
  rw [max_eq_right hpos_full.le, max_eq_right hpos_rank.le]
  linarith

/-- **Corollary XT-2.Cal (`cor_xt2_cal_acyclic_safety`)**:
Non-circular 2-stage composition of Law V trust-region editing with GUT-11 conformal calibration
(closing Tension T-04, valid for both centered `δ_{F_0} = 0` and general `δ_{F_0} ≥ 0` edits):
1. Pre-edit Stage 1 fixes radius `R = B.rBall` BEFORE selecting `u`, bounding every realized
   displacement `δ_{F_0} + (‖J‖_op + η_eff) ‖u‖ + (L_lip/2) ‖u‖^2 ≤ Δ_F(R)`;
2. Under TV sensitivity `lTV ≥ 0`, every Stage 2 edit `‖u‖ ≤ R` obeys
   `Δα_shift(u) ≤ min(1, lTV * Δ_F(R))`, yielding the deployed post-edit selective safety lower
   bound with zero circularity and explicit OOD separation guard (`M-013`). -/
theorem cor_xt2_cal_acyclic_safety (B : XT2Budget)
    (lTV uNorm piOod alphaEff deltaEff alphaNov deltaShiftOod : ℝ)
    (hlTV : 0 ≤ lTV) (hu0 : 0 ≤ uNorm) (huR : uNorm ≤ B.rBall)
    (_hpi0 : 0 ≤ piOod) (hpi1 : piOod ≤ 1) :
    let deltaFR := deltaF0 B + (B.opNormJ + etaEff B) * B.rBall + (B.lLip / 2) * B.rBall ^ 2
    let shiftU :=
      min 1 (lTV * (deltaF0 B + (B.opNormJ + etaEff B) * uNorm + (B.lLip / 2) * uNorm ^ 2))
    let shiftCap := min 1 (lTV * deltaFR)
    (shiftU ≤ shiftCap) ∧
    (1 - (1 - piOod) * (alphaEff + deltaEff + shiftCap) -
        piOod * min 1 (alphaNov + deltaShiftOod) ≤
      1 - (1 - piOod) * (alphaEff + deltaEff + shiftU) -
        piOod * min 1 (alphaNov + deltaShiftOod)) := by
  dsimp only
  have hop_nn : 0 ≤ B.opNormJ := le_trans B.hopNormRankR_nn B.hopNormRankR_le
  have heta_nn : 0 ≤ etaEff B :=
    (xt2_etaEff_mono B B (le_refl _) (le_refl _) (le_refl _) (le_refl _) (le_refl _)
      (le_refl _) (le_refl _)).1
  have hdisp :
      deltaF0 B + (B.opNormJ + etaEff B) * uNorm + (B.lLip / 2) * uNorm ^ 2 ≤
        deltaF0 B + (B.opNormJ + etaEff B) * B.rBall + (B.lLip / 2) * B.rBall ^ 2 := by
    have h1 : (B.opNormJ + etaEff B) * uNorm ≤ (B.opNormJ + etaEff B) * B.rBall :=
      mul_le_mul_of_nonneg_left huR (by linarith)
    have h2 : uNorm ^ 2 ≤ B.rBall ^ 2 := by nlinarith
    have h3 : (B.lLip / 2) * uNorm ^ 2 ≤ (B.lLip / 2) * B.rBall ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by linarith [B.hlLip_pos])
    linarith
  have hmul :
      lTV * (deltaF0 B + (B.opNormJ + etaEff B) * uNorm + (B.lLip / 2) * uNorm ^ 2) ≤
        lTV * (deltaF0 B + (B.opNormJ + etaEff B) * B.rBall + (B.lLip / 2) * B.rBall ^ 2) :=
    mul_le_mul_of_nonneg_left hdisp hlTV
  have hshift :
      min 1 (lTV * (deltaF0 B + (B.opNormJ + etaEff B) * uNorm + (B.lLip / 2) * uNorm ^ 2)) ≤
        min 1 (lTV * (deltaF0 B + (B.opNormJ + etaEff B) * B.rBall +
          (B.lLip / 2) * B.rBall ^ 2)) :=
    le_min (min_le_left _ _) (le_trans (min_le_right _ _) hmul)
  have h1mpi : 0 ≤ 1 - piOod := sub_nonneg.mpr hpi1
  have hlin : (1 - piOod) * (alphaEff + deltaEff +
      min 1 (lTV * (deltaF0 B + (B.opNormJ + etaEff B) * uNorm + (B.lLip / 2) * uNorm ^ 2))) ≤
      (1 - piOod) * (alphaEff + deltaEff +
      min 1 (lTV * (deltaF0 B + (B.opNormJ + etaEff B) * B.rBall +
        (B.lLip / 2) * B.rBall ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) h1mpi
  exact ⟨hshift, by linarith⟩

end EMFFUnified.TransferXT2
