/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import EMFFUnified.TransferXT2
public import EMFFUnified.StreamingXT3
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Theorem XT-4 Distributed Multi-Node Cooperative Five-Law Coupling (`EMFFUnified/DistributedXT4.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization of GUT-10 Wave 3
(`modules/GUT_10_W3_theorem_xt4_distributed_five_law_coupling.md`), unifying:
- `GUT-03` Wave 3 distributed forgetting-synergy & factor-2 encoding wall (`THM-DIST-FACTOR2-WALL`),
- `GUT-02` Wave 3 asynchronous LO CFO+SFO Stone modulus (`THM-I-NC-PA-SFO`),
- `GUT-12` Wave 4 multi-node space-time-frequency array peeling & phase-coherence guard, and
- `GUT-09` Wave 2/3 multi-layer Schur / Stiefel-Cayley curvature drift into `THM-XT4` and
  `COR-XT4-COOP-UNLOCK`:

1. `DistributedNetworkBudget`: $N_{\mathrm{node}}$-node cooperative network budget with
   rate-limited fronthaul links (`bits` converted via `Real.log 2`, honoring `M-024`),
   distributed encoding wall, asynchronous LO + consensus staleness, and intersected
   safety-cone geometry.
2. Exact distributed information decomposition & fronthaul capacity floor
   (`xt4_info_balance_and_fronthaul_floor`) + exact $N_{\mathrm{node}} = 1$ degeneration
   (`xt4_k1_degeneration_to_single_node`).
3. Node-local safety-cone intersection dominance (`xt4_safety_cone_intersection_dominance`).
4. **Cooperative Phase-Unlocking Theorem (`COR-XT4-COOP-UNLOCK`)**: exact IFF unlocking
   criterion (`xt4_coop_phase_unlocking_iff`), exact minimal fronthaul bit-rate floor
   $B_{\mathrm{link}}^\star$ and $b_{\mathrm{link}}^\star$ (`xt4_minimal_fronthaul_bitrate_floor`),
   irreversible sync/gauge lockout (`xt4_irreversible_sync_lockout`), strict super-additive
   unlocking over individually frozen nodes (`xt4_superadditive_coop_unlock_witness`), and
   distributed-wall / rank-$r$ unlocking taxes (`xt4_distributed_wall_and_rank_unlocking_tax`).
5. All 4/4 non-vacuous Distributed Removal Tests (`xt4_distributed_removal_tests_1_to_3` and
   `xt4_drt_coop_4_cone_shrinkage_witness`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, zero custom axioms,
and zero `unusedVariables` warnings.
-/

@[expose] public section

namespace EMFFUnified.DistributedXT4

open EMFFUnified.TransferXT2
open EMFFUnified.StreamingXT3

/-! ## Section 1: Distributed Multi-Node Five-Law Network Budget & Exact Balance -/

/-- Cooperative $N_{\mathrm{node}}$-node SDR network budget coupling Laws I–V across
rate-limited fronthaul links (`bits` via `Real.log 2`), asynchronous LO CFO/SFO &
consensus staleness, distributed encoding wall, and intersected node-local safety cones. -/
structure DistributedNetworkBudget where
  /-- Number of cooperative SDR sensor nodes `N_node > 0` (cast to `ℝ`). -/
  nNodes : ℝ
  /-- Total fronthaul bit rate `B_link = ∑ b_{link,j} ≥ 0` (`bits/round`). -/
  bLinkTot : ℝ
  /-- Total joint mutual information `I_tot = I(Θ; X_{1:N}) ≥ 0` (`nats`). -/
  iTot : ℝ
  /-- Centralized `B_link`-bit optimal mutual information `I_cent(B_link)` (`nats`). -/
  iCent : ℝ
  /-- Distributed optimal mutual information `I_dist^{opt}(b_link)` (`nats`). -/
  iDistOpt : ℝ
  /-- Finite-depth local peeling residual `Δ_{III,peel}^{coop} ≥ 0` (`nats`). -/
  deltaIIIPeel : ℝ
  /-- Law IV greedy fronthaul/acquisition penalty `Δ_{IV}^{coop} ≥ 0` (`nats`). -/
  deltaIVGreedy : ℝ
  /-- Intrinsic + Law I local Jacobian uncertainty floor `η_0 + ε_{Law I}^{coop} ≥ 0`. -/
  etaBaseLocal : ℝ
  /-- Asynchronous LO (CFO+SFO) Stone error + consensus staleness `η_{sync,stale}^{coop} ≥ 0`. -/
  etaSyncStale : ℝ
  /-- Multi-layer Schur or Stiefel-Cayley retraction curvature drift `η_{Schur/Cay}^{coop} ≥ 0`. -/
  etaSchurCoop : ℝ
  /-- Cooperative baseline output drift floor `δ_{F_0}^{coop} ≥ 0`. -/
  deltaF0Coop : ℝ
  /-- Positive Jacobian observation Lipschitz constant `A_obs > 0`. -/
  aObs : ℝ
  /-- `M-026` cooperative failure budget `ζ_coop ∈ (0, 1]`. -/
  zetaCoop : ℝ
  /-- Global `C^{1,1}` curvature constant `L_lip > 0`. -/
  lLip : ℝ
  /-- Trust-ball radius `R > 0`. -/
  rBall : ℝ
  /-- Exact Stage A full-rank cutoff on intersected safety cone `η_crit^{coop} > 0`. -/
  etaCritCoop : ℝ
  /-- Exact Stage A rank-`r` LoRA cutoff `η_crit^{coop,(r)} ∈ [0, η_crit^{coop}]`. -/
  etaCritRankR : ℝ
  /-- Baseline distance to intersected safety cone `d_0^{coop} > 0`. -/
  distZeroCoop : ℝ
  /-- Positivity of `nNodes`. -/
  hnNodes_pos : 0 < nNodes
  /-- Nonnegativity of `bLinkTot`. -/
  hbLink_nn : 0 ≤ bLinkTot
  /-- Nonnegativity of `iTot`. -/
  hiTot_nn : 0 ≤ iTot
  /-- Centralized information cannot exceed total joint information. -/
  hiCent_le_tot : iCent ≤ iTot
  /-- Fronthaul bit-capacity ceiling `I_cent ≤ B_link * ln 2` (`M-024`). -/
  hiCent_le_cap : iCent ≤ bLinkTot * Real.log 2
  /-- Distributed encoding wall: `I_dist^{opt} ≤ I_cent`. -/
  hiDist_le_cent : iDistOpt ≤ iCent
  /-- Nonnegativity of `deltaIIIPeel`. -/
  hdeltaIII_nn : 0 ≤ deltaIIIPeel
  /-- Nonnegativity of `deltaIVGreedy`. -/
  hdeltaIV_nn : 0 ≤ deltaIVGreedy
  /-- Realized fused mutual information `I_dist^{opt} - Δ_III - Δ_IV ≥ 0`. -/
  hiFused_nn : 0 ≤ iDistOpt - deltaIIIPeel - deltaIVGreedy
  /-- Nonnegativity of `etaBaseLocal`. -/
  hetaBaseLocal_nn : 0 ≤ etaBaseLocal
  /-- Nonnegativity of `etaSyncStale`. -/
  hetaSync_nn : 0 ≤ etaSyncStale
  /-- Nonnegativity of `etaSchurCoop`. -/
  hetaSchur_nn : 0 ≤ etaSchurCoop
  /-- Nonnegativity of `deltaF0Coop`. -/
  hdF0_nn : 0 ≤ deltaF0Coop
  /-- Strict positivity of `aObs`. -/
  haObs_pos : 0 < aObs
  /-- Strict positivity of `zetaCoop`. -/
  hzeta_pos : 0 < zetaCoop
  /-- Upper bound `zetaCoop ≤ 1`. -/
  hzeta_le : zetaCoop ≤ 1
  /-- Strict positivity of `lLip`. -/
  hlLip_pos : 0 < lLip
  /-- Strict positivity of `rBall`. -/
  hrBall_pos : 0 < rBall
  /-- Strict positivity of `etaCritCoop`. -/
  hetaCrit_pos : 0 < etaCritCoop
  /-- Nonnegativity of `etaCritRankR`. -/
  hetaCritR_nn : 0 ≤ etaCritRankR
  /-- Eckart–Young–Mirsky rank cutoff ordering `η_crit^{(r)} ≤ η_crit`. -/
  hetaCritR_le : etaCritRankR ≤ etaCritCoop
  /-- Strict positivity of `distZeroCoop`. -/
  hd0_pos : 0 < distZeroCoop

/-- Centralized fronthaul rate-floor loss `Δ_{II,cent} = I_tot - I_cent` (`nats`). -/
def deltaIICent (D : DistributedNetworkBudget) : ℝ :=
  D.iTot - D.iCent

/-- Distributed encoding wall penalty `Δ_{dist,wall} = I_cent - I_dist^{opt}` (`nats`). -/
def deltaDistWall (D : DistributedNetworkBudget) : ℝ :=
  D.iCent - D.iDistOpt

/-- Realized fused mutual information `I(Θ; M_{1:N}) = I_dist^{opt} - Δ_III - Δ_IV` (`nats`). -/
def iFusedCoop (D : DistributedNetworkBudget) : ℝ :=
  D.iDistOpt - D.deltaIIIPeel - D.deltaIVGreedy

/-- Total cooperative residual information deficit `Δ_I^{coop} = I_tot - I_fused` (`nats`). -/
def deltaICoop (D : DistributedNetworkBudget) : ℝ :=
  D.iTot - iFusedCoop D

/-- Non-information cooperative baseline uncertainty `η_base^{coop}`. -/
def etaBaseCoop (D : DistributedNetworkBudget) : ℝ :=
  D.etaBaseLocal + D.etaSyncStale + D.etaSchurCoop

/-- Effective cooperative Jacobian uncertainty radius `η_eff^{coop}` (Laws I–V coupled). -/
noncomputable def etaEffCoop (D : DistributedNetworkBudget) : ℝ :=
  etaBaseCoop D + D.aObs * Real.sqrt (deltaICoop D / (2 * D.zetaCoop))

/-- Exact cooperative unlocking information threshold `I_unlock^{coop,*}(η_crit)` (`nats`). -/
noncomputable def iUnlockCoopStar
    (iTot zetaCoop aObs etaCrit etaBase : ℝ) : ℝ :=
  iTot - (2 * zetaCoop / aObs ^ 2) * (etaCrit - etaBase) ^ 2

/-- Minimal total fronthaul bit rate `B_link*(η_crit) = I_unlock^{coop,*} / ln 2` (`bits`). -/
noncomputable def bLinkTotStar
    (iTot zetaCoop aObs etaCrit etaBase : ℝ) : ℝ :=
  iUnlockCoopStar iTot zetaCoop aObs etaCrit etaBase / Real.log 2

/-- **Theorem XT-4(A) Exact Distributed Balance & Fronthaul Capacity Floor
(`xt4_info_balance_and_fronthaul_floor`)**:
1. `Δ_I^{coop}` decomposes identically as `Δ_{II,cent} + Δ_{dist,wall} + Δ_III + Δ_IV ≥ 0`;
2. Every component is nonnegative, and `Δ_I^{coop}` is bounded below by the exact
   `ln 2`-converted fronthaul rate floor `max 0 (I_tot - B_link * ln 2)`. -/
theorem xt4_info_balance_and_fronthaul_floor (D : DistributedNetworkBudget) :
    deltaICoop D = deltaIICent D + deltaDistWall D + D.deltaIIIPeel + D.deltaIVGreedy ∧
    0 ≤ deltaIICent D ∧
    0 ≤ deltaDistWall D ∧
    max 0 (D.iTot - D.bLinkTot * Real.log 2) ≤ deltaICoop D := by
  have hdecomp :
      deltaICoop D = deltaIICent D + deltaDistWall D + D.deltaIIIPeel + D.deltaIVGreedy := by
    unfold deltaICoop iFusedCoop deltaIICent deltaDistWall
    ring
  have hII_nn : 0 ≤ deltaIICent D := sub_nonneg.mpr D.hiCent_le_tot
  have hwall_nn : 0 ≤ deltaDistWall D := sub_nonneg.mpr D.hiDist_le_cent
  have htot_nn : 0 ≤ deltaICoop D := by
    rw [hdecomp]
    linarith [D.hdeltaIII_nn, D.hdeltaIV_nn]
  have hcap : D.iTot - D.bLinkTot * Real.log 2 ≤ deltaICoop D := by
    rw [hdecomp]
    unfold deltaIICent
    linarith [D.hiCent_le_cap, hwall_nn, D.hdeltaIII_nn, D.hdeltaIV_nn]
  exact ⟨hdecomp, hII_nn, hwall_nn, max_le htot_nn hcap⟩

/-- **Exact Single-Node Degeneration (`xt4_k1_degeneration_to_single_node`)**:
When `η_{sync,stale} = 0`, `η_{Schur/Cay} = 0`, and `Δ_{dist,wall} = 0`, `THM-XT4` reduces
identically to the single-node `THM-XT3` / `THM-XT2` uncertainty formula. -/
theorem xt4_k1_degeneration_to_single_node (D : DistributedNetworkBudget)
    (hsync : D.etaSyncStale = 0) (hschur : D.etaSchurCoop = 0)
    (hwall : D.iDistOpt = D.iCent) :
    etaBaseCoop D = D.etaBaseLocal ∧
    deltaICoop D = deltaIICent D + D.deltaIIIPeel + D.deltaIVGreedy ∧
    etaEffCoop D =
      D.etaBaseLocal +
        D.aObs * Real.sqrt ((deltaIICent D + D.deltaIIIPeel + D.deltaIVGreedy) / (2 * D.zetaCoop)) := by
  have hbase : etaBaseCoop D = D.etaBaseLocal := by
    unfold etaBaseCoop
    linarith
  have hdi : deltaICoop D = deltaIICent D + D.deltaIIIPeel + D.deltaIVGreedy := by
    unfold deltaICoop iFusedCoop deltaIICent
    linarith
  refine ⟨hbase, hdi, ?_⟩
  unfold etaEffCoop
  rw [hbase, hdi]

/-- **Distributed Safety-Cone Intersection Dominance (`xt4_safety_cone_intersection_dominance`)**:
Intersecting node-local safety cones `T_{K1} ∩ T_{K2}` takes the union/sum of polar supporting
normals (`Lam₁ ∪ Lam₂`), so the cooperative worst-case risk dominates the maximum of every
single-node worst-case risk (under exact `sup_F inf_u` order). -/
theorem xt4_safety_cone_intersection_dominance {Λ : Type*} [DecidableEq Λ]
    (Lam₁ Lam₂ : Finset Λ) (h₁ : Lam₁.Nonempty) (h₂ : Lam₂.Nonempty)
    (projTerm dualNorm : Λ → ℝ) (rBall lLip dF0 etaVal : ℝ) :
    max (betaRisk Lam₁ h₁ projTerm dualNorm rBall lLip dF0 etaVal)
        (betaRisk Lam₂ h₂ projTerm dualNorm rBall lLip dF0 etaVal) ≤
      betaRisk (Lam₁ ∪ Lam₂) (h₁.mono Finset.subset_union_left)
        projTerm dualNorm rBall lLip dF0 etaVal := by
  unfold betaRisk
  refine max_le ?_ ?_
  · refine Finset.sup'_le h₁ _ (fun lam hmem => ?_)
    exact Finset.le_sup' (f := fun l => dualFaceRisk rBall lLip dF0 etaVal (projTerm l) (dualNorm l))
      (Finset.mem_union_left Lam₂ hmem)
  · refine Finset.sup'_le h₂ _ (fun lam hmem => ?_)
    exact Finset.le_sup' (f := fun l => dualFaceRisk rBall lLip dF0 etaVal (projTerm l) (dualNorm l))
      (Finset.mem_union_right Lam₁ hmem)

/-! ## Section 2: Cooperative Phase-Unlocking Theorem (`COR-XT4-COOP-UNLOCK`) & Minimal `b_link*` -/

/-- **Cooperative Phase-Unlocking Exact IFF Theorem (`xt4_coop_phase_unlocking_iff`)**:
The fused $N_{\mathrm{node}}$-node network strictly unlocks (`η_eff^{coop} < η_crit`)
**if and only if** BOTH:
1. Non-information cooperative baseline obeys `η_base^{coop} < η_crit`; AND
2. Fused mutual information `I(Θ; M_{1:N})` strictly exceeds `I_unlock^{coop,*}(η_crit)` (`nats`). -/
theorem xt4_coop_phase_unlocking_iff
    {iTot iFused zetaCoop aObs etaCrit etaBase : ℝ}
    (haObs : 0 < aObs) (hzeta : 0 < zetaCoop) (hdI_nn : 0 ≤ iTot - iFused) :
    etaBase + aObs * Real.sqrt ((iTot - iFused) / (2 * zetaCoop)) < etaCrit ↔
      etaBase < etaCrit ∧
      iUnlockCoopStar iTot zetaCoop aObs etaCrit etaBase < iFused := by
  have hd_eq : iTot + 0 + 0 - iFused = iTot - iFused := by ring
  have hnn' : 0 ≤ iTot + 0 + 0 - iFused := by linarith
  have hstar :
      deltaIUnlockStar iTot 0 0 zetaCoop aObs etaCrit etaBase =
        iUnlockCoopStar iTot zetaCoop aObs etaCrit etaBase := by
    unfold deltaIUnlockStar iUnlockCoopStar
    ring
  have hxt3 := xt3_phase_unlocking_iff haObs hzeta hnn' (etaCrit := etaCrit) (etaBase := etaBase)
  rw [hd_eq, hstar] at hxt3
  exact hxt3

/-- **Exact Minimal Fronthaul Bit-Rate Floor (`xt4_minimal_fronthaul_bitrate_floor`)**:
Whenever the cooperative network unlocks (`η_eff^{coop} < η_crit`), total fronthaul capacity
`B_link` (`bits`) MUST strictly exceed `B_link*(η_crit) = I_unlock^{coop,*} / ln 2`, and
under symmetric per-node rate `b_link = B_link / N_node`, `b_link` MUST strictly exceed
`b_link*(η_crit) = B_link*(η_crit) / N_node` (`bits/node`). -/
theorem xt4_minimal_fronthaul_bitrate_floor (D : DistributedNetworkBudget) (bPerNode : ℝ)
    (hsym : D.bLinkTot = D.nNodes * bPerNode)
    (hunlock : etaEffCoop D < D.etaCritCoop) :
    bLinkTotStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) < D.bLinkTot ∧
    bLinkTotStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) / D.nNodes < bPerNode := by
  have hdecomp := xt4_info_balance_and_fronthaul_floor D
  have hdI_nn : 0 ≤ D.iTot - iFusedCoop D := by
    change 0 ≤ deltaICoop D
    exact le_trans (le_max_left _ _) hdecomp.2.2.2
  unfold etaEffCoop deltaICoop at hunlock
  have hiff := (xt4_coop_phase_unlocking_iff D.haObs_pos D.hzeta_pos hdI_nn
    (etaCrit := D.etaCritCoop) (etaBase := etaBaseCoop D)).mp hunlock
  have hfused_le_cap : iFusedCoop D ≤ D.bLinkTot * Real.log 2 := by
    unfold iFusedCoop
    linarith [D.hiDist_le_cent, D.hiCent_le_cap, D.hdeltaIII_nn, D.hdeltaIV_nn]
  have hlt_nats :
      iUnlockCoopStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) <
        D.bLinkTot * Real.log 2 :=
    lt_of_lt_of_le hiff.2 hfused_le_cap
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by linarith)
  have hB_lt :
      bLinkTotStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) < D.bLinkTot := by
    unfold bLinkTotStar
    exact (div_lt_iff₀ hlog2_pos).mpr hlt_nats
  have hb_lt :
      bLinkTotStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) / D.nNodes < bPerNode := by
    rw [div_lt_iff₀ D.hnNodes_pos, mul_comm bPerNode D.nNodes]
    linarith [hB_lt, hsym]
  exact ⟨hB_lt, hb_lt⟩

/-- **Irreversible Synchronization/Gauge Lockout (`xt4_irreversible_sync_lockout`)**:
Whenever asynchronous LO drift, consensus staleness, and Law I base errors already satisfy
`η_crit ≤ η_base^{coop}`, even infinite-capacity fronthaul (`Δ_I^{coop} = 0`) leaves the
cooperative network permanently frozen at `d_0^{coop} + δ_{F_0}^{coop}`. -/
theorem xt4_irreversible_sync_lockout (D : DistributedNetworkBudget)
    (hlock : D.etaCritCoop ≤ etaBaseCoop D) :
    D.etaCritCoop ≤ etaEffCoop D ∧
    dualFaceRisk D.rBall D.lLip D.deltaF0Coop (etaEffCoop D) D.distZeroCoop D.etaCritCoop =
      D.distZeroCoop + D.deltaF0Coop := by
  unfold etaEffCoop
  exact xt3_irreversible_gauge_drift_lockout D.haObs_pos.le D.hrBall_pos.le
    D.hd0_pos.le D.hdF0_nn hlock

/-- **Super-Additive Cooperative Phase-Unlocking Over Individually Frozen Nodes
(`xt4_superadditive_coop_unlock_witness`)**:
Whenever EVERY individual node `j ∈ Nodes` is frozen (`η_crit ≤ η_single j`) while the
fused cooperative network satisfies `η_eff^{coop} < η_crit`, every single node has face risk
pinned at `d_0 + δ_{F_0}` while cooperative fusion achieves strictly lower worst-case risk. -/
theorem xt4_superadditive_coop_unlock_witness {Node : Type*}
    (rBall lLip d0 dF0 etaCrit etaCoop : ℝ) (etaSingle : Node → ℝ)
    (hr : 0 < rBall) (hL : 0 < lLip) (hd0 : 0 < d0) (hdF0 : 0 ≤ dF0)
    (hall_frozen : ∀ j : Node, etaCrit ≤ etaSingle j)
    (hcoop_unlock : etaCoop < etaCrit) :
    (∀ j : Node, dualFaceRisk rBall lLip dF0 (etaSingle j) d0 etaCrit = d0 + dF0) ∧
    dualFaceRisk rBall lLip dF0 etaCoop d0 etaCrit < d0 + dF0 := by
  refine ⟨?_, ?_⟩
  · intro j
    unfold dualFaceRisk
    rw [radialConjugate_eq_zero_of_nonpos hr.le (by linarith [hall_frozen j])]
    rw [max_eq_right (by linarith)]
    ring
  · have hphi_pos : 0 < radialConjugate rBall lLip (etaCrit - etaCoop) :=
      radialConjugate_pos_of_pos hr hL (sub_pos.mpr hcoop_unlock)
    unfold dualFaceRisk
    exact max_lt (by linarith) (by linarith)

/-- **Distributed Encoding Wall & Low-Rank LoRA Unlocking Taxes
(`xt4_distributed_wall_and_rank_unlocking_tax`)**:
1. Under distributed encoding wall `Δ_{dist,wall}` + peeling `Δ_III` + greedy `Δ_IV`,
   cooperative unlocking requires centralized rate `I_cent` to strictly exceed
   `I_unlock^{coop,*} + Δ_{dist,wall} + Δ_III + Δ_IV` (`nats`);
2. Whenever `η_base ≤ η_crit^{(r)} < η_crit`, rank-`r` LoRA demands strictly more fused
   information than full-rank editing by the exact quadratic surplus `> 0` (`nats`). -/
theorem xt4_distributed_wall_and_rank_unlocking_tax (D : DistributedNetworkBudget)
    (hbase_r : etaBaseCoop D ≤ D.etaCritRankR) (hr_lt : D.etaCritRankR < D.etaCritCoop) :
    (etaEffCoop D < D.etaCritCoop ↔
      etaBaseCoop D < D.etaCritCoop ∧
      iUnlockCoopStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) +
        deltaDistWall D + D.deltaIIIPeel + D.deltaIVGreedy < D.iCent) ∧
    0 < iUnlockCoopStar D.iTot D.zetaCoop D.aObs D.etaCritRankR (etaBaseCoop D) -
        iUnlockCoopStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) := by
  have hdecomp := xt4_info_balance_and_fronthaul_floor D
  have hdI_nn : 0 ≤ D.iTot - iFusedCoop D := by
    change 0 ≤ deltaICoop D
    exact le_trans (le_max_left _ _) hdecomp.2.2.2
  have hiff := xt4_coop_phase_unlocking_iff D.haObs_pos D.hzeta_pos hdI_nn
    (etaCrit := D.etaCritCoop) (etaBase := etaBaseCoop D)
  have htax := (xt3_lowrank_unlocking_tax (dPrev := D.iTot) (dEvict := 0) (dArr := 0)
    D.haObs_pos D.hzeta_pos hbase_r hr_lt).2
  have heq1 :
      deltaIUnlockStar D.iTot 0 0 D.zetaCoop D.aObs D.etaCritRankR (etaBaseCoop D) =
        iUnlockCoopStar D.iTot D.zetaCoop D.aObs D.etaCritRankR (etaBaseCoop D) := by
    unfold deltaIUnlockStar iUnlockCoopStar; ring
  have heq2 :
      deltaIUnlockStar D.iTot 0 0 D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) =
        iUnlockCoopStar D.iTot D.zetaCoop D.aObs D.etaCritCoop (etaBaseCoop D) := by
    unfold deltaIUnlockStar iUnlockCoopStar; ring
  rw [heq1, heq2] at htax
  refine ⟨?_, htax⟩
  unfold etaEffCoop deltaICoop
  rw [hiff]
  unfold deltaDistWall iFusedCoop
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by linarith⟩

/-! ## Section 3: All 4/4 Non-Vacuous Distributed Removal Tests (`DRT-COOP-1..4`) -/

/-- **Distributed Removal Tests 1–3 (`xt4_distributed_removal_tests_1_to_3`)**:
In the strictly active positive-risk cooperative regime, dropping ANY ONE of:
1. **`DRT-COOP-1`:** Fronthaul compression loss `Δ_{II,cent} > 0`;
2. **`DRT-COOP-2`:** Asynchronous LO + consensus staleness `η_{sync,stale} > 0`;
3. **`DRT-COOP-3`:** Distributed encoding wall + Law IV greedy tax `Δ_{dist,wall} + Δ_IV > 0`
strictly underestimates the worst-case cooperative supporting-normal face risk. -/
theorem xt4_distributed_removal_tests_1_to_3 (D : DistributedNetworkBudget)
    (hactive : etaEffCoop D < D.etaCritCoop)
    (hpos_risk :
      0 < D.distZeroCoop + D.deltaF0Coop -
        radialConjugate D.rBall D.lLip (D.etaCritCoop - etaEffCoop D))
    (hcent_pos : 0 < deltaIICent D)
    (hsync_pos : 0 < D.etaSyncStale)
    (hwall_iv_pos : 0 < deltaDistWall D + D.deltaIVGreedy) :
    let etaNoLink :=
      etaBaseCoop D + D.aObs * Real.sqrt ((deltaDistWall D + D.deltaIIIPeel + D.deltaIVGreedy) / (2 * D.zetaCoop))
    let etaNoSync :=
      D.etaBaseLocal + D.etaSchurCoop + D.aObs * Real.sqrt (deltaICoop D / (2 * D.zetaCoop))
    let etaNoWallIV :=
      etaBaseCoop D + D.aObs * Real.sqrt ((deltaIICent D + D.deltaIIIPeel) / (2 * D.zetaCoop))
    dualFaceRisk D.rBall D.lLip D.deltaF0Coop etaNoLink D.distZeroCoop D.etaCritCoop <
      dualFaceRisk D.rBall D.lLip D.deltaF0Coop (etaEffCoop D) D.distZeroCoop D.etaCritCoop ∧
    dualFaceRisk D.rBall D.lLip D.deltaF0Coop etaNoSync D.distZeroCoop D.etaCritCoop <
      dualFaceRisk D.rBall D.lLip D.deltaF0Coop (etaEffCoop D) D.distZeroCoop D.etaCritCoop ∧
    dualFaceRisk D.rBall D.lLip D.deltaF0Coop etaNoWallIV D.distZeroCoop D.etaCritCoop <
      dualFaceRisk D.rBall D.lLip D.deltaF0Coop (etaEffCoop D) D.distZeroCoop D.etaCritCoop := by
  dsimp only
  have hdecomp := xt4_info_balance_and_fronthaul_floor D
  have hstep : ∀ etaSub : ℝ, etaSub < etaEffCoop D →
      dualFaceRisk D.rBall D.lLip D.deltaF0Coop etaSub D.distZeroCoop D.etaCritCoop <
        dualFaceRisk D.rBall D.lLip D.deltaF0Coop (etaEffCoop D) D.distZeroCoop D.etaCritCoop := by
    intro etaSub hlt
    have hs1_nn : 0 ≤ D.etaCritCoop - etaEffCoop D := sub_nonneg.mpr hactive.le
    have hphi_lt :
        radialConjugate D.rBall D.lLip (D.etaCritCoop - etaEffCoop D) <
          radialConjugate D.rBall D.lLip (D.etaCritCoop - etaSub) :=
      radialConjugate_strictMono D.hrBall_pos D.hlLip_pos hs1_nn (by linarith)
    unfold dualFaceRisk
    rw [max_eq_right hpos_risk.le]
    exact max_lt hpos_risk (by linarith)
  have h2z_pos : 0 < 2 * D.zetaCoop := by linarith [D.hzeta_pos]
  have hlt_1 :
      etaBaseCoop D + D.aObs *
          Real.sqrt ((deltaDistWall D + D.deltaIIIPeel + D.deltaIVGreedy) / (2 * D.zetaCoop)) <
        etaEffCoop D := by
    unfold etaEffCoop
    have hnn1 : 0 ≤ deltaDistWall D + D.deltaIIIPeel + D.deltaIVGreedy := by
      linarith [hdecomp.2.2.1, D.hdeltaIII_nn, D.hdeltaIV_nn]
    have hdiv :
        (deltaDistWall D + D.deltaIIIPeel + D.deltaIVGreedy) / (2 * D.zetaCoop) <
          deltaICoop D / (2 * D.zetaCoop) := by
      rw [hdecomp.1]
      exact div_lt_div_of_pos_right (by linarith) h2z_pos
    have hsq := Real.sqrt_lt_sqrt (div_nonneg hnn1 h2z_pos.le) hdiv
    have hmul := mul_lt_mul_of_pos_left hsq D.haObs_pos
    linarith
  have hlt_2 :
      D.etaBaseLocal + D.etaSchurCoop + D.aObs * Real.sqrt (deltaICoop D / (2 * D.zetaCoop)) <
        etaEffCoop D := by
    unfold etaEffCoop etaBaseCoop
    linarith
  have hlt_3 :
      etaBaseCoop D + D.aObs *
          Real.sqrt ((deltaIICent D + D.deltaIIIPeel) / (2 * D.zetaCoop)) <
        etaEffCoop D := by
    unfold etaEffCoop
    have hnn3 : 0 ≤ deltaIICent D + D.deltaIIIPeel := by
      linarith [hdecomp.2.1, D.hdeltaIII_nn]
    have hdiv :
        (deltaIICent D + D.deltaIIIPeel) / (2 * D.zetaCoop) <
          deltaICoop D / (2 * D.zetaCoop) := by
      rw [hdecomp.1]
      exact div_lt_div_of_pos_right (by linarith) h2z_pos
    have hsq := Real.sqrt_lt_sqrt (div_nonneg hnn3 h2z_pos.le) hdiv
    have hmul := mul_lt_mul_of_pos_left hsq D.haObs_pos
    linarith
  exact ⟨hstep _ hlt_1, hstep _ hlt_2, hstep _ hlt_3⟩

/-- **Distributed Removal Test 4 (`xt4_drt_coop_4_cone_shrinkage_witness`)**:
Intersecting node-local safety cones (`T_{K1} ∩ T_{K2}`) strictly increases zero-edit distance
(`d_0^{single} < d_0^{coop}`) and strictly shrinks the spectral cutoff (`η_crit^{coop} < η_crit^{single}`).
Therefore dropping Node 2's local safety cone strictly underestimates worst-case risk BOTH:
1. In the shrinkage band `η_crit^{coop} ≤ η < η_crit^{single}` (falsely classifies frozen
   cooperative risk `d_0^{coop} + δ_{F_0}` as editable `< d_0^{single} + δ_{F_0}`); AND
2. In the active editable band `η < η_crit^{coop}` whenever cooperative face risk is positive. -/
theorem xt4_drt_coop_4_cone_shrinkage_witness
    {rBall lLip dF0 d0Single d0Coop etaCritSingle etaCritCoop : ℝ}
    (hr : 0 < rBall) (hL : 0 < lLip) (hdF0 : 0 ≤ dF0)
    (hd0_pos : 0 < d0Single) (hd0_lt : d0Single < d0Coop)
    (hcrit_lt : etaCritCoop < etaCritSingle) :
    (∀ etaMid : ℝ, etaCritCoop ≤ etaMid → etaMid < etaCritSingle →
      dualFaceRisk rBall lLip dF0 etaMid d0Single etaCritSingle < d0Single + dF0 ∧
      dualFaceRisk rBall lLip dF0 etaMid d0Coop etaCritCoop = d0Coop + dF0) ∧
    (∀ etaAct : ℝ, etaAct < etaCritCoop →
      0 < d0Coop + dF0 - radialConjugate rBall lLip (etaCritCoop - etaAct) →
      dualFaceRisk rBall lLip dF0 etaAct d0Single etaCritSingle <
        dualFaceRisk rBall lLip dF0 etaAct d0Coop etaCritCoop) := by
  constructor
  · intro etaMid hge hlt
    have hphi_s : 0 < radialConjugate rBall lLip (etaCritSingle - etaMid) :=
      radialConjugate_pos_of_pos hr hL (sub_pos.mpr hlt)
    refine ⟨?_, ?_⟩
    · unfold dualFaceRisk
      exact max_lt (by linarith) (by linarith)
    · unfold dualFaceRisk
      rw [radialConjugate_eq_zero_of_nonpos hr.le (by linarith)]
      rw [max_eq_right (by linarith)]
      ring
  · intro etaAct hlt hpos_c
    have hphi_lt :
        radialConjugate rBall lLip (etaCritCoop - etaAct) <
          radialConjugate rBall lLip (etaCritSingle - etaAct) :=
      radialConjugate_strictMono hr hL (sub_nonneg.mpr hlt.le) (by linarith)
    unfold dualFaceRisk
    rw [max_eq_right hpos_c.le]
    exact max_lt hpos_c (by linarith)

end EMFFUnified.DistributedXT4
