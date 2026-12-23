# EM-FloatFormer Paper A: Formal Verification & Axiom Provenance Map

> **Verification Discipline**: Generated purely by static read-only inspection via [`build_theorem_map.py`](build_theorem_map.py) (zero local `lean`/`lake`/`elan` execution). All counts below strictly separate **total Lean LOC** from **exact independent `theorem`, `lemma`, and `def` declarations**, report the exact **2×2 visibility × keyword breakdown** (raw and deduplicated-unique), and explicitly flag duplicate files and uncertified workflows.

## 1. Repository-Wide Accounting Summary (`HEAD @ ea054e42`)

| Metric | Exact Count | Scope & Hygiene Note |
|---|---:|---|
| Total `.lean` files scanned under `research/` | **29** (28 unique) | `v2j_c_fork_lean_tight/ForkCert.lean` is a byte-identical dependency copy of `v2j_c_fork_lean/ForkCert.lean`. |
| Total Lean LOC (all 29 files) | **29,991** (29,647 unique) | Physical line count; **never** equated with theorem count. |
| Non-empty comment-stripped code LOC | **25,872** (25,590 unique) | Excludes blank lines and `--` / `/- -/` comments. |
| Public `theorem` declarations | **509** (485 unique) | Non-`private` `theorem` keywords across all 29 files. |
| Public `lemma` declarations | **10** (10 unique) | All 10 reside in `Stage8Math/Prelude.lean` as helper lemmas. |
| Total public `theorem` + `lemma` declarations | **519** (**495** unique) | Deduplicated count excludes the 24 duplicated `ForkCert.lean` declarations. |
| `private` `theorem` declarations | **8** (8 unique) | Internal helpers in `CacheRouting` (3), `OneBit` (3), `SharedRouting` (2). |
| `private` `lemma` declarations | **375** (375 unique) | Internal proof helpers (including `57` in `Stage22_CFO_NonDeg.lean`). |
| Total `private` `theorem` + `lemma` declarations | **383** (383 unique) | Internal proof helpers excluded from public theorem counts. |
| Grand total `theorem` + `lemma` declarations | **902** (**878** unique) | Equivalently `517` (`493` unique) `theorem` + `385` `lemma` by keyword. |
| Declarations with explicit `#print axioms` | **497** (**473** unique) | Matches all public declarations 1:1 in 28/29 files (`Stage8Math/Prelude.lean` prints 27 root theorems; 22 public helpers are transitively checked). |
| Definitions (`def`/`abbrev`/`structure`/`inductive`/`class`) | **438** (424 unique; 415 public, 23 private raw) | Strictly separated from proved theorems. |
| Prohibited tokens (`sorry`/`admit`/`native_decide`/`bv_decide`/`axiom`/`unsafe`) | **0** | Clean across all 29 `.lean` files (0 UTF-8 BOMs). |
| **`VERIFIED_IN_CLOUD_CI`** (archived Run ID / SHA-256 cert) | **177** theorems (11 files) | Strict `Classical.choice, Quot.sound, propext` whitelist on Lean `4.36.0` (`mathlib4 @ fc4f59e5`). |
| **`STATIC_ONLY_NEEDS_CI_CHECK`** (wired w/o archived Run ID, or local-log-only) | **342** raw (**318** unique, 18 files) | Includes Stage 19 (`7`), Stage 8–9A (`184` incl. 22 unprinted `Prelude` helpers), and Stage 14 `v2j_c_*` (`151` raw / `127` unique, not in `.github/workflows/`). |

### 1.1 Exact 2×2 Visibility × Keyword Breakdown (Unified Fleet-T / Fleet-E Taxonomy)

| Visibility \ Lean Keyword | `theorem` (Raw / Unique) | `lemma` (Raw / Unique) | **Row Total (Visibility Axis)** |
|---|---:|---:|---:|
| **Public** (exported) | **509** / **485** | **10** / **10** | **519** / **495** |
| **`private`** (internal helper) | **8** / **8** | **375** / **375** | **383** / **383** |
| **`protected`** | **0** / **0** | **0** / **0** | **0** / **0** |
| **Column Total (Keyword Axis)** | **517** / **493** | **385** / **385** | **902** / **878** |

## 2. Cloud Lean 4.36.0 CI Verification Ledger

| Run ID | Workflow | Verified Commit | Files Covered | Theorems | In-Repo Evidence |
|---:|---|---|---|---:|---|
| `50314913121` (Job `155202368183`) | `.github/workflows/stage22-cfo-nondeg-lean.yml` | `ea054e42` | `Stage22_CFO_NonDeg.lean` | 5 | `research/stage22_phys_1b/formal/README.md` |
| `50237236911` | `.github/workflows/stage20-21-lean.yml` | `109ed661` | `Stage20_Locked.lean`, `Stage21_LV5.lean` | 12 | `research/stage20_rcg_rnd/locks/s20_lock_manifest.json` |
| `47431585826` | `.github/workflows/stage12-math-lean.yml` | `f4a5ed8c` | `C1_RMSNormSaturation.lean`, `C2_NumeralManifold.lean`, `C3_SimplexSaddleSoftmax.lean`, `C4_WriteCollisionWindow.lean`, `C5_PhaseBlindCoherentLift.lean` | 139 | `docs/ci_certs/stage12_math/stage12_math_C1..C5.json` |
| `50266044723` | `.github/workflows/stage10-lean-and-audit.yml` | `dad4d52c` | `Stage10TheoremSuite.lean`, `ObservationOperator.lean` | 10 | `research/stage10/formal/LEAN_LOCAL_PRECHECK.txt` |
| `46439135970` | `.github/workflows/lean-and-audit.yml` | `9512732e` | `Routing.lean` | 11 | `research/prefix_routing_dynamics/LEAN_CHECK.txt` |

> **CRLF/LF Digest Note**: Root `.gitattributes` sets `* text=auto eol=crlf` for `research/` (overridden to LF in `research/stage10/.gitattributes`), while git stores all 29 `.lean` blobs in pure LF. `THEOREM_TO_AXIOM_MAP.json` therefore records **both** `file_sha256_lf` (matching git blobs and Stage 10/20/21/22 `SHA256SUMS`) and `file_sha256_crlf` (matching Ubuntu `eol=crlf` checkout certificates in `docs/ci_certs/stage12_math/stage12_math_C1..C5.json`).

## 3. Per-File Inventory (All 29 `.lean` Files on `HEAD @ ea054e42`)

| Stage | File | LOC | Pub Thm | Pub Lem | `#print` | Priv | Defs | SHA-256 (LF, 12) | Workflow / Run ID | Status |
|---|---|---:|---:|---:|---:|---:|---:|---|---|---|
| Stage 9 (Q2) | [`research/m2_m3_exact_frontier/M2M3Exact.lean`](../../research/m2_m3_exact_frontier/M2M3Exact.lean) | 214 | 12 | 0 | 12 | 0 | 0 | `d4e97abd7915` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_LOCAL_AXIOM_LOG) |
| Stage 10 (Baseline) | [`research/observation_to_operator/formal/ObservationOperator.lean`](../../research/observation_to_operator/formal/ObservationOperator.lean) | 73 | 3 | 0 | 3 | 0 | 1 | `619285694ed4` | `stage10-lean-and-audit.yml` (Run `50266044723`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 9 (Q1) | [`research/one_bit_evidence_routing/CacheRouting.lean`](../../research/one_bit_evidence_routing/CacheRouting.lean) | 144 | 6 | 0 | 6 | 3 | 9 | `cdc843620c9c` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID) |
| Stage 9 (Q1) | [`research/one_bit_evidence_routing/OneBit.lean`](../../research/one_bit_evidence_routing/OneBit.lean) | 110 | 3 | 0 | 3 | 3 | 11 | `2c8305b96ebc` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID) |
| Stage 9 (Q3) | [`research/prefix_routing_dynamics/Routing.lean`](../../research/prefix_routing_dynamics/Routing.lean) | 129 | 11 | 0 | 11 | 0 | 6 | `824d951e8272` | `lean-and-audit.yml` (Run `46439135970`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 10 | [`research/stage10/formal/Stage10TheoremSuite.lean`](../../research/stage10/formal/Stage10TheoremSuite.lean) | 996 | 7 | 0 | 7 | 21 | 16 | `027b566d0eb0` | `stage10-lean-and-audit.yml` (Run `50266044723`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 12 (C1) | [`research/stage12_math/formal/C1_RMSNormSaturation.lean`](../../research/stage12_math/formal/C1_RMSNormSaturation.lean) | 4292 | 38 | 0 | 38 | 47 | 33 | `3f3aa6a804e5` | `stage12-math-lean.yml` (Run `47431585826`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 12 (C2) | [`research/stage12_math/formal/C2_NumeralManifold.lean`](../../research/stage12_math/formal/C2_NumeralManifold.lean) | 2021 | 9 | 0 | 9 | 50 | 11 | `ca05d40ac7af` | `stage12-math-lean.yml` (Run `47431585826`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 12 (C3) | [`research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean`](../../research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean) | 2831 | 38 | 0 | 38 | 21 | 22 | `e04141372c2e` | `stage12-math-lean.yml` (Run `47431585826`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 12 (C4) | [`research/stage12_math/formal/C4_WriteCollisionWindow.lean`](../../research/stage12_math/formal/C4_WriteCollisionWindow.lean) | 1370 | 37 | 0 | 37 | 5 | 7 | `2b9527958871` | `stage12-math-lean.yml` (Run `47431585826`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 12 (C5) | [`research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean`](../../research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean) | 2745 | 17 | 0 | 17 | 35 | 32 | `04bcd0450725` | `stage12-math-lean.yml` (Run `47431585826`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 14 (V2-J C) | [`research/stage14_open_signal/v2j_c_fork_lean/ForkCert.lean`](../../research/stage14_open_signal/v2j_c_fork_lean/ForkCert.lean) | 344 | 24 | 0 | 24 | 0 | 14 | `f219a35a26d4` | *none* | `STATIC_ONLY_NEEDS_CI_CHECK` (NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY) |
| Stage 14 (V2-J C) | [`research/stage14_open_signal/v2j_c_fork_lean_tight/ForkCert.lean`](../../research/stage14_open_signal/v2j_c_fork_lean_tight/ForkCert.lean) *(dup)* | 344 | 24 | 0 | 24 | 0 | 14 | `f219a35a26d4` | *none* | `STATIC_ONLY_NEEDS_CI_CHECK` (NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY) |
| Stage 14 (V2-J C) | [`research/stage14_open_signal/v2j_c_fork_lean_tight/ForkRank.lean`](../../research/stage14_open_signal/v2j_c_fork_lean_tight/ForkRank.lean) | 456 | 30 | 0 | 30 | 0 | 10 | `f7816ab743c9` | *none* | `STATIC_ONLY_NEEDS_CI_CHECK` (NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY) |
| Stage 14 (V2-J C) | [`research/stage14_open_signal/v2j_c_ring_period/RingPeriod.lean`](../../research/stage14_open_signal/v2j_c_ring_period/RingPeriod.lean) | 423 | 30 | 0 | 30 | 0 | 16 | `ca3daec335dc` | *none* | `STATIC_ONLY_NEEDS_CI_CHECK` (NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY) |
| Stage 14 (V2-J C) | [`research/stage14_open_signal/v2j_c_summary_labels/CacheColors.lean`](../../research/stage14_open_signal/v2j_c_summary_labels/CacheColors.lean) | 338 | 20 | 0 | 20 | 0 | 17 | `360579301251` | *none* | `STATIC_ONLY_NEEDS_CI_CHECK` (NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY) |
| Stage 14 (V2-J C) | [`research/stage14_open_signal/v2j_c_two_host_witness/ProductWord.lean`](../../research/stage14_open_signal/v2j_c_two_host_witness/ProductWord.lean) | 359 | 23 | 0 | 23 | 0 | 14 | `1e53e41dafc0` | *none* | `STATIC_ONLY_NEEDS_CI_CHECK` (NOT_IN_GITHUB_WORKFLOWS_LOCAL_FRESH_LOG_ONLY) |
| Stage 19-20 | [`research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean) | 544 | 7 | 0 | 7 | 9 | 10 | `637b0a418493` | `stage19-em-lean.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID) |
| Stage 20 | [`research/stage20_rcg_rnd/formal/Stage20_Locked.lean`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean) | 2548 | 7 | 0 | 7 | 96 | 72 | `fed79968705a` | `stage20-21-lean.yml` (Run `50237236911`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 21 (LV5) | [`research/stage20_rcg_rnd/formal/Stage21_LV5.lean`](../../research/stage20_rcg_rnd/formal/Stage21_LV5.lean) | 963 | 5 | 0 | 5 | 13 | 28 | `1884c1b796b2` | `stage20-21-lean.yml` (Run `50237236911`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 22B | [`research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean`](../../research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean) | 1486 | 5 | 0 | 5 | 57 | 34 | `a2924313147a` | `stage22-cfo-nondeg-lean.yml` (Run `50314913121`, Job `155202368183`) | `VERIFIED_IN_CLOUD_CI` |
| Stage 8 (M1-M4) | [`research/stage8_math_optimal/lean4/Stage8Math/M1M4Frontier.lean`](../../research/stage8_math_optimal/lean4/Stage8Math/M1M4Frontier.lean) | 1413 | 21 | 0 | 21 | 7 | 2 | `a2851385c8ef` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID) |
| Stage 8 (M6-M7) | [`research/stage8_math_optimal/lean4/Stage8Math/M6M7HostFrontier.lean`](../../research/stage8_math_optimal/lean4/Stage8Math/M6M7HostFrontier.lean) | 1359 | 22 | 0 | 22 | 6 | 9 | `d0ff9c29cb36` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID) |
| Stage 8 (M8) | [`research/stage8_math_optimal/lean4/Stage8Math/M8MemoryTradeoff.lean`](../../research/stage8_math_optimal/lean4/Stage8Math/M8MemoryTradeoff.lean) | 1627 | 27 | 0 | 27 | 4 | 14 | `1830b4932b74` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID) |
| Stage 8 (M9-M5) | [`research/stage8_math_optimal/lean4/Stage8Math/M9M5FeedbackIdent.lean`](../../research/stage8_math_optimal/lean4/Stage8Math/M9M5FeedbackIdent.lean) | 1281 | 20 | 0 | 20 | 2 | 5 | `2fa4fd1110ef` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID) |
| Stage 8 (Prelude) | [`research/stage8_math_optimal/lean4/Stage8Math/Prelude.lean`](../../research/stage8_math_optimal/lean4/Stage8Math/Prelude.lean) | 1168 | 39 | 10 | 27 | 2 | 11 | `97ef1949e170` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_NO_ARCHIVED_RUN_ID) |
| Stage 9A | [`research/stage9a/SharedRouting.lean`](../../research/stage9a/SharedRouting.lean) | 161 | 9 | 0 | 9 | 2 | 11 | `6dae21483202` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_LOCAL_AXIOM_LOG) |
| Stage 9 (Q1-U1) | [`research/u1_shared_evidence/FiniteEnvelope.lean`](../../research/u1_shared_evidence/FiniteEnvelope.lean) | 42 | 2 | 0 | 2 | 0 | 3 | `d0681035e1b3` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_LOCAL_AXIOM_LOG) |
| Stage 9 (Q1-U1) | [`research/u1_shared_evidence/U1Routing.lean`](../../research/u1_shared_evidence/U1Routing.lean) | 210 | 13 | 0 | 13 | 0 | 6 | `94cbe7825ce9` | `lean-and-audit.yml` | `STATIC_ONLY_NEEDS_CI_CHECK` (WORKFLOW_WIRED_LOCAL_AXIOM_LOG) |

## 4. Paper A Core Theorems: Hypothesis -> Conclusion -> Scope & Axiom Provenance

The table below covers the primary Paper A formal backbone across **Stage 22B (`22B-1..22B-5`)**, **Stage 20 (`20-E..20-K`)**, **Stage 21 LV5 (`21-A..21-E`)**, **Stage 19–20 (`S19-A..C, S20-A..D`)**, and **Stage 10 (`S10-T1..T5`)** (all 31 flagship theorems). Every one of the 519 repository-wide public declarations (including all 139 Stage 12 C1–C5 theorems, all Stage 8–9A theorems, and all Stage 14 finite-state witnesses) is indexed with exact line numbers, verbatim signatures, and SHA-256 digests in [`THEOREM_TO_AXIOM_MAP.json`](THEOREM_TO_AXIOM_MAP.json).

| ID | Qualified Theorem | File & Line | Hypothesis -> Conclusion | CI Run / Axioms | Status |
|---|---|---|---|---|---|
| `S10-T1` | `Stage10.TheoremSuite.single_anchor_unidentifiability_and_counterexample` | [`Stage10TheoremSuite.lean:L85`](../../research/stage10/formal/Stage10TheoremSuite.lean#L85) | **Hyp**: Single-anchor disclosure (bin 0 = 1) separating flat world C0=(1,1) and scaled world C1=(1,M) for M >= 1. **Conc**: Every single-anchor predictor suffers worst-case error >= (M-1)/2; exact scaling incurs unbounded negative transfer (M-1)/sqrt(2) relative to flat_from_late (error 0). | Run `50266044723`; Classical.choice, Quot.sound, propext | `VERIFIED_IN_CLOUD_CI` |
| `S10-T2` | `Stage10.TheoremSuite.projection_visibility_and_collinear_blindspot` | [`Stage10TheoremSuite.lean:L374`](../../research/stage10/formal/Stage10TheoremSuite.lean#L374) | **Hyp**: Nonzero anchor vector x in C^K and target vector y in C^K. **Conc**: Complex projection residual Q = 0 iff y in span_C{x}; when K = 1, Q = 0 identically for all y. | Run `50266044723`; Classical.choice, Quot.sound, propext | `VERIFIED_IN_CLOUD_CI` |
| `S10-T2c` | `Stage10.TheoremSuite.collinear_phase_jump_blindspot` | [`Stage10TheoremSuite.lean:L431`](../../research/stage10/formal/Stage10TheoremSuite.lean#L431) | **Hyp**: Nonzero x in C^K and whole-band scalar/phase-jump target y = exp(i theta) * x. **Conc**: Q = 0 identically (blind to phase jump) while complex projection gain cProj - 1 = exp(i theta) - 1 (explicitly -2 != 0 at theta = pi). | Run `50266044723`; Classical.choice, Quot.sound, propext | `VERIFIED_IN_CLOUD_CI` |
| `S10-T3` | `Stage10.TheoremSuite.robust_shrinkage_relative_to_fallback` | [`Stage10TheoremSuite.lean:L523`](../../research/stage10/formal/Stage10TheoremSuite.lean#L523) | **Hyp**: Bounded anchor perturbation \|\|e_A\|\| <= B_A and target perturbation \|\|e_E\|\| <= B_E relative to fallback b_E. **Conc**: Q <= B_A^2, \|\|C_E - p\|\| <= D, safe shrinkage C_hat guarantees \|\|C_hat - C_E\|\|^2 - \|\|b_E - C_E\|\|^2 <= -(alpha_safe * d)^2 <= 0 with zero negative transfer, exact rejection for d <= D, and boundary sharpness. | Run `50266044723`; Classical.choice, Quot.sound, propext | `VERIFIED_IN_CLOUD_CI` |
| `S10-T4` | `Stage10.TheoremSuite.operator_error_to_discrete_decision_margin` | [`Stage10TheoremSuite.lean:L771`](../../research/stage10/formal/Stage10TheoremSuite.lean#L771) | **Hyp**: Sorted thresholds t1 < t2 with left-closed tie-maps-up 3-class amplitude quantizer and complex error <= eps. **Conc**: Exact class preservation whenever predicted amplitude stays > eps from {t1, t2}, and pairwise amplitude/class order preservation whenever predicted gap exceeds 2*eps. | Run `50266044723`; Classical.choice, Quot.sound, propext | `VERIFIED_IN_CLOUD_CI` |
| `S10-T5` | `Stage10.TheoremSuite.gated_state_operator_rank_separation` | [`Stage10TheoremSuite.lean:L892`](../../research/stage10/formal/Stage10TheoremSuite.lean#L892) | **Hyp**: Finite-dimensional real space V, reachable subspace W of dimension d > r, distinct scalar gates g1 != g0, and rank <= r map L. **Conc**: Scalar gate difference (g1 - g0)*id has full rank d on W and disagrees with L on a nonzero reachable kernel witness w in W with L w = 0. | Run `50266044723`; Classical.choice, Quot.sound, propext | `VERIFIED_IN_CLOUD_CI` |
| `S10-T5c` | `Stage10.TheoremSuite.gated_state_matrix_factorization_gap` | [`Stage10TheoremSuite.lean:L941`](../../research/stage10/formal/Stage10TheoremSuite.lean#L941) | **Hyp**: Factored rank-<=r matrix U * Vt on R^d with r < d and distinct scalar gates g1 != g0. **Conc**: Exists unit kernel vector u in ker(U * Vt) attaining exact Euclidean operator gap \|g1 - g0\| > 0. | Run `50266044723`; Classical.choice, Quot.sound, propext | `VERIFIED_IN_CLOUD_CI` |
| `S19-A` | `Stage19_20.text_prior_cancellation_binary` | [`Stage19_20_EMTheorems.lean:L196`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean#L196) | **Hyp**: Additive logit decomposition l(x, q, y) = c(q, y) + s(x, q, y) with signal-independent prior c. **Conc**: Antisymmetric counterfactual binary contrast cancels c identically, vanishes whenever x_pos = x_neg (POWER_68 / NULL_68), and flips sign under swapping (x_pos, x_neg). | No Run ID; unverified (static only) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| `S19-B` | `Stage19_20.text_prior_cancellation_multiclass_centered` | [`Stage19_20_EMTheorems.lean:L218`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean#L218) | **Hyp**: K-page group (K > 0) with additive signal-independent text prior c(q, y). **Conc**: Group-centered logits cancel c identically, vanish on constant-representation groups, and sum identically to zero across the K pages. | No Run ID; unverified (static only) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| `S19-C` | `Stage19_20.b2_edge03_parity_identity` | [`Stage19_20_EMTheorems.lean:L253`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean#L253) | **Hyp**: Any integer 4-slot phase vector phi : Fin 4 -> Z. **Conc**: Exact parity identity b2X2(phi) % 2 = (phi 3 - phi 0) % 2 explaining the 1/2 single-edge baseline, paired with explicit mod-4 witnesses proving no function of phi 3 - phi 0 (or mod 4) determines b2X1 % 2. | No Run ID; unverified (static only) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| `S20-A` | `Stage19_20.hermitian_symplectic_u1_invariance` | [`Stage19_20_EMTheorems.lean:L311`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean#L311) | **Hyp**: Complex frame vectors x, y in C^K and global phase angle theta in R. **Conc**: Global U(1) rotation leaves cInner (both real symmetric and imaginary symplectic parts) invariant; cInner y x = conj(cInner x y) yields exact Re symmetry and Im antisymmetry. | No Run ID; unverified (static only) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| `S20-B` | `Stage19_20.wilson_loop_local_u1_gauge_invariance` | [`Stage19_20_EMTheorems.lean:L332`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean#L332) | **Hyp**: Complex frame triple z1, z2, z3 in C^K under independent local U(1)^3 phases or linear CFO theta_r = theta0 + omega0 * t_r. **Conc**: 3-point complex Wilson loop cInner(z1,z2)*cInner(z2,z3)*cInner(z3,z1) is strictly invariant. | No Run ID; unverified (static only) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| `S20-C` | `Stage19_20.cfo_single_edge_rotation_and_equidistant_cancellation` | [`Stage19_20_EMTheorems.lean:L380`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean#L380) | **Hyp**: Linear CFO phase drift theta(t) = theta0 + omega0 * t on arbitrary or equidistant frames m, m+d, m+2d. **Conc**: Single-edge cross-product rotates by exact factor exp(i omega0 (n-m)) cancelling theta0; equidistant second-difference product cancels both theta0 and omega0 identically. | No Run ID; unverified (static only) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| `S20-D` | `Stage19_20.rank1_scalar_wilson_loop_real_nonneg` | [`Stage19_20_EMTheorems.lean:L430`](../../research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean#L430) | **Hyp**: Scalar (K=1) or arbitrary-K rank-1 collinear complex frame triple z_r = c_r * u. **Conc**: Wilson loop collapses identically to a nonnegative real scalar with Im = 0 (strictly positive when nonzero), establishing the rank-1 cycle-consistency caveat. | No Run ID; unverified (static only) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| `20-E` | `Stage20_Locked.c4_exact_power` | [`Stage20_Locked.lean:L215`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean#L215) | **Hyp**: Integer I/Q coordinates (I, Q) in Z x Z and quarter-turn indices k, m in Fin 4. **Conc**: c4Act forms an exact order-4 group action preserving I^2 + Q^2 and ordered squares (min(I^2,Q^2), max(I^2,Q^2)); preserves symmetric int16 [-32767,32767]^2; and fails closure on asymmetric [-32768,32767]^2 at -32768 for k in {1,2,3}. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `20-F` | `Stage20_Locked.comp_fiber_and_interventions` | [`Stage20_Locked.lean:L899`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean#L899) | **Hyp**: All 256 discrete 4-slot phase states phi : Fin 4 -> Fin 4, offsets delta1, delta2 in Fin 4, and option bijections opt : FinPerm 4. **Conc**: Exact fiber count 16 per (x1, x2); fixing any directed edge leaves 16 preimages per x1; fixing edge 0->3 (or 3->0) yields 32 parity-matched / 0 mismatched preimages for x2 while every other edge yields 16; T1/T2 interventions shift targeted sums, T1(1)T2(-1) preserves sums, shared slot-2 shift preserves edge 0->3 while shifting x2 by +2 mod 4, and opt bijections invert uniquely. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `20-G` | `Stage20_Locked.canonical_relabel_conjugate` | [`Stage20_Locked.lean:L1305`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean#L1305) | **Hyp**: Any 4-slot permutation sigma : FinPerm 4, pairwise distinct integer start times s : Fin 4 -> Z, and real-diagonal upper-triangular Hermitian operator U. **Conc**: Canonical ascending-start relabeling with reversal conjugation yields strictly ascending starts, Hermitian canonical matrix, identical canonical starts/matrix/ordered query endpoints under sigma; explicit non-distinct counterexample proves distinctness is necessary (+i != -i). | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `20-H` | `Stage20_Locked.tree_gauge_and_cycle` | [`Stage20_Locked.lean:L1545`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean#L1545) | **Hyp**: Finite rooted tree T on Fin n with unit-modulus Hermitian edge matrix U, plus complex frame triples in C^K. **Conc**: Unit-modulus tree potential d (d root = 1) trivializes all directed tree edges to 1 and places gauge-invariant fundamental cycle products on chords; collinear nonzero triples have normalized Wilson loop = 1; witness z1=(1,0), z2=(1,1), z3=(1,i) yields raw loop 1+i and Im(normLoop) > 0. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `20-I` | `Stage20_Locked.centered_phase_bound` | [`Stage20_Locked.lean:L1744`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean#L1744) | **Hyp**: Burst length L >= 1, sample index 0 <= t < L, centered coordinate tau = t - (L-1)/2, residual frequency error delta in R, complex sample x in C. **Conc**: \|delta * tau\| <= \|delta\| * (L-1)/2, unit-circle chord \|\|exp(i theta) - 1\|\| <= \|theta\|, and combined sample perturbation \|\|exp(i delta tau) * x - x\|\| <= \|delta\| * ((L-1)/2) * \|\|x\|\|. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `20-J` | `Stage20_Locked.triangle_covariance` | [`Stage20_Locked.lean:L1849`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean#L1849) | **Hyp**: Hermitian matrix G, symmetric real mask M, real positive degrees deg, real scales alpha, s, and diagonal unit-modulus gauge d. **Conc**: triProd, emMaskedStep, and RMS-normalized EM2 layer are strictly gauge-covariant (H -> D* H D) and preserve Hermitian symmetry; 3-point Wilson loops are gauge-invariant and cannot separate opposite-sign Hermitian witness states loopWitnessGPos (+i) and loopWitnessGNeg (-i). | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `20-K` | `Stage20_Locked.integer_gate_certificates` | [`Stage20_Locked.lean:L2427`](../../research/stage20_rcg_rnd/formal/Stage20_Locked.lean#L2427) | **Hyp**: Float-free exact integer tail inequalities at alpha_slot = 1/600 (30-slot Bonferroni family) for n = 64. **Conc**: Exact Binom(64, 4/5) boundaries 60/61 and 40/41; exact McNemar 11:0 pass vs 10:0 fail and complete threshold characterization across all w + l <= 64 (infeasible for l >= 20); and exact DIR threshold table for all f in 48..64. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `21-A` | `Stage21_LV5.two_witness_equal_law` | [`Stage21_LV5.lean:L116`](../../research/stage20_rcg_rnd/formal/Stage21_LV5.lean#L116) | **Hyp**: Two valid 2-state homogeneous witness worlds L=(3/20, 13/40, 1/2) and H=(1/2, 2/5-sqrt(51)/40, sqrt(51)/20). **Conc**: Both worlds have error rates < 1/2 and slopes k > 0 with d_L != d_H, yet induce identical 4-cell joint law (307, 333, 333, 627)/1600 and identical pushforward laws/expectations under every deterministic post-processing F(W1, W2). | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `21-B` | `Stage21_LV5.three_view_inverse` | [`Stage21_LV5.lean:L230`](../../research/stage20_rcg_rnd/formal/Stage21_LV5.lean#L230) | **Hyp**: 2-state conditionally independent 3-witness mixture with 0 < d < 1 and positive slopes k1, k2, k3 > 0. **Conc**: Exact covariances C_ij = d(1-d) k_i k_j, 3rd central moment B = d(1-d)(1-2d) k1 k2 k3, skewness z = B/sqrt(C12 C13 C23) satisfying 4 + z^2 = 1/(d(1-d)) and d = (1 - z/sqrt(4+z^2))/2, baseline-calibrated 2-witness inverse d = h1 h2/(h1 h2 + C12), and R27 3rd-moment separation 357/32000 != 0. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `21-C` | `Stage21_LV5.frechet_paired_error` | [`Stage21_LV5.lean:L378`](../../research/stage20_rcg_rnd/formal/Stage21_LV5.lean#L378) | **Hyp**: Any nonnegative 4-cell paired error law (p00, p01, p10, p11) summing to 1 with error marginals a, b'. **Conc**: Exact Frechet overlap bounds max(0, a+b'-1) <= t <= min(a, b'), sharp disagreement interval \|a - b'\| <= q_d <= min(a+b', 2-a-b'), exact signed-difference variance Var(Y) = q_d - \|a-b'\|^2, and constructive coupling witnesses attaining both endpoints. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `21-D` | `Stage21_LV5.receipt_charge_and_budget` | [`Stage21_LV5.lean:L705`](../../research/stage20_rcg_rnd/formal/Stage21_LV5.lean#L705) | **Hyp**: Any finite LedgerTrace starting from initLedger (quota Kread = 16) under pre-charge and no-refund transition rules. **Conc**: Every REQUEST pre-charges 1 unit without refund on fail/reject; paid = requestCount, paid + remaining = 16, validReceipts.length <= paid, every valid receipt satisfies tCommit < tStart with unique nonces, all prefixes satisfy paid <= 16, and 16 requests block further requests. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `21-E` | `Stage21_LV5.same_target_majority_and_transport` | [`Stage21_LV5.lean:L894`](../../research/stage20_rcg_rnd/formal/Stage21_LV5.lean#L894) | **Hyp**: 2b+1 binary reports on target bit y, plus paired-arm finite couplings or TV distances <= eps_E, eps_L with [0,1]-bounded losses. **Conc**: At most b errors guarantees strictMajority = y while >= b+1 errors inverts it; under either coupling disagreement bounds or finite-space TV bounds <= eps_E, eps_L, the two-arm expected 0-1 loss gap shifts by at most eps_E + eps_L. | Run `50237236911`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `22B-1` | `Stage22_CFO_NonDeg.edge_only_cfo_gauge_nonidentifiability` | [`Stage22_CFO_NonDeg.lean:L119`](../../research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean#L119) | **Hyp**: Slot centroids tau, node potentials phi : Fin n -> R, CFO slope g, gauge shift delta : R, edge amplitudes rho, optional defects alpha, and deterministic edge-only operator F. **Conc**: Shifting phi'_i = phi_i - delta*tau_i and g' = g + delta leaves every directed edge phase, triangle holonomy sum, complex edgeObs/unitEdge/triangleHolonomy (via Complex.exp), and F(edgeObs) identically invariant (plus per-slot single-half coboundary invariance), while delta != 0 separates g + delta != g and phi' != phi whenever tau is non-constant. | Run `50314913121`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `22B-2` | `Stage22_CFO_NonDeg.intraburst_two_half_breaks_gauge` | [`Stage22_CFO_NonDeg.lean:L333`](../../research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean#L333) | **Hyp**: Intra-burst two-half-window observations at centered offset +/- Delta_tau != 0, plus even centered burst grid tau[t] = t - H + 1/2. **Conc**: Half-window difference theta^(+) - theta^(-) = 2*g*Delta_tau (and complex cross-product conj(U^(-))*U^(+) = exp(i*2*g*Delta_tau)) cancels phi_j - phi_i and g*(tau_j - tau_i), uniquely recovers g and phi_j - phi_i, breaks CFO-node-gauge shifts for every delta != 0, and certifies exact centered-grid Nyquist pi-inversion exp(i*2*pi*(t - H + 1/2)) = -1. | Run `50314913121`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `22B-3` | `Stage22_CFO_NonDeg.b2_nondeg64_zero_single_edge_mi` | [`Stage22_CFO_NonDeg.lean:L947`](../../research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean#L947) | **Hyp**: Uniform 4-node Z4^4 potential space (256 states) and canonical quotient Z4^4/Z4 (64 states), any four-distinct-node directed edge pair (u->v, w->z), and any non-self-loop edge a->b. **Conc**: Exact uniform edge/target marginals (64/256, 16/64) and joint fiber (16/256, 4/64), identically zero single-edge mutual information (singleEdgeMI = singleEdgeMIQuot = 0), and exact 1/4 Bayes accuracy ceiling (64/256, 16/64) across every deterministic single-edge predictor f. | Run `50314913121`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `22B-4` | `Stage22_CFO_NonDeg.b2_collapsible_edge_pairs_exact_count` | [`Stage22_CFO_NonDeg.lean:L1109`](../../research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean#L1109) | **Hyp**: All 144 ordered pairs of non-self-loop directed edges E12 x E12 on Fin 4. **Conc**: Exact partition: 72/144 (50%) collapsible (12 reverse + 12 duplicate + 48 telescoping), 48/144 (1/3) shared-node non-telescoping, and 24/144 (1/6) four-distinct-node non-degenerate; exact equivalence with FourDistinct; and an explicit <=1-edge algebraic collapse function for every collapsible pair. | Run `50314913121`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |
| `22B-5` | `Stage22_CFO_NonDeg.deterministic_frontend_host_bound` | [`Stage22_CFO_NonDeg.lean:L1362`](../../research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean#L1362) | **Hyp**: Any finite sample s : Finset Omega, deterministic host H (pure or paired-query q), frontends T_E and T_star, labels y, and non-negative sample weights w >= 0. **Conc**: \|Acc(H o T_E) - Acc(H o T_*)\| <= Pr(T_E != T_*) in exact N/Z counting, uniform empirical R (empAcc/empDisagree), and weighted paired-query forms, together with exact zero-disagreement equality and a universal Bool sharpness witness attaining equality. | Run `50314913121`; subset of {propext, Classical.choice, Quot.sound} | `VERIFIED_IN_CLOUD_CI` |

## 5. Stage 12 C1–C5 Certified Theorem Summary (139 Theorems, Run `47431585826`)

All 139 public theorems across `C1_RMSNormSaturation.lean` through `C5_PhaseBlindCoherentLift.lean` have individual SHA-256-verified Cloud CI certificates committed in `docs/ci_certs/stage12_math/stage12_math_C1..C5.json` (`status = PASS`, Lean `4.36.0`, `mathlib4 @ fc4f59e5`, `-DwarningAsError=true`, every theorem strictly within `{Classical.choice, Quot.sound, propext}`):

| Module | Theorems | Cert File | Cert SHA-256 Match | Mathematical Role in Paper A Section 4 |
|---|---:|---|---|---|
| `C1_RMSNormSaturation.lean` | 38 | [`stage12_math_C1.json`](../../docs/ci_certs/stage12_math/stage12_math_C1.json) | `CRLF_CHECKOUT_EXACT` | Affine scalar and 2-column residual writes into parameter-free RMSNorm on R^D, two-point Lipschitz sensitivity tradeoff S(z1)S(z2) <= D L^2/(z1-z2)^2, threshold crossing-slope collapse, paired quadrature constant-norm basis, and isometric K+1 compression. |
| `C2_NumeralManifold.lean` | 9 | [`stage12_math_C2.json`](../../docs/ci_certs/stage12_math/stage12_math_C2.json) | `CRLF_CHECKOUT_EXACT` | Rank-<=1 affine approximation of curved/helical numeral manifolds in R^D, sharp quarter-turn R/sqrt(2) arbitrary-line lower bound, band-indicator impossibility, semicircle 3-yes/4-no threshold obstruction, and biorthogonal barycentric spline recovery. |
| `C3_SimplexSaddleSoftmax.lean` | 38 | [`stage12_math_C3.json`](../../docs/ci_certs/stage12_math/stage12_math_C3.json) | `CRLF_CHECKOUT_EXACT` | Spherical-square simplex parametrization u_j^2/||u||^2 (2^m sign-orthant fibers, smoothed-CE zero-coordinate wall and gradient spike, Gini-impurity Frobenius Jacobian), Softmax CE convexity modulo constants, Reverse-KL logit floor, and S_d intertwiner equivariance. |
| `C4_WriteCollisionWindow.lean` | 37 | [`stage12_math_C4.json`](../../docs/ci_certs/stage12_math/stage12_math_C4.json) | `CRLF_CHECKOUT_EXACT` | Final pre-RMSNorm affine logit order invariance and cross-primitive knife-edge grammar conditions, two-window Schur selective-readout bound (1 - rho^2) and Gram optimality iff rho=0 and equal norms, and L2-regularized asymmetric field-weight desynchronization bands. |
| `C5_PhaseBlindCoherentLift.lean` | 17 | [`stage12_math_C5.json`](../../docs/ci_certs/stage12_math/stage12_math_C5.json) | `CRLF_CHECKOUT_EXACT` | Diagonal complex operator Gram invariance under U(1)^d, row-support <= 1 boundary for general matrices, exact O(2) conjugation-blindness of self/real probes, mixed complex-probe polarization recovery, sharp 3d-2 fixed-intensity chart lower bound, and dual-simplex projected fibers. |

## 6. Complete Index of All 519 Public Declarations by File

Every public `theorem` and `lemma` on `HEAD @ ea054e42` is enumerated below with its 1-based line number, `#print axioms` audit flag, and verification status (full signatures and axiom lists live in [`THEOREM_TO_AXIOM_MAP.json`](THEOREM_TO_AXIOM_MAP.json)):

### `research/m2_m3_exact_frontier/M2M3Exact.lean` (12 public, 214 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 18 | `theorem` | `A2Frontier.cluster_mse` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 36 | `theorem` | `A2Frontier.tangent_read` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 44 | `theorem` | `A2Frontier.centered_mse` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 61 | `theorem` | `A2Frontier.strict_ray_budget` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 67 | `theorem` | `A2Frontier.thick_line_multiplicity` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 79 | `theorem` | `A2Frontier.exponential_chart` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 89 | `theorem` | `A2Frontier.common_column_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 101 | `theorem` | `A2Frontier.two_query_bin` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 112 | `theorem` | `A2Frontier.crowding_converse` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 131 | `theorem` | `A2Frontier.grid_square_sum` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 142 | `theorem` | `A2Frontier.rank_gap` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 175 | `theorem` | `A2Frontier.spaced_grid_variance` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/observation_to_operator/formal/ObservationOperator.lean` (3 public, 73 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 25 | `theorem` | `ObservationOperator.identifiable_iff` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 53 | `theorem` | `ObservationOperator.write_recovers` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 63 | `theorem` | `ObservationOperator.write_answers` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |

### `research/one_bit_evidence_routing/CacheRouting.lean` (6 public, 144 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 44 | `theorem` | `EMFloatFormer.CacheRouting.routingGain` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 74 | `theorem` | `EMFloatFormer.CacheRouting.strictGainIff` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 88 | `theorem` | `EMFloatFormer.CacheRouting.twoStrataCrossing` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 109 | `theorem` | `EMFloatFormer.CacheRouting.pairedIndependentDifference` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 116 | `theorem` | `EMFloatFormer.CacheRouting.independentLeBestFixed` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 131 | `theorem` | `EMFloatFormer.CacheRouting.oppositeSignsExample` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/one_bit_evidence_routing/OneBit.lean` (3 public, 110 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 33 | `theorem` | `EMFloatFormer.OneBit.bestBitDominates` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 48 | `theorem` | `EMFloatFormer.OneBit.bestBitGain` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 99 | `theorem` | `EMFloatFormer.OneBit.bestOfTwoWords` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/prefix_routing_dynamics/Routing.lean` (11 public, 129 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 14 | `theorem` | `PrefixRouting.erase_energy` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 20 | `theorem` | `PrefixRouting.erase_nonexpansive` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 27 | `theorem` | `PrefixRouting.erase_key_increment` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 34 | `theorem` | `PrefixRouting.update_difference` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 49 | `theorem` | `PrefixRouting.retain_is_erase` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 60 | `theorem` | `PrefixRouting.pair_iterate` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 68 | `theorem` | `PrefixRouting.strict_erasure` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 75 | `theorem` | `PrefixRouting.strict_witness_noncommutes` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 85 | `theorem` | `PrefixRouting.order_reads_a_bit` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 91 | `theorem` | `PrefixRouting.replay_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 108 | `theorem` | `PrefixRouting.index_cardinality` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage10/formal/Stage10TheoremSuite.lean` (7 public, 996 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 85 | `theorem` | `Stage10.TheoremSuite.single_anchor_unidentifiability_and_counterexample` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 374 | `theorem` | `Stage10.TheoremSuite.projection_visibility_and_collinear_blindspot` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 431 | `theorem` | `Stage10.TheoremSuite.collinear_phase_jump_blindspot` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 523 | `theorem` | `Stage10.TheoremSuite.robust_shrinkage_relative_to_fallback` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 771 | `theorem` | `Stage10.TheoremSuite.operator_error_to_discrete_decision_margin` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 892 | `theorem` | `Stage10.TheoremSuite.gated_state_operator_rank_separation` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 941 | `theorem` | `Stage10.TheoremSuite.gated_state_matrix_factorization_gap` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage12_math/formal/C1_RMSNormSaturation.lean` (38 public, 4292 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 442 | `theorem` | `Stage12Math.C1.centered_ray_decomposition` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 469 | `theorem` | `Stage12Math.C1.ray_circle_or_ellipse` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 611 | `theorem` | `Stage12Math.C1.collinear_ray_cases` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 913 | `theorem` | `Stage12Math.C1.ray_difference_quotient_tendsto` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1075 | `theorem` | `Stage12Math.C1.ray_speed_sq` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1168 | `theorem` | `Stage12Math.C1.ray_speed_le_envelope` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1238 | `theorem` | `Stage12Math.C1.lagrange_two_point` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1248 | `theorem` | `Stage12Math.C1.ray_speed_product` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1302 | `theorem` | `Stage12Math.C1.ray_speed_product_eq_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1572 | `theorem` | `Stage12Math.C1.readout_sensitivity_product` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1605 | `theorem` | `Stage12Math.C1.center_leverage_tradeoff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1767 | `theorem` | `Stage12Math.C1.one_power_lipschitz_counterexample` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1947 | `theorem` | `Stage12Math.C1.normalized_chord_identity` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2048 | `theorem` | `Stage12Math.C1.ray_chord_global` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2213 | `theorem` | `Stage12Math.C1.ray_chord_same_side` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2361 | `theorem` | `Stage12Math.C1.ray_chord_to_endpoint` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2526 | `theorem` | `Stage12Math.C1.threshold_head_optimal` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2754 | `theorem` | `Stage12Math.C1.threshold_slope_and_tail` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2976 | `theorem` | `Stage12Math.C1.two_write_radial_limit` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3036 | `theorem` | `Stage12Math.C1.two_write_crowding` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3122 | `theorem` | `Stage12Math.C1.two_write_threshold_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3226 | `theorem` | `Stage12Math.C1.thermometer_sqnorm` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3248 | `theorem` | `Stage12Math.C1.skew_antipodal_zero` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3277 | `theorem` | `Stage12Math.C1.bipolar_extremes_indistinguishable` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3302 | `theorem` | `Stage12Math.C1.paired_sqnorm` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3359 | `theorem` | `Stage12Math.C1.paired_step_margin` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3399 | `theorem` | `Stage12Math.C1.paired_ramp_sign` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3558 | `theorem` | `Stage12Math.C1.quadrature_order` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3609 | `theorem` | `Stage12Math.C1.paired_skew_isometry` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3645 | `theorem` | `Stage12Math.C1.paired_order_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3659 | `theorem` | `Stage12Math.C1.paired_order_pos_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3692 | `theorem` | `Stage12Math.C1.paired_step_order_exact` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3712 | `theorem` | `Stage12Math.C1.augmented_step_gram` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3843 | `theorem` | `Stage12Math.C1.augmented_step_order` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 3987 | `theorem` | `Stage12Math.C1.scaled_write_norm` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 4016 | `theorem` | `Stage12Math.C1.scaled_write_chord` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 4080 | `theorem` | `Stage12Math.C1.write_gain_perturbation` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 4175 | `theorem` | `Stage12Math.C1.perturbed_step_margin` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage12_math/formal/C2_NumeralManifold.lean` (9 public, 2021 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 339 | `theorem` | `Stage12Math.C2.rank1_affine_three_knot_minimax_error` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 469 | `theorem` | `Stage12Math.C2.helical_three_knot_affine_lower_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 558 | `theorem` | `Stage12Math.C2.arbitrary_line_quarter_turn_lower_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 717 | `theorem` | `Stage12Math.C2.rank1_monotone_threshold_counterexamples` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 862 | `theorem` | `Stage12Math.C2.rank1_band_indicator_impossibility` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 913 | `theorem` | `Stage12Math.C2.frozen_positive_dependence_readout_obstruction` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1089 | `theorem` | `Stage12Math.C2.zero_bias_semicircle_three_yes_four_no` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1583 | `theorem` | `Stage12Math.C2.barycentric_knot_interpolation_exact_and_quadratic_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1842 | `theorem` | `Stage12Math.C2.barycentric_dual_linear_separability_and_band_realization` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean` (38 public, 2831 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 426 | `theorem` | `Stage12Math.C3.sqSimplex_mem_simplex` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 442 | `theorem` | `Stage12Math.C3.sqSimplex_sign_scale_invariant` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 466 | `theorem` | `Stage12Math.C3.sqSimplex_fiber_equiv_signs` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 550 | `theorem` | `Stage12Math.C3.sqSimplex_fiber_card` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 595 | `theorem` | `Stage12Math.C3.smoothCE_min_iff_threshold` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 805 | `theorem` | `Stage12Math.C3.smoothCE_self_min_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 864 | `theorem` | `Stage12Math.C3.sqCE_midpoint_gap` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 999 | `theorem` | `Stage12Math.C3.sqCE_flip_argmax_strict` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1142 | `theorem` | `Stage12Math.C3.sqCE_nonmax_flip_counterexample` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1244 | `theorem` | `Stage12Math.C3.linearHead_midpoint_witness` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1303 | `theorem` | `Stage12Math.C3.sqSimplex_partial` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1347 | `theorem` | `Stage12Math.C3.sqSimplex_radial_null` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1369 | `theorem` | `Stage12Math.C3.sqCE_partial` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1433 | `theorem` | `Stage12Math.C3.sqCE_spike_eval` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1477 | `theorem` | `Stage12Math.C3.sqCE_wall_second_deriv` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1573 | `theorem` | `Stage12Math.C3.sqCE_wall_positive_curv_counterexample` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1609 | `theorem` | `Stage12Math.C3.sqCE_stationary_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1707 | `theorem` | `Stage12Math.C3.sqLoss_grad_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1780 | `theorem` | `Stage12Math.C3.affine_energy_bounds` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1813 | `theorem` | `Stage12Math.C3.sqJac_frob_sq` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1857 | `theorem` | `Stage12Math.C3.sqJac_vertex_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1907 | `theorem` | `Stage12Math.C3.softmaxJac_frob_sq` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1948 | `theorem` | `Stage12Math.C3.softmaxJac_vertex_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2017 | `theorem` | `Stage12Math.C3.softmaxJac_binary_counterexample_sqrt2` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2053 | `theorem` | `Stage12Math.C3.lse_convex` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2123 | `theorem` | `Stage12Math.C3.lse_strict_convex_mod_const` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2218 | `theorem` | `Stage12Math.C3.softmaxCE_convex` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2235 | `theorem` | `Stage12Math.C3.softmaxCE_linear_empirical_convex` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2297 | `theorem` | `Stage12Math.C3.softmaxCE_partial` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2319 | `theorem` | `Stage12Math.C3.softmaxCE_firstOrderGap` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2378 | `theorem` | `Stage12Math.C3.softmaxCE_critical_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2408 | `theorem` | `Stage12Math.C3.softmaxCE_sparse_no_finite_stationary` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2457 | `theorem` | `Stage12Math.C3.uniformKL_logit_grad` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2512 | `theorem` | `Stage12Math.C3.uniformKL_stationary_floor` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2666 | `theorem` | `Stage12Math.C3.intertwiner_iff_rows` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2709 | `theorem` | `Stage12Math.C3.invariant_input_constant` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2766 | `theorem` | `Stage12Math.C3.sharedScorer_reindex` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2778 | `theorem` | `Stage12Math.C3.sharedScorer_rename` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage12_math/formal/C4_WriteCollisionWindow.lean` (37 public, 1370 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 84 | `theorem` | `Stage12Math.C4.rms_scale_pos` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 94 | `theorem` | `Stage12Math.C4.rms_affine_logits` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 103 | `theorem` | `Stage12Math.C4.rms_order_invariance` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 130 | `theorem` | `Stage12Math.C4.takeover_pos_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 148 | `theorem` | `Stage12Math.C4.takeover_neg_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 173 | `theorem` | `Stage12Math.C4.strict_grammar_vertex_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 261 | `theorem` | `Stage12Math.C4.simultaneous_grammar_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 302 | `theorem` | `Stage12Math.C4.knife_edge_equal_slope_and_mean` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 309 | `theorem` | `Stage12Math.C4.knife_edge_intercept_counterexample` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 333 | `theorem` | `Stage12Math.C4.routed_write_separation` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 350 | `theorem` | `Stage12Math.C4.window_schur_decomposition` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 362 | `theorem` | `Stage12Math.C4.window_common_differential_equal_norm` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 373 | `theorem` | `Stage12Math.C4.window_selective_readout_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 393 | `theorem` | `Stage12Math.C4.window_selective_readout_attained` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 433 | `theorem` | `Stage12Math.C4.window_kernel_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 457 | `theorem` | `Stage12Math.C4.window_nonidentifiable_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 479 | `theorem` | `Stage12Math.C4.gram_trace_det_gap` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 488 | `theorem` | `Stage12Math.C4.gram_condition_optimal_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 517 | `theorem` | `Stage12Math.C4.decision_weight_ratio` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 535 | `theorem` | `Stage12Math.C4.equal_decision_weight_ratio` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 545 | `theorem` | `Stage12Math.C4.gradient_sign_dominance` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 569 | `theorem` | `Stage12Math.C4.weighted_gradient_sign_dominance` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 614 | `theorem` | `Stage12Math.C4.sigNeg_range` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 621 | `theorem` | `Stage12Math.C4.sigNeg_strictAnti` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 632 | `theorem` | `Stage12Math.C4.softplus_support` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 710 | `theorem` | `Stage12Math.C4.kkt_exists_unique` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 757 | `theorem` | `Stage12Math.C4.l2_reg_min_gap` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 779 | `theorem` | `Stage12Math.C4.l2_reg_min_iff_kkt` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 811 | `theorem` | `Stage12Math.C4.l2_reg_margin_sign_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 914 | `theorem` | `Stage12Math.C4.twofield_min_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 942 | `theorem` | `Stage12Math.C4.twofield_desync_rectangle_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 956 | `theorem` | `Stage12Math.C4.equal_prior_desync_band` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 967 | `theorem` | `Stage12Math.C4.equal_prior_band_nonempty_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 992 | `theorem` | `Stage12Math.C4.ball_min_from_multiplier` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1067 | `theorem` | `Stage12Math.C4.opposed_leverage_exists_unique` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1204 | `theorem` | `Stage12Math.C4.opposed_leverage_min_iff_kkt` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1256 | `theorem` | `Stage12Math.C4.opposed_leverage_margin_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean` (17 public, 2745 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 451 | `theorem` | `Stage12Math.C5.diagGram_phaseRotate_invariant` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 488 | `theorem` | `Stage12Math.C5.diagGram_eq_iff_coordU1Equiv` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 576 | `theorem` | `Stage12Math.C5.gram_factoring_readout_phase_blind` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 594 | `theorem` | `Stage12Math.C5.crossWindowGram_eq_iff_mode_products` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 652 | `theorem` | `Stage12Math.C5.matrixGram_eq_iff_normal_matrix_eq` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 709 | `theorem` | `Stage12Math.C5.entrywise_phase_blind_iff_row_support_le_one` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 777 | `theorem` | `Stage12Math.C5.coherent_scaling_and_u1_invariance` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 841 | `theorem` | `Stage12Math.C5.self_and_real_probe_conjugation_blind` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 924 | `theorem` | `Stage12Math.C5.self_and_real_probe_exact_o2_quotient` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1164 | `theorem` | `Stage12Math.C5.symQuad_breaks_conjugation` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1216 | `theorem` | `Stage12Math.C5.mixed_probe_polarization_recovery` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1259 | `theorem` | `Stage12Math.C5.all_complex_intensity_eq_iff_globalU1Equiv` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1336 | `theorem` | `Stage12Math.C5.star_intensity_and_u3_quotient_recovery` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1467 | `theorem` | `Stage12Math.C5.edge_graph_identifiability_and_zero_anchor_breakdown` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 1920 | `theorem` | `Stage12Math.C5.fixed_intensity_chart_lower_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2385 | `theorem` | `Stage12Math.C5.crossCoherent_basis_and_simplex_complete` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |
| 2469 | `theorem` | `Stage12Math.C5.fixed_dual_simplex_heads_projected_fiber_and_collision` | `true` | `[Classical.choice, Quot.sound, propext]` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage14_open_signal/v2j_c_fork_lean/ForkCert.lean` (24 public, 344 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 12 | `theorem` | `ForkCert.gap_symm` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 14 | `theorem` | `ForkCert.tolerance_nontransitive` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 19 | `theorem` | `ForkCert.away_from_boundary` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 41 | `theorem` | `ForkCert.Machine.same_state` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 46 | `theorem` | `ForkCert.Machine.swapped` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 79 | `theorem` | `ForkCert.aab_fails` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 82 | `theorem` | `ForkCert.shorter_safe` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 95 | `theorem` | `ForkCert.aab_shortest` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 101 | `theorem` | `ForkCert.exact_b_fails` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 113 | `theorem` | `ForkCert.Machine.transfer` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 119 | `theorem` | `ForkCert.Machine.least_failure` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 135 | `theorem` | `ForkCert.Machine.consume_pairs` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 180 | `theorem` | `ForkCert.Machine.finite_pair_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 199 | `theorem` | `ForkCert.choose2_twice` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 214 | `theorem` | `ForkCert.pair_count` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 219 | `theorem` | `ForkCert.pair_covered` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 233 | `theorem` | `ForkCert.pool_count` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 239 | `theorem` | `ForkCert.join_choose2` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 247 | `theorem` | `ForkCert.fibre_cost` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 264 | `theorem` | `ForkCert.Machine.fibre_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 284 | `theorem` | `ForkCert.three_cover_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 299 | `theorem` | `ForkCert.scaled_reject` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 305 | `theorem` | `ForkCert.scaled_all_words` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 313 | `theorem` | `ForkCert.scaled_shortest` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage14_open_signal/v2j_c_fork_lean_tight/ForkCert.lean` (24 public, 344 LOC, `STATIC_ONLY_NEEDS_CI_CHECK` — **exact duplicate of `research/stage14_open_signal/v2j_c_fork_lean/ForkCert.lean`**)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 12 | `theorem` | `ForkCert.gap_symm` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 14 | `theorem` | `ForkCert.tolerance_nontransitive` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 19 | `theorem` | `ForkCert.away_from_boundary` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 41 | `theorem` | `ForkCert.Machine.same_state` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 46 | `theorem` | `ForkCert.Machine.swapped` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 79 | `theorem` | `ForkCert.aab_fails` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 82 | `theorem` | `ForkCert.shorter_safe` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 95 | `theorem` | `ForkCert.aab_shortest` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 101 | `theorem` | `ForkCert.exact_b_fails` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 113 | `theorem` | `ForkCert.Machine.transfer` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 119 | `theorem` | `ForkCert.Machine.least_failure` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 135 | `theorem` | `ForkCert.Machine.consume_pairs` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 180 | `theorem` | `ForkCert.Machine.finite_pair_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 199 | `theorem` | `ForkCert.choose2_twice` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 214 | `theorem` | `ForkCert.pair_count` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 219 | `theorem` | `ForkCert.pair_covered` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 233 | `theorem` | `ForkCert.pool_count` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 239 | `theorem` | `ForkCert.join_choose2` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 247 | `theorem` | `ForkCert.fibre_cost` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 264 | `theorem` | `ForkCert.Machine.fibre_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 284 | `theorem` | `ForkCert.three_cover_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 299 | `theorem` | `ForkCert.scaled_reject` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 305 | `theorem` | `ForkCert.scaled_all_words` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 313 | `theorem` | `ForkCert.scaled_shortest` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage14_open_signal/v2j_c_fork_lean_tight/ForkRank.lean` (30 public, 456 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 16 | `theorem` | `ForkRank.advance_valid` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 32 | `theorem` | `ForkRank.rotate_dist` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 37 | `theorem` | `ForkRank.directed_step` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 61 | `theorem` | `ForkRank.rank_step` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 68 | `theorem` | `ForkRank.terminal_dir` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 74 | `theorem` | `ForkRank.reject_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 84 | `theorem` | `ForkRank.reject_rank` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 97 | `theorem` | `ForkRank.lower` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 112 | `theorem` | `ForkRank.rotate_decrease` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 121 | `theorem` | `ForkRank.merge_decrease` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 133 | `theorem` | `ForkRank.greedy` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 159 | `theorem` | `ForkRank.directed_witness` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 180 | `theorem` | `ForkRank.exact_rank` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 193 | `theorem` | `ForkRank.far_rank` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 215 | `theorem` | `ForkRank.extremal` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 247 | `theorem` | `ForkRank.padded_view` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 251 | `theorem` | `ForkRank.padded_step` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 256 | `theorem` | `ForkRank.padded_emit` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 260 | `theorem` | `ForkRank.padded_words` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 269 | `theorem` | `ForkRank.padded_onto` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 279 | `theorem` | `ForkRank.padded_fibre` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 286 | `theorem` | `ForkRank.padded_upper` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 302 | `theorem` | `ForkRank.padded_attained` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 321 | `theorem` | `ForkRank.tight_family` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 332 | `theorem` | `ForkRank.proper_prefix_safe` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 347 | `theorem` | `ForkRank.stretch_reject` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 353 | `theorem` | `ForkRank.stretch_words` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 369 | `theorem` | `ForkRank.group_insert` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 383 | `theorem` | `ForkRank.group_total` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 399 | `theorem` | `ForkRank.all_machines_upper` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage14_open_signal/v2j_c_ring_period/RingPeriod.lean` (30 public, 423 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 38 | `theorem` | `RingPeriod.incompatible_iff` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 57 | `theorem` | `RingPeriod.tone_low` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 62 | `theorem` | `RingPeriod.tone_high` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 68 | `theorem` | `RingPeriod.phase_shift` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 75 | `theorem` | `RingPeriod.phase_zero` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 86 | `theorem` | `RingPeriod.matching` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 115 | `theorem` | `RingPeriod.two_colors` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 120 | `theorem` | `RingPeriod.one_color_fails` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 128 | `theorem` | `RingPeriod.odd_multiple` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 136 | `theorem` | `RingPeriod.antipode_multiple` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 171 | `theorem` | `RingPeriod.propagate` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 179 | `theorem` | `RingPeriod.iterate_period` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 188 | `theorem` | `RingPeriod.phase_lift` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 197 | `theorem` | `RingPeriod.every_repeat` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 215 | `theorem` | `RingPeriod.early_distinct` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 224 | `theorem` | `RingPeriod.first_block` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 233 | `theorem` | `RingPeriod.label_lower` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 249 | `theorem` | `RingPeriod.size_pos` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 252 | `theorem` | `RingPeriod.half_decomposition` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 257 | `theorem` | `RingPeriod.half_residue` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 264 | `theorem` | `RingPeriod.size_divides` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 277 | `theorem` | `RingPeriod.runK` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 286 | `theorem` | `RingPeriod.fixed_quotient` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 292 | `theorem` | `RingPeriod.read_correct` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 311 | `theorem` | `RingPeriod.all_starts_upper` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 321 | `theorem` | `RingPeriod.sharp` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 331 | `theorem` | `RingPeriod.factor_half` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 346 | `theorem` | `RingPeriod.every_even_ring` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 357 | `theorem` | `RingPeriod.powers_unbounded` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 388 | `theorem` | `RingPeriod.four_phase_examples` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage14_open_signal/v2j_c_summary_labels/CacheColors.lean` (20 public, 338 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 28 | `theorem` | `CacheColors.shared_iff` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 73 | `theorem` | `CacheColors.graph_embedding` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 118 | `theorem` | `CacheColors.flip_clash` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 121 | `theorem` | `CacheColors.future_clash` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 127 | `theorem` | `CacheColors.all_time_conflict` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 141 | `theorem` | `CacheColors.two_colors` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 145 | `theorem` | `CacheColors.one_color_impossible` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 161 | `theorem` | `CacheColors.quotient_transport` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 167 | `theorem` | `CacheColors.online_endpoints` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 174 | `theorem` | `CacheColors.quotient_injective` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 205 | `theorem` | `CacheColors.three_quotient` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 222 | `theorem` | `CacheColors.tracks_flip` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 225 | `theorem` | `CacheColors.tracks_all` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 233 | `theorem` | `CacheColors.tracks_correct` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 249 | `theorem` | `CacheColors.two_online` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 252 | `theorem` | `CacheColors.one_online_impossible` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 256 | `theorem` | `CacheColors.same_physical_different_tags` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 261 | `theorem` | `CacheColors.emulator_not_fixed` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 298 | `theorem` | `CacheColors.both_numerical_emulators` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 305 | `theorem` | `CacheColors.two_state_constant` | `true` | `[Classical.choice]` | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage14_open_signal/v2j_c_two_host_witness/ProductWord.lean` (23 public, 359 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 25 | `theorem` | `ProductWord.swap_runs` | `true` | `[propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 33 | `theorem` | `ProductWord.least` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 49 | `theorem` | `ProductWord.consume` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 86 | `theorem` | `ProductWord.pair_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 98 | `theorem` | `ProductWord.cross_length` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 108 | `theorem` | `ProductWord.product_upper` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 143 | `theorem` | `ProductWord.fx_valid` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 146 | `theorem` | `ProductWord.fy_valid` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 159 | `theorem` | `ProductWord.reject_iff` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 164 | `theorem` | `ProductWord.block_lt` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 169 | `theorem` | `ProductWord.level_lt` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 175 | `theorem` | `ProductWord.start_level` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 179 | `theorem` | `ProductWord.last_level` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 190 | `theorem` | `ProductWord.low_steps` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 200 | `theorem` | `ProductWord.high_a` | `true` | `[Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 207 | `theorem` | `ProductWord.high_b` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 223 | `theorem` | `ProductWord.increment` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 246 | `theorem` | `ProductWord.lower` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 261 | `theorem` | `ProductWord.achieve` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 290 | `theorem` | `ProductWord.sorted_sharp` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 302 | `theorem` | `ProductWord.binary_sharp` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 320 | `theorem` | `ProductWord.no_boundary` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 326 | `theorem` | `ProductWord.scaled_words` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage19_routec_bcont/formal/Stage19_20_EMTheorems.lean` (7 public, 544 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 196 | `theorem` | `Stage19_20.text_prior_cancellation_binary` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 218 | `theorem` | `Stage19_20.text_prior_cancellation_multiclass_centered` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 253 | `theorem` | `Stage19_20.b2_edge03_parity_identity` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 311 | `theorem` | `Stage19_20.hermitian_symplectic_u1_invariance` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 332 | `theorem` | `Stage19_20.wilson_loop_local_u1_gauge_invariance` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 380 | `theorem` | `Stage19_20.cfo_single_edge_rotation_and_equidistant_cancellation` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 430 | `theorem` | `Stage19_20.rank1_scalar_wilson_loop_real_nonneg` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage20_rcg_rnd/formal/Stage20_Locked.lean` (7 public, 2548 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 215 | `theorem` | `Stage20_Locked.c4_exact_power` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 899 | `theorem` | `Stage20_Locked.comp_fiber_and_interventions` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 1305 | `theorem` | `Stage20_Locked.canonical_relabel_conjugate` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 1545 | `theorem` | `Stage20_Locked.tree_gauge_and_cycle` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 1744 | `theorem` | `Stage20_Locked.centered_phase_bound` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 1849 | `theorem` | `Stage20_Locked.triangle_covariance` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 2427 | `theorem` | `Stage20_Locked.integer_gate_certificates` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage20_rcg_rnd/formal/Stage21_LV5.lean` (5 public, 963 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 116 | `theorem` | `Stage21_LV5.two_witness_equal_law` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 230 | `theorem` | `Stage21_LV5.three_view_inverse` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 378 | `theorem` | `Stage21_LV5.frechet_paired_error` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 705 | `theorem` | `Stage21_LV5.receipt_charge_and_budget` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 894 | `theorem` | `Stage21_LV5.same_target_majority_and_transport` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean` (5 public, 1486 LOC, `VERIFIED_IN_CLOUD_CI`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 119 | `theorem` | `Stage22_CFO_NonDeg.edge_only_cfo_gauge_nonidentifiability` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 333 | `theorem` | `Stage22_CFO_NonDeg.intraburst_two_half_breaks_gauge` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 947 | `theorem` | `Stage22_CFO_NonDeg.b2_nondeg64_zero_single_edge_mi` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 1109 | `theorem` | `Stage22_CFO_NonDeg.b2_collapsible_edge_pairs_exact_count` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |
| 1362 | `theorem` | `Stage22_CFO_NonDeg.deterministic_frontend_host_bound` | `true` | whitelist `{propext, Classical.choice, Quot.sound}` | `VERIFIED_IN_CLOUD_CI` |

### `research/stage8_math_optimal/lean4/Stage8Math/M1M4Frontier.lean` (21 public, 1413 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 64 | `theorem` | `Stage8Math.M1M4Frontier.m4_coset_bad_event_linear_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 120 | `theorem` | `Stage8Math.M1M4Frontier.m4_endpoint_coupling_and_strip_kernel` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 165 | `theorem` | `Stage8Math.M1M4Frontier.m4_tail_gaussian_exp_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 195 | `theorem` | `Stage8Math.M1M4Frontier.m4_two_point_strip_barrier` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 274 | `theorem` | `Stage8Math.M1M4Frontier.m1_fiber_cs_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 538 | `theorem` | `Stage8Math.M1M4Frontier.m1_liouville_plateau_exact` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 564 | `theorem` | `Stage8Math.M1M4Frontier.m1_continued_fraction_floor_shift` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 608 | `theorem` | `Stage8Math.M1M4Frontier.m1_monomial_span_slow_step` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 678 | `theorem` | `Stage8Math.M1M4Frontier.m1_leading_digit_radix_gap` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 797 | `theorem` | `Stage8Math.M1M4Frontier.m1_sqrt2_pair_norm_gap` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 843 | `theorem` | `Stage8Math.M1M4Frontier.m1_scube_constellation_admissible` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1086 | `theorem` | `Stage8Math.M1M4Frontier.m2_joint_exponent_beats_g9` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1130 | `theorem` | `Stage8Math.M1M4Frontier.m2_boundary_kappa_small_budget` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1145 | `theorem` | `Stage8Math.M1M4Frontier.m2_joint_collision_vertical_offset` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1240 | `theorem` | `Stage8Math.M1M4Frontier.m2_dyadic_maximal_disjoint_sum` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1271 | `theorem` | `Stage8Math.M1M4Frontier.m2_two_query_target_subtract` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1290 | `theorem` | `Stage8Math.M1M4Frontier.m3_veronese_exponent_corrected` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1322 | `theorem` | `Stage8Math.M1M4Frontier.m3_mahler_uk_threshold` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1334 | `theorem` | `Stage8Math.M1M4Frontier.m3_reader_complexity_corrected` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1342 | `theorem` | `Stage8Math.M1M4Frontier.m3_vertical_replication_gap` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1375 | `theorem` | `Stage8Math.M1M4Frontier.m3_quarter_slope_readout_identity` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage8_math_optimal/lean4/Stage8Math/M6M7HostFrontier.lean` (22 public, 1359 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 65 | `theorem` | `Stage8Math.M6M7HostFrontier.rolle_zeros_card_le` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 121 | `theorem` | `Stage8Math.M6M7HostFrontier.exp_sum_zeros_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 218 | `theorem` | `Stage8Math.M6M7HostFrontier.exp_poly1_zeros_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 390 | `theorem` | `Stage8Math.M6M7HostFrontier.weighted_rolle_step` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 415 | `theorem` | `Stage8Math.M6M7HostFrontier.weighted_rolle_iter` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 446 | `theorem` | `Stage8Math.M6M7HostFrontier.boundary_exp_poly1_annihilated` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 566 | `theorem` | `Stage8Math.M6M7HostFrontier.deep_relu_binary_mod_exact` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 640 | `theorem` | `Stage8Math.M6M7HostFrontier.deep_relu_binary_mod_bounded` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 666 | `theorem` | `Stage8Math.M6M7HostFrontier.bss_cs_shift_ineq` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 754 | `theorem` | `Stage8Math.M6M7HostFrontier.bss_tight_step_count_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 781 | `theorem` | `Stage8Math.M6M7HostFrontier.aug_pool_gram_psd` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 868 | `theorem` | `Stage8Math.M6M7HostFrontier.aug_pool_unit_completion` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 921 | `theorem` | `Stage8Math.M6M7HostFrontier.carleman_kappa_kernels` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 998 | `theorem` | `Stage8Math.M6M7HostFrontier.carleman_uniform_two_cue_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1048 | `theorem` | `Stage8Math.M6M7HostFrontier.t11_five_term_telescoping` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1068 | `theorem` | `Stage8Math.M6M7HostFrontier.f2_span_unseen_flip` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1163 | `theorem` | `Stage8Math.M6M7HostFrontier.bernoulli_unseen_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1184 | `theorem` | `Stage8Math.M6M7HostFrontier.host_evidence_cos2_threshold` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1205 | `theorem` | `Stage8Math.M6M7HostFrontier.two_channel_prose_closed_form` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1224 | `theorem` | `Stage8Math.M6M7HostFrontier.prose_snr_interior_peak_iff` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1267 | `theorem` | `Stage8Math.M6M7HostFrontier.schur_complement_snr_gain` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1322 | `theorem` | `Stage8Math.M6M7HostFrontier.markov_pure_prop_zero_gain` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage8_math_optimal/lean4/Stage8Math/M8MemoryTradeoff.lean` (27 public, 1627 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 68 | `theorem` | `Stage8Math.M8MemoryTradeoff.cvar_kernel_energy_avg_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 102 | `theorem` | `Stage8Math.M8MemoryTradeoff.cvar_zero_leak_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 138 | `theorem` | `Stage8Math.M8MemoryTradeoff.cvar_global_floor_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 176 | `theorem` | `Stage8Math.M8MemoryTradeoff.cvar_localized_sidelobe_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 234 | `theorem` | `Stage8Math.M8MemoryTradeoff.support_hit_count_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 268 | `theorem` | `Stage8Math.M8MemoryTradeoff.k_min_cvar_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 360 | `theorem` | `Stage8Math.M8MemoryTradeoff.charge_one_tv_hybrid` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 436 | `theorem` | `Stage8Math.M8MemoryTradeoff.gaussian_chi2_dv_multiplier` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 546 | `theorem` | `Stage8Math.M8MemoryTradeoff.multi_active_markov_survival` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 589 | `theorem` | `Stage8Math.M8MemoryTradeoff.full_circle_alternating_kl_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 647 | `theorem` | `Stage8Math.M8MemoryTradeoff.gaussian_waterfilling_regime1_opt` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 719 | `theorem` | `Stage8Math.M8MemoryTradeoff.gaussian_waterfilling_regime2_opt` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 812 | `theorem` | `Stage8Math.M8MemoryTradeoff.phase_boundary_rho_star_gauss` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 870 | `theorem` | `Stage8Math.M8MemoryTradeoff.three_region_phase_diagram_exact` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1116 | `theorem` | `Stage8Math.M8MemoryTradeoff.blind_fusion_strictly_worse_than_wz` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1146 | `theorem` | `Stage8Math.M8MemoryTradeoff.fusion_phase_boundary_exact` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1196 | `theorem` | `Stage8Math.M8MemoryTradeoff.binary_blind_fusion_llr_cutoff` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1253 | `theorem` | `Stage8Math.M8MemoryTradeoff.binary_wz_strictly_between_twosided_and_ra` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1290 | `theorem` | `Stage8Math.M8MemoryTradeoff.t7_confounding_line_iff` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1306 | `theorem` | `Stage8Math.M8MemoryTradeoff.t7_confounding_negative_weight_exists` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1368 | `theorem` | `Stage8Math.M8MemoryTradeoff.t7_bhattacharyya_nonneg` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1395 | `theorem` | `Stage8Math.M8MemoryTradeoff.t7_bhattacharyya_eq_zero_iff` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1452 | `theorem` | `Stage8Math.M8MemoryTradeoff.t7_dup_nll_bounds` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1490 | `theorem` | `Stage8Math.M8MemoryTradeoff.t7_mis_gt_dup_nll` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1504 | `theorem` | `Stage8Math.M8MemoryTradeoff.t7_stale_nll_pos` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1548 | `theorem` | `Stage8Math.M8MemoryTradeoff.t7_law_of_total_variance` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1579 | `theorem` | `Stage8Math.M8MemoryTradeoff.bpsk_fourth_mixed_cumulant` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage8_math_optimal/lean4/Stage8Math/M9M5FeedbackIdent.lean` (20 public, 1281 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 79 | `theorem` | `Stage8Math.M9M5FeedbackIdent.quadrature_iq_det_exact` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 113 | `theorem` | `Stage8Math.M9M5FeedbackIdent.symbol_cfo_two_window_collision_and_three_window_sep` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 161 | `theorem` | `Stage8Math.M9M5FeedbackIdent.bpsk_always_rank_deficient` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 187 | `theorem` | `Stage8Math.M9M5FeedbackIdent.qpsk_four_probe_rank_obstruction` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 229 | `theorem` | `Stage8Math.M9M5FeedbackIdent.qpsk_five_and_pi4_four_full_rank` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 285 | `theorem` | `Stage8Math.M9M5FeedbackIdent.qpsk_nonlinear_ambiguity_curve_exact` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 378 | `theorem` | `Stage8Math.M9M5FeedbackIdent.rank_one_k_probe_fisher_attainment` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 482 | `theorem` | `Stage8Math.M9M5FeedbackIdent.transfer_cone_minimax_exact` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 518 | `theorem` | `Stage8Math.M9M5FeedbackIdent.transfer_damped_dichotomy` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 586 | `theorem` | `Stage8Math.M9M5FeedbackIdent.high_prob_transfer_all_eta_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 634 | `theorem` | `Stage8Math.M9M5FeedbackIdent.soft_threshold_moments_transfer_bound` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 721 | `theorem` | `Stage8Math.M9M5FeedbackIdent.ridge_eigen_transfer_identity` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 760 | `theorem` | `Stage8Math.M9M5FeedbackIdent.multi_mechanism_risk_decomposition` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 801 | `theorem` | `Stage8Math.M9M5FeedbackIdent.map_tv_margin_stability` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 847 | `theorem` | `Stage8Math.M9M5FeedbackIdent.binary_flip_llr_threshold` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 868 | `theorem` | `Stage8Math.M9M5FeedbackIdent.huber_chernoff_misspec_exponent` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 945 | `theorem` | `Stage8Math.M9M5FeedbackIdent.surgical_revision_iff_cov_orth` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 974 | `theorem` | `Stage8Math.M9M5FeedbackIdent.bhattacharyya_tv_lecam_sharpened` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1090 | `theorem` | `Stage8Math.M9M5FeedbackIdent.fold_collision_integer_and_jensen_kernel` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1170 | `theorem` | `Stage8Math.M9M5FeedbackIdent.fold_near_threshold_exact_kernel` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage8_math_optimal/lean4/Stage8Math/Prelude.lean` (49 public, 1168 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 67 | `theorem` | `Stage8Math.Prelude.gaussGain_zero` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 70 | `theorem` | `Stage8Math.Prelude.gaussGain_nonneg` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 73 | `theorem` | `Stage8Math.Prelude.gaussGain_lt_one` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 78 | `theorem` | `Stage8Math.Prelude.gaussGain_mono` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 84 | `theorem` | `Stage8Math.Prelude.gaussGain_strictMono` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 91 | `theorem` | `Stage8Math.Prelude.gaussGain_concave_gap` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 105 | `theorem` | `Stage8Math.Prelude.gaussGain_concave` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 122 | `theorem` | `Stage8Math.Prelude.gaussMMSE_eq_sub_gain` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 129 | `theorem` | `Stage8Math.Prelude.gaussMMSE_antitone_prec` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 144 | `theorem` | `Stage8Math.Prelude.decorr_phase_boundary` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 165 | `theorem` | `Stage8Math.Prelude.decorr_archival_irreplaceable` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 180 | `theorem` | `Stage8Math.Prelude.decorrEffPrec_bounds` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 196 | `theorem` | `Stage8Math.Prelude.gaussMMSE_decorrEffPrec_eq` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 268 | `theorem` | `Stage8Math.Prelude.binary_pinsker` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 425 | `theorem` | `Stage8Math.Prelude.log_sum_ineq` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 476 | `theorem` | `Stage8Math.Prelude.klDiv_nonneg` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 485 | `theorem` | `Stage8Math.Prelude.tvDist_eq_pos_part` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 515 | `theorem` | `Stage8Math.Prelude.sum_min_eq_one_sub_tvDist` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 531 | `theorem` | `Stage8Math.Prelude.pinsker_finset` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 601 | `theorem` | `Stage8Math.Prelude.tvDist_le_sqrt_half_klDiv` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 615 | `theorem` | `Stage8Math.Prelude.lecam_binary_error_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 630 | `theorem` | `Stage8Math.Prelude.sq_add_sq_ge_half_sub_sq` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 636 | `theorem` | `Stage8Math.Prelude.lecam_mse_tv_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 657 | `theorem` | `Stage8Math.Prelude.lecam_mse_kl_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 672 | `theorem` | `Stage8Math.Prelude.all_miss_coupling_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 695 | `lemma` | `Stage8Math.Prelude.dot_comm` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 699 | `lemma` | `Stage8Math.Prelude.dot_add_left` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 702 | `lemma` | `Stage8Math.Prelude.dot_add_right` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 705 | `lemma` | `Stage8Math.Prelude.dot_sub_left` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 708 | `lemma` | `Stage8Math.Prelude.dot_sub_right` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 711 | `lemma` | `Stage8Math.Prelude.dot_smul_left` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 714 | `lemma` | `Stage8Math.Prelude.dot_smul_right` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 717 | `lemma` | `Stage8Math.Prelude.normSq_nonneg` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 721 | `lemma` | `Stage8Math.Prelude.normSq_add` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 727 | `lemma` | `Stage8Math.Prelude.normSq_smul` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 733 | `theorem` | `Stage8Math.Prelude.cauchy_schwarz_sq` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 759 | `theorem` | `Stage8Math.Prelude.dot_transpose_mulVec` | `false` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 769 | `theorem` | `Stage8Math.Prelude.nullspace_opposite_update` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 781 | `theorem` | `Stage8Math.Prelude.identifiable_iff_orth_ker` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 798 | `theorem` | `Stage8Math.Prelude.rowspace_ker_pythagoras` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 810 | `theorem` | `Stage8Math.Prelude.transfer_cone_weighted_cs` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 841 | `theorem` | `Stage8Math.Prelude.kernel_component_risk_floor` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 871 | `theorem` | `Stage8Math.Prelude.minimal_disambiguating_probe_rank` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 896 | `theorem` | `Stage8Math.Prelude.weighted_am_gm` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 933 | `theorem` | `Stage8Math.Prelude.exp_bit_split_lower` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 987 | `theorem` | `Stage8Math.Prelude.exp_bit_split_attained` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1074 | `theorem` | `Stage8Math.Prelude.subgrad_kkt_min_opt` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1102 | `theorem` | `Stage8Math.Prelude.exists_fiber_card_ge_avg` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 1132 | `theorem` | `Stage8Math.Prelude.pigeonhole_collision_of_card_lt` | `true` | *static only* | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/stage9a/SharedRouting.lean` (9 public, 161 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 16 | `theorem` | `EMFloatFormer.Stage9A.winnerMember` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 24 | `theorem` | `EMFloatFormer.Stage9A.winnerDominates` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 56 | `theorem` | `EMFloatFormer.Stage9A.optimalSharedEncoder` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 64 | `theorem` | `EMFloatFormer.Stage9A.codebookMonotone` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 81 | `theorem` | `EMFloatFormer.Stage9A.codewordMarginal` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 107 | `theorem` | `EMFloatFormer.Stage9A.oracleWordRegret` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 120 | `theorem` | `EMFloatFormer.Stage9A.antipodalFibreZero` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 136 | `theorem` | `EMFloatFormer.Stage9A.relativeUnitRotation` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 148 | `theorem` | `EMFloatFormer.Stage9A.binaryPilotReliability` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/u1_shared_evidence/FiniteEnvelope.lean` (2 public, 42 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 16 | `theorem` | `U1Route.peak_mem` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 27 | `theorem` | `U1Route.peak_upper` | `true` | `[]` (axiom-free) | `STATIC_ONLY_NEEDS_CI_CHECK` |

### `research/u1_shared_evidence/U1Routing.lean` (13 public, 210 LOC, `STATIC_ONLY_NEEDS_CI_CHECK`)

| Line | Kind | Qualified Name | `#print axioms` | Axioms / Bound | Status |
|---:|---|---|---|---|---|
| 46 | `theorem` | `EMFloatFormer.U1Routing.score_le_envelope` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 56 | `theorem` | `EMFloatFormer.U1Routing.encode_attains` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 73 | `theorem` | `EMFloatFormer.U1Routing.measurable_envelope` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 81 | `theorem` | `EMFloatFormer.U1Routing.measurable_word_event` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 106 | `theorem` | `EMFloatFormer.U1Routing.integrable_envelope` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 114 | `theorem` | `EMFloatFormer.U1Routing.expected_book_optimal` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 123 | `theorem` | `EMFloatFormer.U1Routing.binary_advantage` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 136 | `theorem` | `EMFloatFormer.U1Routing.add_sign_coordinate` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 145 | `theorem` | `EMFloatFormer.U1Routing.unit_action_bound` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 152 | `theorem` | `EMFloatFormer.U1Routing.unit_action_attains` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 171 | `theorem` | `EMFloatFormer.U1Routing.shared_power_product` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 180 | `theorem` | `EMFloatFormer.U1Routing.common_power_covariance` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
| 189 | `theorem` | `EMFloatFormer.U1Routing.gaussian_power_covariance_pos` | `true` | `[Classical.choice, Quot.sound, propext]` | `STATIC_ONLY_NEEDS_CI_CHECK` |
