# Stage 22 NeurIPS/ICLR Reproducibility Master Dossier & Checklist

- **Spec ID:** `EMFF-S22-REPRO-MANIFEST-V2-DRAFT` (`stage22_evidence_v2_draft_schema_v1`)
- **Master Gate Verdict (Dot #58):** `GO_WAVE0_CODE_AND_CLOUD_LEAN_CI / HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND`
- **`blind64` Status:** `SEALED_UNTOUCHED` (`7/7` independent lock sources verified; payload never opened)
- **`stage22_atomic_confirm32` Status:** `SPENT` (disjoint replacement: `stage22_r2_atomic_confirm128`)
- **Checkpoint E1 Status:** `HOLD_E1` (6-pack sign-off pending Wave-B `Q0-Q5` + green Lean Cloud-CI URL)
- **Baseline Publication Audit (`v3.1`):** `WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY (7_PENDING)` (`CAMERA_READY_PASS` revoked; `7` blockers remain on legacy manuscripts)
- **Verified Cloud-CI Lean `4.36.0` Public Declarations:** **`193 (177 frozen + 16 Unwrap cert-verified)`** (`12` files, `454` private lemmas; Run `50444329180` cert verified; `0` pending)
- **V2 Draft Evidence Ledger:** [`evidence_v2_draft.jsonl`](evidence_v2_draft.jsonl) (`239` records: `170 OBSERVED`, `9 DERIVED`, `3 FORMALLY_PROVED`, `1 CI_RUN_RECORDED_NO_INREPO_CERT`, `25 CODE_VERIFIED`, `28 PENDING_WAVE_B`, `3 PENDING_CLOUD_CI`)

> **Zero-Fabrication Contract:** Every unexecuted Wave-B experiment, missing `Q11`/`Q13`/`Q22` artifact, optional coax capture, prospective shielded OTA campaign, and unverified Cloud-CI Lean proof is strictly tagged `PENDING_WAVE_B` or `PENDING_CLOUD_CI` with `value: null`, `numerator: null`, `source_artifact: null`, `source_sha256: null`, and `ci_url: null`. Frozen `research/stage22_evidence/` and historical Stage 8-21 archives remain strictly untouched.

---

## Part I. NeurIPS Paper Checklist (Items 1-16) & ICLR Reproducibility Mapping

Statuses use honest evidentiary grading (`YES_ARCHIVE_ONLY`, `PARTIAL`, `PENDING_WAVE_B`, `PENDING_CLOUD_CI`, `N/A`) — zero premature `[x]` marks for unexecuted claims.

| # | NeurIPS Checklist Item | Status | Exact Evidence Anchor / Honest Gap |
| :-: | :--- | :--- | :--- |
| **1** | **Claims** — Claims accurately reflect scope and experimental evidence | `PARTIAL` | Frozen `CLAIM_LEDGER.md` enforces mandatory downgrades (`D1`-`D12`); `v3.1` revoked `CAMERA_READY_PASS` (`7` legacy `PENDING` claims); `c63_a_s1` false-green `PASS` downgraded to `FORMAT_INIT_ONLY` + `VACUOUS_SIGNAL_BLIND`; `CLEAN B|gold_A=32/32` scoped per Dot #58 #1. Main claims await Wave-B `Q0`-`Q7`. |
| **2** | **Limitations** — Open discussion of assumptions, failure modes, RuleHost ceiling | `YES_ARCHIVE_ONLY` | Closed-DSL `solve_sealed_table_rule_host` (`<0.1 ms`, `0` params) disclosed as Row-0 baseline; `r == r_mag` (`0/1,033,595` discordant pairs), Pluto `dd_evm` Brier (`-20.71%` lower / `r +26.11%` higher), Pluto FER `+3.02 pp`, `L1014` 3-loop `+4.77 dB`, `EM2` `0.351293` contraction, `Q4 omega=pi->0`, `pi/128` wrapping gap, and `FRESH_SHIELDED_OTA_8_4_8_PENDING` documented openly. |
| **3** | **Theory Assumptions & Proofs** — Complete statements, hypotheses, machine-checked proofs | `YES_ARCHIVE_ONLY` | `193 (177 frozen + 16 Unwrap cert-verified)` public Lean `4.36.0` declarations (`12` files, `454` private lemmas; `190` theorem, `1` lemma, `2` demoted propositions; `6` HW assumptions excluded) verified in Cloud CI (`Stage22_CFO_NonDeg.lean` Run `50314913121` / `50444329234`, `Stage22_CFO_Unwrap.lean` Run `50444329180` cert verified). `CRT(256,255)` noiseless uniqueness split from `HIGH_SNR_ONLY_GE_30DB` empirical AWGN hypothesis. |
| **4** | **Experimental Result Reproducibility** — Exact steps, seeds, splits, hashes | `PARTIAL` | Deterministic ledger (`build_repro_manifest.py --check`), `SPLIT_REGISTRY_V2.json` (`40` splits, `0/780` overlaps), `SHA256SUMS` (`33/33` dirs PASS), locked `backend_tuple`, and `8/8` poison-pill checks verified. Live Wave-B multi-seed receipts and `Q11` GLRT calibration table remain `PENDING_WAVE_B`. |
| **5** | **Open Access to Data & Code** — Scripts, configs, manifests, blinded seals | `PARTIAL` | Code, unit tests (`236` static unittest methods across `24/24` Wave-0/Q modules), Stage 9A corpus hash lock (`30` files, `4,019,724,575 B`), and sanitized `c63` archive are in-tree. Raw SDR archive (`EMFF_DATA_CACHE`) requires external host for `PB-v2`; `blind64` remains sealed. |
| **6** | **Experimental Setting / Details** — Hyperparameters, codecs, prompts, tolerances | `PARTIAL` | Phase-1 `locked_train_config` (`lr_peak=2e-4`, `lr_end=2e-5`, `warmup=16`, `wd=0.01`, `clip=1.0`, `TF32=False`, `enable_thinking=False`, `BF16`) archived in `a_s1_receipt.json` / `a_d0r_receipt.json` / `c1..c5_receipt.json`. Wave-B `Stack v2` (`tau_flow=0.50`, `WSD-512`, `beta2=0.98`, `rsLoRA 4/sqrt(r)`, `BD-Orth-ConstNorm`, `FP32-SwiGLU`) code-verified in `W01`/`W05`/`Q14`, unexecuted. |
| **7** | **Experiment Statistical Significance** — Error bars, paired tests, multiplicity, seeds | `PENDING_WAVE_B` | Code-verified in `Q12` (`research/stage22_stats_v2`): Tango/exact unconditional/bootstrap-t/shifted sign-flip non-zero margin CIs, exact Beta-Binomial shared-root calibration, `IUT` vs Holm `K=2` vs Bonferroni, reproducible `confirm128` power sim, split-locked `K=16` `net=0` derangements, and `Re`-signed `Im`-blind PGF null. Query-level p-values banned (`DEFF=2.50x-4.00x`). Live multi-seed runs pending Wave-B. |
| **8** | **Experiments Compute Resources** — GPU type, memory, software, runtime, CU budget | `PARTIAL` | Live L4 anchor recorded verbatim: `NVIDIA L4` (`22.034 GiB`, SM `8.9`, `2.73 CU/hr`), `torch 2.14.1+cu130`, `transformers 5.24.1`, `flash_linear_attention 0.6.2`, `causal_conv1d=null`, `numpy 2.4.6`, `python 3.13.18`. Phase-1 CU spend `22.12 CU` (`2453.11 -> 2430.99 CU`, verified stop `Active assignments: 0`, `0.00/hr`). Note: `Q30` models post-`c63` balance `2,428.76 CU` (Delta `2.23 CU` reflects `c63` live session; re-verify live billing pre-Wave-B). Wave-B actuals `PENDING_WAVE_B`. |
| **9** | **Code of Ethics** — Adherence to venue ethics & privacy hygiene | `YES_ARCHIVE_ONLY` | Pure synthetic RF/symbolic benchmarks + public archival RF corpora (`PlutoSDR`, `CTTC USRP X310`); zero PII, zero human subjects, zero host paths/usernames/emails in reproducible artifacts. |
| **10** | **Broader Impacts** — Dual-use & safety scope (RF diagnostics / LLM reasoning) | `PARTIAL` | Defensive reliability/failure-mode auditing of scientific AI systems; formal scope prevents misleading safety/RF deployment claims (e.g., `FRESH_SHIELDED_OTA_8_4_8_PENDING`, `RuleHost` ceiling). Final manuscript broader-impact paragraph tracked in `Q19` (`stage22_main_ml_v2`). |
| **11** | **Safeguards** — Release controls, fail-closed gates, blind-set air gap | `PARTIAL` | `blind64 = SEALED_UNTOUCHED`, `8/8` poison-pill checks (`W10`), `EMFFBypassLatch` (`max_abs_diff = 0.0`), `verify_gpu_release_receipt` stop guards (`Q30`), and `E1_SIGNED_UNSEAL_TOKEN` anti-replay (`Q21`). Explicit downstream launch-ticket non-issuance suite (`Q13`) pending merge. |
| **12** | **Licenses for Existing Assets** — Base models, libraries, archival datasets | `PARTIAL` | Frozen base host `Qwen/Qwen3.5-4B` pinned at rev `851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`; pure-attn control `Qwen/Qwen2.5-3B` specified in `W07a`; Stage 9A corpus locked via `research/stage9a/inputs.json`. Complete SPDX license table to be finalized inside submission camera-ready `ARTIFACT_PROVENANCE.md` (`Q19`). |
| **13** | **New Assets** — Documentation, checksums, splits for newly created benchmarks | `PARTIAL` | `SPLIT_REGISTRY_V2.json`, `codecs_signed_s22r2.py` (`155`/`209`), `panels_1bt_hol.py`, `track1d_generator.py`, and sanitized `c63` negative-control archive are documented with `SHA256SUMS`. Dataset cards & external archival DOI minting occur only post-Wave-B/E1. |
| **14** | **Crowdsourcing / Human Subjects** — Recruitment, compensation, consent | `N/A` | Zero crowdsourcing or human-subject experiments. |
| **15** | **IRB Approvals** — Institutional review for human subjects | `N/A` | Zero human-subject data collection. |
| **16** | **Declaration of LLM Usage** — Transparent disclosure of AI assistance | `PARTIAL` | Research/engineering drafting and cross-review workflows documented internally in provenance templates; venue-compliant disclosure statement required in final manuscript text before submission (`Q16`-`Q19`). |

**ICLR Reproducibility Alignment Summary:** Reproducibility Statement (`PARTIAL` — points to this dossier + `evidence_v2_draft.jsonl`), Theoretical Proofs (`YES_ARCHIVE_ONLY` — `193 (177 frozen + 16 Unwrap cert-verified)`, `0` pending), Datasets/Splits (`PARTIAL` — `0/780` overlaps verified, `pub128`/`confirm128` unexecuted), Code & Seeds (`PARTIAL` — unit-tested on CPU with `torch.set_num_threads(1)`, Wave-B live GPU unexecuted), Portfolio LaTeX Audit (`AUDIT_BLOCKED (7_BLOCKERS)`, `missing_canonical_roles=["companion_frozen_note"]`, `7` blockers tracked in `publication/stage22_portfolio_build/portfolio_build_report.json`).

---

## Part II. `blind64 = SEALED_UNTOUCHED` Lock & Compute Environment Anchor

| Source Artifact | Verified Field | Observed Value | Locked |
| :--- | :--- | :--- | :-: |
| `research/stage22_evidence/SPLIT_REGISTRY.json` | `splits[stage22_blind64]` | `lifecycle_status=SEALED_PENDING,is_blind=True` | `PASS` |
| `research/stage22_r2_audit/SPLIT_REGISTRY_V2.json` | `blind64_mde_banner.status` | `SEALED_UNTOUCHED` | `PASS` |
| `research/stage22_r2/R2_GATE_TICKET.json` | `blind64_status` | `HOLD_BLIND_SEALED_UNTOUCHED` | `PASS` |
| `research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json` | `blind64_status` | `SEALED_UNTOUCHED` | `PASS` |
| `research/stage22_phys_1b/results/colab_bf16/colab_bf16_summary.json` | `blind64_status` | `SEALED_UNTOUCHED` | `PASS` |
| `research/stage22_bcont_1c/results/colab_bf16/colab_bf16_summary.json` | `blind64_status` | `SEALED_UNTOUCHED` | `PASS` |
| `research/stage22_dot59_packet/dot59_checklist.json` | `blind64_status/e1_status` | `SEALED_UNTOUCHED/HOLD_E1` | `PASS` |

**Split Registry V2 Check:** `40` splits, `3108` unique root IDs, `780` pairwise checks, **`0` overlaps**. `stage22_blind128_v2` remains an unminted policy reservation (`MINT_ONLY_IF_V2_SUPERSEDES_V1`).

**Pinned Silicon & Software Stack (Phase-1 & Live `c63` `bootstrap_env_manifest.json`):**
- GPU: `NVIDIA L4` (`22.034 GiB`, SM `8.9`, `2.73 CU/hr`, `mamba_ssm_dtype='float32'` -> `49.50 MiB/page` GDN cache)
- Software: `python 3.13.18`, `torch 2.14.1+cu130`, `cuda 13.0`, `transformers 5.24.1`, `flash_linear_attention 0.6.2`, `causal_conv1d=None`, `numpy 2.4.6`, `bf16_supported=True`
- Frozen Host: `Qwen/Qwen3.5-4B` @ `851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a` (`TF32=False`, `enable_thinking=False`)
- Phase-1 Archived Stop Receipt: `cu_start=2441.00 -> cu_end=2430.99` (`cu_delta=10.01`, total Phase-1 `22.12 CU` from `2453.11`, `stop_rc=0`, `Active assignments: 0`, `Usage rate: 0.00/hr`)
- Historical Cloud-CI Runs Tracked in `BASELINE_MANIFEST.json`: `10` runs (`5` `VERIFIED_IN_CLOUD_CI`, incl. Stage 22 Run `50314913121`)

---

## Part III. Verified Archived Stage 22 Phase-1 Receipt Inventory

Inventoried **`33`** finite, BOM-free JSON receipts across `research/stage22_{host_1a,host_1a_compact,phys_1b,bcont_1c}/results/`:

| Receipt Path | LF Bytes | LF SHA-256 (16-hex) | `is_mock` | Key Observed Fact |
| :--- | ---: | :--- | :-: | :--- |
| `research/stage22_host_1a/results/colab_bf16/a_d0r_receipt.json` | 302880 | `6219e86e11089d60` | `False` | status=STOP_ADDRESS; B1=16/16; AB=16/16; B2_jump=14/16; B2_comp=9/16; FREE_10ID_exact=0.78125; wall_s=1789.632 |
| `research/stage22_host_1a/results/colab_bf16/a_s1_receipt.json` | 179538 | `295ff0110e24686e` | `False` | status=PASS; strict_pair=3/40; drop=0.025000000000000022; wall_s=1012.579; bypass=0.0 |
| `research/stage22_host_1a/results/colab_bf16/bootstrap_env_manifest.json` | 347 | `0e9397da210bda9a` | `None` | gpu=NVIDIA L4; vram_gb=22.034; torch=2.14.1+cu130; transformers=5.24.1; fla=0.6.2; causal_conv1d=None |
| `research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json` | 3494 | `6ec00ca47ff3d45d` | `None` | spec_id=EMFF-S22A-BSTRUCT-TF-v1; blind64_status=SEALED_UNTOUCHED |
| `research/stage22_host_1a/results/colab_bf16/gpu_release_receipt.json` | 1054 | `cfa62fd7b4241953` | `None` | cu_start=2441.0; cu_end=2430.99; cu_delta=10.01; stop_rc=0 |
| `research/stage22_host_1a/results/colab_bf16/smoke_receipt.json` | 18437 | `96a6b3d8a9563632` | `False` | status=PASS; wall_s=97.34; bypass=0.0 |
| `research/stage22_host_1a/results/compact_bpe_certificate.json` | 7407 | `c22ddcdb428e55be` | `None` | spec_id=EMFF-S22A-BSTRUCT-TF-v1; passed=None |
| `research/stage22_host_1a/results/stage22a_cpu_preflight.json` | 6716 | `c015550170bb94d3` | `False` | spec_id=EMFF-S22A-BSTRUCT-TF-v1; passed=None |
| `research/stage22_host_1a_compact/results/compact63_cpu_preflight.json` | 74368 | `9cd48faf4beafc2a` | `False` | status=PASS; b2_comp_op_counts={"T1": 128, "T2": 128} |
| `research/stage22_phys_1b/results/b2_shortcut_census.json` | 44199 | `745867579772da7b` | `None` | spec_id=stage22_b2_shortcut_census_v1; passed=True |
| `research/stage22_phys_1b/results/cfo_identifiability_audit.json` | 13576 | `772109434336f6b3` | `None` | spec_id=stage22_cfo_identifiability_audit_v1; passed=True |
| `research/stage22_phys_1b/results/colab_bf16/bootstrap_env_manifest.json` | 347 | `0e9397da210bda9a` | `None` | gpu=NVIDIA L4; vram_gb=22.034; torch=2.14.1+cu130; transformers=5.24.1; fla=0.6.2; causal_conv1d=None |
| `research/stage22_phys_1b/results/colab_bf16/colab_bf16_summary.json` | 5210 | `a4cde6c8dbd06f70` | `None` | spec_id=EMFF-S22-1B-T-V1; blind64_status=SEALED_UNTOUCHED |
| `research/stage22_phys_1b/results/colab_bf16/eval_1bt_s1_g4_snr0.json` | 21465 | `95bd99e5f2a275c5` | `False` | passed=True; wall_s=2747.432; pooled_delta_deg_q=-0.0020833333333333814; pooled_delta_deg_r=0.0 |
| `research/stage22_phys_1b/results/stage22_1b_cpu_audit.json` | 761150 | `25d4be2f96693701` | `None` | passed=True; grid_cells=12; T_EM2_min_root=1.0; T_B0_min_root=0.0 |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C1/c1_receipt.json` | 22758 | `a58771b2db19af41` | `False` | arm=C1; dev32=5/32 (shuf=4/32); dev_gate_passed=False; wall_s=2308.478 |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C1/queue_manifest.json` | 517 | `202ed81e7a5879ca` | `None` | spec_id=None; passed=None |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C2/c2_receipt.json` | 22765 | `bda11dc0ba8afa25` | `False` | arm=C2; dev32=10/32 (shuf=4/32); dev_gate_passed=False; wall_s=2286.839 |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C2/queue_manifest.json` | 517 | `202ed81e7a5879ca` | `None` | spec_id=None; passed=None |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C3/c3_receipt.json` | 28002 | `0e45fb3262d82664` | `False` | arm=C3; dev32=12/32 (shuf=5/32); dev_gate_passed=False; wall_s=4185.619 |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C3/queue_manifest.json` | 517 | `bd12009f45cf7d73` | `None` | spec_id=None; passed=None |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C4/c4_receipt.json` | 27903 | `45d39ae8e9573973` | `False` | arm=C4; dev32=6/32 (shuf=6/32); dev_gate_passed=False; wall_s=4353.163 |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C4/queue_manifest.json` | 517 | `5a69f58e0757ca8b` | `None` | spec_id=None; passed=None |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C5/c5_receipt.json` | 30963 | `47908e54f63407b2` | `False` | arm=C5; dev32=5/32 (shuf=1/32); dev_gate_passed=False; wall_s=2585.804; confirm32=10/32 (shuf=6/32) |
| `research/stage22_bcont_1c/results/colab_bf16/arm_C5/queue_manifest.json` | 517 | `202ed81e7a5879ca` | `None` | spec_id=None; passed=None |
| `research/stage22_bcont_1c/results/colab_bf16/bootstrap_env_manifest.json` | 347 | `0e9397da210bda9a` | `None` | gpu=NVIDIA L4; vram_gb=22.034; torch=2.14.1+cu130; transformers=5.24.1; fla=0.6.2; causal_conv1d=None |
| `research/stage22_bcont_1c/results/colab_bf16/colab_bf16_summary.json` | 15186 | `c4aac071338e1f56` | `None` | spec_id=EMFF-S22C-BCONT-1C-V1; blind64_status=SEALED_UNTOUCHED |
| `research/stage22_bcont_1c/results/colab_bf16/early_probes_frozen_rnd_bal.json` | 22509 | `389d76f1ae605c59` | `False` | spec_id=EMFF-S22C-BCONT-1C-V1; passed=True |
| `research/stage22_bcont_1c/results/colab_bf16/early_probes_frozen_rnd_raw.json` | 22448 | `3cb148178885bbf9` | `False` | spec_id=EMFF-S22C-BCONT-1C-V1; passed=True |
| `research/stage22_bcont_1c/results/colab_bf16/env_smoke.json` | 571 | `a98c90ae76aea4d2` | `False` | spec_id=EMFF-S22C-BCONT-1C-V1; passed=None |
| `research/stage22_bcont_1c/results/colab_bf16/gpu_release_receipt.json` | 1054 | `cfa62fd7b4241953` | `None` | cu_start=2441.0; cu_end=2430.99; cu_delta=10.01; stop_rc=0 |
| `research/stage22_bcont_1c/results/colab_bf16/smoke_receipt.json` | 3749 | `cf06379e3bf961e3` | `False` | passed=True; wall_s=264.47 |
| `research/stage22_bcont_1c/results/stage22c_geometry_audit.json` | 31123 | `c3c4f49970f3b18e` | `None` | spec_id=EMFF-S22C-BCONT-1C-V1; passed=True |

**Legacy V1 Ledger Cross-Check (`research/stage22_evidence/evidence.jsonl`):** `101` source SHA-256 digests matched verbatim, `0` mismatches.

---

## Part IV. Live `c63` Negative-Control Archive & Forensics

| Sanitized Artifact | LF Bytes | LF SHA-256 (16-hex) | Status / Verdict |
| :--- | ---: | :--- | :--- |
| `research/stage22_r2_audit/c63_negative_control_receipts/c63_negative_control_summary.json` | 1380 | `d6eb2ab7b8057cda` | `codec_disposition=OOD_CLIFF_DISQUALIFIED_FOR_1BT`, `privacy_hygiene_verified=True` |
| `research/stage22_r2_audit/c63_negative_control_receipts/c63_a_s1_sanitized.json` | 4455 | `c23c66e9032d18ae` | raw=`PASS` -> hardened=`FORMAT_INIT_ONLY` + `VACUOUS_SIGNAL_BLIND` (`strict=1/40`, `drop=-0.025000000000000022`, `wall=726.801s`, `1.3932x`) |
| `research/stage22_r2_audit/c63_negative_control_receipts/c63_a_d0r_sanitized.json` | 6662 | `eaf702603911445d` | status=`STOP_ADDRESS` (`B1=0/16`, `AB=0/16`, `B2_jump=0/16`, `B2_comp=1/16`, `FREE=9/32`, `B|gold_A=32/32` CLEAN-only, `wall=1293.234s`) |
| `research/stage22_c63_forensics/c63_forensics_report.json` | 263895 | `17574d47118d054b` | `refutes_diag_sufficiency=True`, `aggregate_proves_3to1=False` |
| `research/stage22_c63_forensics/c63_matched_root_fixture.json` | 615306 | `f1583a9369636dba` | Matched-root CLEAN/T1/T2/T12 intervention fixture (Dot #58 #1) |

> **Dot #58 #1 Epistemic Note:** `space_alpha_bijective_63` is archived as a negative control (`OOD_CLIFF_DISQUALIFIED_FOR_1BT`), without claiming letter encodings are permanently impossible. On `a_d0r_fit`, `CLEAN B|gold_A = 32/32` refutes that diagnostic's sufficiency (prompt-only Bayes achieves `32/32` on `CLEAN`/`T1` and `0/32` on `T2`/`T12`), while aggregate `CLEAN` + OLS alone does **not** uniquely prove a specific `3:1` memorization mechanism.

---

## Part V. Merged Wave-0, Dot #58 & Q-Series Modules + `SHA256SUMS` Coverage

- **Wave-0 / Q-Series Modules Present:** `24/24` (`236` static unittest methods)
- **Audited Package `SHA256SUMS` Coverage:** **`33/33`** passed (LF-normalized where `.gitattributes` checks out CRLF on Windows; zero missing, zero mismatched, zero unexpected uncovered files)

| Slot | Path | Files | Unit Tests | `SHA256SUMS` Mode | Pass | Role |
| :--- | :--- | ---: | ---: | :--- | :-: | :--- |
| `W01` | `research/stage22_host_1a_v2` | 7 | 10 | `LF_NORMALIZED` | `PASS` | Track 1A Stack v2 pure-TF harness |
| `W02` | `research/stage22_codecs_v2` | 6 | 11 | `LF_NORMALIZED` | `PASS` | Signed-decimal codecs v2 & SUFFIX-CANON-v1 |
| `W03` | `research/stage22_phys_1b_v2` | 8 | 17 | `LF_NORMALIZED` | `PASS` | Hardened 1B-T v2 frontend, GLRT & HOL |
| `W04` | `research/stage22_phys_1b/formal` | 4 | 0 | `PARENT_FROZEN_PLUS_ADDITIVE_TRACKED_IN_FORMAL_SYNC` | `PASS` | Additive Stage22_CFO_Unwrap Lean module (pending Cloud CI) |
| `W05` | `research/stage22_bcont_1c_v2` | 8 | 7 | `LF_NORMALIZED` | `PASS` | Track 1C-Conjugation v2 (BD-Orth-ConstNorm, I1-I6, confirm128) |
| `W06` | `research/stage21_realrf_v2` | 8 | 8 | `LF_NORMALIZED` | `PASS` | Real-RF PB-v2 replay & LV5-ANG-v1 coax protocol spec |
| `W07a` | `research/stage22_crossarch` | 7 | 8 | `LF_NORMALIZED` | `PASS` | S5 pure-attention Qwen2.5-3B cross-arch control |
| `W07b` | `research/stage22_track1d` | 8 | 5 | `LF_NORMALIZED` | `PASS` | Track 1D open-spec NL+RF pilot & RuleHost Row-0 baseline |
| `W08` | `research/stage22_l4_engine` | 8 | 12 | `LF_NORMALIZED` | `PASS` | M14 parity-gated L4 engine & Wave-B Q0-Q7 planner |
| `W09` | `publication/stage22_review_v31` | 10 | 9 | `RAW_EXACT` | `PASS` | Fail-closed cross-paper verifier v3.1 & baseline audit |
| `W10` | `research/stage22_r2_audit` | 12 | 21 | `LF_NORMALIZED` | `PASS` | SPLIT_REGISTRY_V2, 8-fixture poison pills & c63 archive |
| `Q12` | `research/stage22_stats_v2` | 10 | 21 | `LF_NORMALIZED` | `PASS` | Non-zero-margin inference, Beta-Binomial & confirm128 power sim |
| `Q14` | `research/stage22_parity_strict` | 8 | 17 | `LF_NORMALIZED` | `PASS` | Strict batch-grad, clip-order, EMA & SwiGLU dtype-exit suite |
| `Q15` | `research/stage22_c63_forensics` | 7 | 8 | `LF_NORMALIZED` | `PASS` | c63 frequency/prompt-prior forensics & matched-root fixture |
| `Q16` | `publication/stage22_paper_a_v2` | 5 | 0 | `RAW_EXACT` | `PASS` | Paper A v2 formal manuscript (Cloud-CI-only Lean) |
| `Q17` | `publication/stage22_paper_b_v2` | 19 | 6 | `RAW_EXACT` | `PASS` | Paper B v2 real-RF audit manuscript & LV5-ANG-v1 spec |
| `Q18` | `publication/stage22_companion_note` | 9 | 7 | `RAW_EXACT` | `PASS` | Decoupled Stage12Math.C1..C5 companion theory note |
| `Q19` | `publication/stage22_main_ml_v2` | 7 | 8 | `RAW_EXACT` | `PASS` | Main ML Paper v2 skeleton & provenance ledger |
| `Q20` | `research/stage23_nextgen_proto` | 7 | 11 | `LF_NORMALIZED` | `PASS` | Stage 23 BiPrefix-GDN-v1 & Track 1C-Raw Karatsuba prototype |
| `Q21` | `research/stage22_waveb_runner` | 7 | 7 | `LF_NORMALIZED` | `PASS` | Fail-closed Wave-B L4 orchestrator & E1 six-package bundler |
| `Q25` | `research/stage22_dot59_packet` | 8 | 12 | `LF_NORMALIZED` | `PASS` | Dot #59 Wave-B GPU pre-flight packet generator |
| `Q27` | `publication/stage22_portfolio_build` | 8 | 11 | `RAW_EXACT` | `PASS` | Zero-overlap 4-manuscript LaTeX compile & audit harness |
| `Q29` | `research/stage22_formal_sync` | 7 | 7 | `LF_NORMALIZED` | `PASS` | Static Lean 4.36.0 theorem map synchronizer & CI gate |
| `Q30` | `research/stage22_cu_governor` | 7 | 13 | `LF_NORMALIZED` | `PASS` | L4 VRAM/Roofline/CU governor & Colab watchdog |

**Frozen Historical Stage 22 / Publication Packages (`SHA256SUMS` Read-Only Check):**

| Frozen Package | Entries | Raw Exact | LF Norm | Missing / Mismatch / Uncovered | Pass | Note |
| :--- | ---: | ---: | ---: | :---: | :-: | :--- |
| `research/stage22_evidence` | 10 | 1 | 9 | `0/0/0` | `PASS` |  |
| `research/stage22_host_1a` | 17 | 6 | 11 | `0/0/0` | `PASS` |  |
| `research/stage22_host_1a_compact` | 7 | 0 | 7 | `0/0/0` | `PASS` |  |
| `research/stage22_phys_1b` | 19 | 5 | 14 | `0/0/0` | `PASS` | Additive W04 files tracked in `FORMAL_THEOREM_MAP_V2.json`: `formal/Stage22_CFO_Unwrap.lean`, `formal/UNWRAP_THEOREM_INDEX.md` |
| `research/stage22_bcont_1c` | 27 | 17 | 10 | `0/0/0` | `PASS` |  |
| `research/stage22_r2` | 10 | 0 | 10 | `0/0/0` | `PASS` |  |
| `publication/stage22_paper_a_theory` | 11 | 11 | 0 | `0/0/0` | `PASS` |  |
| `publication/stage22_paper_b_hardware` | 17 | 17 | 0 | `0/0/0` | `PASS` |  |
| `publication/stage22_omnibus` | 2 | 2 | 0 | `0/0/0` | `PASS` |  |
| `publication/stage22_review` | 7 | 7 | 0 | `0/0/0` | `PASS` |  |

**Not Yet Merged / Missing Prerequisite Slots (Tracked as `PENDING_WAVE_B`):**

| Slot | Missing Target | Purpose |
| :--- | :--- | :--- |
| `Q11` | `glrt_calibration_table.json` | GLRT tail & overlapping-bin calibration table |
| `Q13` | `ticket_v2` | Machine Ticket v2 & downstream launch-ticket non-issuance assertions |
| `Q22` | `cross_slot_audit` | Cross-slot integration test log |

---

## Part VI. Unexecuted Queue (`PENDING_WAVE_B` & `PENDING_CLOUD_CI` — Zero Fabricated Numbers)

| Record ID | Status | Split | Denom | Scope |
| :--- | :--- | :--- | ---: | :--- |
| `V1_Stage22A_AS2_DEV64` | `PENDING_WAVE_B` | `stage22_dev_gate64` | 64 | PENDING Round-2 GPU execution; Phase-1 A-D0R halted with STOP_ADDRESS at 9/16 strict roots (25/32 FREE_10ID_exact, ERR_A=7/32). |
| `V1_Stage22A_B2_NONDEG64` | `PENDING_WAVE_B` | `stage22_b2_nondeg64` | 64 | PENDING Round-2 GPU execution; fresh Stage 22 split disjoint from Stages 15-20. |
| `V1_Stage22A_CF64` | `PENDING_WAVE_B` | `stage22_cf64` | 64 | PENDING Round-2 GPU execution; untouched in Phase-1. |
| `V1_Stage22A_ENG8` | `PENDING_WAVE_B` | `stage22_eng8_regression` | 8 | PENDING Round-2 GPU execution; explicitly classified regression-only stress set (never standalone inferential primary). |
| `V1_Stage22B_1BT_2HOP_FROZEN_HOST` | `PENDING_WAVE_B` | `stage22_dev_gate64` | 64 | PENDING Round-2 GPU execution; Phase-1 evaluated only weak a_s1_final.pt host (0/192 strict roots, confirming Lean Theorem 5). |
| `V1_Stage22C_COMPOSITION` | `PENDING_WAVE_B` | `stage22_b2_nondeg64` | 64 | PENDING Round-2 GPU execution; gated behind continuous atomic decoding surpassing threshold (Phase-1 C1-C5 all dev_gate_passed=false). |
| `V1_Stage22_BLIND64` | `PENDING_WAVE_B` | `stage22_blind64` | 64 | PENDING Round-2 GPU execution; verified SEALED_UNTOUCHED in all 3 Phase-1 live L4 summaries. |
| `V2_PENDING_CI_CRT_256_255_POLICY_SPLIT` | `PENDING_CLOUD_CI` | `cloud_ci_pending_crt_256_255` | 1 | Dot #58 #6 split: algebraic noiseless CRT(256,255) awaits Cloud-CI URL; AWGN reliability >= 30 dB is NOT_FORMALIZED_EMPIRICAL_NOISY_HYPOTHESIS. |
| `V2_PENDING_CI_STAGE19_20_INREPO_CERT` | `PENDING_CLOUD_CI` | `ci_run_50074071574_cert_pending` | 1 | Legacy Stage19_20_EMTheorems.lean has CI_RUN_RECORDED_NO_INREPO_CERT; remains excluded from verified 177 count until committed JSON cert lands. |
| `V2_PENDING_CI_STAGE22_CFO_UNWRAP` | `PENDING_CLOUD_CI` | `cloud_ci_pending_stage22_cfo_unwrap` | 0 | Static banned-token clean; 16 public declarations upgraded via Cloud-CI cert (Run 50444329180; 193 = 177 frozen + 16 Unwrap cert-verified); entry retained with null fields for legacy ledger schema continuity. |
| `V2_PENDING_WB_BLIND128_V2_RESERVATION` | `PENDING_WAVE_B` | `stage22_blind128_v2_reserved` | 128 | Policy reservation only (MINT_ONLY_IF_V2_SUPERSEDES_V1); never reuses V1 blind64 keys or roots. |
| `V2_PENDING_WB_E1_INDEPENDENT_SIGNOFF` | `PENDING_WAVE_B` | `stage22_checkpoint_e1` | - | Checkpoint E1 independent sign-off and one-shot scorer dry-run (HOLD_E1; blind64 stays SEALED_UNTOUCHED). |
| `V2_PENDING_WB_FRESH_SHIELDED_OTA_8_4_8` | `PENDING_WAVE_B` | `stage21_fresh_shielded_ota_8_4_8` | - | Prospective shielded OTA campaign (FRESH_SHIELDED_OTA_8_4_8_PENDING; BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS). |
| `V2_PENDING_WB_LV5_ANG_V1_COAX_OPTIONAL` | `PENDING_WAVE_B` | `stage21_lv5_ang_v1_coax` | - | Optional CONTROLLED_CABLED_RF coax capture (~25-30 min RF; zero fabricated joules; requires bench authorization). |
| `V2_PENDING_WB_PB_V2_REAL_ARCHIVE_REPLAY` | `PENDING_WAVE_B` | `stage21_o_v2_real_archive` | 2040 | Pending PB-v2 CPU replay on real SDR archive host (102/102 Pluto batches, 1,024 WOR, L1014 loop-matched fix, Pluto L2 fix, VoI Pareto). |
| `V2_PENDING_WB_Q0_352_5REPLAY_SIGN_PROBE` | `PENDING_WAVE_B` | `stage22_d0r_fit16` | - | Wave-B Q0 archived 352 5-replay clamp + T1/T2 split + 16-step SIGN orientation probe. |
| `V2_PENDING_WB_Q11_GLRT_CALIBRATION_TABLE` | `PENDING_WAVE_B` | `stage22_glrt_calibration` | - | Missing Q11 artifact glrt_calibration_table.json certifying complex variance convention, sub-exponential tail, overlapping bins & plug-in sigma_hat. |
| `V2_PENDING_WB_Q13_MACHINE_TICKET_V2` | `PENDING_WAVE_B` | `stage22_ticket_v2_lock` | - | Missing Q13 module verifying explicit downstream launch-ticket non-issuance across all 8 poison pills. |
| `V2_PENDING_WB_Q1_M14_PHASE0_PARITY_BENCH` | `PENDING_WAVE_B` | `stage22_m14_phase0_microbench` | - | Wave-B Q1 M14 Phase-0 microbench (causal-conv1d SM8.9 time-boxed 5m, S_sys autograd, B=4/8 parity, VRAM < 19.5 GiB). |
| `V2_PENDING_WB_Q22_CROSS_SLOT_INTEGRATION_LOG` | `PENDING_WAVE_B` | `stage22_cross_slot_cpu_ci` | - | Pending Q22 merged cross-slot single-thread CPU integration test log. |
| `V2_PENDING_WB_Q2_BASE352_B4_ANCHOR` | `PENDING_WAVE_B` | `stage22_d0r_fit16` | 16 | Wave-B Q2 fresh B=4 base352 anchor under locked backend_tuple. |
| `V2_PENDING_WB_Q3_AD0R_3SEED_STACK_V2` | `PENDING_WAVE_B` | `stage22_d0r_fit16_x3seeds` | 48 | Wave-B Q3 3-seed A-D0R Stack v2 gate (sum>=44/48, min>=13/16, B\|gold_A per-seed x per-intervention; NOT 48 independent confirm roots). |
| `V2_PENDING_WB_Q3_AS1_V2_SIGNAL_GROUNDED` | `PENDING_WAVE_B` | `stage22_a_s1_val40` | 40 | Wave-B Q3 A-S1 v2 strict 6-condition intersection gate (PASS_SIGNAL_GROUNDED vs FORMAT_INIT_ONLY). |
| `V2_PENDING_WB_Q3_AS2_WSD512_VAL64` | `PENDING_WAVE_B` | `a_s2_val64` | 64 | Wave-B Q3 blind WSD-512 cooldown branch selection on disjoint a_s2_val64 (zero dev_gate64 peeking). |
| `V2_PENDING_WB_Q4_CODEC_MATRIX_352_155_209` | `PENDING_WAVE_B` | `stage22_codec_snr_transfer_64` | 64 | Wave-B Q4 3-arm signed-decimal codec matrix (base352 vs dense155 vs arrow_colon_209) + g=0 multi-SNR T_ORACLE(0/5/10/20 dB) gate. |
| `V2_PENDING_WB_Q4_SUFFIX_CANON_V1` | `PENDING_WAVE_B` | `stage22_suffix_canon_v1_dev` | 64 | Wave-B Q4 isolated EMFF-S22A-SUFFIX-CANON-v1 ablation (disjoint from V1/blind64). |
| `V2_PENDING_WB_Q5_1BT_PUB128_HOL` | `PENDING_WAVE_B` | `stage22_1bt_pub128` | 128 | Wave-B Q5 frozen strong-host 1B-T on pub128 (ctrl_n=128, raw G0, co-primary EDGE/SINGER/RAW_F/RuleHost, 1B-T-HOL A-D, non-zero-margin LB > +0.20, clean NI LB > -0.05). |
| `V2_PENDING_WB_Q6_1C_CONJUGATION_CONFIRM128` | `PENDING_WAVE_B` | `stage22_r2_atomic_confirm128` | 128 | Wave-B Q6 post-1B-T 1C-Conjugation (BD-Orth-ConstNorm, I1-I6, K=16 locked net=0 derangements, 3-seed M2-act vs iso-active M6-act r=30). |
| `V2_PENDING_WB_Q7_S5_QWEN25_3B` | `PENDING_WAVE_B` | `stage22_s5_qwen25_3b_crossarch` | 128 | Wave-B Q7 S5 pure-attention Qwen2.5-3B control (alpha63 and piped186 banned). |
| `V2_PENDING_WB_Q7_TRACK1D_OPEN_SPEC` | `PENDING_WAVE_B` | `stage22_track1d_open_spec_nl_rf` | 128 | Wave-B Q7 Track 1D open-spec NL+RF pilot (engineering target RuleHost <20% vs LLM >=80%; unseen specs, abstention & wrong-root controls). |
| `V2_PENDING_WB_Q8_CONDITIONAL_LADDER_HERM16` | `PENDING_WAVE_B` | `stage22_conditional_q8` | - | Wave-B Q8 conditional escalation (1A Rungs 1-4 / 0.8B B1a / C-Herm16; triggered only if Q3/Q6 stall). |

### Checkpoint E1 Six-Pack Readiness (Dot #58)

| Pack | Pre-Wave-B State | Description |
| :--- | :--- | :--- |
| `E1-1` | `READY_PREFLIGHT` | Machine tickets, exact thresholds & 8 poison pills |
| `E1-2` | `READY_PREFLIGHT` | Role & data ledger (SPLIT_REGISTRY_V2, confirm32=SPENT, ENG-8 reg-only) |
| `E1-3` | `PENDING_WAVE_B_Q0_Q5` | A-S1/D0R/S2 live runtime tickets, multi-seed strict & parity receipts |
| `E1-4` | `PENDING_WAVE_B_Q5` | 1B-T pub128 public pack (GLRT, raw G0, HOL A-D, ctrl 0/128, Holm K=2) |
| `E1-5` | `READY_FOR_WAVE_B` | Reproducible stats, verifier v3.1, PB-v2 replay & green Lean CI URL |
| `E1-6` | `HOLD_E1_BLIND64_SEALED_UNTOUCHED` | Independent sign-off & one-shot scorer dry-run (blind64 sealed) |

---

## Part VII. Deterministic Verification Commands (Zero Local Lean / GPU / Network)

```bash
# Regenerate draft evidence ledger and checklist deterministically
python -B research/stage22_repro_manifest/build_repro_manifest.py --write-sha256sums

# Verify committed outputs match freshly computed bytes + SHA256SUMS
python -B research/stage22_repro_manifest/build_repro_manifest.py --check

# Run unit verification suite (single-thread PyTorch guard enforced)
python -B -m unittest -v research.stage22_repro_manifest.tests.test_repro_manifest
```
