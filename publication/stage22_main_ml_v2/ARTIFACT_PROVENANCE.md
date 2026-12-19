# Artifact Provenance & Internal Engineering Ledger — `stage22_main_ml_v2`

> **Separation Mandate:** All internal repository commit anchors, SHA-256 receipt digests, Cloud CI Run IDs, compute-unit (CU) ledgers, split-registry states, internal decision-packet reconciliations, and Wave-B pending-key mappings live **exclusively** in this file. None of these identifiers appear in `main.tex` or `refs.bib`, keeping the submission skeleton anonymous and double-blind clean.
>
> **Hygiene Lock:** Pure UTF-8 (no BOM), pure LF (`\n`), zero host paths, zero usernames, zero emails, zero fabricated Wave-B metrics.

---

## 1. Status Banner & Gate Position

- **Skeleton Status:** `MAIN_ML_V2_SKELETON_READY_WAVE_B_PENDING`
- **Active Branch / Package:** `stage22/q19-main-ml-v2` · `publication/stage22_main_ml_v2/`
- **Frozen Predecessor (Untouched):** `publication/stage22_omnibus/` (NOT edited)
- **Previous Label Revocation:** The legacy `CAMERA_READY_PASS (0/0/0)` string is formally revoked and superseded by `WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY (7/7_SCIENTIFIC_ENDPOINTS_PENDING)`.
- **Master Execution Verdict (post Round-2 Joint Sign-Off #58):** `GO_WAVE0_CODE_AND_CLOUD_LEAN_CI / HOLD_WAVE_B_GPU / HOLD_E1 / HOLD_BLIND`
- **Sealed Blind Domain:** `stage22_blind64` = `SEALED_UNTOUCHED` (V1 only; never opened, never re-evaluated, never used to select V2 codec/suffix; any V2 codec/suffix change requires a brand-new disjoint `stage22_blind128_v2`).
- **Spent Confirmatory Domain:** `stage22_atomic_confirm32` = `SPENT` (used by Phase-1 `C5` at `10/32`; permanently banned from reuse).

---

## 2. Repository, Model, Hardware & Formal Anchors

| Component | Exact Identifier / Anchor | Notes |
| :--- | :--- | :--- |
| Repository Baseline (read-only) | `4e043906e15610d141183a5cfc2376f17fcef415` | Stage 22 audit baseline |
| Joint Sign-Off Verified Commit | `1155372a18419ce3f263575a62170ccb9958089e` | Checked during Round-2 Joint Sign-Off #58 |
| Wave-4 Evidence Base Commit | `d0978363` | `research/stage22_evidence/evidence.jsonl` (`108` rows) |
| Lean Cloud-CI Base Commit | `ea054e42` | `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Historical Stage 10–21 Anchor | `dad4d52c` | Archived non-blind/blind historical runs |
| Prior Zenodo 5-Paper Pin | `a603b9483fa942382b146bd9223edeeff808df3a` | `papers/lv5-dec13/` (`01-online-memory`..`05-safe-revision`, 2026-12-16) |
| Reversible-Clock Companion Pin | `ccd53774` | `papers/reversible-clock/retention-recomputation.pdf` |
| Frozen Primary Host | `Qwen/Qwen3.5-4B @ 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a` | `BF16`, `TF32=False`, `enable_thinking=False`, `mamba_ssm_dtype="float32"` |
| Cross-Arch Control (Wave B `S5`) | `Qwen/Qwen2.5-3B` | `2.775B` body, `0` GDN layers, recomputed `dp*(theta=1e6, partial=1.0)` |
| Live L4 Environment Snapshot | `NVIDIA L4` (`22.034 GiB`, SM `8.9`, `121 TFLOPS` BF16, `300 GB/s`) | `torch 2.14.1+cu130`, `transformers 5.24.1`, `numpy 2.4.6`, `python 3.13.18`, `flash_linear_attention 0.6.2`, `causal_conv1d: null` |

---

## 3. Cloud-CI Formal Verification Runs (Read-Only Reference; Never Cited as Headline Counts in `main.tex`)

| Module Group | Cloud CI Run ID | Commit | Public Theorems | Status |
| :--- | :---: | :---: | :---: | :--- |
| `Stage20_Locked.lean` (7) + `Stage21_LV5.lean` (5) | `50237236911` | `109ed661` | `12` | `VERIFIED_IN_CLOUD_CI` |
| `Stage22_CFO_NonDeg.lean` (5 pub + 57 priv) | `50314913121` | `ea054e42` | `5` | `VERIFIED_IN_CLOUD_CI` (Job `155202368183`, `-DwarningAsError=true`) |
| `Stage12Math.C1..C5` (5 files; companion note) | `47431585826` | `f4a5ed8c` | `139` | `VERIFIED_IN_CLOUD_CI` (decoupled from LoRA Main ML paper) |
| `Stage10TheoremSuite.lean` (7) + `ObservationOperator.lean` (3) | `50266044723` | `dad4d52c` | `10` | `VERIFIED_IN_CLOUD_CI` |
| Stage 9 Q3 `Routing.lean` | `46439135970` | `9512732e` | `11` | `VERIFIED_IN_CLOUD_CI` |
| **Total Verified in Cloud CI (`11` files)** | `5` Runs | — | **`177`** | Strictly `{propext, Classical.choice, Quot.sound}` |
| Planned additive `Stage22_CFO_Unwrap.lean` (`T1–T8` + HW) | `PENDING` | `PENDING` | `PENDING` | **Do NOT promote `177 -> 185` until green CI URL & per-item audit land** |

*(Internal note: repository-wide static declaration counts including `CI_RUN_RECORDED_NO_INREPO_CERT` and standalone Stage 14 files are intentionally omitted from `main.tex` titles, abstracts, and claims.)*

---

## 4. Verbatim Archived Phase-1 & Live `c63` Negative-Control Receipt Digests

### 4.1 Phase-1 Archived Receipts (`research/stage22_evidence/evidence.jsonl`, base `d0978363`)

| Claim ID | Relative Artifact Path | SHA-256 (full or 12-prefix) | Exact Value Reproduced in `main.tex` |
| :--- | :--- | :--- | :--- |
| `Stage22A_AS1` | `research/stage22_host_1a/results/colab_bf16/a_s1_receipt.json` | `295ff0110e24686ed91d88067b12b11c3746d840878990d487d724cbfbc082dc` | `3/40` (`SIGN 3/8`, others `0/8`), `1,012.6s`, `POWER_68=NULL_68=0/40`, `bypass=0.0`, false-green `"PASS"` |
| `Stage22A_AD0R` | `research/stage22_host_1a/results/colab_bf16/a_d0r_receipt.json` | `6219e86e11089d60fee01559709674ae9f4b2f3135adc0cebb479d9deb917201` | `STOP_ADDRESS`, `B1=16/16`, `B_ABST=16/16`, `B2-jump=14/16`, `B2-comp=9/16`, `FREE_10ID=25/32`, `B/S/L\|gold_A=32/32` (`CLEAN`-only), `ERR_A=7/32`, `1,789.6s` |
| `Stage22B_1BT_S1_WEAK_HOST` | `research/stage22_phys_1b/results/colab_bf16/eval_1bt_s1_g4_snr0.json` | `95bd99e5f2a275c5bace303cdaca308dbb4888f58c68ec05cb39b9f946eb66b1` | `1,920` paired queries, `0/192` strict roots, `pr_tables_differ_root=1.0`, `delta=-0.002083`, `POWER_68=NULL_68=0/4` (`2,747.4s`) |
| `Stage22C_FROZEN_EARLY_PROBES` | `research/stage22_bcont_1c/results/colab_bf16/colab_bf16_summary.json` | `c4aac071338e1f56dd9cf8f087985a32c74d22514fc8ed1b044719cca7e19e53` | `h3 can_sign=100%`, `z4_4way=90.1–91.0%`, `phase_R2=0.861–0.879`, `cf_cosD 0.6544 -> 0.8822`, `row_id 0.9984 -> 0.9594` |
| `Stage22C_C1` | `research/stage22_bcont_1c/results/colab_bf16/arm_C1/c1_receipt.json` | `a58771b2db19af414be6995daf943cc3df4e29cc5333e2322a7e0927e68aa5ba` | `dev32=5/32`, `shuf=4/32`, `alias=6/32`, `s20b=6/32`, `logit_delta=+2.598`, `2,308.5s` |
| `Stage22C_C2` | `research/stage22_bcont_1c/results/colab_bf16/arm_C2/c2_receipt.json` | `bda11dc0ba8afa25d21301ba6e7053b380ccdcd932011bfd5b80465d2d7aaf62` | `dev32=10/32`, `shuf=4/32`, `alias=10/32`, `s20b=6/32`, `+2.674 -> +0.164`, `2,286.8s` (downgraded Simpson cancellation) |
| `Stage22C_C3` | `research/stage22_bcont_1c/results/colab_bf16/arm_C3/c3_receipt.json` | `0e45fb3262d8264753b40f8966587adb26da3710c62fc2` | `dev32=12/32`, `shuf=5/32`, `alias=10/32`, `s20b=8/32`, `logit_delta=+5.251`, `4,185.6s` (downgraded even-parity variance collapse) |
| `Stage22C_C4` | `research/stage22_bcont_1c/results/colab_bf16/arm_C4/c4_receipt.json` | `45d39ae8e9573973f481b5acca737ef7e188536dd774a00d24544ddd17fcfe29` | `dev32=6/32`, `shuf=6/32`, `alias=8/32`, `s20b=4/32`, `logit_delta=+3.383`, `4,353.2s` |
| `Stage22C_C5` | `research/stage22_bcont_1c/results/colab_bf16/arm_C5/c5_receipt.json` | `47908e54f63407b2bc1d00986c255c3ffc53eedc5edd7c96068617cdfb579e49` | `dev32=5/32`, `confirm32=10/32` (`SHUF +0.4531 > FULL +0.4375`), `||W||_F=0.0273`, `2,585.8s`, `SPENT` |
| `Stage22_PHASE1_COLAB_L4_CU` | `research/stage22_host_1a/results/colab_bf16/colab_bf16_summary.json` | `6ec00ca47ff3d45d162d3b1aa6b2603b0d5052de09787f66585dda0630fa708d` | `2,453.11 -> 2,430.99 CU` (`22.12 CU` total Phase-1; `14.34 CU` v3; stop receipt `10.01 CU`) |
| `S20C_F_MF_EM2_LATENCY_P50_MS` | `research/stage20_pairformer_cpu/results/stage20c_results.json` | `3e3f590c29928f05124b3736fc72334efd8926f0b846bf9a80275dee58937f54` | `p50=35.21 ms/page` (single-thread CPU), `64/64` on `54/54` cells (`EM2===SINGER===EDGE`) |
| `S21O_*` (archive citations only) | `research/stage21_realrf_archive/results/stage21_o_results.json` | `d7e2bd5349cfb20c49ccd146def4d9ebfc3ab2d463c1cf19f0e9890c4b593c10` | `r==r_mag` (`0/1,033,595`), Pluto `dd_evm` Brier `0.069093` vs `r 0.087135`, Pluto `FER +3.02 pp` |

### 4.2 Live Round-2 `space_alpha_bijective_63` Negative-Control Receipts

| Artifact | Key Digests | Verbatim Measured Summary |
| :--- | :--- | :--- |
| `c63_a_s1/a_s1_receipt.json` | `alphabet_sha256 = e41f50c3b3c4cd9a56fbd76c418b1806c8cc0484b62e496b79e6699b6a809fcd`; `checkpoint_lora_sha256 = 139ad90c05aea0d7e6b5f5f18a706a91a565af925fb3534d1b1df6f3cbaeaa89` | `160` steps, `wall_seconds = 726.801` (`1.393x` vs `352`'s `1,012.579s`), `signal_compression_ratio = 5.587302`, `strict_pair = 1/40 (0.025)`, `side0 = 14/40 (0.35)`, `side1 = 21/40 (0.525)`, `shuffled_acc = 0.375`, `signal_causal_drop = -0.025`, `same_pred = 0.90`, `gold_logit_delta = -0.0015625`, `first_id_flip = 0.075`, `alias_eq = 0.825`, `option_remap_eq = 0.5625`, `POWER_68 = NULL_68 = 0/40`, `bypass = 0.0`, final `JUMP/SIGN = 0.310566 / 0.007430 = 41.8x`, stamped false-green `"status": "PASS"` (reclassified `FORMAT_INIT_ONLY`) |
| `c63_a_d0r/a_d0r_receipt.json` | `alphabet_sha256 = e41f50c3b3c4cd9a56fbd76c418b1806c8cc0484b62e496b79e6699b6a809fcd`; `source_a_s1_lora_sha256 = 139ad90c05aea0d7e6b5f5f18a706a91a565af925fb3534d1b1df6f3cbaeaa89` | `256` steps, `wall_seconds = 1,293.234` (`1.384x` vs `352`'s `1,789.6s`), `status = STOP_ADDRESS`, `B1 = 0/16` (`query_acc = 0.520833`), `B_ABST = 0/16` (`0.50`), `B2-jump = 0/16`, `B2-comp = 1/16`, `joint_root = 0/16`, `FREE_10ID_exact = 9/32 (0.28125)`, `A_exact = 10/32 (0.3125)`, `B_exact_given_gold_A = 32/32 (1.0, CLEAN-only)`, `ERR_A = 23/32`, `ERR_B = 0`, `four_distinct = 5/16`, `shared_node = 4/16`, `grad_norm_preclip > 1.0` on `19/256` steps (max `4.2256`), `bypass = 0.0`, `nonfinite_grad_count = 0` |
| `c63_smoke/smoke_receipt.json` | `spec_id = EMFF-S22A-COMPACT-ABLATION-v1` | `3,145,728` nominal LoRA params (`2,621,440` active after `q_gate` isolation), `total_model_params = 4,542,411,264`, `bypass max_abs_diff = 0.0` |
| `compact63_cpu_preflight.json` | Internal CPU preflight | Confirms `a_s2_schedule.balance.b2_comp_op_counts = {"T1": 128, "T2": 128}` (`0/256` dual-flip `T1∧T2` pairs) |

*(Caveat logged from `c63_a_d0r`: `d0r` resumed from weak `c63_a_s1` whose `SIGN` gradient had already dropped `2.09x`, and only `19/256` steps clipped, yet it still collapsed across every task (`B1=0/16, B_ABST=0/16, B2-jump=0/16, B2-comp=1/16`). Both receipts serve strictly as archived negative-control evidence; neither authorizes `alpha63` in `1B-T` or `blind64`.)*

---

## 5. Reconciliation Log: Council Blueprint vs. Round-2 Joint Sign-Off (#58)

The following **7 concrete corrections** from Round-2 Joint Sign-Off #58 are enforced verbatim in `main.tex`:

1. **Item 1 (`c63`, `352/155/209`):** `alpha63` archived as negative control without claiming alphabetic coding is universally impossible; `0/5 dB` `T_ORACLE` gate enforces *two* distinct inequalities (`>= 58/64` **AND** `<= 3/64` net drop vs same-root `10 dB`); `CLEAN B|gold_A = 32/32` refutes diagnostic sufficiency, not by itself proving a unique `3:1` memorizer without frequency/cue baselines and `CLEAN/T1/T2/T12` interventions.
2. **Item 2 (`Stack v2` & 3-seed arithmetic):** Fixed the erroneous `59.2%` false-reject claim from the earlier council draft — exact i.i.d. binomial `[Pr(Bin(16,q)>=15)]^3` at `q=0.97` is `0.774162` (false-reject **`0.225838`**, NOT `59.2%`!); new `sum>=44, min>=13` pass rates (without `B` condition) are `0.463266 / 0.905760 / 0.984577` at `q=0.90/0.95/0.97`. Shared roots are never counted as 48 independent confirmation roots; `a_s2_val64` is dev (not confirmation); `beta_2=0.98` half-life is descriptive; `cos >= 0.9999` is paired with norm-ratio / rel-err / per-layer / mask / 1-step optimizer checks; `A-D0R` weights never enter `A-S2`.
3. **Item 3 (`A-S1` fail-closed & `SUFFIX-CANON`):** `PASS_SIGNAL_GROUNDED` is the **intersection** (all 6 conditions + legal/finite/complete/leak-free), NOT union; `FORMAT_INIT_ONLY` issues zero automatic downstream launch tickets; 8 poison-pill tests verify blocked launch tickets, not merely status text.
4. **Item 4 (`1B-T`, GLRT, raw `G_0`, Holm):** GLRT threshold `max(0.25, 3 sqrt((2 sigma_hat^2 + sigma_hat^4) ln(16W)/W))` is explicitly flagged *pending-calibration statistic* (not level-`alpha`); period `pi/128` yields safe alias-free half-width `< pi/256`; primary inference = one pre-specified degraded same-root `EM2 - B0` paired-diff CI (`> +0.20`) + one clean NI (`> -0.05` `pub128` / `> -0.08` `blind64` if pre-justified); zero-diff exact McNemar is NOT used for non-zero margin `delta_min`; joint success = intersection-union, separate claims = Holm; `0/128` CP UB `2.31%` assumes 128 independent control roots.
5. **Item 5 (`1C`, retire verbatim `C6`):** Dead cols = implementation, `E[g]=0` = optimization, BF16 = numerical (none alone proves architectural impossibility); `M2` vs `M6` (`+0.67%` params) reports FLOPs/time/dtype/tokens/clip; unsimulated `92.3%–98.6%` power claims are **banned** from `main.tex`; `K=16` does not inflate `128` roots to `2,048`; only one frozen comparison enters `confirm128`.
6. **Item 6 (Additive Lean & `PB-v2`):** `177 -> 185` is **not** automatic; `CRT(256,255)` exact existence vs `>= 30 dB` noisy coverage are separated; `PB-v2` requires matched loop energy/repeats/read cost.
7. **Item 7 (`S5`, `1D`, V2 Blind Isolation):** `RuleHost < 20%` vs LLM `>= 80%` is an engineering target, not a venue acceptance bar; V2 codec/suffix creates a brand-new disjoint blind domain without touching V1 `blind64`.

---

## 6. Zero-Overlap Portfolio Partition Matrix

| Manuscript | Venue Target | Exclusive Content | Overlap w/ `main.tex` |
| :--- | :--- | :--- | :---: |
| Paper A (Formal) | `ITP / CPP / IEEE TIT` | Cloud-CI Lean `4.36.0` (`21-A/B`, `21-C`, `20-H/J`, `22B`, planned `CFO_Unwrap` + HW appendix + `Prop. 1`) | **0** shared theorems/figs/tables (cited only) |
| Paper B (Real RF) | `IEEE TSP` or `NeurIPS D&B / TCCN` | Two-level anti-shortcut audit + `PB-v2` Pluto/CTTC replay + optional `LV5-ANG-v1` coax | **0** shared empirical tables/figs (disclosed/cited only) |
| Companion Theory Note | `TMLR` / Workshop | `Stage12Math.C1..C5` (`139` frozen RMSNorm / simplex / diagonal-Gram theorems) | **0** shared theorems (non-LoRA scope) |
| 5 Prior Zenodo Preprints | Zenodo (`a603b948`) | `01-online-memory`..`05-safe-revision` (discrete finite-state memory/revision) | **0** shared theorems/claims |
| **This Paper (`stage22_main_ml_v2`)** | `NeurIPS / ICLR Main` (Alpha/Beta) or `TMLR / D&B` (Gamma) | `1A` (`Stack v2` + codec matrix), `1B-T pub128` + `1B-T-HOL`, `1C` (`Z_corr` / `Herm16` / `Adapt` / `Tier 2`), `S5` + `Track 1D`, `0.5`-p L4 Roofline | Exclusive owner |

---

## 7. Complete Mapping of `\PENDING{WAVE_B_...}` Macros to Target Receipts

Every `\PENDING{WAVE_B_...}` cell in `main.tex` awaits one of the following Wave-B outputs (no value may replace a macro without a SHA-256-verified receipt):

- `WAVE_B_Q1_*`: Phase-0 L4 parity microbench (`causal-conv1d` SM 8.9 status, `S_sys` autograd non-mutation, `B=4/8` throughput, checksum ms, VRAM GiB, BF16/FP32 parity & optimizer-step tolerances).
- `WAVE_B_Q2_*`: Fresh `B=4` `base352` `backend_tuple`-locked anchor receipt.
- `WAVE_B_Q3_*`: `A-S1 v2` (`PASS_SIGNAL_GROUNDED` 6-condition intersection), 3-seed `A-D0R` (`22100–22102`, `sum>=44/48`, `min>=13/16`, per-intervention `B|gold_A`), `A-S2 WSD-512` (`a_s2_val64` dev selector + one-shot `dev_gate64` / `CF64` / `ND64` / `T12` / `POWER_68` / `NULL_68`).
- `WAVE_B_Q4_*`: 3-arm codec matrix (`base352` vs `dense155` vs `arrow_colon_209`, optional `arrow_signed_aligned_209`), `g=0` multi-SNR `T_ORACLE(0/5/10/20 dB)`, `EMFF-S22A-SUFFIX-CANON-v1`, optional `60s` `c63` `T_ORACLE` cliff sweep.
- `WAVE_B_Q5_*`: Frozen strong-host `1B-T` on `stage22_1bt_pub128` (`(0,10)`, `(4,5)`, `(4,0)`, `T_ORACLE`, `T_EM2`, `T_B0_PHYS`, `T_EDGE`, `T_SINGER`, `T_RAW_F`, `T_B0_PHYS_CAL`, `N=256` control stress, `1B-T-HOL` A–D).
- `WAVE_B_E1_BLIND64_*`: One-shot sealed `stage22_blind64` (V1 only; gated behind Round-2 + E1 independent sign-off).
- `WAVE_B_Q6_*`: Post-`1B-T` `1C` `confirm128` (`BD-Orth-ConstNorm`, `K=16` `net=0` + `mod 2` shuffle, `C-QGate-Bal`, `M2-act` vs `M6-act r=30`, `C3-WSD-1024-WD`, `C6-160-decoupled`, conditional `C-Herm16`, quarantined `Tier 0-H`/`Tier 2`).
- `WAVE_B_Q7_*`: `S5` (`Qwen2.5-3B` pure-attention control) and `Track 1D` open-spec NL+RF pilot.
- `WAVE_B_Q8_*`: Conditional `1A` capacity ladder Rungs 1–4 (`q_gate=False`, `E3a` vs `E3b`, `P2_act` vs `8FA_act r=30`, `0.8B B1a`).
- `WAVE_B_LEAN_CI_CFO_UNWRAP_COUNT`: Additive Cloud-CI `Stage22_CFO_Unwrap.lean` verified theorem count (only updated after green Cloud-CI URL and per-theorem axiom check).

---

## 8. Internal Compute Budget Context (Excluded from `main.tex`)

- Phase-1 Colab L4 CU spend: `2,453.11 -> 2,430.99 CU` (`22.12 CU` total Phase-1; `14.34 CU` v3).
- Estimated Wave-B L4 budget: Core `Q0–Q5` `6.8–9.8 CU` (`2.5–3.6 hr`); Full `Q0–Q7` `15.6–22.3 CU` (`5.6–8.1 hr`); conditional `Q8` `0–5.2 CU`.
- Pre-registered compute rule: single L4 (`backend_tuple`-locked) for all `0.8B/3B/4B` runs; `A100-80GB` reserved exclusively for `BF16 9B` if ever triggered. `B1c-DoRA` banned on L4 (`+13.1 GiB` OOM).
