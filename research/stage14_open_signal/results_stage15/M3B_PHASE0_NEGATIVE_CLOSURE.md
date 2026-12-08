# M3B.2c Path B — Honest Phase 0 Negative Closure Report

- **Schema**: `stage15_m3b_phase0_negative_closure_v1`
- **Generated UTC**: `2026-12-08T16:39:50.901937+00:00`
- **Milestone / Path**: `M3B.2c` / `Path_B`
- **Verdict Status**: `V2_NEGATIVE_STOPPED_FOR_PHASE1`
- **Curve Selection Status**: `CURVE_FAILED_BOTH`
- **Auto-Extend (`500k -> 750k`)**: `should_extend_to_1_5m = False`
- **Failure Diagnosis Label**: `zero_gap_failure`
- **Handoff Target**: `Phase 1 (P0/P1 Frozen-Token Legibility Probe)`

## 1. Protocol & Non-Opening Attestations

- `qual_opened`: `False`
- `qual_bridge_opened`: `False`
- `opened_panels`: `{}`
- `ad_hoc_v2_gpu_diagnostics_launched`: `False`
- `in_proj_ab_lora_launched`: `False`
- `givens_mixed_launched`: `False`

## 2. Frozen Baselines & Cross-Device Parity

- **Active L4 (`B=8`, `equal_len_scored_exact`)** (`m3b_frozen_baseline.json`, `NVIDIA L4`): amp=3/200 (0.0150), freq=0/200 (0.0000), c5=0/200 (0.0000), cont_diag=0/200 (0.0000)
- **Archived A100 (`B=1`, `b1_authoritative`)** (`m3b_frozen_baseline_a100.json`, `NVIDIA A100-SXM4-40GB`): amp=1/200 (0.0050), freq=0/200 (0.0000), c5=0/200 (0.0000), cont_diag=0/200 (0.0000)
- **A100 (`B=1`) vs L4 (`B=8`) Parity** (`1600` rows / `800` pairs): row_correct_agree=0.994375, pair_both_agree=0.997500, parsed_agree=0.996875

## 3. Training Telemetry (`750k` Target)

| Arm | Provisioned GPU | Updates | Tokens | Start/End Grounded CE | Frontend SHA Unchanged | Max Q Delta | `log_beta` Unchanged |
|---|---|---:|---:|---|---|---|---|
| `arm_a` | `NVIDIA A100-SXM4-40GB` | 345 | 751940 | 0.29233 -> 0.06404 | `True` | 0.0 | `True` |
| `arm_b` | `NVIDIA A100-SXM4-80GB` | 345 | 751940 | 0.29233 -> 0.0615 | `False` | 0.0059918127954006195 | `True` |

## 4. Curve Margins, Donor Tracking & Continuous-Angle Diagnostics

| Dose | Arm | Worst Margin | Amp (`p / s / b_14b / b_cur / m`) | Freq (`p / m`) | C5 (`p / m`) | Amp Donor (`both / marg / repro`) | ContAngle (`both / donor_repro / c5_pow_eq`) |
|---:|---|---:|---|---|---|---|---|
| 250000 | `arm_a` | -0.7000 | 0.075 / 0.050 / 0.015 / null / -0.625 | 0.000 / -0.700 | 0.000 / -0.700 | 0.075 / 0.522 / 0.998 | 0.000 / 0.978 / 200/200 |
| 250000 | `arm_b` | -0.7000 | 0.140 / 0.140 / 0.015 / 0.000 / -0.560 | 0.000 / -0.700 | 0.000 / -0.700 | 0.135 / 0.510 / 0.990 | 0.000 / 1.000 / 200/200 |
| 500000 | `arm_a` | -0.7000 | 0.030 / 0.025 / 0.015 / null / -0.670 | 0.000 / -0.700 | 0.000 / -0.700 | 0.030 / 0.492 / 1.000 | 0.000 / 1.000 / 200/200 |
| 500000 | `arm_b` | -0.7000 | 0.115 / 0.115 / 0.015 / 0.000 / -0.585 | 0.000 / -0.700 | 0.000 / -0.700 | 0.115 / 0.517 / 0.988 | 0.000 / 0.988 / 200/200 |
| 750000 | `arm_a` | -0.7000 | 0.010 / 0.005 / 0.015 / null / -0.690 | 0.000 / -0.700 | 0.000 / -0.700 | 0.010 / 0.500 / 0.998 | 0.000 / 0.990 / 200/200 |
| 750000 | `arm_b` | -0.7000 | 0.120 / 0.125 / 0.015 / 0.000 / -0.580 | 0.000 / -0.700 | 0.000 / -0.700 | 0.110 / 0.502 / 0.988 | 0.000 / 0.990 / 200/200 |

## 5. `500k -> 750k` Auto-Extend & `probe_evidence`

- **`arm_a` Auto-Extend (`n_boot=20000`, `alpha=0.1`)**: `500k=-0.7`, `750k=-0.7`, `delta=0.0`, `lcb90=0.0`, `qualifies=False`
- **`arm_b` Auto-Extend (`n_boot=20000`, `alpha=0.1`)**: `500k=-0.7`, `750k=-0.7`, `delta=0.0`, `lcb90=0.0`, `qualifies=False`

| Arm | Dose | `gap0_ll` | `gap0_pos` | `gap0_ebq` | `d32` | `d96` | `gap96_pos` | `useful_0` | `decayed` | Diagnosis |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|---|
| `arm_a` | 250000 | -0.005748 | 0.1333 | 0.0083 | +0.003428 | -0.000857 | 0.0333 | `False` | `False` | `zero_gap_failure` |
| `arm_a` | 500000 | +0.013141 | 0.0667 | 0.0083 | -0.019141 | -0.020215 | 0.0917 | `False` | `False` | `zero_gap_failure` |
| `arm_a` | 750000 | +0.004302 | 0.1250 | 0.0000 | -0.003740 | +0.004315 | 0.1333 | `False` | `False` | `zero_gap_failure` |
| `arm_b` | 250000 | -0.012700 | 0.0167 | 0.0417 | +0.015756 | +0.012892 | 0.1500 | `False` | `False` | `zero_gap_failure` |
| `arm_b` | 500000 | +0.011219 | 0.1583 | 0.0417 | -0.001601 | -0.014124 | 0.1917 | `False` | `False` | `zero_gap_failure` |
| `arm_b` | 750000 | +0.012441 | 0.1750 | 0.0667 | -0.010759 | -0.009587 | 0.1500 | `False` | `False` | `zero_gap_failure` |

## 6. CPU-Only `score_independent_physical_reference` Check (Curve Panel)

- **Status**: `COMPLETED_CPU_ONLY` (GPU spend: `$0.00`, Phase 1 512-pair P0/P1 table: `PENDING_PHASE1`)
- **Arm A (Frozen Stage 14B)** (`stage14b_full_final.pt`, `wall=75.913s`): amplitude_ordering: raw=1.000, bf16_inv=1.000; signed_frequency_offset: raw=1.000, bf16_inv=1.000; c5_relative_phase: raw=0.980, bf16_inv=0.980 (`all_raw=True`, `all_bf16_inv=True`)
- **Arm B (750k Joint QR)** (`stage15_m3b_arm_b_s15002_tok750000.pt`, `wall=74.544s`): amplitude_ordering: raw=1.000, bf16_inv=1.000; signed_frequency_offset: raw=1.000, bf16_inv=1.000; c5_relative_phase: raw=0.980, bf16_inv=0.980 (`all_raw=True`, `all_bf16_inv=True`)

## 7. 4-Cell `B=1` EBQ, `0/32/96` Delay Trajectories & 24-Layer DeltaNet Summary

| Dose | Arm | `nat/nat` | `nat/adp` | `adp/nat` | `adp/adp` | `adp/adp` `gap0 -> gap32 -> gap96` LL (`first_diff` / `both_pos`) |
|---:|---|---:|---:|---:|---:|---|
| 250000 | `arm_a` | 0.0000 | 0.0333 | 0.0000 | 0.0083 | -0.0057 (-0.0026/0.133) -> -0.0023 (+0.0000/0.075) -> -0.0066 (-0.0052/0.033) |
| 250000 | `arm_b` | 0.0000 | 0.0667 | 0.0000 | 0.0417 | -0.0127 (-0.0052/0.017) -> +0.0031 (+0.0005/0.150) -> +0.0002 (-0.0047/0.150) |
| 500000 | `arm_a` | 0.0000 | 0.0083 | 0.0000 | 0.0083 | +0.0131 (+0.0068/0.067) -> -0.0060 (-0.0063/0.067) -> -0.0071 (-0.0042/0.092) |
| 500000 | `arm_b` | 0.0000 | 0.0667 | 0.0000 | 0.0417 | +0.0112 (+0.0031/0.158) -> +0.0096 (+0.0089/0.217) -> -0.0029 (+0.0016/0.192) |
| 750000 | `arm_a` | 0.0000 | 0.0000 | 0.0000 | 0.0000 | +0.0043 (+0.0068/0.125) -> +0.0006 (+0.0042/0.117) -> +0.0086 (+0.0036/0.133) |
| 750000 | `arm_b` | 0.0000 | 0.0500 | 0.0000 | 0.0667 | +0.0124 (+0.0089/0.175) -> +0.0017 (+0.0057/0.125) -> +0.0029 (+0.0016/0.150) |

### DeltaNet `24/24` Layer Gate Summary (`750k`, `gap=96`)

| Arm | Stage | Layers Observed | Real Qwen Params | `mean_step_log_decay` | `mean_retention_exp_cum_g` | `mean_beta` |
|---|---|---:|---|---:|---:|---:|
| `arm_a` | `signal` | 24 | `True` | -0.192420 | 0.405637 | 0.349768 |
| `arm_a` | `gap` | 24 | `True` | -0.200471 | 0.449425 | 0.323600 |
| `arm_a` | `post_prompt` | 24 | `True` | -0.254301 | 0.214038 | 0.437420 |
| `arm_a` | `answer_prefix` | 24 | `True` | -0.268589 | 0.479608 | 0.501587 |
| `arm_a` | `answer_suffix` | 24 | `True` | -0.214852 | 0.451428 | 0.414775 |
| `arm_a` | `all` | 24 | `True` | -0.232152 | 0.301174 | 0.403163 |
| `arm_b` | `signal` | 24 | `True` | -0.173727 | 0.412951 | 0.343632 |
| `arm_b` | `gap` | 24 | `True` | -0.201089 | 0.432282 | 0.324332 |
| `arm_b` | `post_prompt` | 24 | `True` | -0.248986 | 0.213330 | 0.431944 |
| `arm_b` | `answer_prefix` | 24 | `True` | -0.265481 | 0.483588 | 0.496757 |
| `arm_b` | `answer_suffix` | 24 | `True` | -0.209311 | 0.459312 | 0.411559 |
| `arm_b` | `all` | 24 | `True` | -0.228670 | 0.301188 | 0.399958 |

## 8. Reload Re-Verification & Geometry Invariants

| Dose | Arm | Passed | Clean Bypass Diff | Isometry Max Err | BF16 NRMSE `<2%` | Silence Max | Weak `-30 dBc` | C5 Pow Equal |
|---:|---|---|---:|---:|---:|---:|---:|---|
| 250000 | `arm_a` | `True` | 0.0 | 6.683e-07 | 1.0 | 0.0 | 1.0 | 200/200 |
| 250000 | `arm_b` | `True` | 0.0 | 6.277e-07 | 1.0 | 0.0 | 1.0 | 200/200 |
| 500000 | `arm_a` | `True` | 0.0 | 6.683e-07 | 1.0 | 0.0 | 1.0 | 200/200 |
| 500000 | `arm_b` | `True` | 0.0 | 6.466e-07 | 1.0 | 0.0 | 1.0 | 200/200 |
| 750000 | `arm_a` | `True` | 0.0 | 6.683e-07 | 1.0 | 0.0 | 1.0 | 200/200 |
| 750000 | `arm_b` | `True` | 0.0 | 6.822e-07 | 1.0 | 0.0 | 1.0 | 200/200 |

## 9. Hardware Provenance & Modal Billing Closure

- **Final Modal Billing Snapshot**: `compute_spend_usd=$18.710574`, `metered_cost_usd=$19.725181`, `billed_cost_usd=$0.0`, `cap_usd=$27.5`, `within_cap=True`
- **All Modal Containers Clean (`[]`)**: `True`
- **External Checkpoints Registered**: `12` (filenames + byte sizes + SHA-256s only; zero local paths)
