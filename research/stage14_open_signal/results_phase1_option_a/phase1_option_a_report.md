# Phase 1 Option A: Calibrated Shallow-Probe & Held-Out Control Report

- **Schema**: `phase1_option_a_diagnostic_v1`
- **Device**: `cuda` (`tf32_disabled=True`)
- **Wall Time (s)**: `1511.719`
- **External Readers Ship With Candidate**: `False`
- **Modality Label**: `IQ_ONLY` (`NOT_RUN_PENDING_MASKED_TILER_ADMISSION`)
- **Fail-Closed Integrity Passed**: `False`

## Split: `opt_a_eval`

| Endpoint | Legacy Shallow (BF16) | Calibrated Shallow (BF16) | Linear (BF16) | Power-Only | Meta-Only | Swap | Delta vs Legacy (LCB90) | Lead vs Power (LCB90 / Hoeffding) | Calib Alpha |
|---|---|---|---|---|---|---|---|---|---|
| `amplitude_ordering` | 0.00% | 0.00% | 92.38% | 0.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | +0.00 / -9.48 pp | 0.0215 |
| `open_signed_frequency` | 64.26% | 77.34% | 4.49% | 50.39% | 0.00% | 2.73% | +13.09 pp (+9.96) | +23.63 / +17.47 pp | 0.0289 |
| `onset_and_offset` | 0.00% | 0.00% | 0.00% | 0.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | +0.00 / -9.48 pp | 0.0278 |
| `continuous_c5_phase` | 0.00% | 0.00% | 0.00% | 0.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | +0.00 / -9.48 pp | 0.0228 |

## Split: `opt_a_heldout_tpl`

| Endpoint | Legacy Shallow (BF16) | Calibrated Shallow (BF16) | Linear (BF16) | Power-Only | Meta-Only | Swap | Delta vs Legacy (LCB90) | Lead vs Power (LCB90 / Hoeffding) | Calib Alpha |
|---|---|---|---|---|---|---|---|---|---|
| `amplitude_ordering` | 0.00% | 0.00% | 59.18% | 0.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | +0.00 / -9.48 pp | 0.0215 |
| `open_signed_frequency` | 58.01% | 70.31% | 5.86% | 23.05% | 0.00% | 1.56% | +12.30 pp (+9.38) | +44.14 / +37.78 pp | 0.0289 |
| `onset_and_offset` | 0.00% | 0.00% | 0.00% | 0.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | +0.00 / -9.48 pp | 0.0278 |
| `continuous_c5_phase` | 0.00% | 0.00% | 0.00% | 0.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | +0.00 / -9.48 pp | 0.0228 |

