# Phase 2 Frozen-Token Promotion & 2nd-Seed Verification Report

- **Verdict**: `SINGLE_SEED_SCREEN_ONLY`
- **Eval Split**: `phase2_promotion`
- **Primary Arm**: `global_recon_only`
- **Selected Arm**: `None`
- **Demoted to Simpler**: `False`
- **External Readers Ship With Candidate**: `False`
- **Modality Label**: `IQ_ONLY` (`NOT_RUN_PENDING_MASKED_TILER_ADMISSION`)

## Ablation Ladder Summary (Seed 1)

| Arm | Encoder | Objective | Data | Passed S1 |
|---|---|---|---|---|
| `global_recon_only` | `global_4layer` | `recon_only` | `synth_only` | `False` |
| `qr_rho0` | `global_4layer` | `recon_only` | `synth_only` | `False` |
| `const_nuisance` | `global_4layer` | `recon_only` | `synth_only` | `False` |
| `rand_nuisance` | `global_4layer` | `recon_only` | `synth_only` | `False` |
| `shuffled_mismatch` | `global_4layer` | `recon_only` | `synth_only` | `False` |
| `global_recon_plus_op` | `global_4layer` | `recon_plus_op` | `synth_only` | `False` |

## seed1_selected_result (`passed=False`)

| Endpoint | Raw DSP | BF16 Inv | QR BF16 | Cand BF16 | Delta vs QR (LCB90) | 4-Cell (WW/Fix/Brk/RR) | LCB90 (>=75%) | 3-Way Ctrl Lead LCB90 (>=15pp) | Nuisance Lead LCB90 | Pass |
|---|---|---|---|---|---|---|---|---|---|---|
| `amplitude_ordering` | 100.00% | 100.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | 512/0/0/0 | 0.00% | `swap` +0.00 pp | +0.00 pp | `False` |
| `open_signed_frequency` | 100.00% | 100.00% | 93.95% | 81.45% | -12.50 pp (-14.45) | 27/4/68/413 | 79.30% | `power_only` +32.03 pp | -2.93 pp | `False` |
| `onset_and_offset` | 100.00% | 100.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | 512/0/0/0 | 0.00% | `swap` +0.00 pp | +0.00 pp | `False` |
| `continuous_c5_phase` | 100.00% | 100.00% | 0.00% | 0.00% | +0.00 pp (+0.00) | 512/0/0/0 | 0.00% | `swap` +0.00 pp | +0.00 pp | `False` |
