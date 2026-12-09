# Phase 1 Option A `$0` CPU Diagnostic Controls Report

- **Schema**: `phase1_option_a_cpu_controls_v1`
- **Device**: `cpu` (`$0.00` Modal / `$0.00` Colab)
- **Wall Time (s)**: `11888.412`
- **Checkpoint**: `stage14b_full_final.pt` (`sha256=ba4822a0dcffb81c...`)

## 1. Amplitude Factorized Row-Space + Fixed-Slot Readout (F.A1)

- `W_rows` equivalence (`opt_a_eval`): `FP32 max_abs_diff=1.28e-06`, `flips=0`
- `W_rows` equivalence (`opt_a_heldout_tpl`): `FP32 max_abs_diff=1.31e-06`, `flips=0`
- `template_id` invariance `max_abs_diff`: `0.00e+00`
- `ready_for_b1_secondary_control`: `True` (`matched_routing_required=True`)

| Arm | `opt_a_eval` BF16 | `opt_a_heldout_tpl` BF16 | `route_swap` Flip (eval) |
|---|---:|---:|---:|
| `D2560_fixed_slot` | 92.38% | 59.18% | 72.27% |
| `Wrows19_factorized` | 92.38% | 59.18% | 72.27% |
| `Qrows64_fixed_slot` | 85.74% | 48.05% | 68.95% |
| `W64_init_fixed_slot_none_tok_only` | 59.57% | 29.69% | 69.24% |
| `W64_init_fixed_slot_none_with_coords` | 60.55% | 21.68% | 72.27% |
| `W64_init_fixed_slot_pre_tok_only` | 51.95% | 25.59% | 64.36% |
| `W64_init_fixed_slot_pre_with_coords` | 46.48% | 22.46% | 71.39% |
| `W64_init_fixed_slot_post_tok_only` | 51.37% | 27.15% | 62.50% |
| `W64_init_fixed_slot_post_with_coords` | 46.29% | 23.05% | 69.04% |
| `W64_joint_fixed_slot_none_tok_only` | 92.19% | 73.05% | 79.79% |
| `W64_joint_fixed_slot_none_with_coords` | 92.38% | 71.88% | 78.52% |
| `W64_joint_fixed_slot_post_tok_only` | 54.88% | 19.53% | 37.50% |
| `W64_joint_fixed_slot_post_with_coords` | 48.44% | 9.57% | 29.79% |
| `Wrand19_fixed_slot_s1` | 42.77% | 4.10% | 60.74% |
| `Wrand19_fixed_slot_s2` | 35.94% | 20.31% | 57.03% |
| `Wrand19_fixed_slot_s3` | 44.92% | 16.02% | 55.37% |
| `Wrand64_fixed_slot_s1` | 48.83% | 30.47% | 69.34% |
| `Wrand64_fixed_slot_s2` | 68.75% | 16.80% | 61.33% |
| `Wrand64_fixed_slot_s3` | 63.48% | 19.34% | 72.85% |
| `D2560_slots_15_18_only_retrained` | 99.41% | 97.85% | 99.80% |
| `D2560_slots_0_14_only_retrained` | 28.12% | 0.00% | 0.00% |
| `Wrows19_slots_15_18_only_acute` | 99.61% | 94.53% | 99.51% |
| `Wrows19_slots_0_14_only_acute` | 33.98% | 0.00% | 0.00% |
| `coords_only_fixed_slot` | 0.00% | 0.00% | 0.00% |
| `Qrows64_learned_pool_frozen_pre_ln_with_coords` | 67.38% | 1.56% | 41.70% |
| `Qrows64_learned_pool_frozen_no_ln_with_coords` | 0.00% | 0.00% | 0.00% |
| `Qrows64_learned_pool_frozen_no_ln_tok_only` | 0.00% | 0.00% | 0.00% |
| `W64_joint_fixed_slot_pre_tok_only` | 66.21% | 29.30% | 45.90% |
| `W64_joint_fixed_slot_pre_with_coords` | 59.18% | 19.53% | 38.96% |
| `W64_learned_pool_pre_ln_with_coords` | 0.00% | 0.00% | 0.00% |
| `W64_learned_pool_no_ln_with_coords` | 0.00% | 0.00% | 0.00% |
| `W64_learned_pool_no_ln_tok_only` | 0.00% | 0.00% | 0.00% |

## 2. Timing 64-Block Local Energy / Change-Edge Probe (F.A2)

- Trainable params: `98852` (`<= 250000`)
- `meta_only_bf16_torch_equal_all`: `opt_a_eval=True`, `opt_a_heldout_tpl=True`, `near_boundary_stress=True`

| Split | Arm | Pair Both | Member Both | Onset MAE | Offset MAE |
|---|---|---:|---:|---:|---:|
| `opt_a_eval` | `local_energy_plus_edge_refine_bf16` | 94.14% | 96.68% | 28.49 | 28.22 |
| `opt_a_eval` | `coarse_block_only_bf16` | 92.77% | 95.90% | 42.87 | 41.95 |
| `opt_a_eval` | `change_edge_only_retrained_bf16` | 100.00% | 100.00% | 12.99 | 12.88 |
| `opt_a_eval` | `local_energy_only_retrained_bf16` | 1.37% | 10.16% | 346.50 | 452.48 |
| `opt_a_eval` | `shuffled_64_blocks_bf16` | 0.00% | 0.20% | 2132.93 | 2008.57 |
| `opt_a_eval` | `swap_bf16` | 0.00% | 0.00% | 2898.93 | 2897.00 |
| `opt_a_eval` | `coords_only_bf16` | 0.00% | 0.00% | 1505.60 | 1447.82 |
| `opt_a_heldout_tpl` | `local_energy_plus_edge_refine_bf16` | 92.97% | 96.29% | 33.62 | 39.24 |
| `opt_a_heldout_tpl` | `coarse_block_only_bf16` | 90.82% | 95.21% | 41.32 | 48.37 |
| `opt_a_heldout_tpl` | `change_edge_only_retrained_bf16` | 99.80% | 99.90% | 26.73 | 26.36 |
| `opt_a_heldout_tpl` | `local_energy_only_retrained_bf16` | 0.59% | 3.91% | 422.14 | 497.84 |
| `opt_a_heldout_tpl` | `shuffled_64_blocks_bf16` | 0.00% | 0.00% | 2382.34 | 2207.21 |
| `opt_a_heldout_tpl` | `swap_bf16` | 0.00% | 0.00% | 3311.84 | 3313.43 |
| `opt_a_heldout_tpl` | `coords_only_bf16` | 0.00% | 0.00% | 1659.64 | 1655.92 |
| `near_boundary_stress` | `local_energy_plus_edge_refine_bf16` | 93.75% | 96.09% | 34.18 | 45.39 |
| `near_boundary_stress` | `coarse_block_only_bf16` | 68.75% | 83.59% | 39.96 | 65.18 |
| `near_boundary_stress` | `change_edge_only_retrained_bf16` | 100.00% | 100.00% | 25.94 | 25.66 |
| `near_boundary_stress` | `local_energy_only_retrained_bf16` | 0.78% | 2.73% | 398.39 | 558.44 |
| `near_boundary_stress` | `shuffled_64_blocks_bf16` | 0.00% | 0.00% | 2407.64 | 2437.13 |
| `near_boundary_stress` | `swap_bf16` | 0.00% | 0.00% | 2604.67 | 2673.67 |
| `near_boundary_stress` | `coords_only_bf16` | 0.00% | 0.00% | 1914.63 | 1950.11 |

## 3. Token-Level Directed C5 (`c2 * conj(c1)`) Check (F.A3)

- Constrained probe params: `4160` (`<= 250000`)

| Split | Model | Both Correct | Member Acc | Median Err (rad) |
|---|---|---:|---:|---:|
| `opt_a_eval` | `token_linear_uncompanded` | 100.00% | 100.00% | 0.0007 |
| `opt_a_eval` | `token_linear_uncompanded_no_cross_block` | 0.00% | 25.78% | 1.5708 |
| `opt_a_eval` | `token_linear_gain_scaled` | 100.00% | 100.00% | 0.0007 |
| `opt_a_eval` | `constrained_learned_probe` | 100.00% | 100.00% | 0.0125 |
| `opt_a_eval` | `constrained_learned_probe_no_cross_block` | 0.00% | 25.78% | 1.5708 |
| `opt_a_heldout_tpl` | `token_linear_uncompanded` | 100.00% | 100.00% | 0.0007 |
| `opt_a_heldout_tpl` | `token_linear_uncompanded_no_cross_block` | 0.00% | 24.90% | 1.5708 |
| `opt_a_heldout_tpl` | `token_linear_gain_scaled` | 100.00% | 100.00% | 0.0007 |
| `opt_a_heldout_tpl` | `constrained_learned_probe` | 100.00% | 100.00% | 0.0026 |
| `opt_a_heldout_tpl` | `constrained_learned_probe_no_cross_block` | 0.00% | 24.90% | 1.5708 |
| `low_snr_m10db_stress` | `token_linear_uncompanded` | 3.12% | 18.75% | 1.6336 |
| `low_snr_m10db_stress` | `token_linear_uncompanded_no_cross_block` | 0.00% | 33.59% | 1.5708 |
| `low_snr_m10db_stress` | `token_linear_gain_scaled` | 0.00% | 19.53% | 1.6211 |
| `low_snr_m10db_stress` | `constrained_learned_probe` | 4.69% | 24.22% | 1.5999 |
| `low_snr_m10db_stress` | `constrained_learned_probe_no_cross_block` | 0.00% | 33.59% | 1.5708 |

## 4. Frequency Within-Band Coherence & Zero-Train Hann `L=64, H=16` (F.A4)

- 96-tone raw FP64 STFT max abs error: `1.110e-16`
- 96-tone BF16 token-inverted blind L64 max abs error: `6.250e-02`
- Coherence swap (`erase_raw_only` coh_t+coh_f): orig residual `+0.01566` -> swapped `-0.00171` (flip rate `57.8%`)

| Split | Method | Value Both | Sign Both | MAE | Bias |
|---|---|---:|---:|---:|---:|
| `opt_a_eval` | `L64_oracle_band_upper_bound` | 100.00% | 100.00% | 0.00001 | -0.00000 |
| `opt_a_eval` | `L64_blind_L64_power` | 74.80% | 100.00% | 0.00788 | +0.00787 |
| `opt_a_eval` | `L64_blind_L1024_power` | 98.63% | 100.00% | 0.00043 | +0.00042 |
| `opt_a_eval` | `L256_blind_L1024_power` | 36.13% | 100.00% | 0.01596 | +0.00043 |
| `opt_a_eval` | `L1024_blind_L1024_power` | 45.70% | 100.00% | 0.01579 | +0.00043 |
| `opt_a_eval` | `signed_power_ridge` | 0.78% | 75.00% | 0.20432 | +0.12841 |
| `opt_a_eval` | `signed_power_rbf_template` | 9.57% | 100.00% | 0.13456 | +0.00003 |
| `opt_a_eval` | `erase_raw_only` | 85.94% | 100.00% | 0.00644 | +0.00018 |
| `opt_a_eval` | `retrained_time_lag_only` | 78.91% | 100.00% | 0.00760 | -0.00120 |
| `opt_a_eval` | `retrained_freq_lag_only` | 61.91% | 99.61% | 0.01052 | +0.00146 |
| `opt_a_eval` | `erase_raw_shuffle_time_lag` | 0.39% | 40.43% | 0.20151 | +0.00932 |
| `opt_a_eval` | `erase_raw_shuffle_freq_lag` | 37.30% | 99.41% | 0.01533 | +0.00169 |
| `opt_a_eval` | `erase_raw_shuffle_both_lags` | 0.78% | 35.94% | 0.21694 | +0.00328 |
| `opt_a_eval` | `full_trained_on_full` | 84.57% | 100.00% | 0.00713 | +0.00085 |
| `opt_a_heldout_tpl` | `L64_oracle_band_upper_bound` | 100.00% | 100.00% | 0.00001 | -0.00001 |
| `opt_a_heldout_tpl` | `L64_blind_L64_power` | 76.37% | 100.00% | 0.00739 | +0.00738 |
| `opt_a_heldout_tpl` | `L64_blind_L1024_power` | 98.83% | 100.00% | 0.00038 | +0.00036 |
| `opt_a_heldout_tpl` | `L256_blind_L1024_power` | 37.30% | 100.00% | 0.01566 | +0.00037 |
| `opt_a_heldout_tpl` | `L1024_blind_L1024_power` | 45.70% | 100.00% | 0.01555 | +0.00037 |
| `opt_a_heldout_tpl` | `signed_power_ridge` | 3.12% | 65.23% | 0.11892 | -0.06926 |
| `opt_a_heldout_tpl` | `signed_power_rbf_template` | 15.43% | 100.00% | 0.09587 | +0.00003 |
| `opt_a_heldout_tpl` | `erase_raw_only` | 66.99% | 100.00% | 0.01136 | +0.00394 |
| `opt_a_heldout_tpl` | `retrained_time_lag_only` | 67.97% | 100.00% | 0.01191 | +0.00234 |
| `opt_a_heldout_tpl` | `retrained_freq_lag_only` | 42.58% | 93.36% | 0.02864 | +0.01742 |
| `opt_a_heldout_tpl` | `erase_raw_shuffle_time_lag` | 0.78% | 39.45% | 0.20163 | +0.00736 |
| `opt_a_heldout_tpl` | `erase_raw_shuffle_freq_lag` | 28.71% | 99.22% | 0.02248 | +0.00497 |
| `opt_a_heldout_tpl` | `erase_raw_shuffle_both_lags` | 0.20% | 34.77% | 0.21997 | +0.00235 |
| `opt_a_heldout_tpl` | `full_trained_on_full` | 66.60% | 99.22% | 0.01058 | +0.00132 |

