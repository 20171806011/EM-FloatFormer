# Phase 1.5 (Option B(i)) Frozen-Host S/P/A Causal Diagnostic Report

- **Mode**: `gpu_run`
- **Run Profile**: `dev-micro`
- **Model**: `Qwen/Qwen3.5-4B` (`851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`)
- **16-Split Disjointness Passed**: `None`
- **21-Split Disjointness Passed**: `True`
- **Budget Estimated Cost**: `$0.2725` (cap `$0.40`)

## P / R / U Decision Table

- **P0 Passed**: `True` (raw=True, bf16_inv=True)
- **Contract Clean**: `False`
- **P / R / U**: `000` (`P=False, R=False, U=False`)
- **Gate Verdict**: `FIX_CONTRACT_BEFORE_INTERPRETING_PRU`
- **Diagnosis**: P1, A-boundary host state, and native head all fail.
- **Next Action**: Fix reversible/relational frontend representation (Phase 2) before LLM alignment.

## 4-Way Fork Parity Ladder

- `same_segment_fork_parity.passed`: `True` (hidden_max=0.000000, full_cache_equal=True)
- `full_vs_segmented_arithmetic.passed`: `False` (hidden_max=8.750000, logits_max=4.656250, flips=0)

## Per-Space `R_t` & Pearson Summary (`F` @ `A`)

| Space | n_valid / n_pairs | R_t Median | R_t IQR | Pearson r |
|---|---:|---:|---:|---:|
| `dn_rec` | 4/4 | 0.1532 | 0.0836 | 0.6628 |
| `dn_conv` | 3/4 | 0.0107 | 0.0160 | 0.5409 |
| `attn_kv_sig` | 4/4 | 1.0000 | 0.0000 | 0.4044 |
| `resid` | 4/4 | 0.1459 | 0.1046 | 0.0078 |

## Donor Interventions, Unchanged Fact & 3-Tier Oracle

- `intact_both_correct_acc`: `0.0`
- `donor_truth_both_acc`: `0.0`
- `genuine_reused_intact_F_count`: `0`
- `donor_repro_overall`: `1.0`
- `donor_repro_when_donor_right`: `None` (n=0)
- `donor_repro_when_donor_wrong`: `1.0` (n=8)
- `recipient_residual_both_acc`: `0.0`
- `unchanged_fact_intact_acc`: `0.0`
- `unchanged_fact_after_swap_acc`: `0.0`
- `unchanged_still_correct_both_acc`: `0.0`
- `unchanged_still_identical_both_rate`: `0.25`
- `unchanged_still_correct_given_pre_correct`: `None`
- `local_update_claim_all`: `True`
- `noop_max_abs_margin_drift`: `0.0`
- `oracle_tier1a_pair_acc`: `0.5`
- `oracle_tier2_clarity_C_pair_acc`: `0.0`
- `oracle_tier2_clarity_F_pair_acc`: `0.5`
- `oracle_tier3_pair_acc`: `0.0`

