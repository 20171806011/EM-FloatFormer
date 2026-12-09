# Phase 1.5 (Option B(i)) Frozen-Host S/P/A Causal Diagnostic Report

- **Mode**: `gpu_run`
- **Model**: `Qwen/Qwen3.5-4B` (`851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`)
- **16-Split Disjointness Passed**: `True`
- **Budget Estimated Cost**: `$0.8740` (cap `$1.50`)

## P / R / U Decision Table

- **P0 Passed**: `True` (raw=True, bf16_inv=True)
- **Contract Clean**: `False`
- **P / R / U**: `100` (`P=True, R=False, U=False`)
- **Gate Verdict**: `FIX_CONTRACT_BEFORE_INTERPRETING_PRU`
- **Diagnosis**: Host-free P1 passes, but host drops signal before/at A and native head fails.
- **Next Action**: Check F vs C vs N: if C restores R/U while F/N fail -> fix post_prompt format/position; if C also fails while S is readable -> audit DeltaNet write/KV cache & pure-attention contrast; if S is unreadable -> fix host bridge.

## Sealed `F / C / N` Condition Summary

| Cond | Dual-Win First-Div | Full-LL both_pos | Val-Span Mean NLL | Not-Phys-First-Div |
|---|---:|---:|---:|---:|
| `F` | 0.0312 (LCB90=0.0000) | 0.0312 | 2.7342 | 0 |
| `C` | 0.0000 (LCB90=0.0000) | 0.0938 | 2.9470 | 0 |
| `N` | 0.0000 (LCB90=0.0000) | 0.1250 | 2.9731 | 0 |

## Donor Interventions & Unchanged Fact

- `intact_both_correct_acc`: `0.0`
- `donor_truth_both_acc`: `0.0`
- `donor_repro_overall`: `1.0`
- `donor_repro_when_donor_right`: `None` (n=0)
- `donor_repro_when_donor_wrong`: `1.0` (n=64)
- `recipient_residual_both_acc`: `0.0`
- `unchanged_fact_intact_acc`: `0.0`
- `local_update_claim_all`: `True`
- `self_donor_max_abs_margin_drift`: `0.0`

