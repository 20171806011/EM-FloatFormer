# Stage 22 Post-1B-T Wave-B Q6 (`1C-Conjugation`) Execution Glue Package

> **Spec ID**: `EMFF-S22-Q6-1C-WAVEB-GLUE-V1`
> **Exclusive Scope**: `research/stage22_1c_waveb_glue/` (strictly additive; zero mutations to frozen historical directories, `stage22_host_1a`, `stage22_r2`, Lean files, or `blind64`).

## Direct Merged Package Integrations

- `research.stage22_bcont_1c_v2` — `BD-Orth-ConstNorm`, `rnd_bal_eq_orth`, `herm16_diag`, `I1-I6` anti-cheat audits (incl. `I6` Lipschitz/off-axis `SO(2)` check), `stage22_r2_atomic_confirm128`, split-locked `K=16` stratified `net=0` + `mod 2`-balanced derangements, same-cache `u>v <-> v>u` query-direction flip, `Reply:` full-depth probe, and unstripped `per_root_predictions.jsonl`.
- `research.stage22_l4_engine` — `backend_tuple` locking (`TF32=False`), Ruling H6 `q_proj` flag validation, `rsLoRA 4/sqrt(r)`, `frozen_weights_sha256`, `49.50 MiB/page` FP32 GDN accounting, `run_phase0_parity_suite`, Wave-B `Q0-Q7` DAG manifest validator, and `GpuStopSafetyGuard`.
- `research.stage22_stats_v2` — `Re`-signed `Im`-blind PGF null with independent-calibration status guard (`build_resigned_conditional_pgf_null`), reproducible PCG64 Monte Carlo power simulator (`simulate_confirm128_power` & `simulate_confirm128_binary_paired_power`), Tango & exact unconditional non-zero margin inference, Holm-Bonferroni / Bonferroni step-down, exact Clopper-Pearson bounds, and cross-arm `verify_split_locked_shuffle_plan`.
- `research.stage22_parity_strict` — matched-exit-dtype SwiGLU quadratic cross-term benchmark (`Q14`), 6-criterion batch-vs-serial gradient parity certifier (`B=4` right-padded + `S_sys`), and per-flow clip-order / `beta2=0.98` / `WSD-512` / active-row diagnostics.

## Enforceable Dot2API #58 & Round-3 Guardrails

1. **Anti-Preemption Guard (`PreemptionGuardError`)**: Track `1C` (`Q6`) cannot execute without an existing, finite, verified `stage22_1bt_frozen_host_eval_v2` receipt (rejects mock receipts in live mode, disqualified `space_alpha_bijective_63` / `alpha63` / `compact63`, failed controls/integrity/Holm gates, halted Wave-B state, or incomplete `Q5`).
2. **Exploratory `dev` vs ONE-SHOT `confirm128` Lock**:
   - Exploratory screening of `C-QGate-Bal`, `M2-act`, `M6-act` (`r=30`), `C6-160-decoupled`, and `C3-WSD-1024-WD` runs strictly on disjoint `stage22_r2_atomic_dev32`.
   - `stage22_r2_atomic_confirm128` is guarded by an atomic exclusive-create lock (`confirm128_oneshot_lock.json`) allowing exactly one frozen comparison invocation; any retry or second round fails closed with `Confirm128AlreadySpentError`.
   - `stage22_atomic_confirm32` remains permanently `SPENT`; `blind64` remains `SEALED_UNTOUCHED`.
3. **Anti-Cheat & Statistical Rigor**:
   - `I1-I6` invariants enforced on every arm (`AntiCheatVetoError` on failure).
   - `K=16` split-locked balanced derangements verified cross-arm (`effective_sample_size_roots == n_roots`; never inflates `n=128` to `2048`).
   - `Re`-signed `Im`-blind PGF null marks `calibrated=False` on `dev` and `calibrated=True` on one-shot `confirm128`.
   - Matched-exit-dtype SwiGLU parity (`Q14`) and reproducible PCG64 Monte Carlo power (`Q12`) logged on every run.
4. **Conditional `C-Herm16` Knock-In**: Strictly segregated under regime `B-Cont-Fixed-Herm16` on disjoint split `stage22_r2_herm16_diag` (never reuses `confirm128`), triggered when `M2-act` stalls or explicitly requested as a diagnostic upper bound.

## Modules

- `__init__.py` — Locked identifiers, arm roster, confirmation thresholds, and guard constants.
- `waveb_q6_1c_pipeline.py` — End-to-end pipeline orchestrator and CLI (`preflight`, `power-report`, `dev-screen`, `confirm-oneshot`, `run`).
- `tests/test_waveb_q6_1c_glue.py` — Single-threaded (`torch.set_num_threads(1)`) CPU unit and full `--mock` E2E tests.
- `SHA256SUMS` — POSIX-sorted pure-LF SHA-256 manifest covering all files in this directory except `SHA256SUMS`.

## Verification Commands

```bash
python -B -m unittest -v research.stage22_1c_waveb_glue.tests.test_waveb_q6_1c_glue
python -B -m research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline preflight --mock
python -B -m research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline power-report --n-mc 1000
python -B -m research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline run --1bt-receipt <1bt_mock_receipt.json> --out-dir <out_dir> --mock
```
