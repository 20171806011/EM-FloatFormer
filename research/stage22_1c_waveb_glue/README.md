# Stage 22 Post-1B-T Wave-B Q6 (`1C-Conjugation`) Execution Glue Package

> **Spec ID**: `EMFF-S22-Q6-1C-WAVEB-GLUE-V1`
> **Exclusive Scope**: `research/stage22_1c_waveb_glue/` (strictly additive; zero mutations to frozen historical directories, `stage22_host_1a`, `stage22_r2`, Lean files, or `blind64`).

## Direct Merged Package Integrations

- `research.stage22_bcont_1c_v2` — `BD-Orth-ConstNorm`, `rnd_bal_eq_orth`, `herm16_diag`, `I1-I6` anti-cheat audits (incl. `I6` Lipschitz/off-axis `SO(2)` check), `stage22_r2_atomic_confirm128`, split-locked `K=16` stratified `net=0` + `mod 2`-balanced derangements, same-cache `u>v <-> v>u` query-direction flip, `Reply:` full-depth probe, and unstripped `per_root_predictions.jsonl`.
- `research.stage22_l4_engine` — `backend_tuple` locking (`TF32=False`), Ruling H6 `q_proj` flag validation, `rsLoRA 4/sqrt(r)`, `frozen_weights_sha256`, `49.50 MiB/page` FP32 GDN accounting, `run_phase0_parity_suite`, Wave-B `Q0-Q7` DAG manifest validator, and `GpuStopSafetyGuard`.
- `research.stage22_stats_v2` — `Re`-signed `Im`-blind PGF null with independent-calibration status guard (`build_resigned_conditional_pgf_null`), reproducible PCG64 Monte Carlo power simulator (`simulate_confirm128_power` & `simulate_confirm128_binary_paired_power`), Tango & exact unconditional non-zero margin inference, Holm-Bonferroni / Bonferroni step-down, exact Clopper-Pearson bounds, and cross-arm `verify_split_locked_shuffle_plan`.
- `research.stage22_parity_strict` — matched-exit-dtype SwiGLU quadratic cross-term benchmark (`Q14`), 6-criterion batch-vs-serial gradient parity certifier (`B=4` right-padded + `S_sys`), and per-flow clip-order / `beta2=0.98` / `WSD-512` / active-row diagnostics.

## Enforceable Dot2API #58, #59 & Round-3 Guardrails

1. **Anti-Preemption & Post-E1 Receipt Chain (`PreemptionGuardError`, `E1AuthorizationError`, `SessionIsolationError`)**:
   - Track `1C` (`Q6`) cannot execute without an existing, finite, verified `stage22_1bt_frozen_host_eval_v2` receipt (rejects mock receipts in live mode, non-bool `is_mock`, disqualified `space_alpha_bijective_63` / `alpha63` / `compact63`, failed controls/integrity/Holm gates, non-zero independent control events, halted Wave-B state, or incomplete `Q5` / missing live `Q5` receipt SHA).
   - In live mode (`mock=False`), `Q6` additionally requires a verified post-Q5 / Checkpoint E1 authorization receipt (`schema == "stage22_e1_post_q5_q6_authorization_v1"`, `e1_authorized == True`, `e1_sixpack_verified == True`, `is_mock == False`, `confirm32 == "SPENT"`, `blind64 == "SEALED_UNTOUCHED"`, `q5_completed == True`, `l4_released_after_q5 == True`, `pre_authorized_in_q0_q5 == False`, `piggyback_in_q0_q5_session == False`, `session_scope == "POST_E1_Q6_STANDALONE"`, distinct `q6_session_id != q0_q5_session_id`, SHA-locked `q5_1bt_receipt_sha256`, and `q6_budget_locked == True` with finite positive `q6_cu_budget`). Strictly prevents `Q6` from piggybacking inside a `Q0-Q5` session (Dot #59 Choice A).
   - Live `Q6` requires a verified non-synthetic same-model 6-criterion batch-vs-serial parity receipt (`live_host_6criterion_certified == True`); synthetic CPU FP32 `run_tiny_self_check` is explicitly tagged `SYNTHETIC_CPU_FP32_SELF_CHECK_ONLY` and never substitutes for live parity (Dot #59 Blocker #1).
2. **Exploratory `dev` vs ONE-SHOT `confirm128` Lock**:
   - Exploratory screening of `C-QGate-Bal`, `M2-act`, `M6-act` (`r=30`), `C6-160-decoupled`, and `C3-WSD-1024-WD` runs strictly on disjoint `stage22_r2_atomic_dev32`.
   - `stage22_r2_atomic_confirm128` is guarded by an atomic exclusive-create lock (`confirm128_oneshot_lock.json`, also refusing pre-existing `confirm128_lock.json` in either `out_dir` or `out_dir/confirm128_oneshot`) AND fails closed on ANY dev invariant violation (`I1-I6`/`F_evil`, `K=16` split-locked `net=0`/`mod 2` balanced derangements, `Re`-signed `Im`-blind PGF null with `calibrated=False` on dev, `M2-act` vs `M6-act r=30` active-param match within 1%) BEFORE invoking the `confirm128` builder or evaluator.
   - `stage22_atomic_confirm32` remains permanently `SPENT` (explicitly rejected with `RequestedSplitForbiddenError` if requested); `blind64` remains `SEALED_UNTOUCHED` (never creates/touches `blind128_v2`).
3. **Anti-Cheat & Certified Statistical Rigor**:
   - `I1-I6` invariants enforced on every arm (`AntiCheatVetoError` / `DevInvariantGateError` on failure).
   - `K=16` split-locked balanced derangements verified cross-arm (`effective_sample_size_roots == n_roots == 128` live; never inflates `n=128` to `2048`).
   - `confirm128` gate wires F1's certified BnB global supremum (`exact_unconditional_paired_diff_test` with `certified_global_supremum == True`, `bnb_converged == True`, and `bound_method == "exact_trinomial_monotone_interval_enclosure_bnb"`) on both all-roots and odd-parity subsets, plus Holm/Bonferroni adjustment over certified p-values.
   - Negative controls (`power_68`, `null_68`) are aggregated across all arms and seeds via `evaluate_independent_control_events` (deduplicated strictly by `root_id` with logical-OR across whole-root hits, twin-cache mismatch, twin-output mismatch, and cache mutation; never hardcoded `0/n`).
   - `Re`-signed `Im`-blind PGF null marks `calibrated=False` on `dev` and `calibrated=True` on one-shot `confirm128`.
   - Matched-exit-dtype SwiGLU parity (`Q14`) and reproducible PCG64 Monte Carlo power (`Q12`) logged on every run.
4. **Conditional `C-Herm16` Knock-In**: Strictly segregated under regime `B-Cont-Fixed-Herm16` on disjoint split `stage22_r2_herm16_diag` (never reuses `confirm128`), triggered when `M2-act` stalls or explicitly requested as a diagnostic upper bound.

## Modules

- `__init__.py` — Locked identifiers, Dot #59 schemas/session-isolation constants, lock filenames, arm roster, confirmation thresholds, and guard constants.
- `waveb_q6_1c_pipeline.py` — End-to-end hardened pipeline orchestrator and CLI (`preflight`, `power-report`, `dev-screen`, `confirm-oneshot`, `run`).
- `tests/test_waveb_q6_1c_glue.py` — Single-threaded (`torch.set_num_threads(1)`) CPU unit tests, 4 zero-GPU negative-control spy tests (missing/mock E1 & Q0-Q5 piggyback, `I1-I6`/`F_evil` dev invariant failure, pre-spent `confirm128` lock, mistaken `confirm32` request), certified-BnB / control-accounting tests, and full `--mock` E2E tests.
- `SHA256SUMS` — POSIX-sorted pure-LF SHA-256 manifest covering all files in this directory except `SHA256SUMS`.

## Verification Commands

```bash
python -B -m unittest -v research.stage22_1c_waveb_glue.tests.test_waveb_q6_1c_glue
python -B -m research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline preflight --mock
python -B -m research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline power-report --n-mc 1000
python -B -m research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline run --1bt-receipt <1bt_mock_receipt.json> --out-dir <out_dir> --mock
```
