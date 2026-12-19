# Stage 22 Main ML Zero-Hallucination Macro & Table Hydrator

Package: `publication/stage22_main_ml_hydrator/`  
Spec ID: `EMFF-STAGE22-MAIN-ML-HYDRATOR-V1`

Stdlib-only, fail-closed LaTeX macro and table hydrator for
`publication/stage22_main_ml_v2/main.tex` (read-only input).

## Guarantees

1. **Complete dynamic extraction (`72` unique / `77` occurrences):**
   Scans `main.tex` dynamically outside comments for every Pending macro call and verifies
   `0` unmapped keys against `PENDING_MACRO_REGISTRY`:
   - `1` prose pattern marker (`WAVE_B_...`, 3 occurrences)
   - `1` formal Cloud-CI entry (`WAVE_B_LEAN_CI_CFO_UNWRAP_COUNT`, 2 occurrences) bound to
     `FORMAL_THEOREM_MAP_V2.json` (`177 + 16 = 193` public declarations; role split `190/1/2`:
     `190` theorem, `1` lemma, `2` demoted propositions; additive module `14+1+1`; `6` hardware
     assumptions excluded; empirical `CRT(256, 255)` noisy hypothesis kept separated per Dot #59
     Clause #6)
   - `38` core Q1--Q5 metric/timing/summary/conclusion keys (`40` total `q0_q5_core_unique` including `WAVE_B_...` and formal CI)
   - `32` post-Q5 keys covering Q6 (`13`), Q7 (`9`: S5 + Track 1D), Q8 (`2`), sealed V1 E1
     `blind64` (`2`), and post-Q5 conclusion slots (`6`) — left explicitly Pending until their
     own verified receipts are supplied (Dot #59: Q5 does not pre-authorize Q6/Q7/blind64)
2. **Fail-closed mock & Dot #59 refusal:**
   Refuses `is_mock == True`, `PASS_MOCK_DIAGNOSTIC`, `mock_*` mode, `MockLLM(...)`, NaN/Infinity,
   duplicate JSON keys, missing required keys, uncertified Q1 batch modes or synthetic CPU FP32
   Q14 certificates, Q3 `A-D0R -> A-S2` weight leaks or aliased T12/hardcoded POWER/NULL zeros,
   Q4/Q5 banned codecs or cross-codec mismatches, Q5 bool-to-p HOL conversions or zero-diff McNemar
   for non-zero margins, and unauthorized E1 `blind64` hydration.
3. **Watermarked synthetic preview mode:**
   Passing `--allow-synthetic-preview` permits mock/synthetic receipts strictly for pipeline
   testing and stamps `SYNTHETIC_MOCK_PREVIEW_DO_NOT_SUBMIT` visibly across `out_tex`,
   `waveb_results_macros.tex`, and `report.json`.
4. **Row-0, finite formatting, D10, and hygiene preservation:**
   Enforces exact `solve_sealed_table_rule_host` Row-0 preservation across all `6` Row-0 tables
   (`tab:1a`, `tab:1bt`, `tab:1c_fixed`, `tab:1c_herm16`, `tab:1c_adapt`, `tab:1d`) covering all
   `4` Track groups plus `tab:roofline`, finite formatting (`%.4f` / `k/N`), zero raw commit SHAs
   (D10), balanced LaTeX environments, pure LF (`\n`), UTF-8 without BOM, and zero host paths /
   usernames / emails.
5. **Clean diffable macro output:**
   Always emits `waveb_results_macros.tex` (sorted `\WaveBDef{KEY}{VALUE}` table). Inline mode is
   the default so `--out-tex` is self-contained; pass `--use-macro-refs` to emit `\WaveBVal{...}`
   references plus `\input{waveb_results_macros.tex}`.

## Files

- `__init__.py` — public package exports
- `hydrate_main_ml_macros.py` — registry, validators, formatters, verifier, and CLI
- `tests/test_main_ml_hydrator.py` — unit & poison-pill test suite
- `SHA256SUMS` — pure-LF, POSIX-sorted SHA-256 manifest

## CLI Usage

Hydrate from live Q0--Q5 receipts + `FORMAL_THEOREM_MAP_V2.json`:

```bash
python -B publication/stage22_main_ml_hydrator/hydrate_main_ml_macros.py \
  --main-tex publication/stage22_main_ml_v2/main.tex \
  --waveb-dir <path_to_waveb_receipts> \
  --formal-map research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json \
  --require-stages formal,q1,q2,q3,q4,q5 \
  --out-tex <out_dir>/main_hydrated.tex \
  --report-json <out_dir>/hydration_report.json
```

Run tests:

```bash
python -B -m unittest -v publication/stage22_main_ml_hydrator/tests/test_main_ml_hydrator.py
```

## Notes on Q1--Q5 Schema Extensions

Core fields match `research/stage22_waveb_glue/waveb_q0_q5_pipeline.py`,
`research/stage22_l4_engine/parity_microbench.py`,
`research/stage22_phys_1b_v2/panels_1bt_hol.py`,
`research/stage22_stats_v2/paired_nonzero_inference.py`, and
`research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json`.
A few manuscript table cells require additive telemetry fields (explicitly fail-closed when
absent, never guessed or fabricated):

- `q1`: `optimization_telemetry.prefix_cache_bench.{colon209_ssys,dense155_ssys}`,
  `m14_phase0_parity.stage22c_step_bench.{serial_step_s,pair_bwd_step_s}`
- `q3`: `a_s1_v2_receipt_summary.{wall_seconds,strict_6_intersection.metrics}`,
  `a_d0r_3seed.wall_seconds`, `a_s2_wsd512.{wall_seconds,a_s2_gate.counts}`
- `q4`: `alias_bpe_audit_canon_v1.wall_seconds`, `nocache_bench.{dense155_s,colon209_s}`
- `q5`: `eval_1bt_pub128_full.t_oracle_by_snr.{0dB,5dB,10dB}.host_acc`
