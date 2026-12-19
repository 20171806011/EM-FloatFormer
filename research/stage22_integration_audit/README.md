# Stage 22 Wave-0 & Dot #58 Cross-Package Integration Audit

Owned exclusively by **Q22_End2End_Integration_Audit** under `research/stage22_integration_audit/`.

## Purpose

Provides a read-only (aside from writing `wave0_integration_report.json`) master verifier covering all auto-discovered packages matching:

- `research/stage22_*`
- `research/stage21_realrf_v2` (if present)
- `research/stage23_nextgen_proto` (if present)
- `publication/stage22_*`

Checks performed:

1. **Manifest Integrity (`(a)`)**: Verifies `SHA256SUMS` exists, is pure LF and POSIX-sorted, has no duplicates/blank lines/unsafe paths, matches exact file inventory (excluding `SHA256SUMS`), and matches every SHA-256 digest byte-exact.
   - In `--sha-mode auto` (default), clean tracked text files under `.gitattributes` `eol=crlf` checkouts are verified byte-exact against their pure-LF `HEAD` git blob (recorded explicitly as `git_blob_lf_exact_clean_crlf_checkout`). Modified/untracked files, binaries, `publication/`, `research/stage22_integration_audit/`, and `--sha-mode strict-raw` always require exact raw disk bytes and zero CR bytes.
2. **Hygiene (`(b)`)**: Enforces zero `__pycache__`/`.pyc`/`.pyo`, zero symlinks, `<= 25 MiB` file limit, UTF-8 without BOM, pure LF, zero host paths/usernames/emails/credentials/chat-archive tags, and strict finite JSON/JSONL (no `NaN`/`Infinity`, no duplicate keys). Binary figures/arrays/checkpoints (`.png`, `.pdf`, `.npz`, `.npy`, `.pt`, etc.) skip text decoding.
3. **Immutable Historical Guard (`(c)`)**: Verifies zero working-tree, index, or committed modifications (vs `--baseline-ref`, default `1155372a` when reachable) inside `research/stage8_*`..`research/stage20_*`, `research/stage21_realrf_archive`, `scripts/ci/*`, and `research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean`, plus the pinned LF SHA-256 lock on `Stage22_CFO_NonDeg.lean`.
4. **`blind64` Seal (`(d)`)**: Confirms no `blind64`-named file exists under `research/` or `publication/` (filename scan only — never opens any sealed file) and cross-checks `SEALED_PENDING` / `PENDING` / `SEALED_UNTOUCHED` attestations across `SPLIT_REGISTRY.json`, `evidence.jsonl`, Phase-1 live summaries, and `R2_GATE_TICKET.json`.
5. **Discovered `unittest` Execution (`(e)`)**: Runs every discovered `test_*.py` module in an isolated subprocess (`-u -B`, single-threaded BLAS env vars, `HF_HUB_OFFLINE=1`, `TRANSFORMERS_OFFLINE=1`, `torch.set_num_threads(1)` when `torch` is installed, configurable `--suite-timeout`). Skips recursive self-invocation unless `--include-self-test` is passed. Any traceback excerpt stored in `wave0_integration_report.json` is sanitized of host paths, usernames, emails, and credentials, and the serialized JSON report passes self-hygiene checks before write.
6. **Dot #58 / Wave-0 Readiness Diagnostics (`(f)`)**: Records open Wave-0 items honestly (additive `Stage22_CFO_Unwrap.lean`, `R2_GATE_TICKET.json` codec order and null `A-S2` thresholds, `A-S2` `T1&T2` dual-flip coverage, legacy Phase-1 `A-S1` false-green status, `BASELINE_MANIFEST.json` drift vs post-`1155372a` `stage22_host_1a/SHA256SUMS`, and `cross_paper_audit.json` badge vs `PENDING` endpoints).

## Usage

```text
python -B research/stage22_integration_audit/run_all_wave0_and_dot58_checks.py
python -B research/stage22_integration_audit/run_all_wave0_and_dot58_checks.py --skip-tests --no-write
python -B research/stage22_integration_audit/run_all_wave0_and_dot58_checks.py --sha-mode strict-raw
python -B -m unittest -v research.stage22_integration_audit.tests.test_integration_audit
```

## Note on `wave0_integration_report.json`

The committed `wave0_integration_report.json` captures the audited snapshot at the time `SHA256SUMS` was generated (including per-suite CPU `duration_seconds` and honest `FAIL`/`TIMEOUT`/`PASS` outcomes from the repository baseline — never suppressed or greenwashed). Re-running the verifier with default `--output` updates `duration_seconds` and requires regenerating `SHA256SUMS`. Use `--output <tmp_path>` or `--no-write` for non-mutating checks.

## Guardrails

Never invokes `lean`, `lake`, `elan`, Colab, GPU, or network APIs, and never opens any `blind64` file.
