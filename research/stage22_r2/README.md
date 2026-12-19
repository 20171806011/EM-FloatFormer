# Stage 22 Round-2 Contract & Diagnostic Suite (`research/stage22_r2`)

Deterministic pre-registration contract, 4-way causal KV-fork diagnostic replay,
unified same-card host runner, and seal-first frozen strong-host `1B-T` evaluator
implementing the Cloud Dot2API #57 Round-2 engineering requirements.

## Files

- [`__init__.py`](__init__.py): Round-2 locked constants and policy identifiers (`EMFF-S22-R2-CONTRACT-v1`).
- [`codec_utils.py`](codec_utils.py): Shared codec context (`table_352`, `space_alpha_bijective_63`, `dense_offset_digit_131`), fail-closed canonical `B-Struct` table parser, checkpoint loader, and finite pure-LF JSON writer.
- [`build_gate_ticket.py`](build_gate_ticket.py) / [`R2_GATE_TICKET.json`](R2_GATE_TICKET.json): Deterministic machine-locked pre-registration ticket separating existing repo-locked constants from newly pre-registered Round-2 policy rules (with `dev_gate64_pass_rule.exported_thresholds: null` and `must_be_signed_before_blind: true`, and `blind64_status: "HOLD_BLIND_SEALED_UNTOUCHED"`).
- [`d0r_4way_diag.py`](d0r_4way_diag.py): Exact 4-way paired pure-causal KV-fork replay (`all_free`, `clamp_a_only`, `free_a_clamp_b`, `clamp_a_and_b`) on `a_d0r_fit` `B2-comp`, legal wrong-`a` suffix-recomputed counterfactuals, exact FP64 NLL legal-set decomposition (`|nll_total - (nll_illegal_mass + nll_within_legal)| < 1e-4`), and R&D-only `rescue_fraction_clamp_a` triage.
- [`r2_host_runner.py`](r2_host_runner.py): Unified same-card runner (`smoke`, `run_a_s1`, `run_a_d0r`, `run_a_s2`, `eval_public`) across `table_352`, `space_alpha_bijective_63`, and `dense_offset_digit_131`, supporting `256`/`512` steps, clean `256 -> 512` `A-D0R` continuation with restored optimizer/LR/step/RNG and explicit provenance, and fail-closed `A-D0R` isolation on `A-S2`.
- [`eval_1bt_strong_host_r2.py`](eval_1bt_strong_host_r2.py): Seal-first frozen strong-host `1B-T` evaluator keeping `canonical_table_sha256` strictly separate from `compact_prompt_sha256`, certifying roundtrip equivalence, source-label-swap input invariance, and tamper rejection, and computing exact 2x2 McNemar, deterministic paired root bootstrap (`10,000` resamples), Holm-Bonferroni across `(g=4, 0 dB)` and `(g=4, 5 dB)`, clean non-inferiority at `(g=0, 10 dB)`, root-level paired DiD, oracle table recovery, and `POWER_68`/`NULL_68` twin cache identity.
- [`tests/test_stage22_r2.py`](tests/test_stage22_r2.py): CPU unit & `--mock` E2E verification suite.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF integrity manifest.

## Quick Verification Commands

```bash
python -B research/stage22_r2/build_gate_ticket.py --check
python -B -m unittest -v research.stage22_host_1a.tests.test_stage22_host_1a research.stage22_r2.tests.test_stage22_r2
python -B scripts/ci/verify_manifests_and_hygiene.py
```
