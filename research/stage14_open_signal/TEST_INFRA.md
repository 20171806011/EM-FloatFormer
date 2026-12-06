# E2E Test Infra: EM-FloatFormer Stages 14B-16 (Open-Signal Physical Understanding)

## Test Philosophy

The Stage 14B-16 E2E test suite under `e2e_tests/` is an independent, requirement-driven, opaque-box verification harness grounded in `ORIGINAL_REQUEST.md`, `PROJECT.md`, `SCOPE.md`, and the locked Astra Q1-Q7 architectural decisions.

1. **Opaque-Box Contract Verification**: Tests exercise public module contracts (`iq_frontend`, `gated_lora`, `analytic_sim`, `public_datasets`, `colab_utils`, and `gate_auditor_e2e`) plus progressive milestone contracts (`MilestoneResolver`) without reaching into private helper internals or duplicating unit tests in [tests/test_stage14a.py](tests/test_stage14a.py) or [tests/test_m1_datasets_and_utils.py](tests/test_m1_datasets_and_utils.py).
2. **Offline Deterministic CPU Execution**: All tests run locally on Windows CPU (`KMP_DUPLICATE_LIB_OK=TRUE`, `numpy` imported before `torch`) with zero `transformers`/`accelerate` imports, zero network downloads, and zero Colab GPU sessions. Paired model tests instantiate `TinyHybridQwen35(hidden_size=320)` (`>= MIN_ISOMETRIC_HIDDEN_SIZE = 307`) with `ReversibleIQFrontend(hidden_size=320)` and non-zero `lora_B` weights so gate bypass or isolation leaks fail loudly.
3. **Strict `MilestoneResolver` Skip-vs-Fail Semantics**: Upcoming modules (`stage14b_align`, `stage15_train`, `stage15_eval`, `stage16_eval`, `plotting`) skip cleanly via `pytest.skip` while absent on disk, and fail loudly with `AssertionError` if present on disk yet broken or missing contract symbols. Existing [colab_utils.py](colab_utils.py) contracts are verified via both `require_module` and `require_symbol`/`require_symbols`.
4. **Anti-Cheating, Hardened Gate Auditing & Hygiene Enforcement**: Negative hygiene payloads (synthetic drive paths, emails, credentials, non-finite JSON) are constructed dynamically in memory at runtime. Zero literal paths, usernames, emails, or broken relative Markdown links exist anywhere in `research/stage14_open_signal/`. All gate evaluators reject missing required metrics (no `-1.0` defaults), non-finite strings (`"nan"`, `"inf"`), string-encoded booleans, non-Mapping arm/source entries, contradictory 4-cell tables, suboptimal arm selection, and raw-vs-summary discrepancies.

---

## Feature Inventory & Locked Astra Q1-Q7 Contracts

Every feature from `PROJECT.md` (`F0.1`-`F4.1`) and locked Astra Q1-Q7 contracts maps to the 7 E2E verification groups in `SCOPE.md` across Tiers 1-4:

| Group | `PROJECT.md` / Astra IDs | Scope & Contracts Verified | Tier 1 | Tier 2 | Tier 3 | Tier 4 |
|---|---|---|---|---|---|---|
| `F-FE` | `F1.1`, `F1.4`, `Q6` | Reversible C1+C5 I/Q frontend `[B, 92, D]`, non-vacuous `full` vs `raw_only` vs `power_only` `forward()` & BF16 `reconstruct_raw_from_embeddings`, exact `torch.equal` BF16 C5 collision gate, `OrthogonalIsometricLinear`, `TypedCSIEncoder` | 7 | 6 | `T3_01`, `T3_02`, `T3_03`, `T3_07` | `T4_01`, `T4_02`, `T4_07` |
| `F-DATA` | `F3.1`, `Q5` | 14-key allowlist `ALLOWED_IQ_META_KEYS`, 9-key `ALLOWED_CSI_META_KEYS`, 49-key `FORBIDDEN_LEAK_KEYS`, external-only cache dir, SHA-256 `assign_parent_group_split`, positive & negative `verify_zero_group_overlap`, `8192/1024/7168` multi-page earliest-page ownership & `P<=16`/`P<=32` token caps, binary/SigMF/CSI decoders | 6 | 6 | `T3_04`, `T3_07` | `T4_05` |
| `F-GATE` | `F2.1`, `F2.3`, `F2.4`, `Q1` | 4-arm causal gate (`frozen`, `token_only`, `prefix_latched`, `ungated`), bit-exact `clean_bypass` (`max_abs_diff == 0.0`), `TinyHybridQwen35` module audit, `ConversationSignalSession` cache invalidation, `B=1` EBQ multi-token/single-token continuation & root/sibling immutability | 6 | 5 | `T3_03` | `T4_01`, `T4_02`, `T4_07` |
| `F-HYG` | `F4.1` | Filtered `contracts.check_hygiene == 0`, CI `scan_file_hygiene` + valid `.md` relative links, immutable git OIDs (`stage9a` `3ea7965...`, `stage10`, `stage12_*`, `stage13_pilot`, `.github/workflows/`), legacy manifests, untracked `stage11_pilot` snapshot | 5 | 5 | `T3_06` | `T4_06` |
| `F-14B` | `F0.1`, `F0.2`, `F1.2`-`F1.5`, `Q6` | Stage 14A Step-5 telemetry (`>= 30` steps), `>= 500` pairs/family, `>= 70%` both-correct & `>= +15 pp` vs swap, post-train BF16 NRMSE `< 2%` (`>= 99%`) & `-30 dBc >= 95%`, narrowed fallback (`geometry_passed and not all_fams_ok`), structured JSON v1 schema & 7 frozen abstention reasons, strict bounds, anti-collapse & `both_correct <= marginal_acc` check | 6 | 6 | `T3_02`, `T3_08`, `T3_09` | `T4_03` |
| `F-15` | `F2.2`-`F2.7`, `Q4`, `Q6` | 4-arm x 3-seed completeness, `wilson_ci` exact endpoints, permutation-invariant `grouped_paired_bootstrap` (rejecting non-Sequence/Mapping/`set`), `paired_four_cell` (`np.bool_` + strict int counts via `_coerce_binary_vector`), `tango_paired_noninferiority_ucb` (`alpha=0.0125`), `exact_concordant_break_ucb` (`299/368/437`), confirmatory `N>=5000` retention (`<= 1 pp` Tango & bootstrap UCB, locked `alpha` & `confirmatory` non-downgrade, complete `native_ok`/`adapted_ok` paired arrays & safe `(ValueError, TypeError)` rejection), Hungarian mixture event matching (`IoU >= 0.50`, `f_tol_hz`, finite/strict-int validation), empirical winner enforcement & mandatory `frozen` EBQ baseline (`ebq_gain_over_frozen`) verification | 8 | 10 | `T3_05`, `T3_08` | `T4_04` |
| `F-16` | `F3.2`, `F3.3`, `Q2` | Locked policy enforcement, `>= 2` independent sources (`>= 20` groups, `>= 100` cases, `acquisition_groups <= scored_cases`, grouped 95% LCB `>= 70%`, `>= +15 pp` vs control), complete raw `case_ok`/`control_ok`/`group_ids` & strict binary `{0,1}` coercion via `_coerce_binary_vector`, dual-blind 2-judge isolation (`Mistral-7B-Instruct-v0.3` + `Olmo-3-7B-Instruct`, `calibration_cases >= 100`, `>= 90%` recall/agreement, `2/2` non-numeric support + deterministic numeric tie-break, 64-hex pre-unblinding SHA-256 ledger), Wilson bounds (`>= 80%` LCB95 / `<= 10%` UCB95), optional `answerable_coverage >= 0.80`, `(adverse_groups == 0) <-> (unsupported_k == 0)` consistency, unconditional `alpha_adj <= 0.05` cap & `exact_zero_adverse_binomial_ucb` on `unsupported_k == 0` / `adverse_groups == 0` with `adverse_num_groups <= min_src_groups` (`n=20 -> 13.9% > 10%`, `n=29 <= 10%`, `n=42 <= 10%` at `alpha=0.0125`) | 6 | 8 | `T3_08` | `T4_05` |

### Locked Astra Q1-Q7 Decision Summary

- **Q1 (EBQ Hybrid Cache Fork)**: `model.model.language_model` + `model.lm_head` (`model(...)` parity oracle), unpadded `B=1`, `cache=` (omitting `cache_position`), 2-D `int64` `position_ids`, independent `DynamicCache` Full-Attn KV + DeltaNet `conv_states`/`recurrent_states` cloning with zero root/sibling mutation.
- **Q2 (Stage 16 Dual-Blind & Zero-Adverse Guard)**: Serial local `mistralai/Mistral-7B-Instruct-v0.3` and `allenai/Olmo-3-7B-Instruct`, `>= 100` calibration cases (`>= 90%` atomic-claim recall & unsupported agreement), `2/2` non-numeric support + deterministic numeric tie-break, pre-unblinding SHA-256 ledger, and exact zero-adverse binomial guard `1 - alpha^(1/n_groups) <= 0.10`.
- **Q3 (Teacher-KL & `token_only`)**: Clean text only to bypassed native teacher (`clean_bypass=True`), equal-weight mean CE + T=1.0 FP32 chunked KL aligned by answer ordinal (`token_only` matches `prefix_latched` 25% attachment + KL anchors; `ungated` uses 25% clean-text CE replay).
- **Q4 (Retention Sizing)**: `N = 5,000` unique problems/benchmark x 2 contexts (`alpha=0.0125` 4-endpoint adjustment), `tango_paired_noninferiority_ucb` + stratified paired group-bootstrap (`max(UCB) <= 1 pp`), and conservative all-concordant break guard `1 - alpha^(1/N)` (`299/368/437`).
- **Q5 (Multi-Page & CSI)**: Contiguous `[B, 92P, D]`, `8192/1024/7168` overlap/hop, emit subsequent page only when adding `>= 1` new valid sample, earliest-page sample ownership, `P<=16` (`<= 2,048` tok) / `P<=32` (`<= 4,096` tok), preserved parent `total_pages`/`is_last_page`, plus separate `16,384`-token CSI phase (`reconstruct_csi_from_embeddings`).
- **Q6 (Structured Schema & Tolerances)**: Strict one-decode no-repair JSON v1 (`v=1, items, evidence, explanation`), 7 frozen abstention reasons (`FROZEN_ABSTENTION_REASONS`), Hungarian 1-to-1 mixture matching (`IoU >= 0.50`, `f_tol_hz`), and exact `torch.equal` on final BF16 model-visible inputs for power-only C5 collisions.
- **Q7 (Kernels & Sequence Policy)**: Patched PyTorch Step 5 reference baseline before any isolated `causal-conv1d`/`flash-linear-attention` trial (gated on Gate C `528/528`, `max_abs_diff=0.0`, Gate D, Q1 fork, finite determinism); single-conversation sequences (`use_cache=False`, `<= 1,024` tok cap, zero cross-conversation packing).

---

## Test Architecture

### Directory Layout

- [TEST_INFRA.md](TEST_INFRA.md) — this test infrastructure specification
- [TEST_READY.md](TEST_READY.md) — verified execution report, runner commands, and feature checklist
- [e2e_tests/__init__.py](e2e_tests/__init__.py) — E2E package marker
- [e2e_tests/conftest.py](e2e_tests/conftest.py) — offline Windows CPU environment guard (`KMP_DUPLICATE_LIB_OK=TRUE`, `numpy` before `torch`), `MilestoneResolver`, and deterministic CPU fixtures (`frontend_320`, `tiny_hybrid_pair_320`)
- [e2e_tests/gate_auditor_e2e.py](e2e_tests/gate_auditor_e2e.py) — independent statistical bounds (`wilson_ci`, `grouped_paired_bootstrap`, `paired_four_cell`, `tango_paired_noninferiority_ucb`, `exact_concordant_break_ucb`, `exact_zero_adverse_binomial_ucb`), strict validators (`validate_stage16_dual_blind_ledger`, `validate_structured_json_v1`, `match_mixture_events_hungarian`), Go/No-Go gate evaluators (`evaluate_stage14b_gates`, `evaluate_stage15_gates`, `evaluate_stage16_gates`), and repository hygiene/OID auditor (`audit_repo_hygiene_and_immutability`)
- [e2e_tests/test_e2e_stage14_16_contracts.py](e2e_tests/test_e2e_stage14_16_contracts.py) — Tier 1-4 opaque-box test suite

### Implemented Target Modules Verified

- [iq_frontend.py](iq_frontend.py) — C1/C5 reversible complex I/Q and typed CSI frontend
- [gated_lora.py](gated_lora.py) — 4-arm causal prefix-latched gated LoRA & `TinyHybridQwen35`
- [analytic_sim.py](analytic_sim.py) — physical counterfactuals, `-30 dBc` weak recovery, C5 phase collisions, stress suite
- [public_datasets.py](public_datasets.py) — allowlist sanitization, parent-group splitting, decoders, `8192/1024/7168` multi-page coverage, external cache guard
- [colab_utils.py](colab_utils.py) — resilient BF16 Colab provisioning and zero-billing guard
- [README.md](README.md) — Stage 14A documentation

### Runner Command

```powershell
$env:KMP_DUPLICATE_LIB_OK="TRUE"
python -m pytest research/stage14_open_signal/e2e_tests -v
```

---

## Real-World Application Scenarios (Tier 4)

Tier 4 executes end-to-end dry-runs combining frontend encoding, hybrid backbone gating, statistical gate auditing, and repository purity checks:

1. **`test_t4_01_e2e_evidence_swap_sensitivity_and_clean_bypass_on_hybrid_model`**: Verifies clean-text bit-exact native bypass (`max_abs_diff == 0.0`) alongside active-path evidence-swap sensitivity (`sig_pos` vs `sig_neg`) on `TinyHybridQwen35(hidden_size=320)` + `ReversibleIQFrontend(hidden_size=320)` with pre-signal prefix invariance.
2. **`test_t4_02_e2e_ebq_cache_cloning_and_multi_turn_question_after_signal`**: Simulates Encode-Before-Question (`EBQ`): encodes I/Q into hybrid KV + DeltaNet `past_key_values`, clones the cache independently for two unseen post-signal questions without cross-clone mutation, and verifies counterfactual waveform changes alter answer logits.
3. **`test_t4_03_e2e_stage14b_pass_fallback_and_anti_cheat_audit`**: Audits full Stage 14B pass, geometry-pass/frozen-fail fallback eligibility, and trivial always-flip 50% binary collapse rejection.
4. **`test_t4_04_e2e_stage15_4arm_3seed_empirical_selection_and_cheating_traps`**: Audits 4-arm x 3-seed empirical arm selection (`prefix_latched` vs `ungated`), catches biased arm selection, and rejects suppressed failed gates.
5. **`test_t4_05_e2e_stage16_locked_field_and_dual_blind_adjudication`**: Audits multi-group real field sources cross-checked via `grouped_paired_bootstrap`, case-study isolation (`madrid_adsb`), and dual-blind 2-judge identity masking & disagreement resolution.
6. **`test_t4_06_e2e_repo_hygiene_markdown_links_and_immutability_gate`**: Verifies `HYGIENE_HITS == 0`, valid `.md` relative links, legacy SHA manifests, pinned git tree OIDs, and zero mutation of untracked `research/stage11_pilot/`.
7. **`test_t4_07_q1_ebq_b1_multitoken_singletoken_continuation_and_root_immutability`**: Verifies Astra Q1 `B=1` EBQ cache cloning across multi-token and single-token continuations, zero root/sibling cache mutation, and bit-exact parity with fresh identical-chunking prefills.

---

## Coverage Thresholds

- **Tier 1 (Feature Contracts)**: `>= 5` tests per feature across all 7 groups (`>= 35` tests required; `44` implemented).
- **Tier 2 (Boundary & Negative Error Cases)**: `>= 5` tests per feature across all 7 groups (`>= 35` tests required; `46` implemented).
- **Tier 3 (Cross-Feature Pairwise Interactions + Progressive Milestones)**: `>= 7` pairwise tests + `6` progressive `MilestoneResolver` module checks + `colab_utils` symbol contract verification (`9` functions / `14` collected items).
- **Tier 4 (Real-World E2E Scenarios)**: `7` full-pipeline, Q1 EBQ, & anti-cheating gate audit scenarios (`7` implemented).
- **Hygiene & Regression**: `contracts.check_hygiene == 0`, `ci_hyg.scan_file_hygiene` passes on all files, and unit suites under [tests/test_stage14a.py](tests/test_stage14a.py) + [tests/test_m1_datasets_and_utils.py](tests/test_m1_datasets_and_utils.py) pass 100%.
