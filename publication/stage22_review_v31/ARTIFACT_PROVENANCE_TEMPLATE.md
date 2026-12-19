# Artifact Provenance Template (Out-of-Band Submission Supplement)

> **Purpose:** Move all internal engineering provenance, compute-unit accounting, commit hashes, orchestration traces, and uncertified static Lean inventories **out of submission PDFs** into this separate, versioned artifact provenance file. Double-blind and venue-ready manuscripts (`.tex` / `.pdf`) must pass `check_cross_paper_consistency_v31.py --strict-submission` with zero `D10` internal-token leaks.

---

## 1. Release & Manuscript Metadata

| Field | Value (Replace Before Archival) |
| :--- | :--- |
| Manuscript ID | `<paper_a_formal \| companion_frozen_note \| paper_b_real_rf \| main_ml_paper>` |
| Target Venue / Track | `<ITP / CPP / IEEE TIT \| TMLR / Workshop \| IEEE TSP / NeurIPS D&B / TCCN \| NeurIPS / ICLR / TMLR>` |
| Artifact Bundle Version | `<vX.Y.Z>` |
| Public Archive DOI / URL | `<PENDING_DEPOSIT_OR_DOI>` |
| License | `<CC-BY-4.0 / Apache-2.0 / MIT>` |
| Anonymized Submission Check | `<PASS \| FAIL>` (`D10` zero internal codenames, host paths, emails, SHAs, CU balances) |

---

## 2. Compute & Runtime Environment Provenance *(Excluded from Main PDF)*

| Field | Recorded Value |
| :--- | :--- |
| Hardware SKU & VRAM | `<e.g., 1x NVIDIA L4 22.034 GiB, SM 8.9>` |
| Software Stack | `<torch / cuda / transformers / fla / causal-conv1d versions>` |
| Locked `backend_tuple` | `<precision, attention_backend, conv_backend, batch_size, kv_cache_mode>` |
| TF32 Setting | `False` |
| Compute-Unit Ledger (Internal Only) | `<start_balance -> end_balance = spent_units; rate_per_hr; active_assignments_after_stop=0>` |
| Wall-Clock Breakdown | `<train_s / val_s / prefill_s / decode_s / checksum_s>` |
| Peak GPU Memory | `<GiB>` |

---

## 3. Formal Verification & Cloud-CI Provenance (`ci_status` Enum Registry)

> **Policy:** Only modules with `ci_status` in `{VERIFIED_IN_CLOUD_CI, CLOUD_CI_UNWRAP_GREEN}` and a verified green GitHub Actions URL count toward the headline verified theorem total (`177`, bumping to `185` **strictly after** `Stage22_CFO_Unwrap.lean` records a green CI URL). `STATIC_ONLY_NEEDS_CI_CHECK`, `CI_RUN_RECORDED_NO_INREPO_CERT`, and `ARCHIVED_STANDALONE_LEAN_PACKAGE` items remain strictly segregated in this appendix.

| Module Path | `ci_status` Enum | Lean Version & Mathlib Pin | Public Theorems | Cloud-CI Run URL | `-DwarningAsError` | Axioms Audited |
| :--- | :--- | :--- | ---: | :--- | :---: | :--- |
| `<path/to/Module.lean>` | `<VERIFIED_IN_CLOUD_CI>` | `4.36.0` / `<mathlib_pin>` | `<N>` | `<https://github.com/ORG/REPO/actions/runs/RUN_ID>` | `true` | `{propext, Classical.choice, Quot.sound}` |
| `research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean` | `<STATIC_ONLY_NEEDS_CI_CHECK \| CLOUD_CI_UNWRAP_GREEN>` | `4.36.0` / `<mathlib_pin>` | `8` | `<REQUIRED_FOR_185_UNLOCK>` | `<true>` | `<PENDING_GREEN_CI>` |

### Static-Only & Archived Lean Inventory *(Never Cited as Headline Verified Theorems)*

- Raw `.lean` file count, deduplicated unique file count, physical/code LOC, `private` helper counts, and `ARCHIVED_STANDALONE_LEAN_PACKAGE` modules are recorded exclusively here with SHA-256 digests and MUST NOT appear in submission titles or abstracts.

---

## 4. Dataset Split Registry & Seal Integrity

| Split ID | Lifecycle Status | Sample Count ($n$) | Disjointness Verified | Notes |
| :--- | :--- | ---: | :---: | :--- |
| `<stage22_dev_gate64>` | `<DEV_OPEN>` | `64` | `<YES/NO>` | Public development gate |
| `<stage22_1bt_pub128>` | `<PUBLIC_CONFIRMATORY>` | `128` | `<YES/NO>` | Shared `base_split`, `ctrl_n=128` |
| `<stage22_r2_atomic_confirm128>` | `<PUBLIC_CONFIRMATORY>` | `128` | `<YES/NO>` | `K=16` split-locked `net=0` + `mod 2` shuffle |
| `<stage22_atomic_confirm32>` | `SPENT` | `32` | `YES` | Permanently non-reusable for new confirmatory claims |
| `<stage22_blind64>` | `SEALED_UNTOUCHED` | `64` | `YES` | One-shot V1 escrow; do not mutate |
| `<stage22_blind128_v2>` | `<NOT_MINTED \| SEALED_UNTOUCHED>` | `128` | `<YES/NO>` | Required disjoint split if V2 codec/prompt supersedes V1 |

---

## 5. Archived Source Receipts & SHA-256 Manifest *(Internal Audit Only)*

| Artifact Relative Path | LF SHA-256 (Full 64 Hex) | Claim ID(s) | Status (`OBSERVED` / `DERIVED` / `PENDING`) |
| :--- | :--- | :--- | :--- |
| `<relative/path/to/receipt.json>` | `<64-char-hex>` | `<CLAIM_ID>` | `<STATUS>` |

---

## 6. Internal Review & Orchestration Log *(Stripped from Submission PDFs)*

- Internal working-branch identifiers, automated review tags, agent/fleet codenames, and API review packet IDs belong exclusively in this out-of-band file.
- External commit identifiers (if needed for archival reproducibility) should be replaced in submission PDFs by permanent DOIs, Zenodo concept/version records, or tagged GitHub release URLs.

---

## 7. Pre-Submission `v3.1` Gate Checklist

- [ ] `python -B publication/stage22_review_v31/check_cross_paper_consistency_v31.py --strict-submission` exits `0`.
- [ ] Zero `PENDING` claims in `evidence.jsonl` and `CLAIM_LEDGER.md` (no revoked `CAMERA_READY_PASS` badge).
- [ ] Lean theorem headline count matches Cloud-CI enum (`177`, or `185` only with verified green Cloud-CI URL).
- [ ] `D9` passed: zero banned overclaims (`3.712x`, `Proto-Grokking`, `7x PHASE`, `16.3x`, unclustered/query-level p-values).
- [ ] `D10` passed: zero `Fleet-*`, `Dot2API`, `colab`, `CU`, raw commit SHAs, host paths, usernames, or emails in `.tex` manuscripts.
- [ ] `D11` passed: `max_ext_ref_year >= 2022` and `>= 65%` external citations in every submission manuscript.
- [ ] `D12` passed: zero overlap across the 4 portfolio manuscripts and 5 prior Zenodo preprints; Row-0 `solve_sealed_table_rule_host` present in all Main ML empirical tables.
