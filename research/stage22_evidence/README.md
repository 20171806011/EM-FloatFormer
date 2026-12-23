# Stage 22 Evidence Ledger & Audit Package (`research/stage22_evidence/`)

Fleet-E canonical numerical source of truth, baseline lock, split taxonomy, static formal theorem map, and claim-downgrade audit anchored at Wave-4 Live L4 archival commit `d0978363` (Stage 22 Lean Cloud CI Run `50314913121` commit `ea054e42`; historical Stages 9A & 15–21O anchor `dad4d52c`).

## Files
- [`__init__.py`](__init__.py) — Package constants (`BASE_COMMIT`, `LEAN_STAGE22_COMMIT`, `HISTORICAL_ANCHOR_COMMIT`, `FROZEN_HOST_REPO`, `FROZEN_HOST_REV`, schema keys, `VALID_STATUSES`, `STAGE22_PHASE1_OBSERVED_CLAIM_IDS`, and `STAGE22_PENDING_CLAIM_IDS`).
- [`build_evidence_ledger.py`](build_evidence_ledger.py) — Zero-dependency deterministic generator reading archived Stages 9A & 15–21O JSONs plus Stage 22 Phase-1 live Colab L4 BF16 receipts (`stage22_{host_1a,phys_1b,bcont_1c}/results/colab_bf16/`) and statically scanning all `29` raw (`28` unique) `.lean` files (never invoking `lean`, `lake`, or `elan`).
- [`evidence.jsonl`](evidence.jsonl) — Single canonical JSONL table (`108` records: `91 OBSERVED` [81 historical + 10 Stage 22 Phase-1 live L4 BF16], `6 DERIVED`, `3 FORMALLY_PROVED`, `1 CI_RUN_RECORDED_NO_INREPO_CERT`, `7 PENDING` Round-2/sealed endpoints).
- [`BASELINE_MANIFEST.json`](BASELINE_MANIFEST.json) — Frozen host `Qwen/Qwen3.5-4B@851bf6e8`, archived package SHA-256 roots, SDR archive corpus lock (`4,019,724,575 B`), Stage 22 Phase-1 live L4 receipt SHA-256 locks (`blind64 = SEALED_UNTOUCHED`, `22.12 CU`, `0.00/hr`), and Cloud CI run ledger (`50314913121`, `50266044723`, `50237236911`, `47431585826`, `46439135970`, plus hygiene runs and recorded-no-inrepo-cert runs).
- [`SPLIT_REGISTRY.json`](SPLIT_REGISTRY.json) — Complete Stage 15–22 split lifecycle registry (retirements, regression-only stress sets, frozen historical splits, Stage 22 Phase-1 evaluated splits, and untouched Stage 22 Round-2 / sealed `blind64` splits).
- [`FORMAL_THEOREM_MAP.json`](FORMAL_THEOREM_MAP.json) — Unified 2×2 visibility × keyword & byte-deduplicated static scan of all `29` raw (`28` unique) `.lean` files (`29,991` raw / `29,647` unique physical LOC; `25,872` raw / `25,590` unique comment-stripped code LOC; `519` raw / `495` unique public declarations = `509` raw / `485` unique public `theorem` + `10` public `lemma`; `383` private helpers = `8` private `theorem` + `375` private `lemma`; `902` raw / `878` unique total; `0` banned tokens; `11` files / `177` public theorems `VERIFIED_IN_CLOUD_CI`, `12` files / `191` public declarations `CI_RUN_RECORDED_NO_INREPO_CERT`, `6` raw / `5` unique files `ARCHIVED_STANDALONE_LEAN_PACKAGE`).
- [`CLAIM_LEDGER.md`](CLAIM_LEDGER.md) — Enforced Astra 6.3 Section 2.3 mandatory claim downgrades (`D1–D9`), exact arithmetic reconciliation table, `R2-M08` read-only historical reconciliation note, Stage 22 Phase-1 live L4 table, and Round-2 `PENDING` governance table.
- [`tests/test_stage22_evidence.py`](tests/test_stage22_evidence.py) — Deterministic regeneration, SHA-256 integrity, Phase-1 live L4 verification, Round-2 pending-slot isolation, unified Lean 2×2 + CI provenance, hygiene, and `SHA256SUMS` verification suite.
- [`SHA256SUMS`](SHA256SUMS) — Pure-LF, POSIX-sorted cryptographic digest manifest covering every file in `research/stage22_evidence/`.

## Reproduction & Verification
```bash
python -B research/stage22_evidence/build_evidence_ledger.py --sync-paper --write-sha256sums
python -B research/stage22_evidence/build_evidence_ledger.py --check
python -B -m unittest -v research.stage22_evidence.tests.test_stage22_evidence
python -B scripts/ci/verify_manifests_and_hygiene.py
```
