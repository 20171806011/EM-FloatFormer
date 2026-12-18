# Stage 22 Evidence Ledger & Audit Package (`research/stage22_evidence/`)

Fleet-E canonical numerical source of truth, baseline lock, split taxonomy, static formal theorem map, and claim-downgrade audit anchored at commit `dad4d52c`.

## Files
- [`__init__.py`](__init__.py) — Package constants (`BASE_COMMIT`, `FROZEN_HOST_REPO`, `FROZEN_HOST_REV`, schema keys, Stage 22 `PENDING` IDs).
- [`build_evidence_ledger.py`](build_evidence_ledger.py) — Zero-dependency deterministic generator reading archived Stages 9A & 15–21O JSONs and statically scanning all `.lean` files (never invoking `lean`, `lake`, or `elan`).
- [`evidence.jsonl`](evidence.jsonl) — Single canonical JSONL table (`100` records: `81 OBSERVED`, `6 DERIVED`, `3 FORMALLY_PROVED`, `10 PENDING`).
- [`BASELINE_MANIFEST.json`](BASELINE_MANIFEST.json) — Frozen host `Qwen/Qwen3.5-4B@851bf6e8`, archived package SHA-256 roots, SDR archive corpus lock, and verified Cloud CI run ledger (`50266044723`, `50237236911`, `50232253697`, `50232398323`, `50158766356`, plus earlier Lean CI runs).
- [`SPLIT_REGISTRY.json`](SPLIT_REGISTRY.json) — Complete Stage 15–22 split lifecycle registry (retirements, regression-only stress sets, frozen historical splits, and fresh Stage 22 splits).
- [`FORMAL_THEOREM_MAP.json`](FORMAL_THEOREM_MAP.json) — Static scan of all `28` repository `.lean` files separating LOC (`28,505`), helper `lemma` count (`328`), and headline `theorem` count (`512`), mapped to Cloud CI workflows and run IDs.
- [`CLAIM_LEDGER.md`](CLAIM_LEDGER.md) — Enforced Astra 6.3 Section 2.3 mandatory claim downgrades and full arithmetic reconciliation table.
- [`tests/test_stage22_evidence.py`](tests/test_stage22_evidence.py) — Deterministic regeneration, SHA-256 integrity, pending-slot isolation, hygiene, and `SHA256SUMS` verification suite.
- [`SHA256SUMS`](SHA256SUMS) — Cryptographic digest manifest covering every file in `research/stage22_evidence/`.

## Reproduction & Verification
```bash
python -B research/stage22_evidence/build_evidence_ledger.py --write-sha256sums
python -B -m unittest -v research.stage22_evidence.tests.test_stage22_evidence
python -B scripts/ci/verify_manifests_and_hygiene.py
```
