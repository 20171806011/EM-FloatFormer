# Stage 22 V2 Reproducibility Master Dossier & Evidence Ledger (`research/stage22_repro_manifest`)

Self-contained zero-GPU, zero-network, zero-Lean package providing the NeurIPS/ICLR Reproducibility Master Dossier and Stage 22 V2 draft evidence ledger generator. Strictly read-only outside `research/stage22_repro_manifest/`; never modifies frozen `research/stage22_evidence/`, historical Stage 8-21 archives, `scripts/ci/*`, `Stage22_CFO_NonDeg.lean`, frozen manuscripts, or sealed `blind64`.

## Contents

- [`__init__.py`](__init__.py): Locked governance constants (`EMFF-S22-REPRO-MANIFEST-V2-DRAFT`), allowed status taxonomy, and Wave-0 / Dot #58 / Q-series module specs.
- [`build_repro_manifest.py`](build_repro_manifest.py): Deterministic read-only repository auditor and generator that:
  - Inventories every verified archived Stage 22 Phase-1 JSON receipt across `stage22_{host_1a,host_1a_compact,phys_1b,bcont_1c}/results/`.
  - Inventories the sanitized live `c63` negative-control archive (`c63_a_s1`, `c63_a_d0r`, summary) and `c63` forensics report, documenting `c63_a_s1` false-green `"PASS"` -> `"FORMAT_INIT_ONLY"` + `"VACUOUS_SIGNAL_BLIND"` and the Dot #58 #1 caveat on `CLEAN B|gold_A = 32/32`.
  - Inventories all merged Wave-0 (`W01`-`W10`) and Q-series (`Q12`, `Q14`-`Q21`, `Q25`, `Q27`, `Q29`, `Q30`) modules with static unittest counts and `SHA256SUMS` coverage (noting additive `W04` files beside frozen `research/stage22_phys_1b/SHA256SUMS`).
  - Cross-verifies `blind64 = SEALED_UNTOUCHED` across 7 independent artifacts without opening `blind64` payloads.
  - Carries forward all `108` records from frozen `research/stage22_evidence/evidence.jsonl` verbatim (re-tagging unexecuted V1 `PENDING` rows to `PENDING_WAVE_B`) and emits unexecuted Wave-B / Cloud-CI entries strictly tagged `PENDING_WAVE_B` or `PENDING_CLOUD_CI` with `value: null`, `numerator: null`, `source_artifact: null`, `source_sha256: null`, and `ci_url: null`.
  - Maps the dossier point-by-point to all 16 official NeurIPS Paper Checklist items and ICLR reproducibility requirements.
- [`evidence_v2_draft.jsonl`](evidence_v2_draft.jsonl): Deterministically generated pure-LF, finite JSONL evidence ledger draft (zero fabricated outcomes).
- [`REPRODUCIBILITY_CHECKLIST.md`](REPRODUCIBILITY_CHECKLIST.md): NeurIPS/ICLR Reproducibility Master Dossier & Checklist generated from live read-only repository state.
- [`tests/test_repro_manifest.py`](tests/test_repro_manifest.py): Fast single-thread unittest suite verifying zero fabricated numbers, finite JSONL, `blind64` seal enforcement, zero raw drive-letter, user-directory, email, or OS-username leaks, pure LF without BOM, deterministic rebuild, and complete POSIX-sorted `SHA256SUMS` coverage.
- [`SHA256SUMS`](SHA256SUMS): POSIX-sorted pure-LF SHA-256 manifest covering every file in `research/stage22_repro_manifest/` (excluding `SHA256SUMS`).

## Quick Verification

```bash
python -B research/stage22_repro_manifest/build_repro_manifest.py --write-sha256sums
python -B research/stage22_repro_manifest/build_repro_manifest.py --check
python -B -m unittest -v research.stage22_repro_manifest.tests.test_repro_manifest
```
