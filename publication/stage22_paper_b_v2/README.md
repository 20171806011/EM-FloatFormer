# Paper B v2: Real-RF Holonomy Audit, `PB-v2` Replay Design & Pre-Registered `LV5-ANG-v1` Protocol

> **Strict Provenance, Scope & Zero-Overlap Notice**
> - **Domain 1 (Archive Audit):** `HISTORICAL_OFFLINE_ARCHIVE` | `EVAL_MODE = ARCHIVE_REPLAY` | `IS_BLIND = false` | `FRESH_SHIELDED_OTA_8_4_8_PENDING`
> - **`PB-v2` Replay:** `DESIGN_FROZEN_PENDING_DATA_HOST_REPLAY` (zero mutations to frozen Stage 21 archives)
> - **`LV5-ANG-v1` Single-Coax Protocol:** `PRE_REGISTERED_NOT_YET_COLLECTED` (`CONTROLLED_CABLED_RF`; pending hardware authorization, bench calibration, and physical capture evidence)
> - **Energy & Scope Locks:** `ZERO_FABRICATED_JOULES = true` · Zero LLM tables · Zero Paper A formal-proof overlap · Zero internal codenames, commit SHAs, compute balances, or host paths

Standalone, publication-grade revision package targeting *IEEE Transactions on Signal Processing* (with executed `LV5-ANG-v1` coax evidence) or *NeurIPS Datasets & Benchmarks* / *IEEE TCCN* (archive-audit edition). Frozen `publication/stage22_paper_b_hardware/` is left untouched.

## Package Inventory

| File | Description |
| :--- | :--- |
| [`PAPER_B_V2_MANUSCRIPT.md`](PAPER_B_V2_MANUSCRIPT.md) | Complete Paper B v2 manuscript with upfront six-point disclosure ledger, `PB-v2` design, and pre-registered `LV5-ANG-v1` protocol. |
| [`PAPER_B_V2_MANUSCRIPT.tex`](PAPER_B_V2_MANUSCRIPT.tex) | Compilable IEEEtran LaTeX companion linked to [`references.bib`](references.bib) (`49` verified entries; `17` from `2022–2026`). |
| [`references.bib`](references.bib) | Curated real BibTeX bibliography covering Bargmann (1964), Kay (1989), Moose (1994), Fitz (1994), classical/modern calibration, and modern RF ML/SDR benchmarks. |
| [`pb_v2_protocol.py`](pb_v2_protocol.py) | Pure-CPU DSP, calibration, nested 5-fold Pareto `VoI`, phase-pure Pluto Level-2 check, and `3blk-QPSK` waveform primitives. |
| [`verify_and_build_ledger.py`](verify_and_build_ledger.py) | Reproducible ledger builder reading only archived Stage 9A / Stage 21-O real-hardware JSONs and verifying algebraic certificates. |
| [`paper_b_v2_ledger.json`](paper_b_v2_ledger.json) | Pure-LF, strictly finite JSON ledger covering all archive disclosures, `0/64` real Gram non-PSD proof, `PB-v2` spec, and `LV5-ANG-v1` spec. |
| [`generate_paper_b_v2_figures.py`](generate_paper_b_v2_figures.py) | Headless `matplotlib` generator emitting 3 vector `.svg` + 300-DPI `.png` figures under `figures/`. |
| [`check_paper_b_v2.py`](check_paper_b_v2.py) | Comprehensive self-audit script checking hygiene, zero leaks, zero overlap, finite JSON, BibTeX completeness & citation coverage, disclosures, links, and `SHA256SUMS`. |
| [`tests/test_paper_b_v2.py`](tests/test_paper_b_v2.py) | Fast pure-CPU unit test suite validating DSP estimators, adaptive calibration, Pareto `VoI`, Pluto `Im(dc0)==0` fix, `3blk-QPSK` algebra, and `check_paper_b_v2.py`. |
| [`SHA256SUMS`](SHA256SUMS) | POSIX-sorted pure-LF SHA-256 manifest covering every file in this package (excluding `SHA256SUMS`). |

## Reproduction & Verification

Run from the repository root (zero 4 GB SDR cache and zero GPU compute required):

```bash
python -B publication/stage22_paper_b_v2/verify_and_build_ledger.py --check
python -B publication/stage22_paper_b_v2/generate_paper_b_v2_figures.py
python -B publication/stage22_paper_b_v2/check_paper_b_v2.py
python -B -m unittest -v publication.stage22_paper_b_v2.tests.test_paper_b_v2
```
