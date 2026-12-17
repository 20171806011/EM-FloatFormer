# EM-FloatFormer V44–V50 waveform-source and data release

This directory contains waveform sources and aggregate reports. It excludes held recordings, per-example labels, predictions, seeds, study-specific commitments, trained weights, and account or computer paths. The measured experiments used CPU synthetic fixtures. Public smoke runs are unrelated fixtures, not reproductions of the original blinded tests.

| Directory | Evidence released | Scope |
|---|---|---|
| `V44-IQ-panel-public/` | Original I/Q, compact snapshots and preprojection each 864/864 on the main panel and 2304/2304 on the crossed panel; both strict 72/72 roots. | Same 72 roots and 576 repeated query pairs, not two independent confirmations. |
| `V44-IQ-locality-public/` | Integer non-interference certificate and report, 576/576 prescribed synthetic power boxes. | Local-noise-front-end condition only, not channel or prediction robustness. |
| `V45-IQ-panel-public-candidate/` | Three readout paths each 1836/1836, 18/18 strict; 288/288 positive translation triples, +13 bins per adjacent translation. | Synthetic screen with strongly dominant retained clock hypotheses, not universal receiver success. |
| `v46-fixture/` | Pairwise Edit2 triplets, audited physical address moves; three V39-derived readers each 36/36 binding and 6/6 double-address layouts. | Two content and two address roots. Wrong-mother controls reject with compatible timing; background-only ones have no compatible clock. |
| `v47-reuse/` | Oracle and dual-table preparation source, independent aggregate summary. | Privileged oracle 12/18 first root (no second root); known-slot full address 8/8, short-code response 0/8 legal, native blinded formats 0/6 each. |
| `v48-reuse/` | Independent dual-branch preparation and counts. | All 12 replies NO; 8/12 overall, balanced present 4/8, genuine two-slot complete 2/6 due to absent pairs only. No address stage. |
| `v49-v50-datasets/` | Split design, deterministic generation/novelty/chronology audit sources. | V49 288 train + 18 dev, V50 reuses the 288 train with fresh disjoint 18 dev. No final holdout created. This subdirectory does not contain model training. |

The V44/V45 directories derive from the prior public candidates and were pruned to release sources and summaries. Bundled V39 lock files are public input metadata only. Existing acquisition and feature scripts use repository-relative source paths; legacy replay entry points that need separately authorized raw inputs and custody manifests remain for method reference, not for public reproduction of the original tests. Nothing here passes private tapes to a predictor.

## Public mechanics

From this directory, with Python 3.12 and NumPy 2.3.5:

```sh
python -I -B V44-IQ-panel-public/check_public44.py
python -I -B V44-IQ-locality-public/verify.py
python -I -B V45-IQ-panel-public-candidate/check_public45.py
```

For one's own fixture, the generic V46–V50 generation and read-only audit functions are retained with each design. The V49 factory's smoke namespace is permanently outside all official enrollments. `FILES.txt` lists the actual contents.

