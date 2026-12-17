# Continuous I/Q and weighted calibration falsification

Tracking key: EMF-6ba57aef-ec138e98-FALSIFY-20261214. CPU only, 0 CU, no training, no sealed holdouts, no real G2, no physical voltage or 4B run. The two lines answer different questions.

## Continuous late-reference I/Q

[Development and blind results](01-dense-iq/BLIND_README.md) extend the scoped [same-rho baseline](https://github.com/20171806011/EM-FloatFormer/tree/ec138e98508d26c5a6af527bda5f928e606af83f/research/stage14_open_signal/v2j_c_same_rho_audit). On 9 independent synthetic draws and 14 pages, 56/56 raw page/reference cells met the oracle. The old reader abstained on 112/112 calls. The new reader returned 72/72 exact positive onsets and 0/40 no-match false positives across the prespecified requests. The 72 positive calls include repeated gauge/reference/order queries, with 24 distinct planted page-target occurrences, not 72 independent recordings. Independent tails were exact on 16/72 calls; fixed +769 fails all 12 changed-length calls. These are proxy diagnostics, not physical validation or a claim of independent endpoint recovery. The 224 cold banks total 293,601,280 transferred bytes (631,115,024 B across all instrumented links), and isolated child CPU was about 79.78 s.

## Weighted calibration

[Mathematics](02-weighted-calibration/README.md) gives a standalone one-sided diagnostic with 1,024 independently randomized paired positions per physical bin. Count thresholds depend on assumptions: 46 for a verified static table, 38 for matched-first only, 28 with chronological dither and arm-dependent comparators. The stronger cap-weighted 51 is a different prospective design; weighted-error-only 73 is not a guarantee for the total score. The math report identifies what has to be observed and separates 34 Lean statements from the written proof and physical assumptions.

[Paired score audit](03-score-audit/README.md) reproduces six synthetic scenarios with 28,672 rows each, including 16,384 primary paired trials, and rejects all 38 malformed mutations. Local mismatch can drop the mean from 0.128379 to 0.043096 bit despite unchanged branch counts. Common drift drops both arms by 0.136275 bit while preserving the paired score on every row. The differential still has value, but cannot certify absolute arm stability. No thresholds in the original locked experiment changed.

## Reproduction and next discriminating checks

- File integrity: `sha256sum -c SHA256SUMS`.
- In `01-dense-iq`: `python3 -I -B custodian.py --manifest | cmp - BLIND_FREEZE.json`, `python3 -I -B test_custodian.py -v`, `python3 -I -B audit_result.py`, `python3 -I -B verify_transfer.py | cmp - detector_transfer.json`, and `python3 -I -B test_external.py`. The public audit checks the receipt and arithmetic; the single blinded raw run must not be rerun or inferred from public scripts.
- In `02-weighted-calibration`: `python3 -B audit.py | diff -u audit.txt -`; Lean replay instructions identify pinned Lean 4.36.0.
- In `03-score-audit`: `sh replay.sh` regenerates and scores the deterministic synthetic rows. The published package does not contain generated raw rows.

Do not broaden the same synthetic grid. For I/Q, the next fork is whether one eligible disjoint recording plus an authenticated G2 packet runner can preserve the onset observation and independently find the tail; otherwise the physical claim is still untested. For calibration, retain a timestamped absolute raw comparator error trace in at least one arm alongside the paired contrast, and validate dither and matched-first assumptions before using a tighter certificate.
