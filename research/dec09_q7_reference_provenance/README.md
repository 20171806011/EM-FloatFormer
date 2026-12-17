# Q7: the same recording changed its answer without acquiring any new evidence

A reference can have a newer time label, a different numerical answer, or identical bytes without being an independent new sensor observation. On the pinned BRAMS reference-age replay, changing the frequency-axis convention changed the pooled error of the “current calibrator” from **0.653309 Hz to 0.526417 Hz**. Both calculations used the same 39 recorded WAV sources and the same schedule of source windows. This is a concrete counterexample to treating a changed result as evidence of a new experiment.

## What this archive actually establishes

The [reference-age replay](https://github.com/20171806011/EM-FloatFormer/tree/9e6f95f911f5d32b8d9b5ecc62fc131cc32a561b) points to [39 hashed source roles in the parent capture manifest](https://github.com/20171806011/EM-FloatFormer/blob/91925acd42a1de063383e5ae5256073826da9ac1/research/dec07_brams_timing/results.json). There are 39 distinct recorded WAV hashes; those are artifact identities, not evidence of 39 statistically independent experiments. The checker verifies pinned text and source manifests; it does not open the WAVs or recalculate their hashes.

By the pinned replay's extraction code, each candidate slice comes from a fixed half-open five-second window relative to that WAV's first PPS marker. Mapping the endpoints to the PCM indices and selecting the samples happens separately from the frequency-axis choice. Both axis arms therefore use the same **candidate source windows**. The nominal arm changes the frequency calibration used to score those samples, not the sampled interval. Both the beacon estimator and calibrator estimator in a given window use the same FFT of that slice.

| Receipt comparison | Certifiable from the archive | Still unknown |
|---|---|---|
| Current calibrator at offset 130 s, local-clock vs nominal axis, event 79 / Humain | Same parent and recorded support; different processing | A copied vs recomputed downstream payload, exact per-window emitted bytes |
| Beacon vs calibrator from that same five-second window | Different analysis bands of the same acquired PCM evidence | Independence of their noise, or independent sensor acquisition |
| Current reference at [130,135) vs 120 s old reference at [10,15), same event / Humain | Disjoint recorded support inside the same capture and 120 s scheduled separation | Whether the hardware state stayed the same, whether the old reference is stale for a task, statistical independence |
| Humain vs Bedina at event 79, both nominal beacon IF 1,000 Hz | Different manifested WAV digests and distinct declared receiver IDs; Bedina mismatches a request for Humain | Identical configured IF does not prove a matched link, physical identity of receiver chains, or independent noise |
| Missing recording identity or candidate window | Support cannot be linked | Unknown is not evidence of novelty |

The older/current labels refer to sample chronology in an existing archive. No receipt records a newly invoked sensor action, clock-traceable state equivalence, or a measured error lifetime. The 120-second-old vs current pooled errors are 1.185393/0.653309 Hz on the local axis and 0.526620/0.526417 Hz on the nominal axis. Numerical closeness under one convention does not convert the old window into the current one, and divergence under another does not establish physical drift.

## A second trap: matching denominators need not mean matching evidence

The two result files publish **identical per-file eligibility counters**: 471 accepted targets each. That does not by itself provide a paired output ID for all 471. Sixteen files retain all 29 scheduled targets each, so **464 shared identities** follow from completeness. Nineteen retain none, and four partially eligible archives contribute the remaining seven. The conservative intersection interval from counts alone is **464–471**.

This is not just a hypothetical denominator warning. The published event `166 / BEHASS_SYS001` row says 40 valid beacon bins, 56 valid calibrator bins, and one eligible target. The executable audit supplies two hypothetical availability patterns that match those three counters and the exact `current, −5, −30, −60, −120 s` complete-case rule. One retains only 220 s; the other retains only 230 s. Neither mask claims to be the realized data or to reproduce the numerical error summaries. They prove that equality of the released counters does not prove equality of the retained window IDs. An exact paired comparison of the partially eligible records needs per-window eligible IDs and validity reasons rather than an inference from denominators.

## Receipt contract and reproduction

Treat these as separate fields: acquisition ID and receiver/chain/version, immutable parent digest, exact sample span and timestamp basis, analysis band, derivation and software version, optional slice/content digest, and validity status. If a claim needs “same state”, “stale”, “wrong chain”, or “independent fresh measurement”, add the corresponding independent state reference, acceptable chain manifest, or acquisition/action evidence. The checker should say unknown without those, even when predicted values agree. Distinct file digests alone can still describe two encodings of the same acquisition.

    python -B audit.py --download | cmp - result.json
    # Or, with the five pinned text artifacts already cached in upstream/:
    python -B audit.py | cmp - result.json

The program validates file hashes, checks the pinned extraction support rules as source text, reconciles the parent IDs/counters, emits five explicit receipt comparisons, and verifies the eligibility counterexample. It does not execute the detector, access a recording, infer state or freshness from signal values, or rerun a model.
