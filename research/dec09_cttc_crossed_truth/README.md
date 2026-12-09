# CTTC crossed truth: what the logged one-pilot substitution can actually certify

**Yes for equal-budget binary substitution; no for the sequential probability claim.** The public two-pilot CTTC archive is enough to apply the crossed-truth logic to a fixed **minus → plus** substitution. On this held-packet replay, pooled accuracy goes from **751/864 to 745/864**; that one number hides groups that benefit, groups that are harmed, and groups that tie. Exact marginal truth summaries, even when they retain the pre-read cache group on the minus side, fail to identify the sign in some of those already-recorded groups. This is not a new adaptive router, acquisition, rerun of the physical receiver, or forecast after a live choice.

## The same binary label on both sides

Use only the nine CTTC captures in the [published Stage 9A panel](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/ROUTING.md), exactly 32 rows per capture and three queries per row, paired by common opaque packet ID plus query. The retained scorer fields are one `target_positive_I` bit and two binary `correct` values. The original [producer](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/routing_data.py) makes both predictions from the same later received payload symbol against the same TX I sign. Under the archived alignment, the TX sign is computed from a separate verified transmit sequence, not inferred from the received decoder outcome. The two incoming pilot choices are 126 and 127, and the three targets are 135, 167 and 199. Exactly one pilot plus the common mandatory symbol is consumed by each alternative. The [previous support audit](https://github.com/20171806011/EM-FloatFormer/commit/f73a81190b5a129a46017775facb2aefe851198d) warns that the archived anchors are not an independent strict pre-test alignment redesign. We do not change them or claim a new-run causal acquisition.

For Boolean truth Y, each hard prediction is Y if marked correct and 1−Y otherwise. The original code emits a Boolean even at the fixed decision boundary. Before inversion we check both marker slots, three queries, exact categorical and opaque ID domains. There are **no missing or invalid markers**. A received probability near 0.5 and one near 1.0 can give the same hard bit; inversion does *not* recover the probability, calibration or Brier gain.

The predeclared analysis groups are exactly (capture, query, cache1). The archived cache1 is an action code computed from received early offsets 16/20/24 and reference at 0, fitted in that capture's earlier split. It is available before the two pilot reads, but it is not a pre-read target probability, nor a never-fitted capture certificate. We do not choose which groups to route or optimize any policy from their scored facts.

## An empirical coarsening test

The complete joined archive determines true cross counts. To test how much a smaller *release* would lose, hide those cross labels and keep only:

- counts `w` of cells (`cache1, minus hard prediction`) × (`plus hard prediction`);
- positive TX row totals; and
- positive TX plus-column totals **pooled over cache1**, inside each capture and query.

This is a deliberate retrospective coarsening of the published panel, not a claim that CTTC withheld the binary labels. For cells with known occupancy `w` and positive count `x`, a fixed minus-to-plus hard accuracy gain is `(plus−minus)(2x−w)`. Enumerate the entire nonnegative integer completion set, and cross-check endpoints independently with capacity intervals. The pooled accuracy change is already identified by the two forecast margins; the grouped change need not be.

| Coverage / result | Count |
|---|---:|
| Capture × query panels | 27 |
| Predeclared cache strata, nonempty | 48/54 |
| True hard gain / harm / tie across the nonempty strata | 12 / 9 / 27 |
| Cache strata whose exact gain remains unknown after coarsening | 18 |
| Cache strata that permit both strict harm and strict gain | 13 |
| Cache strata where "strictly helps" is not decided | 15 |
| Panels with pooled exact gain but some group exact gain not identified | 9/27 |

A concrete illustrative panel, `f708_snr0_QPSK` query 0, has **no pooled change**: the minus and plus pilots each got 18/32 correct. But the same observed marginal release allows cache0 gain between **−2 and +6** correct out of 14, and cache1 gain between **−6 and +2** out of 18. The actual joins give **+2** and **−2** respectively. Here one audited count, **5** positives with `cache1=0` and the plus hard decision positive, fixes both group gains. The full binary contingency table still has **six** completions even after that exact subgroup count is disclosed.

This is the objective-specific lesson of the [crossed-truth result](https://github.com/20171806011/EM-FloatFormer/commit/c91257a852b3825899b2d8fd0f13a9697401ce66): only one additional scalar subtotal is needed per ambiguous panel for these two gains, and none if its endpoints already agree. It is not necessary to recover each cross cell. After disclosing the one targeted subtotal per panel, **nine** panels still have multiple full cross tables; all 48 nonempty stratum gains are identified. The numbers describe a finite archived panel, not evaluation of a fitted strategy, independent session replicates, or a promised gain on future recordings.

## What remains blocked for new-evidence value

A late pilot alternative is not an old forecast, and a complete TX truth join does not provide scores that were never exported. The earlier [CTTC model/calibration report](https://github.com/20171806011/EM-FloatFormer/blob/1887aee6de9649bc0dd8a4f05fe3c4542f3f6d77/research/realdata_cttc_qpsk/REPORT.md) gives scores for different packet/reference protocols, not these row IDs and forecast pairs.

The separate [Stage 10 SDR aggregate](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/sdr/sdr_results.json) has two synchronization modes and papers' per-capture totals; 17,936 bit judgments across 4,484 packets per mode. In that JSON, `bits` is just a denominator, not a label list. It publishes no exact score transitions, truth cells or prior-score groups. Its [emitter](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/sdr/u5_operators.py#L887-L925) can provide packet-indexed probabilities and the [scorer](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/sdr/blind_score.py#L425-L475) joins independently keyed TX bits. Those source capabilities are not the released aggregate export or a crosswalk to the older panel. The probability called `frozen_old` still uses the later mandatory received payload. It is not causally available at the original pre-pilot choice deadline. Do not substitute NLL/BER, a probability read later, or the held payload for a committed earlier score.

[EXPORT.md](EXPORT.md) gives the minimal truth-margin/transition and observation-order receipt needed to apply the sequential theorem prospectively. A new **replay-only** release order could share the prior logged payload first and meter one extra recorded pilot; a live read claim would need genuinely new acquisition evidence. We did not open the native sealed tests, Stage 10 emitted row files or isolated truth data, or any underlying recordings.

## Reproduce

    python -B fetch.py | cmp - source.sha256
    python -B audit.py | cmp - result.json
    lean ExactHardBridge.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Standard Python. The audit reads paired public Stage 9A reports, source text and a separate SDR aggregate without importing any producer. Six broken-ID/group/marker/order mutations must reject. Lean 4.19 checks binary inversion, signed gain, group count identity, exact two-group feasibility and the targeted subtotal implication; it does not certify waveform alignment or library code.
