# Q8 support audit: paired CTTC pilot outcomes exist, but the released panel is not a new-capture predictor export

**What is usable:** each archived query has two actual received pilot windows and a separately defined transmitted bit as truth. **What is not:** the public host codes are outputs of encoders fitted within the same receiver capture, not a raw or group-clean pre-read feature export. The pilot choices index two windows already present in one recording; no actual fresh read was requested on the basis of a committed decision. No new adaptive policy is scored here.

## What was paired, and where the information stops

Stage 9A CTTC uses early captured samples at symbol offsets 16/20/24 and a known early reference at 0. The two candidate pilot observations are at 126 and 127. They are distinct **received physical samples**, not synthetic future utilities. They are each used independently to calibrate the **same** later payload sample (query targets 135/167/199); the scorer knows its transmitted I-bit from the separate TX source sequence, under the pinned offline alignment. Both pilot outcomes are available to the adjudicator, not to a lawful one-read chooser. See the [original routing protocol](https://github.com/20171806011/EM-FloatFormer/blob/ec55c0e41d31148d236a37461aff4e0a0fe74fe9/research/stage9a/ROUTING_PROTOCOL.md) and [CTTC dataset](https://zenodo.org/records/4895133).

- The executable join finds 352 public rows against 352 adjudicator rows with the same opaque IDs across 11 folds, exactly once per side. Primary CTTC subset: 9 captures × 32 logged rows × 3 questions = 864 paired outcomes. This is the published, time-spaced host panel, **not** all 4,366 original CTTC test packets. The three questions per row reuse a pilot pair; repeated TX cycles and captures are not 864 independent sessions.
- On the pre-read side, only `id, fold, cache1, cache2` and the fold codebooks are exported. The source fits scores and books from a train interval of *each same capture* and emits these codes on that capture's test interval. This is admissible for the original **calibrated-within-capture** replay. Re-fitting a meta-policy on eight captures while supplying the held capture's locally fitted code does **not** evaluate a never-fitted ninth capture. The row format has no receiver prefix amplitude/phase statistic or raw prefix samples to regenerate a cross-capture encoder here; the original recorded I/Q is separate.
- The adjudication side holds `target_positive_I` and two `correct` values per question. These provide useful paired evidence, but a route chosen using either candidate payoff, received pilot, target bit, or a truth-filtered discordance subset is not prospective. The older CTTC content-addressing tables do not restore a joined prefix feature: they are a different packet/reference budget and export learner outcomes, not these opaque row IDs.
- A predeclared policy **could** be evaluated on this paired passive log if an admissible prior feature were exported. That would be recorded-trajectory selection, not a test of acquiring a sample after a live decision, intervention latency, or state changes caused by an active read. Keep these scopes separate.

## Exact support and the only new baseline

From the eight *other* captures, choose the more successful fixed pilot independently for each query (ties choose minus); test that action alone on the held capture. This uses at most one pilot and no held-capture features or outcomes in its action decision. The other two columns are descriptive hindsight ceilings, not policies available at inference.

| CTTC host panel | Correct / 864 |
|---|---:|
| One fixed window per query, chosen from the other eight captures | **746** |
| Better fixed window per question *in the held capture*, selected after scoring | 760 |
| Either window correct, two-outcome oracle | 794 |

Exact paired counts: **702 both correct**, **70 neither**, **49 minus only**, **43 plus only**. Of 92 discordant questions, 78 are in the three nominal 0 dB captures. The 48-query gap to the oracle is opportunity, not evidence that old observations explain it. Part of that gap (14 queries) can already be accounted for by a hindsight change of fixed-window assignment between captures; the remaining hindsight gap is also not a guaranteed adaptive gain. Counts are paired within a row and grouped by entire receiver capture in `result.json`.

## What to export to make Q8 testable

For the same opaque row IDs, add an independently versioned **prior-only feature file**, computed from samples with end time no later than the decision deadline. Include observed sample offsets, capture & session ID for grouping (not as prediction inputs), pre-read reference provenance, and feature-extractor training capture IDs; exclude the held capture from all fitting and normalization used to define its inputs. A small next experiment could lock a gain-normalized early magnitude-change statistic on those old samples, train only a one-feature route on eight captures, and compare the identical one-pilot budget on the ninth. This is a proposal, not a claim about its signal. Keep the two-action payoff and TX truth file with the adjudicator. To claim **fresh** evidence later, add a distinct real trial logging commitment time, selected arm, actual acquisition timestamps and budget, and independent outcome/negative controls. Do not label replay rounds as that trial.

## Reproduce

    python -B audit.py --download | cmp - result.json
    # Or, with the four hash-pinned source texts cached in upstream/:
    python -B audit.py | cmp - result.json

Only two JSON panel files and two producer source texts are read. The producer code is hash-pinned and inspected as text; it is never imported or executed. No raw I/Q, training, GPU, fresh read, or new performance claim for an adaptive router. `PROTOCOL.md` records the audit order, and `result.json` retains full paired counts, group fixed choices, and exact input SHA-256 values.
