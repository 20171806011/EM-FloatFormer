# A late physical pilot selects a new evidence window from one sealed prefix

**Ruling: controlled coarse selection demonstrated; no loss certificate for full116.** This is a synthetic civilian diagnostic using the previously audited, genuinely bound Linux G2 encoder on CPU. It neither admits the historical Windows binding nor changes Stage C or READY. No 4B, paid runtime, GPU, fitting, Fresh, or wider deployment claim.

## What was tested

Each 8,192-sample complex I/Q page contains two off-grid 769-sample noisy coherent events without indexed positions, an exact-copy template, or a fixed middle anchor. The members of each twin swap physical A/B templates while preserving pointwise power, acquisition mask, supports and default metadata. The approved encoder ran **once per page**. Each isolated reader first consumed the same literal 593,920-byte full116 BF16 packet. Only after READY did it receive one independent physical reference as 769 complex64 LE samples: 6,152 raw bytes, 8,215 bytes on the JSON-line wire. A′ is the gauge-equivalent 2i·A. No identifiers, timestamps, event locations, raw capture, calibration inverse, final answer, or other private input enters this process. The exact frozen [standalone reader](public_decoder.py) and [synthetic ABI check](test_public.py) are available without the encoder or blind inputs. It uses only the inherited raw64 portion of full116, with public, fixed lag-128 coherence (641 terms); it does not demonstrate any benefit of the appended relational24 rows.

Frozen procedure: [independent prereg](PREFREEZE.md), [wire and scoring](WIRE_AND_SCORE_FREEZE.md), [confirmation gate](CONFIRM_GATE.md), [heldout aggregate](HELDOUT.json), [pinned sources](SOURCE_SIGNATURES.json). There was no repair or tuning after development. Distinguish 3 public development twins / 6 waves / 36 ordered requests (36/36 correct grid and within tolerance) from **5 separately committed heldout twins / 10 waves / 60 ordered requests**. Request commitments precede corresponding answers; all predictions were sealed before independent raw scoring. The raw oracle exhaustively scores eligible offsets with the normalized squared complex correlation; a separate integer/Fraction implementation matched all 30 distinct scores. Minimum raw peak .99953486 and minimum runner gap .16635069 pass the preregistered .75 and .125 thresholds. [Lineage check](LINEAGE.json) found no exact raw overlaps with those development pages or the fourteen audited previous aligned-pilot pages, not an assertion about all campaigns.

| Blind result | Count / error |
|---|---:|
| Correct physical window, grid coverage, and both endpoint errors within ±64 samples | 60/60 each |
| Gauge-equivalent A→A′ stays / A→B changes | 20/20 each including both orders |
| AB/BA compared for same wave | 10/10 agree |
| Wrong, invalid truth, abstention, protocol stop | 0 each |
| Exact onset / exact stop / exact both | 6/60 / 6/60 / 0/60 |
| Onset MAE / abs max / signed range / signed mean | 27.4 / 45 / [−45,+42] / +1.2 samples |
| Stop MAE / abs max / signed range / signed mean | 27.4 / 46 / [−46,+41] / +0.2 samples |

Sixty requests are repeated views over ten waves in five twins, not sixty independent trials; strengths apply only to this two-signature distribution. Two distinct references carry 12,304 raw B (the A′ retransmission is still charged); total test wire was 492,900 B across 20 fresh isolated children. Raw I/Q was 65,536 B per input page; the retained packet is larger. This is not a retention-rate reduction or sample-exact localization theorem.

## What actually collided, and next decision

On the first predeclared heldout twin, the same late reference has different independently verified truth windows. **Actual final metadata_only outputs were byte-identical**, giving a pair-specific impossibility certificate for that cut (maximum balanced-pair success 1/2 for identical allowed side data). **Actual power_only outputs differed by 19,033 bytes**, despite exact pointwise-power matching. Thus the full result does not control away all spectral-power shortcuts. All five full packet twins differ; inability to read unequal packets would be unresolved readout, not information loss. [Cut design](CUT_DIAGNOSTIC_FREEZE.md) and [receipt](CUTS.json).

The next discriminating test is a twin with identical **actual final power_only** bytes, constant acquisition metadata, and different raw-truth windows for the **same** late physical reference, before rerunning the fixed readout. Only then does raw64-versus-relational ablation isolate what phase-sensitive evidence was retained. Do not start a new paid or native run on the strength of this result.

[Replay and redaction](REPLAY.md) · [Custody commitments](COMMITMENTS.json)
