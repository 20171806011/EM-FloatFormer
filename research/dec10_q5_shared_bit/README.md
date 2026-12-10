# Q5: one bit can share the two questions without answering both reliably

On 24 real BRAMS receiver backgrounds, the fixed shared **one-bit** memory
answered a short burst and a distant relation with **73.96% mean accuracy
per question**. The strongest fixed one-bit specialist averaged **69.79%**.
But **both** answers were correct in just **188/384 (48.96%)** versions;
the two-bit reference reached **264/384 (68.75%)**. The preregistered
strict every-date improvement gate was **NO_GO**: shared beat both
specialists on three archive dates and tied the short specialist at the
one-bit ceiling on the fourth. This tests the difference between
"one cache can help either question" and "the same cache explains both
correctly."

The short pulses and long phase relation are **digitally injected
ground truth on real archival audio**, not real meteor detections, a
physical coherent measurement over 30 seconds, or a study of a trained
language model.

## Physical readouts and the single seal

The pinned [protocol](PROTOCOL.md) reuses all 24 public [BIRA-IASB BRAMS
WAVs](https://data.aeronomie.be/dataset/raw-wav-data-from-the-brams-network)
from the [Q12 sources](https://github.com/20171806011/EM-FloatFormer/commit/63be552afa9167e13f2d53c1db2da21ebdecdbf1)
(Hervé Lamy, 2026, CC BY 4.0; six stations on each of Aug 10, 11, 14, 15, 2026; archive DOI
[10.18758/x620ti37](https://doi.org/10.18758/x620ti37)). This time it uses
different, deliberately spaced sample supports. The 16 balanced edit
versions per parent are controlled counterfactuals on the same background.
Neither these versions, multiple receivers on a date, nor different
subwindows of a source are presumed independent experimental sessions.

- **Recorded background:** original first-channel PCM, with source hashes
  checked. Every timing and template is pinned before opening numeric
  data in these new scored supports. A fixed *earlier* prelude gives
  independent-of-target-label estimates of median matched baseline and
  MAD scale within that parent. No natural event or external source
  classification is used as target truth. No labels or held performance
  fit a model.
- **Short question:** which of two public slots at 50.500 and 50.625 s
  contains a digitally inserted localized burst? Its 128-sample
  footprint is 21.16 ms at 6048 Hz, 23.22 ms at 5512 Hz. The cosine is
  at 13/128 of the header sample rate (614.25 or 559.8125 Hz in WAV
  baseband coordinates). Median injected RMS / raw RMS on the same short
  support is **0.06745** (range **0.01390 to 0.35247**, below one for
  all 384). Those ratios describe time-domain recorded-background
  weakness, not analog SNR, untargeted first arrival, or a false-alarm
  measurement. Presence is guaranteed inside the small menu.
- **Long question:** do two digitally inserted pilot tones have the
  **same or opposite** sign in the known local matched basis, at 21.000
  and 51.000 seconds, **30.000 s** apart on the recorded sample index?
  The 1024-sample pilot templates use bin 149 (880.03125 or 802.0390625 Hz
  in WAV coordinates). The injected older sign is independently balanced,
  so a later sign alone does not supply the injected relation. The signs
  and short slot are independently balanced by factorial construction.
  This is a relation of two widely separated physical sample supports
  after edited local waveforms, not the natural RF transmitter's absolute
  phase or an inference that two real events are related.

The two timing modes alternate the programmed strong/weak matched
levels between the short pulse and the late pilot. Actual PCM samples,
including interference, are available to all waveform arms before
freezing. Encoder gets the public amplitude schedule and earlier
prelude scale as calibration inputs. **No row-level quality/mode
metadata or preread score is supplied to the decoder**; it receives
only its one bit and the question type. Two soft matched scores are
computed heuristically (not certified posteriors on this field
background). The shared codec seals the sign of their sum and answers
either question with that sign. The specialist seals only its task's
sign and uses the fixed +1 for the other question. The no-waveform
control uses fixed +1 for both. The two-bit reference simply retains
both hard task signs, with an explicitly different budget.

This is **one bit of persistent content after the seal**, not one
working bit at each sample. The matched front end reads the allowed
prefix/early/late samples before encoding and stores calibration values,
earlier projections and other floating point work values. The
implementation uses raw archive replay to construct the synthetic edit,
allocates edited sample buffers, and is not a measured constant-memory
streaming receiver. No such extra access or state survives the seal for
any decoder. We make no lower bound on a real peak work buffer or claim
of hardware/energy speedup.

## Results, measured on that finite paired panel

| Arm | Short correct | Long correct | Mean over both questions | Both correct from that same memory |
|---|---:|---:|---:|---:|
| Shared, 1 bit | 287/384 | 281/384 | 568/768 = **73.96%** | 188/384 = **48.96%** |
| Short-only, 1 bit | 344/384 | 192/384 | 536/768 = 69.79% | 172/384 = 44.79% |
| Long-only, 1 bit | 192/384 | 300/384 | 492/768 = 64.06% | 150/384 = 39.06% |
| No waveform / zero bits | 192/384 | 192/384 | 384/768 = 50.00% | 96/384 = 25.00% |
| Two bits (unequal budget) | 344/384 | 300/384 | 644/768 = 83.85% | 264/384 = 68.75% |

Shared minus better one-bit specialist, by date (both codecs locked
before scoring):
**+5.21 pp**, **0.00 pp**, **+4.17 pp**, **+7.29 pp**. Pooled gain
**+4.17 pp** is descriptive, not an independent-record p-value or
a reason to relax the strict gate. The Aug 11 short specialist
already hit 96/96 short judgments, reaching 75% averaged; shared
did not exceed it. In fact 75% is a ceiling in each balanced date
cohort for any two fixed codewords. All four truth pairs are equally
represented. At most two truth pairs can match the two codewords;
every other row can get at most one of two answers correct. Thus the
predeclared strict gate's tie there is at the ceiling, not a
performance deficit to fix by changing tunes or lags. The ceiling is a
separate arithmetic fact, not a post hoc change to the decision rule.

The two quality modes tell a useful story. In short-strong mode,
shared short/long successes were 186/192 and 96/192. In long-strong
mode they were 101/192 and 185/192. These are *aggregate* allocations
of reliability across the same bit scheme, not claims that any
individual stored sign contains two independently recoverable facts.
A qualitative report asserting both facts on an individual episode
is a different evaluation than mean score across an unknown later
question.

## Provenance, distinct from previous work, and replay

Run order: [protocol](PROTOCOL.md) locked; held edited sample bundle
SHA `6003599178055bf33f8f11c6061188067e176b21bbcf678cb1083a9c40e453fc`;
one independent [frozen bit commitment](COMMITTED.json) SHA
`7f567d4107bc6b9e3bb5efe1e665371e2f504f44bad775faa6fec05540358b01`;
then [truth.py](truth.py) produced scorer truth SHA
`486c017e3e81a7f8795877b2593041359be55f8897698fc2cc7579bae6c5dee2`.
It subtracts the archived support from its actual edited samples,
checks that only one short support changed, and independently
reconstructs the early/late signed injected coefficients using
an explicit scalar cosine sum, not the receiver's probabilistic
scores. Max relative amplitude re-evaluation discrepancy is
`8.899e−16`. Both target claims are verified from the edits, not
from continued access by the answer decoder. Source hashes,
sample offsets, per-version receipts and all scores are in
[RESULT.json](RESULT.json); no original or edited PCM is distributed.

The earlier [short/long exact cache](https://github.com/20171806011/EM-FloatFormer/commit/3e8316a5c7e6bb92f6214224601f7727720be434)
separated linked from independent *zero-error* supports;
[streaming-versus-replay](https://github.com/20171806011/EM-FloatFormer/commit/12b54473d773db79f8a2299a04387f9ffdb46176)
charged peak work memory for large signed windows;
[late identity](https://github.com/20171806011/EM-FloatFormer/commit/3a486fb816f58946cdfed1d1d262f1e1d271f837)
asked which old source truly recurs after the seal;
[Q1/Q5 onset relation](https://github.com/20171806011/EM-FloatFormer/commit/13d2e7d3bb643b9a537096fde36a2eb0a72c4543)
used the weak burst's unknown support to select its old range. Here
both observations finish before the seal; questions are independent
typed tasks; the soft average optimum and two-answer limit are
different. [M8 lifetime](https://github.com/20171806011/EM-FloatFormer/commit/3ef5400b12d721094364edd146a003c9f1619509)
is about changing usability through time, not one fixed-retention-rate
contrast. The [BRAMS two-window archive](https://github.com/20171806011/EM-FloatFormer/commit/274cdd6dd73b19f0ecd0a23b8a3f1213bc942858)
compares localization normalization with separately encoded answers;
we neither retune it nor count the same sources as novel sessions.

The result supports trying one-bit sharing when the eventual user
usually asks *one* unknown question. If a downstream step relies on
both claims being right, meter two task-specific bits or explicitly
record uncertainty; a favorable score averaged over prompts is not
sufficient. Follow-up natural-signal validation would require separate
time-matched burst truth and an independently maintained long relation,
neither supplied by this file manifest.

```sh
python3 -B fetch_sources.py                 # reuse exact WAV cache if available
run=$(mktemp -d)
OPENBLAS_NUM_THREADS=1 sh replay.sh "$run" | cmp - RESULT.json
cmp "$run/commit.json" COMMITTED.json
python3 -B exact.py | cmp - EXACT.json
python3 -B guards.py "$run" | cmp - GUARDS.txt
sh replay_lean.sh | cmp - LEAN_CHECK.txt
sha256sum -c SHA256SUMS
```

CPU only; replay used Python 3.12.16 and NumPy 2.3.5. [THEORY.md](THEORY.md)
defines the conditioned posterior sign assumption and reports exactly
which parts Lean checked; it does not infer them from the BRAMS experiment.
