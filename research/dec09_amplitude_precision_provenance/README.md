# Stage 14 amplitude audit: six decimals hid most held-template separations, but not all ordinary ties

**Decision.** The public result contains more than the two displayed
scalar keys. Its independently rounded *pair difference* retains the
sign of negative zero, and the archived summary gives the **unrounded**
difference median. Together they prove two different things:

* On the ordinary panel at least **two opposite-target pairs** already
  had the same binary32 score before the six-decimal export.
* On the held-template panel at most **two** of its 244 equal-key pairs
  were equal before that export. At least **242** were distinguishable
  as two real score values in the logger immediately before rounding.

Neither statement gives the full-precision decoder optimum across
pairs or a recoverable inference input. The previously computed
[136/512 and 150/512 scalar-only oracle maxima](https://github.com/20171806011/EM-FloatFormer/commit/60e96de6ebeb5e4ea541c48e03a8b0150668e4ec)
remain correct **for the published six-decimal keys**. The actual
original shallow decision rule already failed on the unrounded outputs,
whereas existing archived readers of the richer input performed better.

## Pin and data path

Audit exactly endpoint **amplitude_ordering**, condition
**calibrated_shallow_bf16**, two splits **opt_a_eval** and
**opt_a_heldout_tpl**. The public
[pair ledger](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/results_phase1_option_a/phase1_option_a_per_pair_records.json)
and [aggregate report](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/results_phase1_option_a/phase1_option_a_report.json)
at **ea02fff70b1fe4009ba41ff39dd7fbd5619601ca** have Git blobs
**9f2502631fd0583f0c7841b0f7191faad4a3d3e8** and
**f870f0a27bfa00cba7912e08b1d8bb2afc7dc527**, respectively.
The reproducer verifies **both** complete blobs and the declared ledger
byte size, name, split, condition, endpoint, pair count and sign scores.

The BF16 condition describes the **full input tokens**:
the code [casts those tokens to BF16](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L2543-L2546),
but [the calibrated reader casts its inputs to FP32](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L886-L925),
with ordinary trained module parameters transferred to the device
without a dtype override. [Archived device metadata](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/results_phase1_option_a/gpu_info_phase1_option_a_option_a_run_probe.json)
says L4 with BF16 support and TF32 disabled, not that the final emitted
scalar was BF16. The evidence here only requires the **FP32 scalar
copy in the logger**, which is explicit: the code
[does .detach().cpu().float().numpy() and separately decodes out](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L1463-L1472).
It then [stores the separately rounded two keys and the separately
rounded difference](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L1523-L1556):
the subtraction for this endpoint is between the original FP32
array entries, not between their six-decimal renders. The
[median calculation](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L1612-L1635)
uses those **unrounded** differences converted to float64. The
[per-endpoint in-memory summary and paired store](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L2806-L2822)
map the same retained calibrated result to the summary, and
[the per-pair branch](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L2949-L2956)
exports the calibrated BF16 condition's own rows.

The paired array values are not archived intact. The
[numeric sanitizer](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_legibility_probe.py#L198-L221)
leaves finite float values unchanged; the
[compact writer](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L2094-L2101)
uses ordinary numeric JSON and preserves the observed signed-zero
literal. The summary writer does not round its median to six places.

## Exact signed-zero and order-statistic inference

Every bucket of both raw scores, including the half-micro
rounding uncertainty on either side, is contained strictly in the
positive binary32 binade \([2^{-9},2^{-8})\). Thus the FP32
scalar copies are on grid \(2^{-32}\), their differences are
exactly representable on that grid, and a mathematically nonzero
difference cannot underflow in subtraction. Under normal IEEE
round-to-nearest, subtracting two *equal strictly positive* operands
produces positive zero, not negative zero. We use ordinary CPython
six-decimal rounding preserving the sign of negative values
that round to zero (see [its decimal-rounding path](https://github.com/python/cpython/blob/v3.13.0/Objects/floatobject.c#L943-L993)).
Parsing the actual JSON with Decimal preserves this sign: negative
decimal numbers **including -0.0** give precisely the count of
strictly negative original differences; +0.0 may still represent
a small positive difference or an exact tie. These conclusions
assume the pinned producer is used with its stated normal floating
semantics, not a replay under modified floating rounding mode.
The script exhausts all possible difference ticks over the
observed score ranges against the local rounding/JSON semantics.

For the even count 512, the [NumPy median](https://numpy.org/doc/stable/reference/generated/numpy.median.html)
is the mean of zero-based sorted ranks 255 and 256. Their
FP32-derived dyadics are averaged exactly in float64, then exported
at full JSON precision. Therefore:

* **Ordinary:** exactly 255 strictly negative values; ranks 255
  and 256 are both nonnegative. Their reported average is exactly
  0, so both are zero. These are necessarily at least two
  within-pair ties before decimal export, with opposite targets.
  They are not localized to individually known row IDs.
* **Held template:** exactly 254 strictly negative values. If
  three zero differences followed them, ranks 255 and 256 would
  both be zero. The observed median is instead
  reported as 3.725290298461914e-9 (binary64 value exactly \(16\cdot2^{-32}>0\)),
  so only zero, one, or two before-export ties are compatible
  with this inference.

| Public panel | Identical exported keys | Their delta nonzero | Their delta -0.0 | Their delta +0.0 | Bounds on equal FP32 logger scores within pair | Bounds on export-only within-pair ties |
|---|---:|---:|---:|---:|---:|---:|
| Ordinary | 275 | 53 | 102 | 120 | 2–120 | 155–273 |
| Held template | 244 | 40 | 97 | 107 | 0–2 | 242–244 |

The bounds need not be tight after using every other summary
statistic. For example the ordinary row 00003 displays both keys
0.002148 but its separately exported difference is -0.000001;
held row 00016 displays both 0.002110 with difference +0.000001.
The sign-based audit gives many more certified aliases than those
examples. To show the *row-local* limits, the script constructs an
equal pair and a different adjacent-FP32 pair mapping to the identical
+0.0 row: ordinary 00007 and held 00006. Both lifts respect that row's
two keys, pair difference including its sign bit, signed margin
fields, target-conditioned correctness, prediction signs and
straddling indicator. They are not estimates of the unseen logits
or simultaneous fitted within-panel lifts respecting every aggregate.
We do not add pair difference to a single-input reader or re-fit any
cutoff or lookup. Hidden differences do not remove possible
**cross-pair** conflicts of a fixed scalar classifier, and do not
constitute proof of dropout or any particular training failure.

## The existing richer-input controls

The [decoder](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_legibility_probe.py#L1665-L1668)
thresholds the out tensor's score at zero, **before** decimal
rounding. The archived ledger has both predicted signs \(+1\)
and opposite targets in every calibrated BF16-input amplitude pair.
Thus 0/512 both-correct on each split is an original sign-readout
failure, not introduced by the export. Calibrated shallow scores are
also 0/512 in the FP32-input control; the device report and table
cannot establish finer equality between the tensor surfaces.

In contrast, the [linear head evaluation](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L2630-L2649)
takes the same full BF16 token tensors, coordinate tensors and masks
as the shallow head on each panel, but is a separate trained reader
with a [fixed 19-pool physical/metadata interface](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_legibility_probe.py#L1500-L1564).
At 48,641 parameters it yields the archived **473/512** and
**303/512** both-correct. This rules out absence of
all usable discriminating information in the combined
token/coordinate/mask access, not all metadata shortcuts,
causal physical evidence use, or an exact scalar-head mechanism.
It doesn't demonstrate a cache-only result for the collapsed scalar.

The archived 512/512 inversion control on both panels is still
more direct about the signal: it reconstructs waveforms from full
BF16 embeddings and [compares the two RMS amplitudes at the
example's supplied exact query intervals](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_legibility_probe.py#L1195-L1202).
The [inversion and scoring loop](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_legibility_probe.py#L1237-L1276)
passes those intervals and the original example to its physical oracle.
It is not the very same information contract: exact interval coordinates
are supplied, not inferred from the learned tensor output. The
archived fail-closed suite remains failed. Neither control establishes
a new host/RF result or isolates exactly which shallow-head operation
caused its bad readout. The missing evidence for an exact pre-export
scalar oracle is still the **per-example full-precision scalar keys**,
not more statistics or a precision assumption based on the BF16 tag.

## Reproduction

Save the pinned pair and report files above locally as
public-pairs.json and public-report.json. They are not duplicated here.
Use pipefail:

~~~sh
python verify.py public-pairs.json public-report.json | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true SignedMedian.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The byte-pinned audit requires only the Python standard library.
Lean 4.19 checked the two generic ordered-integer median implications
and the finite panel count arithmetic. Float/library behavior, byte
provenance and linkage to the published runtime are verified by
source inspection and exact executable checks, not formalized end to end.
No model, GPU, paid service, new data, sealed labels, or native edits.
