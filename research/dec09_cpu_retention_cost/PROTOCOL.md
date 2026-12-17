# Q19 CPU record-retention microbenchmark: frozen before scoring

**Primary question.** For the same valid Stage 10 byte-records and the same correct
double-precision diagonal operator outputs, does redressing the record format help
one late query and several late queries once the actual promotion is charged?
Which effects are achievable without increasing persistent bytes?

**Matched arms.** All episodes begin with the same canonical 34-byte packet
(32 signed coordinate bytes, 2 unsigned flag bytes). No question is available for
packet construction or promotion. Read-only immutable Python `bytes` retention;
record tuples use the same index/order. All three arms emit the same fresh
`dict` with four fresh NumPy arrays from the same finite complex probe. No probes
or responses cached, no old waveform/model access, no incremental ADC/read.

* `native_wire`: unmodified NumPy reference `apply_diagonal_operator` at commit
  `ea02fff70b1fe4009ba41ff39dd7fbd5619601ca`. Keep 34-byte packets.
* `compact_wire`: keep the same 34 bytes. Length check, signed interleaved view of
  the first 32 bytes, one new float64 array/256-byte numeric decode with in-place
  dyadic scale, complex view, original flags; avoid the general field dictionary,
  two raw copies and separately decoded flag dictionary. Multiply and generate
  all outputs with the same `finish` function as `expanded`.
* `expanded`: once per record, materialize the same 256 bytes of the 16 complex
  values in native-endian complex128 storage plus same 2 raw flag bytes.
  Retire the input packet for this deployment representation (not retained
  alongside the 258 bytes). On each query, use a zero-copy view of this
  process-local representation and never reconstruct the original packet. Use
  the same probe validation/numeric/output function as `compact_wire`.
  No hiding decoded coordinates in a shared/caller object.

**Fixture and order.** Engineering-generated 64 distinct wire packets via the
official quantizer, seed 20261209 NumPy PCG64, exact signed integer coordinates
within [−127,127] scaled by 1/32. Include int8 extrema and zero with unit old/safe
anchor 0; valid-format status bytes, no reserved flag or raw sample. Probes are
32 deterministic complex vectors (include zero and singleton; otherwise signed
dyadic coefficients). The fixed schedule visits all 64 records round-robin for
the prefix of exactly Q = 1, 2, 4, 8, 32 probes. Arms share the same packet/probe
and schedule; code inspects only identical output lookup during timing. Output
of each invocation consumed and dropped before the next. No downloaded
waveforms, sealed data, Qwen runs, or benchmark accuracy replay.

**Correctness.** Before timing, compare all fixed packet × probe combinations
bit-for-bit across all four canonical arrays (dtype, shape, ordered IEEE words,
including sign of zero). Also compare the compact coordinate mapping for every
legal (real byte, imaginary byte) pair to the pinned decoder, amortizing oracle
calls over 8 pairs per oracle invocation. Check wrong wire length and wrong
shape/nonfinite probe explicitly. Do not claim changed nondefault scale,
FP32, strict codec metadata/flags, arbitrary bytearray behavior, or hardware
bit-for-bit equality. This replaces no existing decoder in the project.

**Cost ledger.** Report separately persistent payload (exact byte length) and
same-tree CPython shallow resident `getsizeof` for 64 records + tuple (not
allocator/RSS). Record-only transport starts at the original packet; no claim
about I/O. Show the four common caller-owned output payloads (8×complex128 twice,
32×float64, 34×float64 = 784 bytes) separately. Measured incremental traced
allocation peaks use a warmed standalone per-call workload with query and
retained bytes existing before tracing. Report median/max above-entry peak,
live-at-return delta, and peak excess over final live, not exact temporary
allocation churn; validate NumPy data-domain probe captured. Include separate
promotion peak, with wire packet preexisting and expanded packet returned. An
expanded getsizeof sum excludes the original common fixture, which remains in
the harness for fair repeated launches; the trace excludes inputs.

**Time.** Two fresh processes, same allowed logical CPU and one software thread
for numerical libraries, CPython+NumPy versions and CPU recorded. Warm all paths
then cyclically alternate the six fixed arm/phase cells (including promotion-only) across 9 blocks per Q:
native online, compact online, expanded online (already promoted), compact total
(wire input needs no promotion, includes same workload), expanded total (time all
64 promotions plus full scan). A paired compact-online/expanded-online ratio
compares just the decode/read, paired compact-total/expanded-total keeps promotion
inside the clock. Native comparison uses online against compact-online from the
same block. Report per-block wall and thread CPU nanoseconds, medians per
completed answer, and median paired ratios (with min/max across blocks). CPU
time is the primary stable score; wall time is shown separately. Separately time
a whole-panel promotion at each block position, without using it to infer or
substitute for the measured total. Disable Python cyclic GC while measuring
(reference-count output release still happens); no tracing concurrent with
timing. No trial/phase exclusions or choice of a fastest block. Repetition is
within a cloud worker, not independent hardware.

**Interpretation lock.** Declare expanded `amortizes at an observed Q` only when
the median paired total CPU ratio is <1 in both launches (not a formal confidence
claim or interpolated threshold). At Q=1 and 32 separately report if the two
launches disagree. If no ratio beats wire, record that. Fixed Q only; neither
timing result changes query semantics. This is an engineering measurement, no
joule, throughput/latency over air, extrapolated host score, guaranteed timing,
or lower bound on all possible schemes. No new mathematical theorem.
