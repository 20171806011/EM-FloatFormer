# Q19: how much does 34-byte retention cost at readout?

**No additional retained information is needed to shorten this CPU readout.**
On the fixed 34-byte Stage 10 record, a specialized exact decoder took
**0.565–0.615×** the native reference's online thread CPU time, over the five
fixed revisit counts and two launches. Both retained the same bytes and returned
the same four arrays. Promoting once to a 258-byte process-local record further
lowered online readout cost, but its actual promotion made a single late query
**10–20% slower** than the specialized 34-byte path. Repeated queries changed the
tradeoff: at 32 queries the promoted path's measured total CPU cost was
**12–14% lower**. It bought that modest gain with **224 more persistent bytes per
record**; it did not buy prediction quality, precision, an extra observation, or
any new information.

This is one deterministic CPU **engineering microbenchmark**, not a holdout or
an efficiency claim about the radio, the neural host, or production deployment.

## Same workload, three costs

All three arms consume the same canonical packets (two signed interleaved complex
coordinate windows and two flags) and later the same finite complex probes. They
return exactly the same two complex products, interleaved projection and gate
input, including raw flag normalization. They do not retain previous queries or
outputs. Retention is charged between read calls. The fixture is generated
synthetically using the frozen public codec; it is not a physical recording.

| Arm | Persistent payload / CPython object | Single read traced peak | At return, traced live delta | Peak excess above final live |
|---|---:|---:|---:|---:|
| Native reference | 34 / 67 B | 2,576 B | 1,200 B | 1,376 B |
| Specialized compact | 34 / 67 B | 1,728 B | 1,248 B | 480 B |
| Expanded, already resident | 258 / 291 B | 1,360 B | 1,232 B | 128 B |
| Promotion only, wire preexisting | returned 258 / 291 B | 737 B | 291 B | 446 B |

Trace medians across 31 same-call samples per launch were identical in both
launches; ranges are retained. The per-record decoded coordinate buffer is a
separately accounted 256 B in the specialized compact path and zero newly
allocated coordinate **payload** in the expanded path (still a view/header).
Every completed answer in the first three rows has 784 B of numerical outputs;
caller-owned outputs and interpreter metadata are included in the trace.
The trace is the incremental peak/live from a warmed call with inputs already
present, not the sum of allocations, heap size, exact scratch liveness, or RSS.
The harness verifies that NumPy's data allocator registers a 1,024 B sentinel
with the tracing domain. A pool of 64 retained records occupies exactly
2,176 vs 16,512 B of payload or 4,840 vs 19,176 B of shallow CPython record
objects plus equal indexing tuple; those are not system-memory claims. The
shared constant test-fixture copy used to run repeated trials is not counted as
part of either deployment API's retained state.

## Preparation is not free

Numbers below are medians of within-block **thread CPU ratios** in each process,
not ratios of the separately computed medians or substituted amortization
formula. Lower is better. Total expanded time starts with wire payloads, pays for
all promotions and then performs exactly the same full query loop; compact total
does not require promotion. The input fixture was generated before the stopwatch
for all arms. Nine alternating-order blocks per Q per fresh process; wall
ratios, nanoseconds per completed answer, and paired ranges remain in the run
files.

| Queries per retained record | Specialized compact / native, online | Expanded / compact, online | Expanded / compact, total |
|---:|---:|---:|---:|
| 1 | 0.566 / 0.565 | 0.737 / 0.863 | **1.203 / 1.103** |
| 2 | 0.566 / 0.615 | 0.849 / 0.874 | 0.931 / 0.965 |
| 4 | 0.598 / 0.584 | 0.829 / 0.843 | 0.917 / 0.912 |
| 8 | 0.574 / 0.571 | 0.849 / 0.875 | 0.890 / 0.872 |
| 32 | 0.611 / 0.592 | 0.811 / 0.850 | **0.877 / 0.858** |

The first tested Q meeting the frozen paired-median criterion in both runs is
2, not a universal break-even or confidence claim. Promotion, software
allocation, and loop/dispatch cost can vary on a shared cloud CPU. Array shapes,
order, and result bytes are fixed, but implementation choice changes actual
memory allocations and speed. A different compact/batched decoder, time
interleaving, hardware, or working-set size could change the crossover; this is
not an optimality claim. The immediate engineering default would be to specialize
the compact path before paying for a larger memoized representation.

## Integrity and boundaries

* [Pinned Stage 10 reference](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/common/contracts.py)
  at the latest public Stage 10 branch head checked for this run. The literal
  NumPy reference is invoked unmodified. The two new arms share the same result
  construction code path, and array type, shape and IEEE words match the
  reference. 2,048 complete record × query fixtures; 16,384 individual
  four-array/cross-arm comparisons, all 65,025 legal signed (real, imaginary)
  byte pairs at the decode stage, and nine malformed-length/shape/nonfinite
  controls. No public scored holdout, packet hex datasets, raw radio data or
  models are used. The generated fixture is not a source-to-wire producer
  receipt.
* [M6](https://github.com/20171806011/EM-FloatFormer/blob/7381b5e2a1a8e77841a83488b09b590ee849a1c8/research/dec02_m6_math/REPORT.md)
  provides abstract bits, quality and ADC/comparison-beat bounds, not CPU
  latencies. [Dec 8 gradient locality](https://github.com/20171806011/EM-FloatFormer/blob/e014c749ec2b3e95888aaee0fb1f2263d3b3385a/research/dec08_gradient_locality/README.md)
  measures recurrent/backprop layout cost, not a cached radio record operator.
  [Q19 certificate](https://github.com/20171806011/EM-FloatFormer/tree/59aed813784beb13b9216dd387342944006fa0da)
  proves accuracy may favor a different resource under a different task mix;
  this experiment holds correctness fixed and measures a separate cost axis.
* This times compact/promotion and the **scalar NumPy reference's output
  operator**, not production batch FP32 tensors, RF acquisition, prompt parsing,
  analysis, model inference, scorer, transport, disk, allocator RSS, system
  energy, joules or over-the-air bandwidth. The production host would require
  a matched batching/device/probe schedule and real producer receipt; this
  benchmark does not change the Stage 10 stop gate. The alternative decoder
  was not installed or recommended as a drop-in validation, strict metadata,
  non-default-quantization or arbitrary-buffer parser. There is no new
  mathematical theorem requiring a Lean check here.

## Reproduce

```sh
bash fetch.sh
sha256sum -c prescore.sha256
python3 -B benchmark.py --verify-only | cmp - exact-check.json
python3 -B summarize.py | cmp - summary.json
# On this machine CPU 7 was an allowed logical CPU. Otherwise choose an allowed
# CPU and use the same CPU in both invocations. Values will vary across runs.
for n in 1 2; do
  taskset -c 7 env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
    MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 python3 -B benchmark.py > "repeat$n.json"
done
python3 -B summarize.py repeat1.json repeat2.json
```

CPython 3.12.16, NumPy 2.3.5, Linux x86-64, one recorded logical CPU on AMD EPYC
9V74. The exact-check file includes CPython object sizes, so compare its
`verification` block separately if using a different allocator/runtime.
[Protocol](PROTOCOL.md) and tracked code were hashed before timed runs.
[Run 1](run1.json) · [Run 2](run2.json) · [Independent ratio summary](summary.json).
