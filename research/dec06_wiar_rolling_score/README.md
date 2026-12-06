# Exact rolling panel scores, no repeated sorting

On the pinned WiAR replay, replacing repeated six-grade sorts with rolling
integer sums left **all 748,026 panel decisions unchanged**. On this CPU
run, the replacement was **5.32× faster** for scoring already graded panels,
and **2.00× faster** when the existing grade computation was included.
This is CPU timing of a particular evaluator, not receiver acquisition,
end-to-end inference, or a measurement of energy.

## What is being computed

The [baseline shaped replay](../dec06_wiar_shaped_update/README.md)
grades each non-anchor frequency as 0, 1 or 2 and scores the unordered
six-grade multiset of each of 29 cyclic panels. Each successive panel
drops one grade and adds one. Assign weights 0, 1, 7 to grades 0, 1, 2.
A panel's sum is c1+7c2. Because 0<=c1<=6, equality of sums implies
equality of both counts. The count of grade zero is implied by size six.
A sum therefore fits in six bits (maximum 42); not all codes are used.
In this ring, extending 29 grades by the first five permits prefix
differences to compute all 29 windows. Even the largest prefix sum is
34*7 = 238, so uint8 never wraps on this declared input.
The general observation that sliding-window work can be avoided
is discussed in the [NumPy window documentation](https://numpy.org/doc/stable/reference/generated/numpy.lib.stride_tricks.sliding_window_view.html).

The grade thresholds, inputs and forecasting models are identical.
Only the grader's panel comparison changes. The checker enumerates all
729 possible length-six grade sequences (28 distinct multisets), requires
pointwise agreement on every archive panel flag and independently checks
the stored per-bin and panel totals. Neither algorithm scores which
frequency had which grade. This representation must not replace the
frequency-resolved record for questions about order, position or evidence.

## Measured scope

One virtual cloud CPU environment reporting AMD EPYC 9V74, Python 3.12.16,
NumPy 2.3.5, one BLAS/OMP thread; 16 alternating-order matched rounds
per scope, after warm-up. Each round scores the full extracted batch
over six prior arms, two archives and three lags. Report median wall and
process CPU time; raw repetitions are in timing.json.

| Measured section | Original median wall | Rolling code median wall | Speedup |
|---|---:|---:|---:|
| Graded arrays to panel flags and totals | 55.23 ms | 10.37 ms | 5.32× |
| Quantize the grades, then score flags and totals | 87.84 ms | 43.95 ms | 2.00× |

The timing excludes decoding, training, forecast generation, data I/O,
and measuring the anchor. These are repeat timings on the same arrays,
not independent RF trials. It is not a comparison with every possible
optimized evaluator. There is no claim that the receiver or model got
faster, or that it used fewer joules. A real measurement using the
[same-request energy and deadline protocol](https://github.com/20171806011/EM-FloatFormer/blob/f22ad094c6ef8ec2f66a824ed061ebdbe8ad2b74/research/dec06_joint_answer_energy/README.md)
would be needed for an energy result.

## Reproduce

From this directory, run LEAN=/path/to/lean ./verify.sh. The script will
download the six public WiAR archives to temporary files and validate
their hashes using the pinned parent decoder. Alternatively pass A through
F archive paths in order. For timing, run with those paths:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 panel.py --timing A.rar B.rar C.rar D.rar E.rar F.rar

The deterministic results and Lean output must match exactly; timing
is deliberately not compared by the verifier. Lean 4.19.0 at trust zero
checks six integer statements for code injectivity, implied zeros,
rolling and prefix arithmetic, and output/prefix bounds. It does not
check NumPy's implementation, the signal decoding, or the timing.
