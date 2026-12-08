# Equal gradient counts, unequal compute cost

**In a single-thread CPU BPTT microbenchmark, two layouts kept the same 4,096 out of 65,536 recurrent weight gradients.** A contiguous row layout cut the full forward/backward step by about **21%**; computing only scattered entries with a compiled dot-product routine instead made the full step **8–9% slower**. Counting retained gradients alone predicts neither the size nor the sign of the timing change.

Motivation: [Turcu, Cornford et al. (preprint v3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC13277828/) distinguish synapses updated via nonlocal backpropagation from locally updated synapses; their evidence is not a wall-energy measurement. At the inspected [public code revision](https://github.com/DenisTurcu/psRNN/tree/b750af860a2b9e8ee87fab0f6aa4e8f73d64bdb5), [masking combines full matrices](https://github.com/DenisTurcu/psRNN/blob/b750af860a2b9e8ee87fab0f6aa4e8f73d64bdb5/src/models/hebb_ret_app_rnn.py#L312-L323) before [dense recurrent products](https://github.com/DenisTurcu/psRNN/blob/b750af860a2b9e8ee87fab0f6aa4e8f73d64bdb5/src/models/base_rnn.py#L178-L190). The new benchmark is our simplified fixed-mask test; it does not reproduce that paper or model its switching/local rule.

## Primary comparison

N=256, 32 steps × 32 simultaneous examples, fixed dense recurrence, 6.25% kept. Ratios are medians of within-block ratios to the same layout's full-gradient BLAS-and-extract control, reported for both launches.

| Selected method | Weight-gradient kernel only | Full forward/backward + requested weight gradients |
|---|---:|---:|
| Contiguous rows, BLAS | 0.104× / 0.112× | 0.791× / 0.789× |
| Same contiguous rows, individual C dot products | 0.816× / 0.912× | 0.998× / 0.976× |
| Scattered entries, individual C dot products | 0.616× / 0.638× | 1.089× / 1.082× |

The same-layout C control matters: its different timing from the row-BLAS implementation prevents attributing this to layout alone. Likewise, “weights receive fewer gradient entries” does not mean hidden states need less gradient propagation. The dense recurrent forward and state-adjoint paths are identical here. In the isolated gradient test the compiled scattered method does beat its dense control; this gain does **not** survive inclusion of the two recurrent passes on this worker. At N=128 the scattered 6.25% result is not a repeat of the N=256 sign: it comes out below the dense full-step control in both launches. Full data includes the second tested fraction (25%) and within-block variation. These are observed combined layout/kernel effects, not intrinsic lower bounds for scattered computation.

The frozen primary criterion passed by the “isolated vs full-step savings differ by at least 30 percentage points” clause in both launches. It did not pass its alternative that the isolated scattered kernel be no faster than 0.75× of dense. No method or threshold was retuned after timed outcomes.

## Correctness and cost boundary

A float32 dense tanh recurrence generates the common hidden states H and pre-activation adjoints D. All compared methods return the specified entries of HᵀD in the same order. Finite differences validated all 16 weights in a small float64 recurrence; maximum absolute discrepancy was 4.59×10⁻¹¹. All retained entries in every timed case passed against independent float64 dot-product sums from the same float32 trace (absolute tolerance 2×10⁻⁵, relative tolerance 3×10⁻⁴). We do not assert bitwise equality across reduction orders.

Timing includes the neuron-major copies and output allocation in the C route, and includes gathering in the dense BLAS route. Generated inputs, masks, initialization and compilation are outside the timing. Full step includes forward state, backward state, and requested weight gradients, **not** optimizer updates, a local Hebbian calculation, training to a target score, physical memory traffic, or energy. Counts are not CPU or chip joules. This is one shared AMD EPYC cloud worker model with one software thread in BLAS; CPU frequency and scheduler are not under our control. In particular, ratios of individual kernels should not be added to predict whole-step time across repeated cache/memory schedules.

A worthwhile next test is to preserve the same task quality and topology while changing the physical optimizer/storage layout, then measure wall joules to an accuracy target. A sparse backward kernel that still allocates the dense optimizer state is not sufficient evidence.

## Reproduce

Python 3.12, NumPy 2.3.5, threadpoolctl. GCC/OpenBLAS version and per-block nanosecond-clock-derived microseconds are in the two data files. The compiled object is not distributed.

```sh
sha256sum -c prescore.sha256
cc -O3 -march=native -ffast-math -fPIC -shared edges.c -o edges.so
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python bench.py > new_run.json
```

[Protocol frozen before timing](PROTOCOL.md) · [First launch](run1.json) · [Second launch](run2.json). Timings will vary, so byte equality is not a reproduction criterion. This empirical report adds no mathematical theorem.
