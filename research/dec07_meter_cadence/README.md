# How a power logger can hide a small inference-energy change

**Result.** In Lenovo's published MLPerf Inference v5.1 B200x8 power submissions, retaining only one second of meter information every 10 seconds produced a **5.10% 95th-percentile integration error** on 20-second windows, compared with the same logs integrated at native cadence. On ten-minute windows it was **0.76%**, but one phase still erred by 2.00%. Randomly moving the read within each interval did not reliably cure the short-window error at equal sample count.

## Source and comparison

We replayed eight links from [MLCommons' v5.1 release](https://github.com/mlcommons/inference_results_v5.1/tree/5ea4f62ef62536e6bf4d78a9b440fb9035ddfb4a/closed/Lenovo/results), two Lenovo B200x8 configurations and Llama 3.1 8B/405B plus Llama 2 70B under Server/Offline. One pair of 70B Offline submission entries has identical meter *and* detail logs; it counts once. This leaves seven unique measured traces, not seven independent devices. All seven have a VALID LoadGen status. Only intervals within the official power markers enter the calculation. The logger samples at approximately 1 s, with aggregate Watts matching the sum of the three channels when present. These are reported load-side meter values, not GPU-only telemetry. No claims are made about an unmetered component or other server systems.

The [frozen protocol](protocol.md), SHA-256 `443b158ed1886e691198794cc77bd2b9c3713a20d25af813e6386f0144d1d6bb`, compares piecewise-linear integration of the native timestamped meter data with sparse sampling of its 1 s bucket means. Omit incomplete tail windows. Within each h-second stratum keep one such mean and multiply by h. Fixed phase uses the same offset in every stratum, repeating over **all** possible phases. Jitter chooses uniformly and independently within each stratum; its pooled absolute error used 1,024 seeded draws per window. Conditionally on each archived trace, jitter is unbiased by averaging, but its variance need not be smaller than that of a uniform once-chosen phase for a given waveform. Neither mathematical property substitutes for a hardware test at the intended cadence.

## Results

Absolute integration errors in percent relative to native-cadence integration after deduplication:

| Window | Retained cadence | Windows | Fixed-phase p95 | Fixed-phase maximum | Jitter p95 |
|---:|---:|---:|---:|---:|---:|
| 20 s | 2 s | 826 | 0.724 | 2.022 | 1.050 |
| 20 s | 5 s | 826 | 2.783 | 11.178 | 2.912 |
| 20 s | 10 s | 826 | 5.096 | 28.141 | 5.039 |
| 600 s | 2 s | 26 | 0.090 | 0.124 | 0.189 |
| 600 s | 5 s | 26 | 0.469 | 0.630 | 0.520 |
| 600 s | 10 s | 26 | 0.763 | 2.004 | 0.899 |

**Sign sensitivity.** Scale the same measured power waveform by 0.973 to create a *counterfactual* population with exactly 2.7% less energy. Compare the scaled and unscaled versions across all independent choices of sampling phase, not actual alternative runs. With a 10 s cadence the lower-energy version was incorrectly estimated as at least equal in 6,977/82,600 pairings (8.45%) for 20 s windows and 4/2,600 (0.15%) for 600 s windows. One 405B Server run supplied 5,765 of the 6,977 short-window reversals. These proportions are conditional on this selected set, not probabilities for new platforms. The chosen 2.7% effect size illustrates the median GPU-only result reported by [LLM-PowerTrace Figure 34](https://arxiv.org/html/2610.38315v1); it is **not** measured here, and the metering boundary differs.

**Design implication.** For a low-single-digit cache or evidence-policy claim, use cumulative joules at shared run boundaries when verified available, or integrate timestamped native samples. Match quality, offered workload and warmup. Avoid picking a 20-second window and relying on a sparse spot reading even if runs are repeated. Longer blocks reduced sampling error here, but do not remove drift or confounding. The native log is the reference for this thinning audit, not independently validated high-frequency electrical truth. We did not measure application correctness, FP8 policies, emissions, or new hardware.

## Reproducibility

```sh
python3 fetch.py
OPENBLAS_NUM_THREADS=1 python3 replay.py > /tmp/power-cadence.json
cmp results.json /tmp/power-cadence.json
python3 audit.py
```

Python 3.12, NumPy 2.3.5. All source files pinned and hashed. Two replays were byte-identical; 16 clipped integrations were independently checked with exact rational areas. This is an empirical reprocessing of public metered data, not a new formal theorem or Lean result. The raw logs remain with MLCommons.
