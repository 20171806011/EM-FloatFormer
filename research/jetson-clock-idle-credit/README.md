# The clock setting that looks cheaper depends on whose idle power was prepaid

**Q19 measured receipt.** For one MobileNetV2 FP16 engine on a Jetson Orin Nano, the pinned-clock run has slightly *higher* measured board-input energy per timed inference than the DVFS run. Subtract each policy's **own measured idle** from its run and pinned looks considerably cheaper. Subtract **one common** nonnegative ready-idle power instead and the ranking cannot flip for these two records. The same implementation and matched model quality are better controlled here than in a comparison between two networks; this is not a measurement of EM-FloatFormer itself.

## Sources and replay

The authors’ [original benchmark and clock comparison](https://github.com/vdavid21/edge-inference-benchmark-lab/blob/a6f8b5238fd773f6311ee6e9aee61020eed7bb0b/results/energy/summary-e3e0867e26c9.md) already distinguishes total from marginal energy and reports both. The [runner](https://github.com/vdavid21/edge-inference-benchmark-lab/blob/a6f8b5238fd773f6311ee6e9aee61020eed7bb0b/scripts/measure_energy.py) and [telemetry code](https://github.com/vdavid21/edge-inference-benchmark-lab/blob/a6f8b5238fd773f6311ee6e9aee61020eed7bb0b/framecost/telemetry.py) explain its accounting. This audit independently reintegrates the public samples and tests **common versus policy-specific baselines**, a conditional cost allocation that is not an energy-saving claim.

The nine upstream files in `sources.json` (two working and two idle power traces, two benchmark logs, two result manifests and one separate accuracy log) are pinned by commit, size and SHA-256. They are not redistributed here. Python 3 standard library only, no Jetson or GPU needed; do not pass -O. From this directory:

    python -B replay.py /tmp/jetson-clock-data --fetch > /tmp/jetson-clock-replay.json
    diff -u result.json /tmp/jetson-clock-replay.json

Drop `--fetch` for an already populated cache. All calculations use rational arithmetic until nine-decimal output. No new theorem or Lean claim.

## What is held fixed

Both traces are from the September 20 25 W configuration on the same reported board. The firmware exposes a 306–918 MHz versus a 918–918 MHz GPU policy. The latter was set using jetson_clocks, not a controlled intervention on the GPU alone. Both TensorRT logs specify the same FP16 engine file, batch-one 1×3×224×224 shape, CUDA Graph, 2 s warm-up and 120 s timed target. Both result manifests give the same 16-character SHA-256 prefix, 0ebf47890331aa59. A [separate accuracy log](https://github.com/vdavid21/edge-inference-benchmark-lab/blob/a6f8b5238fd773f6311ee6e9aee61020eed7bb0b/results/run/20260920T102737Z_bff3273/eval_trt_fp16.log) with that prefix records 58.59% top-1 and 81.04% top-5 on the same 9,000-image evaluation split. Neither energy run repeated that accuracy test or archived output vectors; both are TensorRT timing runs on random input, not identical image streams with verified predictions. Queries per second differ, so match work by **per timed query**, not by pretending total counts are equal. These are compute-benchmark joules, not end-to-end image pipeline joules.

## Independently integrated observations

For each interval, average consecutive VDD_IN readings (mW), multiply by their timestamp difference (s), and sum; this gives measured-sample integral in mJ, not a TDP proxy. Do this separately on the work and idle recordings. Let G be the work integral divided by the log's measured query count; u the work sample span divided by that count; and P the idle integral divided by the idle sample span. We use consistent mW, seconds and mJ. The idle energy is measured in a separate idle run: subtracting P×u treats that rate as the counterfactual for an equal duration, not a direct observation of an unobservable alternative.

| Raw-record quantity | DVFS | Pinned |
|---|---:|---:|
| Timed calls (both log 120.002 s) | 158,397 | 159,546 |
| Work sample span, s | 123.187 | 122.718 |
| Work integral, board J | 1,699.870807 | 1,718.702382 |
| Idle sample span, s | 30.182 | 30.264 |
| Idle integral, board J | 106.623752 | 176.305276 |
| Idle rate, W | 3.532693 | 5.825577 |
| G, gross mJ/timed call | **10.731711** | 10.772457 |
| G − P×u, above own idle, mJ/timed call | 7.984298 | **6.291597** |

The published method uses sample-mean power times the sampler's entire measured duration rather than integrating just first-to-last CSV points. Its reported gross pair is 10.7531/10.7877, and own-idle pair 7.9991/6.2982 mJ in the same order, consistent in sign. Work telemetry covers process startup, loading and warm-up as well as timed calls. There are no time-aligned start/end markers for every individual timed query in these files, so this is **not active kernel energy**. Left-end and right-end quadrature give the same qualitative order; their gross differences are +0.041269 and +0.040223 mJ, respectively. That is a sensitivity check, not an error interval or meter-accuracy certificate.

## Which question is being asked?

1. **Same standby obligation.** Charging both policies relative to the same nonnegative idle rate B gives pinned-minus-DVFS difference (Gp−Gd)+B(ud−up). Both terms have nonnegative sign here, the first strictly positive: 0.040746 mJ and a span difference of 8.540417 microseconds per call. With the DVFS idle rate as B, the difference is +0.070917 mJ. The raw rank reversal cannot be explained by subtracting a common idle baseline.
2. **Different already-paid states.** Give the pinned policy credit for fraction f of its extra standby power above the measured DVFS baseline, and leave DVFS's baseline unchanged. Then subtract f(Pp−Pd)up from the preceding +0.070917 mJ. The tie occurs at f=0.040211, or about **4.02%** of that extra rate. Giving full credit produces the measured-baseline marginal comparison above. f is an accounting choice, not a hardware property. Which baseline makes sense depends on whether the device would actually have remained pinned without this job.
3. **Fixed shared service horizon.** As a separate projection, extend each recorded saturated-window average by idling in its own chosen mode up to H seconds per query. The projected energy is G+P(H−u). Its equality point is H=738.241 microseconds, below the minimum jointly feasible H of 777.710 microseconds. Because pinned draws more idle power, it costs more on this projection for *every feasible H*, despite its smaller own-baseline marginal. This is an amortized active block followed by idle: H is not a per-query latency, and we did not run intermittent inference, observe transitions or measure a new duty cycle.

One sequential run per arm on one board; the recorded provenance flags the generating checkout as dirty. The tiny gross difference (0.38%) is descriptive and not resolved against run-to-run variation, thermal order, instrumentation bias, or a clock transition cost. VDD_IN is an onboard input rail, not an integrated AC meter or host-side measurement; the upstream report's wall readings are snapshots and do not establish per-job wall joules. A new controlled deployment test should specify whether its high-idle state would exist without the job, match deadlines and end-to-end task outputs, alternate repeated runs, and record complete power traces on the intended boundary.
