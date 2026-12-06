# Power is not energy per answer: a trace-level MLPerf replay

The same eight-B200 system drew roughly **10.4 kW** in all four submitted
Llama 2 70B entries. The Server entries nevertheless used about **4.5%
more measured system energy per completed sample** at their published
operating points than Offline, because they completed fewer samples per
second. Also, the two Offline accuracy tiers use byte-identical power,
performance-detail and performance-summary files. Counting the four rows
as four independent performance/power measurements would be wrong.

This is a replay of one Lenovo closed submission, not a new hardware run
or a survey of all MLPerf systems.

| Scenario | Accuracy tier | Mean W | Completed samples/s | J/sample | J/output token |
|---|---:|---:|---:|---:|---:|
| Offline | 99 | 10401.0 | 376.512 | 27.6246 | 0.10107 |
| Offline | 99.9 | 10401.0 | 376.512 | 27.6246 | 0.10107 |
| Server | 99 | 10442.3 | 361.47 | 28.8883 | 0.10531 |
| Server | 99.9 | 10434.7 | 361.62 | 28.8554 | 0.10518 |

The labels 99 and 99.9 denote MLPerf accuracy tiers relative to reference
performance, not percentages of requests with correct answers.
The Offline accuracy summary scores are identical but their accuracy log
hash strings differ; this audit does not deduplicate the accuracy runs.
The meter and performance files of the two Server entries differ, but
there is one trace per Server entry, not replicated inference per setting.
The difference between the two Server energy figures is about 0.11%;
it cannot be attributed to the quality tier or interpreted as a reliable
gain without independent repeats and controls.

## Sources and reconstruction

- [MLPerf Inference v5.1 results](https://docs.mlcommons.org/inference_results_v5.1/).
- [Pinned submission](https://github.com/mlcommons/inference_results_v5.1/tree/5ea4f62ef62536e6bf4d78a9b440fb9035ddfb4a/closed/Lenovo/results/SR680a_V3_B200SXMx8_TRT)
  and [system description](https://github.com/mlcommons/inference_results_v5.1/blob/5ea4f62ef62536e6bf4d78a9b440fb9035ddfb4a/closed/Lenovo/systems/SR680a_V3_B200SXMx8_TRT.json).
- [Pinned MLCommons submission checker](https://github.com/mlcommons/inference/blob/50de99161e33f32b569c7a00b6ccf56f274d418d/tools/submission/submission_checker.py#L1822-L1870)
  defines the positive total-W samples strictly inside LoadGen's reported
  power interval and their arithmetic mean. The matching LoadGen version
  is recorded by the detail logs. [MLCommons](https://mlcommons.org/benchmarks/inference-datacenter/)
  describes the scope as full measured system power, not device TDP.

Use each run's actual window, not its entire meter file or its ranging
pretest. The parser verifies scenario and validity, checks completed
throughput against detail logs within reported precision, and uses the
published summary throughput for J/sample = W/(samples/s) and
J/output token = W/(output tokens/s). Scheduled request rate is not the
denominator. These are derived rates, not per-request power traces.
Shifting both meter boundaries by a second changes mean power by at most
1.13 W in these logs. This is a window-sensitivity check, not a confidence
interval or a meter calibration claim.

## What this means for EM-FloatFormer

Server and Offline intentionally use different scheduling and latency
requirements. This comparison is descriptive across two operating points;
it does not isolate an intervention at fixed reliability. For a controlled
comparison of cache, extra observation and readout, fix the input trace,
accuracy and p99 latency requirements, and the metering boundary. Use
randomized repeated measurements of each policy. Report energy per completed
answer alongside the error and latency distributions; if actual correct
answers are measured on the run, separately report energy per correct
answer. Keep any radio or off-system sensing cost separate unless the meter
covers it. Deduplicate identical traces before counting replicates. A GPU
TDP or a FLOP reduction is not a measurement of any of these quantities.

## Reproduce

Run fetch.sh from a scratch data directory (17 pinned files, a few MiB),
then run verify.sh with that directory as its argument. The verifier checks
all SHA-256s and reproduces results.json with Python's standard library.
Published meter logs are not redistributed here. No new mathematical
theorem is used and no Lean formalization is claimed.
