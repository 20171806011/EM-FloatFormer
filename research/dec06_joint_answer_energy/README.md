# How much extra energy is a better receiver answer worth?

From the existing WiAR replay, **one useful anchor versus no new reading**
has much more room to justify its energy than a more complex correction
using the **same** anchor. The exact archived panel counts, temporarily
treating all answers as on time, give these break-even increases in total
energy:

| Archive / lag | Common anchor vs no-read | Shaped vs common, same anchor | Shaped vs common if up to ceil(1% of offered panels) are late |
|---|---:|---:|---:|
| A / 1 | 30.45% | 3.27% | 0.43% |
| A / 4 | 46.56% | 1.56% | -1.07% |
| A / 16 | 59.30% | 2.25% | -0.89% |
| C / 1 | 33.61% | 0.34% | -3.09% |
| C / 4 | 23.48% | 4.12% | 0.33% |
| C / 16 | 24.12% | 1.83% | -2.47% |

The last column is a **sensitivity scenario**, not an observed deadline
rate. Assume common is always on time and lateness may hit precisely the
shaped arm's correct panels. Negative values mean a potential energy
saving would be required for a guarantee, not that the shaped method was
measured to be worse. At C lag 1, shaped gets 5,353 correct versus
5,335 correct out of 18,299 panels; 18 late but otherwise correct shaped
answers would already erase its advantage at equal energy.

The [pinned WiAR results](https://github.com/20171806011/EM-FloatFormer/blob/f29375cb9487c0f6182da27cdebdd99614a0a79c/research/dec06_wiar_shaped_update/results.json)
give these counts without rounding the accuracy percentages. Each read
feeds 29 overlapping panels. Offer an identical task schedule and charge
the anchor once per opportunity, not once per panel. None of these data
measure energy, wall-clock decision times, or independent physical
recordings from a new device. Do not turn a headroom number into measured
savings.

## Sharp joint-outcome check

For a measurement window write E for energy and J for answers that qualify.
For positive J in both arms, candidate E1/J1 beats baseline E0/J0 iff
E1*J0 < E0*J1. Define qualifying as correct **and** on time on the same
request, and include correct evidence attribution if the task requires it.
Include energy for work that missed a deadline or did not qualify.

If only N offered requests, C correct and T on time are known, the joint
count is between max(0,C+T-N) and min(C,T). These are sharp endpoints:
the four cells for a proposed J are J, C-J, T-J, and N-C-T+J. With no
cross-policy pairing restrictions supplied, the worst comparison uses
the baseline's largest joint count and candidate's smallest; the best
uses the opposite. Zero qualifying answers have no finite per-qualifying
metric. Passing separate marginal quality and latency requirements is
not evidence of a particular joint rate. For instance, even with both
marginals at 95% for both arms, consuming 3% less total energy can lead
to either 2.39% *more* or 8.11% *less* energy per qualifying answer.
The report's lower/upper endpoints do not depend on an independence assumption.

## A small measurement worth doing first

1. Freeze the same offered capture stream, task IDs, arrival schedule and
   per-request deadline. Use decoded trial as the grouping unit; no
   independent confidence interval over the overlapping panels. Compare
   conventional CPU no-read versus matched common correction before
   testing matched shaped correction. Keep clock, threads, warmup and
   other software identical; measure order-balanced matched windows.
2. Measure whole-window host energy on a verified boundary (for example,
   logging AC meter covering the host). Start accounting before the first
   timed offer and finish after the common fixed drain horizon; separately
   record setup policy and keep it the same. Include idle, missing,
   wrong and late work that consumed energy. If a physical observation
   uses a separate radio, include it in a matched meter boundary or
   report separately; replaying from cache measures CPU-side work only.
3. Do not treat component power as whole-system energy. As a reference,
   [MLPerf replay](../dec06_mlperf_energy_replay/README.md) recovers the
   run-local total system power from meter files. [Hossen et al.](https://arxiv.org/html/2610.23249v1)
   find different GPU-component energy at the same 25% fallback fraction
   (Qwen confidence 8.93 kJ, random 8.50 kJ); those numbers are not a
   CPU, AC, or EM-FloatFormer result.

The new trace checker accepts two arms in one JSON file:

    {
      "baseline": {"whole_window_joules":"20.1","requests":[
        {"id":"A/1/1","offered_ns":0,"deadline_ns":100,"finish_ns":80,
         "correct":true,"evidence_correct":true}]},
      "candidate": {"whole_window_joules":"19","requests":[
        {"id":"A/1/1","offered_ns":0,"deadline_ns":100,"finish_ns":null,
         "correct":false,"evidence_correct":false}]}
    }

    python3 budget.py --trace trial.json --require-evidence

An unfinished request still needs a row with null finish. Include venue
and metering context in experiment notes; the checker does not validate
the meter or prove the window was controlled. Supply an eligible correct
abstention as correct only if the predefined scoring rule permits it.
Exact energy ratios are serialized as rational strings. The trace schema
uses time relative to the common start, not machine wall-clock offsets.

## Verify

    LEAN=/path/to/lean ./verify.sh

Python retrieves and hash-checks the prior pinned results, evaluates six
exact-count scenarios, and checks 246,015 finite overlap cases plus a
paired deadline reversal. Lean 4.19.0 at trust zero checks the integer
table construction, marginal bounds, cross-product ordering and reversal
arithmetic in four declarations. This report neither runs a new physical
meter test nor estimates actual WiAR deadline misses.
