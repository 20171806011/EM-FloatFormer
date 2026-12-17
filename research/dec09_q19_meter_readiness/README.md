# Q19: meter-ready event adapter for the matched 34-byte decoder workload

**Ready to hand to a metered Linux host; not an energy result.** The pinned
[42535e6 experiment](https://github.com/20171806011/EM-FloatFormer/tree/42535e6823a3a6412213801c7b4fc1c9726b4ea5/research/dec09_cpu_retention_cost)
has callable `fixture()`, `workload()`, native reference and compact decoder, but
its published CPU/time JSON has **durations**, not the absolute monotonic
start/end markers of a captured meter stream. Its existing trace cannot be
joined retroactively with energy. The cloud workspace exposed no
`/sys/class/powercap` directory and no independently obtained meter receipt.
No sensor/device was connected, read or configured here. No CPU or energy
benchmark was launched. The shipped synthetic tests never call `run-external`.

## What this removes from the external operator's work

The operator no longer needs to rewrite the decode loop, make A and B event
lists manually, or decide after capture how to align meter samples and score
missing data. The run adapter hash-checks and imports unmodified upstream
functions. It uses the original 64 wire packets and the registered prefix
$Q\in\{1,2,4,8,32\}$ of the original query set; the inputs have the same archived
canonical hashes. Both arms retain **34 bytes** and call the same pinned
round-robin `workload`:
- A: Stage 10's pinned native reference `apply_diagonal_operator`.
- B: the specialist `compact` from the pinned experiment.

At lock time specify $R$, even number of matched pairs, sampling limits and
one fixed slot length. Each paired slot completes exactly $64QR$ answers
with identical packets, probes and canonical outputs. Order is AB, BA,
repeated. Selected full-array correctness is verified before metered slots,
and each finished pass is checksum-checked after its slot. The retained
format experiment keeps the 258-byte promotion path **out**; it is not this
A/B head-to-head. Two slots run the common synthetic `fixture()` preparation,
two are idle without decode or preparation. Machine startup, imports,
correctness checking, warmup, and checks inside the unscored guards are not
charged. Preparation here is the literal warmed engineering input generator
and quantizer, not RF preprocessing, cold launch, or a measured live demand
profile.

Each slot has two boundary pairs: fixed-length common-estimand
`slot_start_ns,slot_end_ns`, and the actual work-only
`work_start_ns,work_end_ns`. The worker sleeps for the padding;
unequal active durations are expected and are not turned into equal wall
times by deleting samples. The equal-duration estimand counts padding on
both arms; the work-only estimand counts the actual shorter or longer run.
Idle uses only the fixed slot, is reported separately, and is **not**
automatically subtracted. The worker locks a full deterministic schedule,
fails a missed/overrunning slot, and writes the event receipt only after the
collection windows. The meter must collect continuously before the first
and after the last slot, including throughout guards.

## Meter contract and permitted conclusions

The checker needs *unwrapped, reset-free cumulative drawn energy* from
one declared meter and scope, not watts, bare CPU time, or stitched
independent run totals. Package energy and whole-system wall energy are
different reported variables and may not be combined. Linux PowerCap's
[`energy_uj` and range semantics](https://www.kernel.org/doc/html/v5.8/power/powercap/powercap.html)
motivate the `uJ` adapter unit, not a claim that every machine exposes a
package counter or that other domains are included. The checker never
unwraps silently. Provide the meter's calibrated unit, reported cumulative
error bound, and trustworthy upper power bound in the lock. Accepted
units are **J, mJ, uJ, Wh**, read as exact integers/decimal strings and
converted to J; report values are exact rational strings when necessary.
Instrument provenance, calibration, wrap/reset handling, update or transport
delay bounds and meter scope must be established independently. A unit
string, instrument name or file digest is not that evidence.

The worker uses Linux `CLOCK_MONOTONIC` with boot ID and time namespace
in its domain receipt, not wall UTC. Supply each raw cumulative value
with a certified host-clock acquisition interval `[lo_ns, hi_ns]` that
covers counter refresh time, transport/acquisition and synchronization
error where applicable. A sidecar using the same clock may record an
actual bracket; a foreign device clock needs an independent mapping to
that host's monotonic domain with bounded error. Host receive time without
a bound to the physical counter sample, or a mere UTC/boot label, does
not qualify. An epoch change, unknown clock alignment, missing interior
samples, boundary gaps, possible resets, scope/unit changes or lost tasks
are failures, not interpolation opportunities.

For block endpoints $b,e$, let $C(t^-)$ be the last cumulative sample
certifiably no later than $t$, and $C(t^+)$ the first one certifiably no
earlier. With calibrated per-value absolute counter error $\eta$, the
receipt bounds block energy by the intersection
$$
 [C(e^-)-C(b^+)-2\eta,\; C(e^+)-C(b^-)+2\eta]
 \cap[0,P_{\max}(e-b)].
$$
Here the power cap is an upper limit on the scoped draw, not an assumed
constant; the right endpoint converts elapsed nanoseconds to seconds.
The brackets must be present and close to both boundaries; the checker
also rejects excessive gaps/overlapping timestamp uncertainty throughout
the supplied stream. This uses monotonicity, not artificial linear
interpolation. If a paired difference interval includes zero, the joined
receipt does not determine its sign. Results on an actual qualified target
would still be scoped package/wall paired differences, not CPU-only draw,
a lifetime/traffic decision, or a population claim. Use the same meter
duty and background controls for both arms; metering and other tasks
inside the metered scope may themselves draw power. The analysis CLI
labels foreign-form receipts `EXTERNAL_RECEIPT_REQUIRES_ATTESTATION`.
It cannot attest physical origin or protect against a fabricated stream.

## Reproduce locally without a device

```sh
# /path/to/pinned includes the archived benchmark.py and source/contracts.py.
python3 -B meter_ready.py pin-check /path/to/pinned
python3 -B selftest.py | cmp - selftest.txt
python3 -B selftest.py --emit /tmp/sim-receipts
python3 -B meter_ready.py ingest /tmp/sim-receipts/{lock,events,counter}.simulation.json
sha256sum -c SHA256SUMS
```

Recover the unchanged inputs from the
[pinned benchmark](https://github.com/20171806011/EM-FloatFormer/blob/42535e6823a3a6412213801c7b4fc1c9726b4ea5/research/dec09_cpu_retention_cost/benchmark.py)
and the
[pinned native contract](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/common/contracts.py);
place them at `benchmark.py` and `source/contracts.py`. The pin check simply
hashes the existing files; do not run the original benchmark to generate
missing meter timestamps.

## External work order (not run here)

1. Predeclare scope, hardware and actual meter limits. The following
   example time sizes are placeholders to set **before** scoring, not
   measurements. Change them if the target's task duration or metering
   resolution requires it. Never adjust a template from the more favorable
   arm after seeing results.
2. Plan on the destination Linux clock, start the existing authorized
   meter logger before the worker, and keep it running through the guard
   after the last slot. The adapter does **not** start or read the meter.
3. Import the resulting cumulative stream using the `counter.simulation.json`
   schema (only real attested metadata/counter values may use
   `kind: external_counter`). Join its lock digest, clock identity,
   meter identity and scope to the worker receipt. An invalid/incomplete
   receipt stops comparison rather than salvaging the fastest pairs.

```sh
clock=$(python3 -B meter_ready.py clock-id)
python3 -B meter_ready.py plan --q 8 --pairs 4 --repeats 8 \
  --slot-ns 2000000000 --guard-ns 400000000 --start-late-ns 50000000 \
  --max-gap-ns 100000000 --scope cpu_package --counter-unit uJ \
  --counter-error "$CALIBRATED_COUNTER_ERROR" --max-power-w "$SCOPED_UPPER_POWER_W" \
  --clock-id "$clock" --trial-id "$TRIAL_ID" --meter-id "$METER_ID" > lock.json
# Independent counter logger already armed; TASK_CPU is the predeclared allowed CPU.
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 \
  taskset -c "$TASK_CPU" python3 -B meter_ready.py run-external lock.json pinned > events.json
# After the meter has captured the final post-slot bracket, assemble counter.json.
python3 -B meter_ready.py ingest lock.json events.json counter.json > bounded-report.json
```

The synthetic suite exercises all four units, distinct equal-slot and
active windows, preparation, idle, AB/BA marks, uncertainty brackets, and
rejection of 17 malformed cases including missing endpoints and literal
dropped samples. It uses invented rates and no workload timings. No hardware
energy/elapsed-time result or deployment conclusion is present.
