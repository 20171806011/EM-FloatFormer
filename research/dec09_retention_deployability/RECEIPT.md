# Q19 closed-burst measurement receipt v1

Two implementations of the **same 34-byte Stage 10 numerical operator**, not a
generic trace or a new RF experiment. The decision is per locked workload
class: retain compact for all admissions, or promote all before knowing their
query counts. Do not use realized counts to select records. Expand-on-Nth-query
would need a separately locked third arm; the two-arm table cannot simulate its
delay.

## Independent inputs

| Owner | Required information |
|---|---|
| Upstream intake / demand logger | Before treatment and trial: freeze window, warm-in rule (v1 requires verified empty start), complete retire/drain and declared caps. Supply every admission, including zero offers, with parent, admission and expiry timestamps, canonical 34-byte record digest and every offered query ID, immutable query digest and intended arrival-time offset. Right-censored cannot become zero-use. |
| Independent numerical referee | Canonical expected output digest keyed by record/wire/query ID/query digest; define array dtypes/shapes/byte order before hashing. This is operator correctness, not independent waveform truth. |
| Paired target-runtime measurements | Lock target environment, caller/batch/worker rules and builds. Replay the same relative offered schedule and expiry across isolated arms. Measure actual preparation completion and preparation thread CPU, and per query echoed offer, compute start, answer-to-caller completion and thread CPU, with input, path and output digests. Time from planned shared availability, not eventual dequeue or compute start. |
| Independent evaluation owner | Authenticate canonical digest of the assembled independently sourced trace. Neither aggregate outputs nor a self-authored digest authenticate all demand or truth. |

If slower outputs prevent later submissions, a controlled open-loop replay
does not identify policy-invariant user behavior. Log or replay independently
offered demand and state its intended scope; include arrivals during preparation
and offers after the report window for admitted records through expiry. The v1
interface requires complete lifetimes and complete outputs, not silently
adapted timeout, drop, reordering or allocation policies.

## Machine interface and scoring

`selftest.build` supplies all exact field names and examples. Top-level
`schema: emff.q19.closed-burst.v1`, `kind`, `prospective_lock`/SHA-256, `cohort`
and `records`. See `inventory_view` and `oracle_view` for hashes of the two
independent file views after exact keyed join. Canonical JSON uses sorted keys,
ASCII escaping, no optional whitespace, and retained array order. Use
`--approved-sha256` only with the value independently authenticated from the
evaluation owner, never the submitting report/checker or a synthetic control.
Digest verification cannot itself establish authentic clocks or a truthful
fingerprint. This tool cannot alter service configuration. Synthetic data is
always barred from making a deployment recommendation.

Wire is held from admission until preparation completes. Expanded atomically
replaces it and remains until expiry, as does the unexpanded alternative in
its run. Lifetimes are half-open `[admit, expire)`. Same-tick events have one
net transition: expire/release old before new capacity is charged. If the
actual implementation retains both forms across queries, that is a different
scope. The cap concerns retained packet payload; scratch, driver buffers,
language runtime overhead and RSS need separate evidence.

Compare summed CPU on named stage operations, **preparation and every offered
read**, including preparations for records that never receive a query. This
does not include other uninstrumented scheduler/network/background work.
Use per-offer wall time from common offered availability to answer, including
preparation wait. Report worst, nearest-rank empirical p95, paired slower/
faster counts, and per-parent CPU. Fixed expansion is eligible on an authenticated
panel only if it matches the oracle for every offer, satisfies predeclared
maximum offers per record, peak bytes and hard wall deadline, and strictly
lowers the charged CPU. No population confidence or cross-machine inference.
