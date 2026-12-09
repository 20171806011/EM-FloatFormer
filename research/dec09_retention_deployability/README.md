# Q19: a 34-byte operator optimization is not yet a deployment saving

**Keep the compact implementation as the conservative default; do not expand
in deployment on currently archived evidence.** The published
[CPU benchmark](https://github.com/20171806011/EM-FloatFormer/tree/42535e6823a3a6412213801c7b4fc1c9726b4ea5/research/dec09_cpu_retention_cost)
established exact numerical equivalence and measured fixed synthetic
round-robin counts of 1, 2, 4, 8 and 32 queries. On that worker promotion paid
by the paired-median criterion at tested Q≥2. That does not show that two visits
are typical, that a live pool can absorb +224 bytes per record, or that sooner
CPU completion means an earlier answer.

## Public evidence audit

11 commit-pinned public aggregate/protocol files, 116,165 bytes. This is a
limited negative finding, not a claim about every unpublished experiment.

| Archive | Can reuse | Does not measure |
|---|---|---|
| CPU retention | Exact byte layouts, operator equivalence and fixed single-worker schedules | Target traffic, lifetimes or end-to-end latency |
| [Stage 10](https://github.com/20171806011/EM-FloatFormer/tree/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage10/verdict) | Native scope, 256 Gate 1 cases across 13 arms | Bundle UTC is emission metadata, not arrivals. SDR TTI 655 is an RF burst, not query traffic. Gate 2 remains sealed. |
| [Q13](https://github.com/20171806011/EM-FloatFormer/blob/b41d10d66e916ef27ea738e6067b14063635b5be/research/dec08_revision_scope/protocol.md) and [BRAMS ladder](https://github.com/20171806011/EM-FloatFormer/blob/943072eeece58fcfc34520d333a1ba75a934a39d/research/dec09_evidence_ladder/prereg-check.json) | Scripted question roles for 85 paired revision rows, 80-query repeat subsets and 35 BRAMS controls | Query arrival/retire clocks or promotion and answer durations; serial and concurrent keys label the experiment. |
| [POWDER](https://github.com/20171806011/EM-FloatFormer/blob/b25328e273cf09754103d1a74e96e969bef73548/research/dec09_powder_registered_replay/PROTOCOL.md) | Ordered acquisitions and grouped one-read forecast over 13 parents | Forecast index or source sample timestamp is not a request arrival. The 15-byte RSS cache is not the Stage 10 operator. |
| [Q5 model](https://github.com/20171806011/EM-FloatFormer/blob/3e8316a5c7e6bb92f6214224601f7727720be434/research/dec09_transient_long_cache/README.md) | Exact streaming peak vs terminal state distinction | Numbered synthetic waveform windows do not establish cache lifetimes. |

Completed answers omit silent admissions, queued and dropped offers. Even a
true marginal revisit histogram cannot establish readiness: peak bytes depend
on overlap, and wall time on scheduling and promotion.

## Runnable boundary

`policy.py` compares two fixed policies: compact every admission or expand every
admission before inspecting future queries. [Receipt requirements](RECEIPT.md)
specify complete upstream offered demand, both observed lifecycles, matched
oracle and paired target CPU/preparation/wall clocks. Missing/unmatched
responses, hidden warm-in, censoring, and altered input or truth block.
An authenticated result applies only to its measured workload scope.

**Synthetic validator exercises, not measured traffic:**

| Exact test | Offer-count histogram | Charged stage CPU, compact → expanded | Peak bytes, compact → expanded | Feasibility |
|---|---:|---:|---:|---|
| Serial lifetimes, same-tick expiry/admission | 1 with zero, 2 with two | 40 → 33 ns | 34 → 258 B | Fits 400 B cap |
| Shift one lifetime and its offers, keeping length and relative schedule | Same | 40 → 33 ns | 68 → 516 B | Violates 400 B cap |
| Serial lifetimes, one response has to wait for preparation | Same | 40 → 33 ns | 34 → 258 B | 14 ns offer-to-answer exceeds 12 ns deadline |

All three remain barred from deployment. Sixteen invalid or unauthenticated
receipt cases also block (including dropping an offered reply, substituting
capture time for a demand clock, and just renaming synthetic traffic). The
guard separately tests declared revisit limits and identical-answer checks.
No new mathematical theorem requiring Lean is asserted.

**Next measurement:** freeze one narrow target decoder workload and its
payload-and-wall limits. Independently record complete admissions and offers
with a drain, generate the numerical referee, then replay both paths on the
same intended runtime configuration. A real receipt has not been obtained.
No model, RF, sealed holdout, hardware purchase or scored CPU rerun was
performed; no claim about energy, bandwidth or deployment advantage.

## Reproduce

```sh
bash fetch.sh
python3 -B archive_audit.py | cmp - archive-audit.json
python3 -B selftest.py | cmp - selftest.json
python3 -B policy.py archive-audit.json  # BLOCKED_MISSING_OR_INVALID_RECEIPT
sha256sum -c SHA256SUMS
```

See `relevant-refs.tsv`, `sources.tsv` and `source.sha256` for commit/file pins.
Fetched upstream files need not be distributed.
