# Dense I/Q: independent sealed CPU evaluation

[Prelock](BLIND_PRELOCK.md) · [17-file freeze](BLIND_FREEZE.json) · [draw commitment](BLIND_COMMITMENT.json) · [full anonymized result](BLIND_RESULT.json) · [source screen](SOURCES.md)

**Scope.** This independent synthetic test does not run Linux G2, consume a
recording, fit a parameter, or change any prior verdict. The synthetic projection
has 64 populated rows and 52 zero-padded rows in a 116-row BF16 wire frame.
The main packet is larger than the input. Both readers use identical main
and reference bytes. “Swap” is a swap of the planted code at two physical sample
intervals in a simulation, not a transmission or receiver run. Physical, hybrid
and four-billion-parameter performance are untested.

## Replay the public checks

Linux x86-64, CPython 3.12, NumPy 2.3.5 and libseccomp.so.2. No GPU, weights,
network or writable repository needed. From this directory:

```sh
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 MALLOC_ARENA_MAX=2
python3 -I -B custodian.py --manifest | cmp - BLIND_FREEZE.json
python3 -I -B test_custodian.py -v
python3 -I -B audit_result.py
```

The first checks the exact precommitted source set. The second exercises eight
invariants, negative controls and isolated non-decision handshakes. The third is
a post-run accounting checker: verifies aggregates, byte ledgers, source locks,
raw thresholds and endpoint accounting, including eight negative mutations.
It does not recover the private inputs. To exercise the complete pipeline on
**a different, public deterministic demonstration**, use
`python3 -I -B custodian.py --replay`; it is not the confirmation or a
credential to reproduce its hidden pages. No results of that demo enter the table.

The one-shot run used `--prepare PRIVATE_DIRECTORY`, published the commitment
to the coordinator, then `--confirm PRIVATE_DIRECTORY` once, using an
owner-only directory outside the archive. The salted hashes attest the
coordinator's existing record; public readers cannot infer chronology from
the hashes alone. The internal journal commits raw input and sealed-prefix
digests, replay digests, one external query and actual bank per invocation and
its serialized reply, before advancing. No archives from earlier blinded trials
participated. Trial units are nine independent synthetic source draws, comprising
five paired scenes and four additional controls. A repeat in reverse order is
not an additional independent recording.

## What the single run did and did not show

The independent integer oracles agreed across 7,424 complete candidate lags for
each of 56 page/reference cells (415,744 windows, 141,204 energy-eligible).
All 36 present and 20 absent cells were resolved. Minimum positive
squared score / gap was 0.998048 / 0.164661 on the primary and
0.973748 / 0.142393 on the stress pages (rounded). The maximum absent
score was 0.097206 or less. No page collided by SHA-256 with a dev original.
All 64 raw-row byte strings differed on every page. Consequently the unchanged
legacy reader returned NO_STRICT_QUIET_MAJORITY on **all 112** requests:
zero hits, but also zero false alarms. Abstention alone is not evidence of search.

| New reader, by requests (not independent trials) | 10 fixed-length twin pages | 4 duration/count controls |
|---|---:|---:|
| Positive requests, right unique event and exact onset | 60/60 | 12/12 |
| Absent requests answered in error | 0/20 | 0/20 |
| Grid containing the entire true support and no other | 60/60 | **10/12** |
| Exact stop by start + 769 | 60/60 | **0/12** |
| Exact stop, fitted separately conditional on chosen start, phase, sign | **10/60** | **6/12** |
| Both edges within 64, derived / measured | 60/60 · 60/60 | 12/12 · 12/12 |
| A vs 2i·A stay; A vs B true switch | 20/20 · 20/20 | 4/4 · 2/2 |
| Reversing the query sequence gives byte-identical replies | 10/10 pages | 4/4 pages |
| Same query follows the swapped event in the other page | 30/30 | n/a |

The 72 positive deliveries per reader correspond to **24 distinct planted
page/target occurrences**; gauge and ordering replicate some of them. All
40 missing deliveries include a genuine nonproportional no-match code, or a
template absent on a particular control. There is no confidence claim about
general population rates. The two reader orders were fresh processes; the
reference bank was not shared across these repeats, but recomputed exactly.

The measured stop on fixed-length positives had MAE 1 sample (signed −2 to
+5); on controls its MAE was 0.5 (−1 to +1). In comparison, using the fixed
width on controls gave MAE 13⅔ (−18 to +19); it remained inside ±64 despite
**not getting a single changed-length end right**. This is why endpoint
accuracy and grid coverage are not interchangeable with locating the onset.
The supplementary estimator is not a free-standing detector: it conditions on
a start selected with a 769-sample template. The primary protocol still uses
that known template extent and accepts one unique occurrence per query, not
an arbitrary repeated-pilot stream. Order agreement alone is also vacuous
for an always-abstaining comparator.

## Actual cost and limits

The main prefix is 593,920 B per 65,536 B page (9.0625×). The four-way replay
per page used the **same sealed prefix**, not a second encode. Each 6,152 B
external reference became a fresh 1,310,720 B bank (213.056×), 293,601,280 B
of banks total into the readers. No reuse or compression benefit was assumed.
There were 756 links in the private hash-chain journal. All 294 cold children
passed the post-import OS restrictions with denial probes, then exited 0.

| Child role | Processes | User + kernel CPU s | Max individual RSS KiB | All pipe bytes including control |
|---|---:|---:|---:|---:|
| Synthetic main | 14 | 2.492368 | 34,460 | 9,233,392 |
| Reference-only, cold | 224 | 47.188557 | 46,184 | 294,995,456 |
| Legacy | 28 | 13.297180 | 34,460 | 163,438,968 |
| Dense | 28 | 6.452729 | 38,456 | 163,447,208 |

All pipes combined carried **631,115,024 B**, counting each producer→custodian
and custodian→reader link, not 631 MB of unique information. The reference
compiler consumed more CPU than either reader. These totals include repeated
process startup and validation and are **not** production latency estimates.
The loop took 79.540 s wall and approximately 79.780 CPU s (including 10.349 s
custodian CPU); custodian max RSS 34,460 KiB. The 2,999,984,128 B Linux address
limit applied independently to each process, not as a global RSS/commit limit.
This excludes the separate dev run, unit tests, interpreter startup for the
custodian, and pre/post-administrative work. See the JSON for exact counts.
No GPU or CU, no external compute runtime, no training, no selection.

No two swapped main packets were byte-identical. No information-loss claim,
power-only attribution, general measured-tail guarantee, real-encoder success
or real-data claim follows. The next physical attempt needs the actual pinned
producer **and** vetted independent recording provenance; this result does not
replace either gate. No further synthetic expansion was performed.
