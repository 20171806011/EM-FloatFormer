# Decide whether to read again before seeing the new anchor

On the previously archived WiAR replay, a selector trained to forecast
how many answers would change did not choose useful measurements.
At equal read budget, old spectral drift outperformed that selector
and also the learned net-benefit selector. It did not reliably route
every test condition. There is a large gap to knowing which reads help.

## Setup

Use the same fitted no-read prediction and one-anchor shaped correction
as the [parent WiAR replay](../dec06_wiar_shaped_update/README.md);
switch **per packet opportunity**, not per panel. All 29 overlapping
panels of a packet receive the chosen operation. Utility is the number
of entirely correct sorted panels relative to no read. Candidate
selectors see only the old normalized magnitudes, old amplitude
thresholds, and the mean of the previous four frames. No candidate
sees the future anchor value or targets when allocating reads.

Learned routing labels come from out-of-person predictions over
B/D/E/F (leave out each volunteer when generating that volunteer's
training labels). The final read/no-read prediction models use all
B/D/E/F; A and C are excluded from all fits in this run. These are
held-out volunteers for this routing fit, not newly collected or
never-previously-inspected data. Pre-run protocol digest:
`15489a4e828affaffeb37b82b9a754afb7c7bf8f587591ed4e77a72ebd58bdb8`.

The half-budget chooses 401 of 802 opportunities for A and 315 of
631 for C at each lag. Ties use the input order specified by the
parent decoder. Use the exact expected value of a uniform
budget-matched sample, not a favorable seed. An always-read score
uses twice the budget (or one more than twice); the outcome-aware
oracle uses the same budget but sees both potential outcomes, so
is only a hindsight ceiling. This addresses a setting where two
actions (skip, measure the one available anchor) are both scored using
recorded data; it is not online randomized logging or causal evidence
from a deployed logging policy. For that distinction see
[Dudík et al., ICML 2011](https://icml.cc/2011/papers/554_icmlpaper.pdf).

## Result: counting changes routes poorly

Numbers are net additional **fully correct panels** relative to no read,
not changes in percentage. The same packets and budget are used by
all columns except the always-read comparison.

| Packet lag | Volunteer | Expected random | Predicted changes | Predicted net benefit | Old drift | Hindsight oracle |
|---:|:---:|---:|---:|---:|---:|---:|
| 1 | A | 1089.5 | 1016 | 1185 | 1278 | 2775 |
| 1 | C | 678.9 | 728 | 649 | 832 | 1998 |
| 4 | A | 1474.5 | 1419 | 1858 | 1571 | 3773 |
| 4 | C | 557.6 | 458 | 452 | 493 | 2112 |
| 16 | A | 1462.0 | 1196 | 1420 | 1637 | 3677 |
| 16 | C | 451.3 | 587 | 600 | 508 | 1943 |

Old drift compares the old frequency amplitudes to the previous
four-frame mean. It beats expected random in 5/6 cells, fitted net
benefit in 4/6, and predictions of change in 5/6. At lag 4 on C,
all three old-only selectors are worse than random. Across the six
descriptive cells, selecting by predicted change gives 5,404 net
fully correct panels versus 5,713.8 expected random; old drift gives
6,319, and the hindsight ceiling is 16,278. Old drift still selects
491 measurements with negative net packet benefit out of the 2,148
lag-by-packet slots. The same packet may recur at different lags and
each panel overlaps others. Do not read these as independent trials
or give a significance claim from these pooled counts. A future test
should reserve untouched conditions and enforce an online read budget
rather than a batch quota.

## Verification

```sh
lean --trust=0 -DwarningAsError=true Gain.lean > /tmp/verified-gain.log
cmp /tmp/verified-gain.log lean.log
OPENBLAS_NUM_THREADS=1 python3 route.py /path/{A,B,C,D,E,F}.rar > /tmp/replayed-route.json
cmp results.json /tmp/replayed-route.json
```

Archive SHA-256 values, eligible opportunity counts, read/skip
comparisons and activity totals are recorded in results.json.
All six no-read and all six always-read totals match the pinned parent
experiment. Three Lean 4.19.0 declarations check the bookkeeping:
new correctness minus old correctness equals help minus harm;
a **change in correctness** is not a signed benefit; lists aggregate
the identity. Whether the underlying answer changed is a separate
Python field and can occur even if correctness did not change. Model
fitting and CSI replay run in Python; no extra real read, wall energy,
or GPU performance was measured.
