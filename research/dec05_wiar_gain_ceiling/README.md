# How much an oracle can fix with one common gain

Can an improved gate fix the previous single-anchor update, or has the
update operator itself run out of room? On a new WiAR B archive, a perfect
choice of whether to use the observed gain reaches only **40–41%** whole
panel accuracy. Even an oracle allowed to choose the best common gain
*after seeing all the answers* reaches **61–64%**, not 100%. Allowing a
different oracle gain for each panel gets to **83–84%**, but that is no
longer one common corrected representation.

| Lag (valid frames) | Retain old | Apply real anchor gain | Hindsight: use or retain | Best shared gain | Separate gains by panel |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1  | 21.04% | 35.14% | 41.07% | 61.44% | 84.10% |
| 4  | 16.76% | 36.26% | 40.99% | 63.01% | 83.99% |
| 16 | 13.93% | 36.52% | 40.49% | 63.73% | 82.74% |

There are 868 opportunities at each lag, with 29 overlapping panel
targets per opportunity. The equal panel weights are frozen. Using the
actual anchor gain harms net panel correctness on 243/219/185
opportunities across the three lags. It improves net correctness on
516/555/578 opportunities. The hindsight switch selects between the
actual update and no update per opportunity, not independently per panel.
This is an upper bound for this particular keep-or-use rule, not for
every possible gate or correction. It does not estimate a policy at a
common physical read budget.

The denominator is 25,172 overlapping panels at each lag in one unused
archive label, not thousands of independent observations. Of 150
prespecified trials, 148 decoded with the required format; see
[protocol](PROTOCOL.md) and [counts](results.json). Grade targets come
from sealed future CSI, rather than independent physical cause labels.
A panel target is a **sorted grade multiset**, not the frequency identity
of its bins. WiAR B is [public](https://github.com/linteresa/WiAR/blob/master/data/volunteer_b_all_data.rar).
Device and collection-group independence are not established. No live
radio, airtime, energy or LLM claim.

## Compute the ceiling

Sort a panel's old magnitudes. Under a nonnegative common gain and a
monotone quantizer, their order is preserved. Pair them with the sorted
target grades and intersect the six half-open admissible gain intervals.
An empty intersection is unreachable even if the gain is allowed to
depend on that individual panel's target. The best achievable common
gain over all 29 panels is the maximum overlap of their intervals, not
the count of panels that could each be fixed by a different gain.

To preserve the replay's floating comparisons, binary-search the ordered
bit codes of nonnegative **finite binary64** gains for the first gain
whose rounded product meets each class threshold. The exclusive
sentinel is never multiplied. Sweep all intervals with deltas grouped at
tied endpoints. Score each winning gain again with the original
quantizer and assert the same score. The two real baseline gains are
also checked against interval membership on every opportunity. Includes
4,081 small numerical checks (duplicates, zeros, boundary ties and
brute-force overlap comparisons). At lag 1, activity 12/trial 1/ref 32,
retaining old gets 9 of 29, the real anchor gets 1, the optimal shared
gain gets 17, and separate gains could fix 20.

This isolates two bottlenecks on the tested replay. The observed anchor
and a switch leave room below the scalar operator's ceiling. Even at
that ceiling, many individually reachable answers cannot be made right
*together*. A richer correction needs to be tested under the same
one-read constraint; those oracle gaps do not prove such a correction
is identifiable from one anchor.

## Verify

`bash verify.sh` downloads the archive and verifies the SHA-256 and
exact result JSON. Or pass one local WiAR-B archive. Tested with
Python 3.12.16, NumPy 2.3.5, libarchive and Lean 4.19.0
(use `LEAN=/path/to/lean` if needed). The script checks the Lean
axiom output with `--trust=0 -DwarningAsError=true`. Lean proves
that, on natural-number gain keys, some left endpoint or zero
preserves every interval hit by any gain, and verifies a disjoint-band
witness. The IEEE threshold implementation and CSI replay are
numerically checked, not Lean-proved. No raw recordings redistributed.
