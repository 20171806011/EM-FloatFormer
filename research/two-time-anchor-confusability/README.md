# When two exact timestamps save a cache bit

A second exact read need not save any cache, but it **does** in the smallest symmetric boundary-only version of the [late timestamp model](https://github.com/20171806011/EM-FloatFormer/tree/da0e5fd03b9e923746e70039ee2cf2098eb035a6/research/late-time-anchor-cache). With three named events and three clock ticks, a query-blind code needs 6 bits for one boundary timestamp or two unrestricted timestamps. It needs **exactly 5 bits** if both timestamps are at the boundary and the reported pair is guaranteed jointly feasible. In the latter case there are exactly **29** distinguishable cache classes, not 64.

## Contract

Keep the original model: the encoder knows a record U of directed caps, not the hidden event-time vector x. There are n≥3 events and integral times in [0,2h] for integral h≥1. Each off-diagonal cap is independently in {h,…,2h}; the diagonal is 0. Admissible worlds obey x_j−x_i≤U_ij. The decoder receives one frozen, fixed-length cache message, then a receipt stating the exact times of two distinct named events, then a deadline question x_c≤d for a third event. The decoder must answer yes-for-all, no-for-all, or ambiguous over worlds consistent with that record and receipt. No answer is demanded for an impossible receipt; it is not an extra output label. An empty posterior is never treated as a vacuous yes. Which identities occur is arbitrary among the permitted pairs; do not assume they are fixed in advance.

### With all ticks allowed, two timestamps buy no reduction (any n,h)

Fix an anchor a and a distinct queried event c in the one-receipt model. Choose b distinct from both. Adding the second report x_b=h leaves the complete set of possible x_c unchanged: any admissible world at the first receipt can replace just x_b by h. For any other event, the new directed differences on edges incident to b are at most h, so satisfy its caps; inequalities away from b are unchanged. Conversely the second report cannot introduce new worlds. This same receipt is feasible in every history compatible with the first report, not a witness relying on impossibility.

The first model exposed each ordered cap at anchor x_a=0, since the reachable maximum of x_c is U_ac. If two records differ at cap U_ac, set the deadline between the two values and use the extra report x_b=h. It still distinguishes every pair of distinct record tables. Storing the whole table attains the lower bound. Thus for two unrestricted timestamps, exactly (h+1)^{n(n−1)} messages, or its base-2 logarithm rounded up. This refers to an allowed worst-case receipt, not a claim that a particular second measurement never helps.

### With boundary-only receipts, exact 29 classes (n=3, h=1)

The permitted clock values for both observed events are 0 and 2, not 1. Either assignment of these values to a distinct unordered pair may arrive, including equal boundary ticks. A purported pair (x_a,x_b)=(0,2) is feasible exactly if U_ab=2 (reverse orientation tests U_ba). Equal boundary timestamps are always compatible. In all feasible cases the remaining event can be at 1 because every difference incident to a midpoint is at most 1. Its possible values at 0 and 2 may independently disappear: 0 is forbidden if a known 2 has an incoming cap of 1 from the target; 2 is forbidden if a known 0 has an outgoing cap of 1 to the target. These are direct checks of the six inequalities, requiring no simulated sensor.

Consequently each feasible receipt has a profile of two flags (whether 0 is possible, whether 2 is possible). Any flag difference is a deadline verdict difference for d=0 or d=1. Draw a conflict edge between U and U' exactly when **some common feasible receipt** gives different flags. Every edge needs distinct messages; any independent color class works because all its members for which the actual receipt is feasible agree on the answer. This is the standard zero-error graph formulation; see [Witsenhausen 1976](https://ieeexplore.ieee.org/document/1055607/). No graph-coloring method is asserted to work outside this instance.

Number states by six tight-cap bits (bit 1 means cap 1, bit 0 means cap 2), in least-to-most significant order 01,02,10,12,20,21. The certificate is that two **distinct** states are nonconflicting exactly when they lie in one of these 13 groups:
```
6 14                7 13 15              9 11
17 49               19 50 51             21 37 53
22 26 30            24 28                34 35
36 52               41 42 43             44 56 60
23 25 27 29 31 38 39 45 46 47 54 55 57 58 59 61 62 63
```
All other states are singletons. This verifies transitivity of nonconflict with equality added; the complement is 16 K1, 6 K2, 6 K3, 1 K18. Give the same message to each group (upper bound). Conversely one representative per group forms a 29-clique (lower bound):
```
0 1 2 3 4 5 6 7 8 9 10 12 16 17 18 19 20 21 22 23 24 32 33 34 36 40 41 44 48
```
The two implementations check every pair against this certificate, including 1,839 common-feasible conflicts out of 2,016. States 6 and 14 can share a message, although receipt (event 1 at 0, event 2 at 2) is feasible only in state 6. States 0 and 1 do conflict on a receipt feasible for both: events 0 and 2 both at 0, target 1, deadline 1. State 0 is ambiguous, state 1 gives certain yes.

The reduction is in the **number of messages**, not only an artifact of bit rounding: 64→29 messages, 6→5 bits. An implementation that includes “impossible receipt” as a required output leaks every tight-cap bit through mixed-receipt feasibility and gets the wrong 64-message answer for this task. If the application must audit whether a receipt is consistent, that is a different decision problem.

**Same source support control.** Even if the encoder and decoder share a promise that the true world has at least two events on boundary ticks, the boundary-only two-receipt results above cannot change (the receipt already ensures the promise). Under this same promise one boundary receipt still needs 64 messages: for each ordered cap examine x_a=0 and deadline x_c≤1. The all-zero world is always available; if U_ac=2, the violating world x_a=0, x_c=2 with third event at 1 obeys all caps and the promise. Hence the savings do not require comparing different hidden-world supports. The acquisition still must be able to return such a pair; this is not a claim about equipment guaranteeing endpoints in arbitrary signals or arbitrary fixed pairs.

## Verification and limitations

```sh
python3 -B verify.py | diff - EXACT.txt
lean --version
lean --trust=0 TwoAnchors.lean | diff - LEAN.txt
sha256sum -c SHA256SUMS
```

Python enumerates the natural integer assignments and checks the six raw difference inequalities; it compares full sets of possible Boolean answers and constructs the first witnessing common receipt/query for every conflict. For each panel the oracle scans 64×27=1,728 record-world combinations and checks all 2,016 unordered record pairs, plus the restricted-world control. It uses no graph-coloring package. Lean 4.19.0 uses kernel reduction to check all pairs against the displayed group membership, verifies the representative count and list, and proves the general midpoint replacement and posterior equivalence. The graph-to-code argument, feasibility interpretation and same-support comparison are stated in prose; there is no full formal RF/acquisition model. No hardware, timing benchmark, data transfer, or claim of world-first graph coloring.
