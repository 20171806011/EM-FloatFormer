# R149｜重试不等于重置：必须同根、且真正打断共故障
## Authorized experiment and same-world evidence
Use R148's original depth-h balanced path mask, one marked node at each
depth and two independent payload streams A,B. Pooled expected Hamming
error D<1/2 evaluated on the marked h bits of a late-named mode; it
purchases only the opposite marked bits, not both sides. Scope: independent
preseal probe policy (no payload sent to auditor), one common irreversible
archive, uniform leaf for lower and worst precommitted leaf for our upper.
A scheduled session is either **honest** (all its preseal membership
attempts true) or **jammed** (one independent fair coin repeated as the
answer at every address in that session). Marginal at a fixed address
is BSC(q/2) if its session jams with probability q.

A reset is a separately authorized paid attempt to obtain a new audit
session **of the same target root**. A trusted root binding is verified and
logged distinct from a new session ID; root binding carries no leaf or
payload bit in this model and is checked before relying on membership.
There is no permission to relabel a fresh source as this one. Identity
check metadata/interface costs and reset latency/cap are separate from
membership attempts. An unverified, wrong-root, or stale source is
NO_COVERAGE (not a success or proven tag) and consumes its actual
attempts without contributing a fresh matched session. Their count n in
the theorem means n available verified matched sessions with the specified
conditional reset law, not n resets commanded by software. Late recovery
reads and declared root check are same whichever archive is chosen.
No waveform, measurement, or cryptographic mechanism is being claimed.

## Minimal legal check and fixed-cost scheduler
Read both root children (two paid membership calls; h≥1). In an honest
session exactly one reply is 1 and determines the first step. In a jammed
session replies equal, either polarity, regardless of true leaf. Thus the
check perfectly separates these two *declared* fault modes, without
the payload or any privately known target leaf. Against unknown leaf,
one child reply alone cannot issue a zero-error honest certificate:
either value is possible in both an honest state and a jammed state.
We do not claim this two-call rule certifies general correlated errors,
or that a complementary pair verifies source identity.

Stop at first passing **matched** session, use its first step already
learned, then issue h−1 usual membership probes along the current route.
If none passes, choose the fallback archive described below. At most
2n+h−1 total membership calls, including failed checks (and n authorized
matched sessions); only 2n calls if all fail. For iid jam q,
    E used sessions = (1−q^n)/(1−q),
    E paired + route calls = 2(1−q^n)/(1−q) +(h−1)(1−q^n).
These are protocol counts, not laboratory delay. Addresses are two fixed
child identifiers for test, dynamic tree node ID thereafter (one may need
ceil(log₂ m) bits per branch address), plus root/session/termination IDs,
counter, active prefix and case tag. A failure archive is not an allowed
condition to look at raw truth; its format is fixed by the test result
before sealing. The late decoder knows original leaf and the format
tag (charge one bit if not a public protocol field).

## Sharp product-tail memory trade and reset threshold
Suppose unmatched sessions are excluded and n matched sessions are
available, with iid conditionally independent jam indicators at a shared
fixed true leaf. Pre-generate their flags and coins even if some remain
unused when adaptive execution stops. The potential event E that **all
n jam** has probability F_n=q^n, independent of the leaf. Conditional on E,
all replies and policy-dependent addressing, stops and session handles
provide zero leaf information under the stated provenance/order rules.
This remains true for any strategy which interleaves or repeats legal
queries and uses at most those n sessions; unused sessions are included
in the proof event, not observed for free. Decoder may be granted this
jam event when proving lower bounds, but the prior archive bit cap still
applies. If advertised overall error≤D, conditional pooled error on E
≤D/F_n. For F_n>2D this is below half. R147's no-information leaf
converse, with full opposite stream only as a proof genie, then gives
archive ≥c·2^((1−2D/F_n)h) for exponent≥2. Independently at least h(1−h₂(D))
bits are needed under a free true-leaf genie. For F_n≤2D the exponential
condition is vacuous. Coins cannot evade the all-failure event.

This tail is sufficient as well as necessary in order. If the scheduler
passes, store the h parity bits of the correct path and recover exactly.
If all checks fail, archive parity on **all** addresses at depths through
    b = ceil(h·max(0,1−2D/F_n)),
letting b=0 when F_n=0. Guess on unretained marked depths (independent
fair coins suffice for fixed payloads). Error ≤F_n(h−b)/(2h)≤D.
There are at most 2^(b+1)−2 fallback bits, and since test result is known
before seal the hard payload width is max(h,2^(b+1)−2), not their sum.
Declare format and prefix length via the stated metadata, keep no guessed
route on fail. This uses the same authorized sessions and actual checks
as the lower contract. If a desired finite randomized risk guarantee must
hold over an unverified noise law, supply a separate conservative upper
bound on F_n rather than inserting an uncalibrated q.

Consequently for fixed D∈(0,1/2) the exact-order worst archive is
    Θ_D(h + 2^[h·max(0,1−2D/F_n)]),
assuming the scheduler's call cap is available. In particular, fixed n
switches from exponential to linear at **q^n≤2D**, i.e.
n≥ceil(log(2D)/log q) verified independent sessions for 0<q<1.
For n varying with h, linear order is allowed once the residual exponent
is O(log h); the threshold is not literally an integer at that scale.
For D=0 fixed finite n with q>0 does not certify absence of the all-jam
event and the exponential obstruction persists. A fresh-session **count**
rather than raw reply count is the resource; any number of retries inside
one permanently jammed session leaves its F_1.

## Two falsifying reset controls without knowing payload
1. **Source identity mismatch.** An honest decoy can return unequal
complement answers, including the exact same entire membership transcript
if its leaf coincides. It may still hold an independent payload at a
different root. The trusted root binding rejects it before paying reliance
on that transcript (the synthetic control runs both to demonstrate that
the complement test alone would not reject). Without such independently
verified provenance, two experiments with different payload roots but
the same leaf and same membership law are indistinguishable to any
membership-only verifier. Therefore absence of a visible mismatch is
not itself proof of a matched reset. Rejected decoys do not create
new independent opportunities for the original target.

2. **Shared upstream component on same-root resets.** Let a global
jam flag have probability α≤q. If present all sessions jam; otherwise
independent session jams have probability β=(q−α)/(1−α). Jam coins may
still be fresh fair per session. Each session's individual jam marginal
remains q, so a one-call accuracy check cannot distinguish independence.
But exact failure tail is
    F_n=α+(1−α)β^n.
All-jammed event still supplies no leaf information and the same
scheduler/retention proof applies by substituting F_n. If α>2D no number
of such resets gives linear archive at fixed D. If α=2D and 0<β<1,
no fixed finite n reaches the strict linear-as-h payoff; an n growing
like log h can reduce the remaining exponent to O(log h). A new ID
per session does not establish the factorization q^n.

Under the qualified two-model family at known q bounded away from 0 and
1, two **matched** complement tests per independent calibration cohort
(root episodes independent across cohorts) reveal the two jam flags.
Their both-jammed probability changes by
    Δ = α(1−q)^2/(1−α)
between independent and shared-component laws. A mean or likelihood
test needs O(Δ^−2 log(1/δ)) cohorts for both mistakes ≤δ, with four paid
membership calls per cohort, and no signed payload. Matching lower in the
**two-session/cohort interface**: conditional on flags, the membership
responses have the same law under both models (true leaf and jam coins
are independent); paired Bernoulli law differs in its four cells by
±Δ and χ² vs independent flags equals Δ²/[q²(1−q)^2], so KL data processing
for the final decision needs Ω(Δ^−2 log(1/δ)) cohorts. This qualifies
only the declared alternatives and independence across calibration cohorts;
it is not proof of future product structure under unobserved upstream
changes, larger hidden dependencies or lookalike physical noise.

Replay `python3 audit.py | cmp - audit.json`. It exhausts small weighted
histories, all their leaves and both coins, checks stopped scheduler and
upstream formulas, and rejects a synthetic wrong-root with identical
observable membership. Numerical h=64 example is exact arithmetic,
not a device or actual trace. No real I/Q, host, training or physical
energy is measured.
