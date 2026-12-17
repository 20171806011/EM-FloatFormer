# R156｜预警来得早才有用，但它不能变成已经删掉的旧数据
## Model: where a reversible copy actually lives
A candidate new representation suffices for routine tasks. An old m-bit
fair word X is still required on an unsupported request. Before deploying
the new representation, seal B hot bits and C additional cold checkpoint
bits (B+C≤m); old data beyond those stored bits is permanently inaccessible.
The checkpoint is an actual separate resident copy, not reconstructable
from the clock, RNG, raw replay or the warning. At most one restore
activation may return its C bits, after preparation latency ℓ>0. A
round's request deadline has an announced cutoff ℓ earlier. Restore
started after that cutoff cannot help that round. If activated in time,
restored bits occupy a separately metered temporary output/local buffer
through the deadline and **must be discarded after that round** if the
episode continues (a longer hot buffer is a different paid action).
No free stash in request IDs or debug logs. Cold bits remain physically
stored up to the relevant horizon whether used or not.

There are T prospective rounds. Conditional on no unsupported request
yet, the next one has known hazard p_t and is the end of the episode.
Independent prospective event/noise roots generate a binary warning W_t
with declared conditional probabilities. It may arrive either:
- early: by that round's last safe prepare cutoff;
- late: after cutoff, still before ordinary scoring/final demand.
The joint W_t/event distribution is identical; only when the guard
can act on W_t differs. Demand type and warnings independent of X.
A compact guard is payload-independent (uses warning, public time,
remaining authorization and past demand status, not a source copy);
encoder/decoder for the data may be nonlinear. Format IDs/flags cannot
encode extra payload. Older negative demand/warning histories are
uninformative about next hazard in this model once current time is
known. This is detection of fresh upcoming conditions, not validation
of a static law from samples taken before deployment. Calibration of
the warning ROC on matched fresh cohorts would be separately paid.
Score complete-word error if a demand occurs, plus λ≥0 per actual
restore start (false alarms included). No true X label can be used to
verify a proposed output at runtime; independently scored success
is not a certificate of exact recovery.

## Exact value recursion, conditional on where bits reside
Let s0=2^(B−m), s1=2^(B+C−m), Δ=s1−s0. Without restore, one guess per
hot label yields conditional correct-word probability at most s0;
on completed restore the pair of labels permits at most s1.
Because the guard never receives X, this cardinality proof applies
conditional on any guard history/action and fresh demand: X remains
uniform. Nested disjoint raw prefixes achieve both caps simultaneously
with fixed guesses on omitted suffix. Thus no nonlinear encoding,
independent coins, or choice of candidate metadata improves these
success rates under the bit caps and guard contract. If hot control is
allowed to read payload and modulate purchase timing, the no-leak
conditioning can fail; that is explicitly out of scope.

From round t with one available token and no prior demand, let V_t be
the maximum saved error MINUS starts' price compared with never restoring.
Write r=P(demand now|W_t) early, r=p_t late. Then
    V_{T+1}=0,
    V_t= E[ max{Δ r−λ, (1−r)V_{t+1}} ] .
With an early alert, maximize separately at each observed W and take
expectation. With delayed alert no W dependence remains at decision,
even though that observation may later aid reviewing the policy.
Proof: restore now saves Δ only if current demand occurs, pays λ whether
or not, and spends the single token so no future gain. Waiting loses
current restore opportunity; if no current demand, precisely the same
future problem remains. This shows exact optimal threshold including
opportunity cost:
    restore iff r ≥ (λ+V_{t+1})/(Δ+V_{t+1})
when denominator positive (ties arbitrary). In particular early W can be
ignored, reproducing late, but not vice versa. A positive signal alone
need not justify using the sole restore authorization if a better future
stage makes the opportunity cost too large. A guard needs a clock,
token and a fixed lookup/threshold; no payload hidden in these fields.
If Δ=0 (no cold payload), optimal gain zero regardless of alert or future
forecast. Prior qualification cannot create Δ or give a fresh forecast
after an unannounced change with no causal warning.

**Prices and capacity, not physical energy.** Base error is
(1−s0)[1−Π_t(1−p_t)]; subtract V_1 for optimal error plus price.
Policy starts/predictions and old-data residency are different ledgers.
Keeping B+C bits across T rounds in this scope costs their actual
bit-times (stopping can reduce realized residence); C may be on slower
storage, but still has to exist. At most C further hot bits are brought
into the local buffer on activation, including false alarms. Cost λ can
represent the declared value of an activation, not a physical joule or
free transfer. If hot and cold have identical residence prices and no hot
cap, simply keeping all B+C bits hot is never worse at equal persistent
bits and avoids restore delay. The warning architecture is sensible
only when hot capacity, persistence prices, ordinary read time or
authorized transfer constraints matter. If the required cold format is
not collectible by deadline, timing of a warning cannot replace it.

## Exact paired stable-law test (no physical run)
T=2, p=.25 per round, TPR=.8 and FPR=.2, four-bit word, hot B=0,
cold C=4, λ=.1. Timely warning posteriors r=4/7 (positive) and
1/13 (negative). Exact recursion: V_2=61/400 and V_1=61/250.
Activate only on a positive warning when unused. The late optimum starts
in round one unconditionally; its V_1=43/320.
 
| Same raw law, different arrival clock | Actual starts | False starts | Caught demands | Word error | Error + restore price |
|---|---:|---:|---:|---:|---:|
| Early/site ready | 14/25 | 6/25 | 8/25 | 141/1280 | 5317/32000 |
| Late/after cutoff | 1 | 3/4 | 1/4 | 45/256 | 353/1280 |

Rates are expectations over independent potential event/alert pairs,
counting only rounds reached. Both reserve the same cold copy and the
same one allowed restore, not free treated time. Choice of guard affects
false activation and hot movement, not acquisition of extra payload.
Even with a perfect W the arrival late is no use to initiate now.
Unlike R155’s earlier stationary-law qualification, this W is fresh
about the currently upcoming event; a correct prior policy schedule
cannot retroactively act on it.

## Worst-case warning != guaranteed safety, even before the cutoff
Take just two declared admissible traces with the **same early positive
warning in round one**: trace A really demands X now; trace B is false
alarm now then timely positive and real demand in round two. There are
no false negatives, C contains the rest of X, and after a false
activation restored data cannot be kept for the next round. One token
only. Any deterministic guard choosing now must fail on one trace
up to the ordinary B-bit guessing risk, even with a perfectly matched
checkpoint. A randomized guard starting round one with probability u
has respective error at least f(1−u), f·u, f=1−2^(B−m); symmetric
u=.5 then restoring in round two if unused attains f/2. This is a sharp
minimax impossibility against a precommitted trace choice with
mean risk over uniform X and private coins. No demand scoring truth
identifies which trace will apply at the shared initial prefix.
An additional physically retained hot copy or additional true restore
authorization changes the result; relabeling false alarms or observing
raw noise sooner does not. It is not a general bound on noisy sensors.

Replay `python3 audit.py | cmp - audit.json`. The fixture exhausts
all allowed two-round guard policies, all weighted demand/alert tapes,
and separately verifies explicit prefix recovery and alert-threshold
arithmetic. An externally validated physical warning/root and priced
restore telemetries would be needed for any deployment; this package
ran no I/Q, training, hardware, capture, model or outward work.
