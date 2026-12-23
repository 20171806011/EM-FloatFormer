# R126｜可用性不是一次读数：挥发状态的探测与刷新
## Model
An arbitrary symbol starts valid in one volatile register. A durable source can
restore the same symbol, but only through a separately charged recall/write.
Each tick, a fresh independent Bernoulli(p) hazard invalidates the copy if valid;
an invalid copy stays invalid until restored. Before the tick's deadline, choose:
skip, blindly refresh once, or inspect the post-hazard validity and then choose
whether to refresh. Inspection is a paid one-bit status read, not a copy of the
payload. No alternative payload memory, hidden free flag, or rewind. The source
can check a late request only through a charged restore before the deadline, not
serve it afterward. Demand is not a free before-deadline status flag.
The service contract is probability at least 1−δ that the copy is valid at
*every* deadline, so even a one-tick outage fails. This is stronger than low
error for one uniformly randomly selected tick. Invalid output abstains; guessing
is not availability. Counts are recall/write obligations and status reads, not
seconds, joules, bit transitions, or a description of real hardware. The durable
store is external and is explicitly part of the interface.

## Exact budgets
With t ticks remaining, B refresh tokens and S status-read tokens (hard pathwise
caps), let F(t,b,s) denote the best probability of no outage conditional on a
valid initial state. F(0,b,s)=1; the finite backward recursion is the maximum
of these legal alternatives, writing a missing-token term as omitted:
* skip: (1−p)F(t−1,b,s);
* blind restore: F(t−1,b−1,s), if b≥1;
* inspect: (1−p)F(t−1,b,s−1)+p 1[b≥1]F(t−1,b−1,s−1), if s≥1.

Refreshing a known valid copy cannot alter its next independent hazard and uses
a token, so is never necessary. All failure paths score zero regardless of what
the controller knows; on successful prefixes the physical state is valid.
Therefore conditioning on the whole accessible history cannot improve the
recursion. Private randomization also cannot exceed the best action. The
recursion specifies a real causal policy; a deployed one needs charged budget
counters (at most ceil(log₂(B+1))+ceil(log₂(S+1)) bits) and a clock; a dense
precompiled action table uses O(TBS) entries for positive B,S (more exactly
O((T+1)(B+1)(S+1))). Analysis tables are not free device resources.

For no status reads, exactly F(T,B,0)=(1−p)^[T−B]_+. Independent random
precommitted calendars do no better. For T allowed status reads, exactly
F(T,B,T)=Pr[Bin(T,p)≤B]: any successful trace must restore every hazard, and
"inspect and restore only on loss" attains this simultaneously for every tape.
Its stopping calculation requires refresh count only, since one inspection per
tick is publicly programmed. With only O(sqrt(T)) refreshes, blind joint success is exp(−Θ(sqrt(T))) at
p=T^(−1/2), e.g. fixed δ=0.1 needs Θ(√T) selective refreshes vs T−O(√T)
blind ones. For the quantile upper use variance ≤√T and Chebyshev; for the
matching lower the binomial count is ≥√T/2 with probability 1−O(T^−1/2).
This is *not* a saving in total calls if monitoring is just as costly as restore:
fully inspected service uses up to T status reads. For fixed weighted accounting
c_s,c_w>0, its stated provision is c_s T+c_w B; compare rather than silently
discard c_s. Using a durable live register instead of a volatile one with
external source trades one always-resident durable symbol for zero refreshes
and zero status reads after initial load. A volatile cache with source available
only at deadline is **not** that alternative.

### Monitor visits cannot be silently treated as free
For 0<p<1,
F(T,B,S) ≤ (1−p)^[T−B−S]_+.
Pre-generate an independent Bernoulli tape for each class of action (blind,
inspect, skip), consuming its next value when that class is selected, before
observing its outcome. Correctness requires that the first [T−B−S]_+ entries of
the skip tape all be zero: successful paths have at most S inspected and B blind
ticks even when their choices depend on prior status. This pathwise inclusion
proves the bound. E.g. p=T^(−1/2), fixed δ and B=O(√T) requires T−O(√T)
status reads, not o(T). This is a physical-resource **proxy** with two explicitly
different priced controls, not an arbitrary common multiplier on query count.

If inspection times must be fixed, and blind-refresh times outside them must
also be fixed, the best joint success is the maximum over x≤B blind slots,
y≤S inspected slots, x+y≤T, of
(1−p)^(T−x−y) Pr[Bin(y,p)≤B−x].
Inspected slots use only necessary restores and reserve x tokens for the blind
ones. Counts determine the formula regardless of slot order. Strict advantage
of dynamically allocating the *mode* appears at T=2,B=S=1, p∈(0,1):
first inspect; if empty restore then skip, otherwise blindly restore at the
second tick. It succeeds with 1−p² vs 1−p in the fixed-category class. A fixed
inspection schedule alone does NOT forbid this policy; both categories must be
fixed for that converse.

### Timing countercontrol
If only last-tick validity is ever required and no earlier service is needed,
one last-tick blind restore guarantees validity for every hazard tape. That same
one charged payload read after the final maintenance operation is available in
all comparisons. The gap comes from where the only local copy lives and from
the service times, not superior final sample accuracy. Without a trusted
matching durable source, a detected expiry cannot be repaired by this policy;
passive marginal failure rates cannot establish recall eligibility. Likewise the
binomial law is invalid for burst/latched hazards without separate conditional
qualification. Nothing here asserts physical energy or measured reliability.

A same-marginal negative control makes the independence premise consequential.
Let one latent J~Bernoulli(p) drive **every** tick: J=0 means no invalidation;
J=1 means invalidation each tick, even after a restore. A one-tick experiment
starting from a valid copy sees the same hazard marginal p as above. Yet any
controller with B<T fails whenever J=1, even if given the latent state and unlimited
status reads. The exact optimum is 1−p for B<T and 1 for B≥T. For fixed p<1 and
a confidence contract stricter than δ=p, this requires every-tick recall, whereas
under fresh hazards the full-inspection refresh budget is pT+O(sqrt(T))
(for fixed δ, a sufficient bound by variance). Paired successive ticks, each
prepared valid under comparable independent sessions, could distinguish the
two models; pooling single-tick samples cannot. This is a synthetic premise
check, not a recommendation for device operation.
