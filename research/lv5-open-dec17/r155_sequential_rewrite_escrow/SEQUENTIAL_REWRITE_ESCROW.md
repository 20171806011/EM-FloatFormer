# R155｜旧表示已经验收过，什么时候能不可逆地删掉？
## Two admissible future task laws and a real rollback deadline
There is one old m-bit fair word Y, independent of qualification and
future task types. A candidate smaller representation retains the routine
fields but discards Y; routine tasks succeed identically with either
representation. The old exact representation can also answer an
unsupported rare complete-word request for Y. We ask whether to deploy
the smaller representation while retaining a separately charged escrow
copy (possibly compressed) long enough to allow rollback. No external
payload replay or future source truth. Score the unconditional probability that an unsupported request occurs
and the complete word is answered incorrectly. The first such request,
if any, ends the episode; episodes with no demand incur no error. Routine tasks and their scoring
do not observe Y or conceal a free copy.

Safe law: no unsupported request. Harmful but stationary law: in each
of T deployment rounds, conditional on no previous unsupported request,
one occurs independently with probability p∈(0,1). Before deployment,
each of at most N paid qualification probes (report + trusted matched
label, separate receipts) can reveal a conclusive witness of the harmful
law with probability a under harmful, never under safe. Neither outcome
contains bits of Y; probes independent across matched qualification roots
and independent of deployment task times. On positive witness abort the
irreversible replacement and keep the original exact representation.
Cost of that knowingly retained unsafe-case store is **not** claimed
small; the resource constrained here is specifically time-integrated
escrow on the no-witness/no-demand history while trying to release the
new representation. Positive veto is not free or equivalent to rolling
back from a deleted source. Limiting retention even after a proven
inadequate replacement would be a different contract.

On each round t with no earlier demand, capacity b_t payload bits of
escrow must already be committed **before** seeing that round's task.
All accessible payload-dependent state at that boundary counts, including
hidden scratch that would aid recovery. Capacity schedule can depend on
prior qualification and observed absence of requests, clock and independent
coins, but not encode Y in uncounted lengths, timing, addresses, or
surrogate metadata; no source rewind. Require the hard bound
Σ_t b_t ≤ S bit-ticks on the blind history (audited using the safe world),
with 0≤b_t≤m integers. Rollback or complete-word prediction, if needed,
uses only this state. A bit-tick models residence time, NOT joules,
running time or actual space after a safety veto. A qualification probe's
measurement time and the prior time of keeping old Y during qualification
are additional prices; not silently made equal to one bit-tick.

## Exact robust rollback schedule even for nonlinear encoders
Write S=m·L+s, 0≤s<m, cap S at mT. Define
    b*_t=m for t≤L;  b*_{L+1}=s if L<T;  b*_t=0 thereafter.
At hard cap N probes and S bit-ticks the exact worst-law risk is
    (1−a)^N Σ_{t=1}^T p(1−p)^(t−1) · (1−2^(b*_t−m)).
The rule is to hold the complete rollback copy as long as the budget
permits, then keep its prefix for one last partial tick, then erase.
Do not spread the shadow word thinly across the horizon under this
complete-word objective. Success of a guess when the word was partially
erased is a **scored** success, not a verifiable rollback. With a strict
compliance requirement to certify the old word rather than guess, treat
any incomplete prefix as no coverage.

**Converse.** Giving all N independent qualification results up front
can only help; running all before deployment is allowed and attained.
With any positive witness the controller may veto the rewrite without
harmful failure. On their all-negative branch, the harmful future still
has geometric first demand. Conditional on that request being at t,
Y remains uniform and only the chosen b_t bits can assist. Any nonlinear
state partitions the 2^m possibilities into ≤2^b_t labels. One whole-word
guess per label can be correct for at most 2^b_t inputs. Random decision
or arbitrary intermediate rewrites do not improve this cardinality
bound; condition on independent clocks/seeds or average their bounds.
No hidden capacity can be added when the incoming rare request is
first observed. For each all-negative/no-demand capacity schedule the
conditional failure is at least Σ_t w_t(1−2^(b_t−m)), w_t decreasing
geometrically. Revealing that harmful law actually applies in this
converse does not restore Y or alter the blind bit-time cap.

To maximize the success sum Σ w_t·2^b_t, reorder b_t decreasingly
(to larger weights), then move bits from a smaller later nonzero b_u
to any earlier unsaturated b_t. Each early gain is at least the removed
late gain by convexity of 2^b and decreasing weights. Iterating gives
exactly b*. This argument even relaxed irreversibility during the
optimization; b* happens to obey it. It applies on each independent
coin path, so random schedules cannot beat it under the hard cap.
 
**Attainment.** Use the original word as a shadow/escrow while enabling
the candidate routine representation, retain nested prefixes according
to b*, and on unsupported demand give the prefix plus a fixed suffix
guess. The latter succeeds with probability 2^(b_t−m) for uniform old
word, not claimed per-word confidence. No reconstruction of old
discarded suffix is assumed; a real protocol would expose uncertified
guesses rather than claim rollback. Old-word guesses or complete
reinstatement use only the stage boundary state. On witness use the
authorized veto/old copy. Safe risk is zero; harmful risk equals formula,
so worst-law minimax attained without agreeing to an informative prior.
Different future task subsets, partial-bit performance criteria, or
variable-length codes implicitly carrying payload outside their nominal
memory don't satisfy the proof.

**Cost decision.** Let R₀(S) be the sum without qualification multiplier.
If exactly one further control purchase is allowed: one more matched
qualification vs s' more bit-ticks, validation yields smaller error iff
    a > 1−R₀(S+s')/R₀(S)
whenever R₀(S)>0. This compares explicit resource options under their
own accounting, not equating one receipt with one bit-tick. For m=4,T=5,
p=1/4,S=10,b*=[4,4,2,0,0], N=1,a=.5 gives .1392517… risk. Another
independent qualification gives .0696259…, while keeping four extra
bit-ticks gives .0766296…. At a=.25 the ordering is reversed.
If production requires rigidly no raw replay until a matched next
boundary, escrow must be on the correct original root; a newer or
lookalike record is not a rollback copy. These are costs of preserving
a validated fallback, not scores of training the new representation.

## When qualification cannot certify the future task law
Allow an adversarially chosen t≤T such that qualification and all
observable earlier requests have exactly the same **safe** history,
but a complete Y request appears at round t. This model permits an
unheralded change after all certified trials; even infinitely many
old-law qualification samples cannot distinguish these continuations
through the boundary. If a deterministic blind schedule drops below m
at any t, the switch there produces error at least 1−2^(b_t−m)≥1/2.
Thus worst-t guarantee <1/2 requires m bits at every possible round,
or else a newly specified timely evidence/rollback capability.
With arbitrary independent randomized schedules and error≤ε for every
precommitted switch time, require E[2^(b_t−m)]≥1−ε at every t.
By the convex chord
    2^(b−m) ≤ 2^−m+(1−2^−m)b/m,
expected live persistence is ≥mT·max(0,1−ε/(1−2^−m)).
This is an information-theoretic indistinguishability result, not a
forecast that real drift is adversarial, and does not authorize a
physical audit. Certifying goodness on observed tasks cannot be taken
as certifying unsupported future inputs; a stated invariance assumption
or correctly charged escrow is needed. Existence of an expected-risk
decision rule in the stable model is not that assumption.

## Reproduction scope
`python3 audit.py | cmp - audit.json` exhausts finite schedules and exact
payload/qualification/request tensors for the declared fixture.
Data-independent state caps, trusted discriminating qualification and
permanent old-payload loss are explicit. This differs from the R94
two-cut percentile comparison: the result is a sharp multi-round
time-integrated-constrained control law against arbitrary partial nonlinear
archives in the complete-word task, not a re-labeled binary posteriors
problem. Default stale/rejected provenance is no coverage, not a false
proof that a model is safe. R151 concerns which validation type to buy;
here even calibrated one-sided validation cannot guarantee future drift.
No I/Q, real sample, native training, device or outward action.
