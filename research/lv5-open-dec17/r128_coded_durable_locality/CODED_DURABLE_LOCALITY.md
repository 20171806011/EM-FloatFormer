# R128｜耐久编码的价值取决于迟到读取预算
## Model and cost
There are n field symbols, arbitrary payload, and one unknown late uniformly
requested index. Before demand and before independent erasures of probability
p, store k fixed linear forms as durable field words. No archival metadata
depending on payload and no extra copy of raw data. One paid volatile-address
attempt returns its value if available, or an explicit erase flag. One paid
durable-address attempt returns one installed form. There is no free status
map. If an interface first checks status and then reads a surviving word, these
are TWO calls; the results below are for the different, explicitly fused
one-attempt return. A status-only attempt at the same price is dominated.
R is a hard total per-request cap; opening the target is mandatory as the first
paid call. A hit terminates; the protocol must either return an exactly
determined value or abstain (no guesses). Flags and index are independent of
payload. Scratch, arithmetic, and layout metadata are additional costs.

## Local regime: one returned durable form
A parity row of support h can rescue each of its h target addresses after an
erasure only if every other h−1 support word survives, and h≤R−1. Indeed the
chosen row plus the queried surviving off-target words must distinguish changes
in the target. If no row involves the target, vary the target alone; if a
support companion has not been read successfully, change it and the target
in opposite weighted directions, preserving the parity. This preserves every
observation and action even for an adaptive protocol (induct on its fixed
coin-and-transcript path; unchanged masks). Conversely reading that one row
and all companions recovers the target, using h+1 calls including the target
flag. Thus under arbitrary adaptive policy with at most one returned form,
the rescue probability conditional on an erased uniform target is bounded by
    min(1, n^−1 Σ_i 1[h_i≤R−1] h_i(1−p)^(h_i−1)).
The summand is zero for a zero row. This union bound uses erased-target
probabilities, not the independence of different rows' repair events; overlap
cannot improve the bound. The unconditional success is 1−p plus p times
conditional rescue. Fixed field coefficients can be any nonzero values on
support: they do not alter this ascertainability bound.

Let H maximize h(1−p)^(h−1) over integers 1≤h≤min(n,R−1). When kH≤n, the
upper is EXACT: choose k disjoint supports of size H, include no hidden
status or routing information, and run the explicit procedure. For every
2≤R, 1≤k≤n and 0<p<1, the optimum conditional rescue has order
    min(1, k min(R−1,1/p)/n)
with absolute constants. For the upper bound h(1−p)^(h−1)≤h and it is
at most the first h-term geometric sum ≤1/p. For the lower, put k disjoint
blocks of size h=min(R−1,floor(1/p),floor(n/k)), with any leftover address
unprotected. Floors lose at most a factor two, and (1−p)^(h−1)≥e^−1,
since log(1−p)≥−p/(1−p). A disjoint block partition requires at most h−1
companion reads (worst case), one durable read, and one target attempt. Its
decoder needs only one field accumulator plus index, failure and counter
control; the installed partition can use fixed contiguous arithmetic.
A dense parity with the same k does not inherit this result.

## Global regime: dense code with any number of returned forms
Consider k≤n and a k×n superregular matrix (every square minor nonsingular).
Such a matrix exists over a field with ≥n+k elements: choose disjoint row
and column parameters and entries 1/(a_i−b_j). For any square submatrix of
size t, a vanishing linear combination of the t row functions evaluated at
t distinct column parameters yields a numerator of degree ≤t−1 with t roots.
So the numerator is zero; evaluation at its poles after clearing denominators
forces all coefficients to be zero. This gives the required minor property.

For an erased target, after s surviving off-target data reads and t returned
durable forms it is ascertainable iff s+t≥n. If n−s≤t, the restriction to
the unresolved columns is injective by superregularity. Otherwise the
unresolved columns excluding the target have rank t, so the target column
is in their span; vary it and undo its parity effect without observed data
changes. As above this argument holds on any adaptive raw transcript, not
just a fixed query set, and cannot be avoided by interpreting a parity value
as a free side channel.

Assume 1≤k≤n. Conditional on target erasure, let a=n−k. If R<n+1 rescue is
impossible. Otherwise put f=R−n−1. With N*=min(n−1,a+f), the exact optimum
conditional rescue probability is
    Pr[Bin(N*,1−p)≥a].
For a=0 this is one at R≥n+1, by reading all n durable forms. Proof: on every
successful path, s+t≥n and t≤k, so at least a successful off-target probes
are needed. The cost includes one target, s surviving probes, all failed
helper probes, and t parity calls, hence at least n+1 plus the number of
failed helpers. Take the iid helper flag stream in actual probe order
(ignoring repeated probes), then the first a successes must arrive by step
N*. The same upper holds with parity calls interspersed, conditional even on
the fixed payload since masks of unvisited addresses are independent. A
helper-first policy probes distinct helpers until a successful values or
until the failure budget makes success impossible; it then reads all k
durable forms. Any extra helpers after a cannot reduce n+1+observed failures.
If R≥2n this includes every case MDS can recover under the installed k rows;
the given binomial rule handles earlier saturation. No free loss map assumed.

## Decision and countercontrols
At n=6,k=2,p=1/4, two disjoint three-word local parities give valid-answer
57/64 under R=4, versus 3/4 for dense MDS. At R=7 and R=8 the dense rule gives
849/1024 and 465/512 respectively: the larger budget eventually overturns the
comparison. The claimed optimum for arbitrary codes is ONLY the one-returned-
parity restriction (exact on its stated packing range, tight order elsewhere).
The global calculation is exact for superregular matrices; it is not a
global code converse. More than one adaptive local parity, nonlinear forms,
encoded IDs and cross-request cache reuse remain outside the lower.

The dense attaining decoder may retain k residual field words and stream each
known surviving value once into their weighted sums, then read k parities
and subtract those sums. Once the a helpers are found, subtracting leaves the
k unresolved columns, including the target; their addresses must be accounted
for (e.g. a fixed-order visited mask with n bits, or a list of erased and not
visited addresses). Gaussian elimination with ordinary temporary storage uses
O(k²) field words and O(k³) field operations, in addition to O(nk) accumulation
operations; precomputed inverses trade this for installed storage instead.
This is an implementation upper, not evidence of minimum scratch.
A paid direct original-source fallback, if allowed, returns the target
after its erased flag with one additional *source* request. That enables
success in two calls if a true source service is available at the deadline;
it is a different interface, and costs expected p source calls per demand
without any coding. A miss can instead invoke it only when local code fails
if that extra slot is reserved. Dormant durable parity costs k field-word
epochs per one-unit residency period; base loading, forming parities,
per-query calls, and workspace are separate. None represents measured
energy or validates physical I/Q availability.
