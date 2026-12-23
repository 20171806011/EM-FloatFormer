# R153｜重复任务里的记忆，不只是备用答案，也能校准未知极性
## Known contract and distinct ledgers
A source X∈{0,1}^m carries independent fair signed bits (zero-error claims
are worst-case on all source values). Qualifying experiments may have
narrowed a law to an unknown common orientation θ∈{0,1}; assume both
possibilities still have positive support. Before a late *exogenous* set
S⊆[m] of k distinct requested addresses arrives, freeze an archive of
B bits. At each addressed position pay one signed reply Y_i=X_i xor θ.
There is no failure flag. This uses R152's normalized conditional read
(Y xor known action), so a controller cannot use a selected action as
an unmetered payload side channel. Optional independent scoring truth
is never accessible to this policy. Same source root assumed, with
matched original/verified session conditions distinct from reading data.

We compare outputs delayed until all k paid reads versus being required
to commit to the first answer when only its one reply is available.
We also compare the same address set under fresh independent bit flips
(each marginal p∈(0,1), the same as the shared flip marginal) and known
drift groups. A paid true label, where expressly enabled, is a different
ticket; it is never implied by an ordinary silent read, by a previous
guess, or by access to a scorer. Multiple addresses do not create
physical energy units; input buffer, archive, labels and installed code
are separate fields. No field data or hardware involved.

## Exact batch archive law by obstruction graph
All k-subsets are permitted and the same archive must serve them. Define
the graph on the binary m-cube with an edge between x,x' iff their Hamming
distance is at least k. Exact minimal **number of archive labels** for
shared silent orientation and zero-error batched output is its chromatic
number (then round log₂ upward for bits). In particular every color cell
must have diameter≤k−1. Necessity: if a same-label pair differs on k
coordinates, choose those as S; x and x' produce precisely the same
answers under opposite orientations, but request distinct X_S.
Sufficiency: given one label and Y_S, X'_S of any compatible same-label
source must be Y_S or its complement. Both possibilities would make a
forbidden distance≥k; enough information remains to recover the released
component. A random zero-error encoder/decoder on this finite problem can
fix a common seed outside all null events, hence does not help. No claim
that general graph coloring gives an efficient codec.

**Exact k=3 family, less archive than raw anchoring.** If m=2^r−1 with
r≥2, the graph requires exactly 2^m/(m+1) colors and B=m−r bits. A
diameter-two cell contains at most m+1 elements: translate it to contain
0, so remaining words are singletons or weight-two edges. Weight-two
edges must pairwise intersect. If at least two meet, they are a star
(common coordinate) or a triangle (any edge avoiding the initial
intersection must use the two other endpoints and then forbids all
additional distinct edges). Each singleton must lie in every edge.
The star has at most m−1 edges and one singleton, triangle three edges and
no singleton. One edge and at most two singletons, or no edges and at
most m singletons also fit the bound. Thus m+1 is universal. Match with
a Hamming parity-check matrix of the m distinct nonzero r-bit columns.
Every source has a unique corrected center at distance≤1: compute
syndrome and flip its associated column, or no flip for zero syndrome.
Each radius-one ball has m+1 points and diameter two, giving exact labels.
Encoder stores only center index (m−r bits); decoder may scan center and
its m one-bit neighbors and select the unique X_S up to the already
resolved orientation, at O(mk) basic comparisons for this direct decoder
plus label instantiation. A simple fixed raw-anchor archive must cover
every k-subset, requiring m−k+1 raw positions; one hit resolves θ if
indeed shared. For m=7,k=3 exact archive 4 bits versus 5 raw anchors.

**First-answer and fresh-noise boundaries.** If a late order may put
any coordinate first and a zero-error answer is due before seeing the
rest, then for every same-label x≠x' choose a differing first coordinate
and flip θ across possibilities. Identical single reply is possible,
forcing failure. Thus first-answer cap requires m bits despite the same
eventual read budget; no future information can correct an irrevocable
past answer. Fresh independent BSC flips with full support require m
bits even if all k responses and a finite number of repeats are buffered:
on every fixed query set any finite transcript has positive likelihood
under every source, so at least X_S must already be determined by the
archive, and all legal S force all X. With adaptive additional legal
addresses the common transcript can be chosen step by step on each
same-label pair with positive probability, if the output must be exact.
This is a zero-error support barrier, not a claim that fresh repeats
cannot reduce mean risk. Likewise finite full-support validation of the
shared θ improves posterior confidence but cannot delete a branch from
the exact graph. A conclusive truly matched orientation/label could
remove that branch, paid separately.

## Known drift groups: exact anchor, storage, and positive pooled law
Take a fixed known set of k matched reads and a known partition thereof
into g nonempty groups. Within each group g' a single θ_g' silently flips
all corresponding replies; between groups independent fair θ_g'. The
receiver pays its usual k silent reads. Within each group Y reveals all
relative signs D_i=X_i xor X_{j_g'} of its coordinates versus a fixed
representative j_g', but its absolute representative Z_g'=X_{j_g'}
remains independently fair given all Y. This gives one independent
orientation degree per group, not one per repeated attempt.
 
If the decoder may additionally buy at most a true matched labels
of requested bits, the exact worst-case zero-error exchange is
    B + a ≥ g,
with B≥0 and count a truncated at g. Entropy lower: H(X_S|Y)=g, a
padded binary paid-output transcript supplies at most a bits
regardless of adaptive choices from M,Y and earlier replies. Upper:
retain representative bits for B groups and buy one true label for each
remaining group; it gives θ_g' from its matched Y and corrects all its
other queries. This proof also applies to a full-support biased independent
orientation as a zero-error statement by using the fair orientation law
only as a supported converse prior. In fair case with B=0 and expected
loss averaged over S, one should buy labels in the a largest-weight groups
(weight |group|/k): each untouched group has conditional risk 1/2 even
after seeing labels elsewhere. Outcome-adaptive choice cannot improve,
since orientations of untouched groups remain fair conditionally.

Without extra trusted labels and under the fair law, exact best B-bit
mean error is the ordinary weighted Hamming quantization distortion for
g independent representative bits, weights |group|/k. For a converse
condition on the exactly observed relative offsets D, already determined
by Y. Z is uniform given D and the representative replies Y_{j_g'} are
independent of Z conditional on D, because θ_g' fair; any irrelevant
outside payload is independent too. Thus a fixed B-bit archive conditional
on D cannot estimate the weighted Z vector better than an optimal
B-bit weighted quantizer (giving independent seeds cannot hurt this lower).
For achievability encode selected representative signs using that quantizer
and reconstruct each target sign by its observed relative offset.
With three equal-size groups one retained bit (majority of representatives)
gives mean 1/4 instead of 1/3 for a single raw representative.
If fresh fair flips independently affect every position, the same
formula instead has g=k; if all positions share the flip, g=1.
Correlated sites with nonfair known priors create a noisy side-information
compression problem not claimed to have this weighted-quantization formula.
Counting uncertain groups requires actual qualification, not observing
equal one-query accuracy. Absolute group boundaries and seal instructions
are a separate metadata ledger.

## Permitted postseal improvement, and evidence that is not learning
For the m7 Hamming archive, center zero contains source candidates e1
and e2. Paying only addresses 1,2 gives compatible opposite orientations
and cannot guarantee their output; adding one distinct matched address 3
separates them (the same orientation must fit every read). This is a
legal postseal update: **new observed relative constraints combine with
already retained information** to calibrate the unknown law.
Repeating exactly the same silent return under the shared θ adds no
constraint; feeding guesses back to the predictor as if they were labels
adds no evidence. With no archive and fair independent unknown group
orientations, seeing other same-group reads alone cannot fix absolute
sign, since the group-wide complement symmetry remains. A paid and
trusted label at a matched address breaks it in that group; an unrelated
root, unknown drift across blocks or private scorer truth cannot be used
as that label. No already-committed wrong answer is retroactively rescued.

Replay `python3 audit.py | cmp - audit.json`; all m7 payloads, k=3
subsets and orientation branches, exact weighted three-group mean and
partial-trajectory ambiguity control. No actual signal acquisition,
native run, training, hardware, physical cost or outward action.
