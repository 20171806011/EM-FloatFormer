# One next technical question and one bold conjecture

## What this stage settled

The actual old tau=1/2 cache fails the fourth query for every one-read
reader and action policy. The proof preserves a positive amount of compact
source mass and the entire cache. Two explicit repairs are now available:
a state-dependent finite label with extra coefficient 1/8 and one read,
or the unchanged old cache with two independent reads. The first milestone
is therefore closed; do not rerun the infinite-period argument or refit a
numerical slope in its place.

## Next falsifiable question: how many additional bits repair this cache?

Define w_add(r) as the smallest fixed number of bits in an appended message
C_r(s,v,z), while the old cache M_r is left unchanged. Both messages are
formed from the exact state before the question and fresh Gaussian noise.
The action a(M_r,C_r,t) in [0,1] and measurable reader are unrestricted.
Allow independent randomized encoding/decoding; no source-dependent real
weight outside the two finite messages. Require risk <=r^2 for each of
{0,1/2,1,sqrt(2)-1}, with sigma=sqrt(r).

Current bounds: w=0 fails eventually, and the constructed label gives

    limsup w_add(r)/log2(1/epsilon) <=1/8.

We have NOT shown that any fixed w fails, that w_add diverges, or that a
positive logarithmic lower coefficient is necessary. Those would be new
results. In particular 1/8 is a construction cost, not a proved minimum.

The immediate discriminating target is either a positive logarithmic lower
bound for arbitrary appended labels, or a repair with
w_add=o(log(1/epsilon)). The first existing pairing cannot simply be reused:
it preserves M but need not preserve C, and actions can change with C.
Analyze the finite feasible alias rectangles and the color classes induced
by C, with one common action for each complete message. Any discrete seed
must be thickened to positive source volume, with boundary and Gaussian
mass estimates; an isolated colored pair is insufficient.

Stop and archive when either conclusion is rigorously proved with actual
Lean kernels and an explicit operational assembly, or when a concrete
positive-mass coloring defeats the proposed within-color pairing lemma.
Do not claim a repair lower bound from its failure for one particular
label. If a sublogarithmic repair is found, the original four-query rate
is 7/8 by the inherited converse, which would directly refute the bold
conjecture below.

## Bold conjecture: four questions already demand coefficient one

Conjecture, still unproved: unrestricted encoders for
{0,1/2,1,sqrt(2)-1} at delta=1 and sigma=epsilon^(1/4) need coefficient 1.
Intuitively, three questions can reuse two wrapped coordinates and let one
new reading choose the right repeat. The fourth question may force us to
remember which repeats were paired, rather than let computation guess it.

This stage proves that statement only for a particular unchanged cache's
failure; it does not prove the conjecture. Even a sharp 1/8 appended-label
lower bound would concern augmentations of that cache, not all encoders.
A wholly different nonlattice encoder can still overturn the conjecture.
The unrestricted continuous-query liminf/limsup interval remains [7/8,1].

A reusable operator is a separate question: fixed/shared weights can supply
computation but do not restore distinctions missing from the input. For a
future learned patch experiment, hold cache, number of independent probes,
parameter precision and sample-specific weight choices accountable. The
present proof already excludes any shared operator for the unchanged cache
with one read; it does not exclude operators after information is repaired.
