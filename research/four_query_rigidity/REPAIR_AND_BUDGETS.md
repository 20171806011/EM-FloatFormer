# Two repairs distinguish lost state information from missing computation

## New knowledge, excluded explanation, next fork

After the first milestone was committed, this stage constructs two repairs
of the very same old three-query cache. A small additional source label
supports all real questions with one reading; alternatively two independent
readings support all real questions with no additional cache bits.

Excluded: a global reusable readout patch alone fixes the old one-read
cache. The previous theorem already allows every measurable readout, so
this failure precedes any architectural restriction. It cannot be removed
by more expressive arithmetic, more fixed weights, or more computation.

Next: determine the least additional sample-specific information needed
to repair this cache with one reading, or construct a different encoder
with coefficient below 1 for the four questions. The extra-bit construction
below is an upper bound, not a lower bound on all repair mechanisms.

## 1. Account for a local weight block at equal information budgets

Give protocols exactly the same old cache M, one fresh Gaussian reading,
action interval, and independent global operator G. G may be arbitrarily
nonlinear, use exact real arithmetic and unbounded computation, and be
selected or trained before the source is drawn. For every such G, the
paired-state proof still gives Risk_u>=c_* sigma^2. Thus the strongest
possible shared operator cannot repair M. This is an information statement
for a specified cache, not a statement about neural networks in general.

If a local block can instead be chosen from 2^w possibilities as a function
of the current exact state, those w bits are an additional message. The
cache/block pair has at most 2^(b+w) values, as kernel-checked in the parent
BoundedPieces.weights_count. It must be charged identically whether called
a cache label, an adapter selector or quantized weights. No continuous
sample-specific real parameter is free. This stage implements the extra
information explicitly as a finite label below, so it cannot be mistaken
for a same-budget improvement. A patch computed only from M and the same Y
is still a function of the original information and remains covered by the
converse. Independent new probes must be counted as new observations.

## 2. Add an anchor-within-anchor label, retain one reading

Keep h,H,K,Delta,s0,c,Wq,A0,B0 from PAIRED_STATE_PROOF.md, where A0,B0
are the known residue representatives and Delta<=r/8. Choose

    J=ceil(12h/H), d=h/J,
    ell=floor((s-s0)/d) in {0,...,J-1}, s1=s0+d ell.

Cache ell in addition to the original M. At boundary s=L use the same
floor convention as the original anchor; s-s0 remains in [0,h).
Then d<=H/12 and |F(s)-F(s1)|<=3d on the original compact interval.
Let Aq,Bq denote the true quantized coordinates. Their difference

    Dq=Aq-Bq = (A0-B0)+H k, k in Z,

approximates F(s)/2 with error at most 2Delta. Thus

    |Dq-F(s1)/2|<=3d/2+2Delta <H/2.

The decoder recovers Dq uniquely from that H-spaced lattice, without any
new observation. This recovers a difference of aliases, not both old state
coordinates. For every real t in [0,1],

    Tq_t=2(1-t)Aq+2t Bq = 2A0-2t Dq+2H n.

It now belongs to a known 2H-spaced lattice, regardless of whether t is
rational. The original one-read coarse tangent estimate B_t, action a=t,
selects the correct point on |Z|<=U. Convex quantization gives
|Tq_t-T_t|<=2Delta<=r/4. Clip to [-F(L),1]; its length is less than four.
The bad-noise probability is <=r^2/64, so every t has risk at most
r^2/16+16r^2/64=5r^2/16. This proves a written full-continuum upper bound
for the augmented encoder; the finite-label assembly and tail argument
remain explicitly outside the end-to-end Lean coverage.

The extra fixed-length field costs

    ceil(log2 J) = (1/8)log2(1/epsilon)+O(log log(1/epsilon))

on sigma=sqrt(r). Indeed h=Theta(sqrt(sigma)), H=Theta(sigma sqrt(log(1/r))).
Multiplying the old count C sigma^(-3/2)(H/r)^2 by J<=C h/H gives
C r^(-2) H/sigma<=C r^(-2) sqrt(log(1/r)). Hence this repair uses total
coefficient 1 and one observation. This does NOT establish that 1/8 is the
smallest possible additional coefficient, or that all encoders need 1.

## 3. Keep exactly the old cache, allow two independent readings

For a separate comparison, change the observation budget from one to two,
with the same source, noise scale, cache-before-query timing and average
squared risk. Preselect a0=0,a1=1 and read

    Y0=v+sigma Z0, Y1=v-s+sigma Z1,

with independent standard Gaussian Z0,Z1. No adaptive second action is
needed. Form

    zhat=Wq+cY0,
    shat=clip(Y0-Y1,[0,L]), fhat=F(shat),
    Ahat=zhat/2, Bhat=(zhat-fhat)/2.

On |Z0|,|Z1|<=U, projection onto [0,L] does not increase s error, F is
3-Lipschitz there, and therefore

    |zhat-z|<=sigma/2+3sigma U,
    |fhat-F(s)|<=6sigma U,
    |Ahat-A|<=sigma/4+3sigma U/2,
    |Bhat-B|<=sigma/4+9sigma U/2.

Each coordinate's TRUE quantized value differs by at most Delta<=r/8.
Since H/2=2(sigma+r)+6sigma U, even after adding r/8 the two bounds are
strictly below H/2. Recover Aq from A0+H Z and Bq from B0+H Z by nearest
point. All real questions are then answered by their convex combination,
with error <=r/4 before clipping. The union tail is <=r^2/32, so risk is
at most 9r^2/16 for every t. This proof uses the same old cache and stores
no second-stage message; it explicitly spends one EXTRA independent read.

The original cache has critical coefficient 7/8. Thus for THIS fixed cache,
no global computational upgrade can replace that extra reading, while the
finite source label in section 2 can. This is not an O(1)-bit equivalence
claim and does not improve the parent's globally optimized two-read 3/4
rate. It isolates why this particular stored representation fails.

## 4. Scope

Repair.lean checks the actual 3-Lipschitz bound for F by its derivative,
alias unrolling, strict refined-anchor guard, convex quantization, coordinate
error budgets, the strict two-read guard INCLUDING quantization, both risk
budgets and storage-exponent algebra. Projection, application of these
lemmas to the complete decoders, Gaussian tails, code counts and complete
operational assemblies remain written. Finite high-precision tests check the explicit decoders;
they neither prove those assemblies nor settle minimal repair cost.
