# Independent audit of the supplementary ideal-quotient construction

The parent supplied this construction after the independent offset-address
encoder and executable decoder were already written and tested. They share
the algebraic-norm mechanism; neither proof needs the other's cache. The
main PROOF.md and executable check_code.py use offsets and Pell recurrence,
so their correctness does not depend on a quotient-index implementation.
The additional algebra/rounding/gap kernels are in ZQuotient.lean.

## Model and inherited results

The source and timing in ../cache_observation_computation/JOINT_NOISE_CURVATURE.md
are precisely the current exact-state, pre-question cache and one Gaussian
read experiment. Its lower-bound argument tests ONLY t=0,1, with arbitrary
measurable cells/readers and a,b in [0,1]; it does not require the continuum
risk assumption elsewhere in the proof. Thus the inherited 7/8 lower bound
covers the present four queries. Its complete analytic converse remains a
written theorem with partial formalization, as originally recorded.

The coarse tangent formula and |e_t|<=sigma,c<=3 are explicitly present in
../one_read_continuum/RATIONAL_GRID.md, section 2. Our h=sqrt(sigma)/2 is
<=L for sigma<=1, so it is that exact coarse code. The new four-query result
does not claim the two old fine residues were adequate after all.

## Candidate, constants and precise embeddings

Let R=Z[sqrt(2)], U=sqrt(2 ln(128/r^2)), and

    H=256(sigma+r+3sigma U), n=ceil(16H/r),
    m=floor(n sqrt(2))+2, beta=m+n sqrt(2),
    beta'=m-n sqrt(2) in (1,2].

The closed [1,2] bound proposed by the parent is valid; the sharper lower
endpoint is strict. beta>=2n>=32H/r. For x=z,F(s), round independently
beta*x/(2H) and beta*x/(2sqrt(2)H) to integers a,b, with a fixed half-tie
rule. Define

    xq=H*(a+b sqrt(2))/beta,
    xq_internal=H*(a-b sqrt(2))/beta'.

The rounding errors ea,eb have magnitude <=1/2. Physical error is bounded
by (H/beta)*(1+sqrt(2))/2 <=3r/64<r/8. The internal ideal terms cancel
exactly, so |xq_internal|<=3H/2<2H. H is a shared EXTERNAL REAL SCALE;
it is NOT subjected to a field embedding or silently assumed algebraic.
Store only the class of a+b sqrt(2) in R/beta R for each of the two x's.

## The quotient has D labels, not D squared

Multiplication by beta on integer coefficient columns is

    M_beta = [[m,2n],[n,m]], D=m^2-2n^2=beta beta'>0.

Here is an explicit two-integer canonical label algorithm, avoiding the
mistake of charging two independent residues modulo D:

1. Set g=gcd(m,n)>0, M=m/g, N=n/g; choose Bezout u,v with uM+vN=1.
2. U=[[u,v],[-N,M]] is an integral matrix with determinant 1 and integral
   inverse [[M,-v],[N,u]]. It sends M_beta to [[g,c],[0,h]], where
   c=g*(2uN+vM), h=g*(M^2-2N^2)=D/g>0.
3. For (x,y)=U(a,b), let ell=y div h, ry=y mod h and
   rx=(x-c*ell) mod g. Transmit (rx,ry) in {0,...,g-1} x {0,...,h-1}.

Subtracting a multiple of (c,h) then (g,0) shows every coset has such a
representative. Two such representatives in one coset must have equal
ry, since their y difference is a multiple of h of magnitude <h; then
rx also agrees. U inverse maps each representative back to an integer
coefficient pair. Thus there are EXACTLY gh=D classes. The displayed
matrix identities and gh=D are kernel checked; the coset-bijection/count
assembly is written, with a separate finite integer test, not a claimed
Lean cardinality theorem.

Because beta<=3n+2 and beta'<=2, D<=6n+4<=96H/r+10. This supplies the
required O(H/r) count for EACH scalar, not O((H/r)^2) per scalar.

## Finite candidate sets and separation

For each label enumerate coefficient pairs in its coset satisfying a
fixed bounded physical interval containing xq and |xq_internal|<=2H.
The two embeddings are an invertible real linear map of Z^2, so this is
finite. The rounding construction makes the true pair feasible. Exact
algebraic comparisons and fixed tie rules define measurable finite maps;
no unbounded real side channel is introduced.

For two feasible state candidates with the same pair of labels, each
physical-coordinate difference belongs to H R. Therefore at every listed
query, since 2t in R,

    d=(zq-t Fq)-(zq'-t Fq') in (H/2)R.

Its internal difference satisfies
|d_internal|<=4H(1+|t'|)<14H, since the largest |t'| is 1+sqrt(2).
For nonzero d, d*d_internal is H^2/4 times a nonzero integer, so
|d|>=H/56. This conclusion does not assume the candidates form one real
arithmetic progression. Equal projected targets are harmless.

The observation/quantized-target error on |Z|<=U is at most
sigma+3sigma U+r/4, less than half of H/56 with the displayed factor 256.
Nearest projected-target decoding followed by the original clipping gives
risk <=r^2/16+r^2/4=5r^2/16. Total message count is
C sigma^(-3/2)(H/r)^2, the same 7/8 leading coefficient on sigma=sqrt(r).
This supplementary operational argument is written; its complete
enumerator and probability/cardinality assembly have not been checked in
Lean or benchmarked as an independent full decoder.

## Relationship and remaining limits

The independent main code stores two small physical offsets to a bounded
quadratic address set. This alternative first makes a very fine algebraic
quantization and stores its finite ideal class. Both preserve a bounded
second embedding, use the integer norm to separate question-dependent
projections, and need only one original sensor action a=t.
The quotient route has smaller constants and no main-code small-r q>=2
selection restriction. Neither argument extends automatically to all real
queries: denominators and conjugate coefficients enter its constants.
