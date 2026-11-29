# Uniform noise, depth and confidence in the inherited tree oracle

Fixed baseline: `98c632edf5acfbc3aa2d26cfd4f6333ff34bbe9b`.
This closes the previous NEXT_TASK conjecture; it does not change the dictionary.

## Model and result

Keep `../probe_backtracking/THEOREM.md` and `LOWER.md` verbatim as the operational
model: N=2^m mechanisms, m>=1; only real internal-node probes with means -1,0,1;
independent N(0,tau^2) noise per physical call; known tau>0; arbitrary independent
seeds; deterministic maximum number K of raw calls; uniform success for EVERY
mechanism. The state cache, source readout, and m-bit persistent global patch
index are unchanged. Calibration is the previously explicit separate mechanism
oracle, not an extra free state observation. Natural logs below.

For 0<delta<=1/4, let K* be the optimal fixed budget for identification. Then,
with UNIVERSAL constants, simultaneously for all m,tau,delta,

    [m+tau^2 m+tau^2 ln(1/delta)]/24 <= K*
    K* <= 384 [m+tau^2 m+tau^2 ln(1/delta)].             (1)

The constants are deliberately loose. The result is an all-scale bound, not a
subsequence or a statement with constants depending on noise. It also gives
Theta(m+tau^2[m+ln(1/eta)]) for worst-mechanism expected continuous-task linear
patch loss 0<eta<=1/8, by the baseline one-hot/nearest-one-hot reductions.

## Upper: retain the conditional error exponent

Use exactly the baseline ONE-batch controller, thresholds h=g=1/2, true original
parent probes on virtual leaf chains, a fixed horizon, no first-leaf stopping.
Write v=tau^2 and take integers

    q=max(1,ceil(128v)),
    L=ln(1/delta),
    T=max(2m,ceil((128v/q)L)).                           (2)

All qT raw calls are counted. A batch mean has variance v/q. The Gaussian
one-sided half-unit tail is <=exp(-q/(8v)). The worst off-path internal state
has two tails. At every history, for every true leaf, the probability of a
move other than the edge towards the true infinite verification path is

    p_bad <= 2 exp(-a),   a=q/(8v)>=16.                 (3)

The true path has means +/-1; a false internal node has mean 0. The signed
parent validation on a false chain has mean 0 or -1. These exhaust root,
internal, sibling-leaf, other-leaf and chain cases. Root rejection is a stay,
which is better than the -1 charged to a bad step. Equality at thresholds has
zero probability, and can be assigned either way.

Let E_T count bad steps. The INFINITE-true-path potential from the baseline
satisfies Phi_T>=T-2E_T. Phi_T>=m certifies the true leaf/chain. Hence, since
T>=2m, failure implies E_T>T/4. No independence of bad steps is assumed.

For every history, with lambda=a/2,

    E[exp(lambda 1_bad)|history]
       =1+p_bad(exp(lambda)-1)
       <=1+2exp(-a/2)<=2.

Iterated conditioning gives E exp(lambda E_T)<=2^T. Markov and 2<=exp(a/16)
therefore give

    P(failure) <= exp(-aT/8) 2^T
                <= exp(-aT/16)=exp(-qT/(128v))<=delta. (4)

This is a conditional-binomial moment bound, not an iid-binomial assertion.
The Lean finite-history recursion proves the moment and failure inequalities.
The inherited physical-controller conditioning and Gaussian-batch assembly
remain a written measure-theoretic step; see FORMAL_COVERAGE.md.

Rounding is harmless uniformly: 1<=q<=1+128v, 128v<=q, and
T<=2m+(128v/q)L+1. Thus, using m>=1,

    qT <= (2m+1)(1+128v)+128vL
        <= 384(m+vm+vL).

As v decreases, q=1 eventually. Confidence then costs v ln(1/delta), until
traversal dominates, instead of always costing ln(1/delta) rounds.

## Lower: three different bottlenecks

1. **Ternary capacity, including randomization.** The inherited noiseless
oracle simulation with fixed random tapes gives (1-delta)2^m<=3^K.
Because delta<=1/4, an integer 2K<m would imply
3^K<=2^(2K)<=2^(m-1)<(3/4)2^m, a contradiction. So K>=m/2.

2. **High-noise depth.** Put a uniform prior on leaves and include all
independent algorithm seeds in the transcript. Given ANY history, the next
chosen probe is fixed; its unknown mean A belongs to {-1,0,1} and has
conditional variance at most 1. Fresh Gaussian noise is independent. The
conditional mutual information in NATS is at most

    min(ln 3, (1/2)ln(1+1/v)) <= 1/(2v).              (5)

For clarity, the Gaussian part follows from h(A+tau Z)<=
(1/2)ln(2 pi e[Var(A)+v]) and h(tau Z)=(1/2)ln(2 pi e v).
These entropies exist: the conditional density is a finite mixture of three
Gaussians with bounded means. Thus this bound applies to posterior input
laws, not just a fixed prior or independent sequence. Conditional chain rule
sums (5) over K calls. Fano gives

    (1-delta)m ln2 - h_binary(delta) <= I <= K/(2v).

Using h_binary(delta)<=ln2 and delta<=1/4, for m>=2 this implies
K>=v m ln2/2. The m=1 case is supplied by the next bound. Consequently for
all m>=1, K>=v m ln2/4>=vm/8.

The standard Gaussian maximum-entropy and Fano facts are used in this
written proof; this stage does not claim a Lean formalization of entropy
or the adaptive conditional-information chain. Primary background:
[MIT 6.441, Chapter 17](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/24fb44b6a101e847c32ffe38bbeeea6e_MIT6_441S16_chapter_17.pdf),
[Chapter 21 on feedback](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/a5ff16d929efde1d8313e12e372aa94b_MIT6_441S16_chapter_21.pdf).
The application to this posterior ternary probe is derived above.

3. **Confidence, including delta=1/4.** Take two leaves. On the same observed
history the policy chooses the same action in both worlds. Each conditional
Gaussian KL is at most 2/v, so the transcript KL is <=2K/v. Data processing
to the event of declaring the first leaf gives

    2K/v >= (1-2delta) ln((1-delta)/delta).

This is the baseline KL cross-check, now needed at delta=1/4 (where the looser
previous affinity lower v ln(1/(4delta)) vanishes). The binary KL minimum over
p>=1-delta and q<=delta is attained at p=1-delta,q=delta: derivatives are
positive in p and negative in q in this rectangle. Since 1-2delta>=1/2 and
ln((1-delta)/delta)>=ln(1/delta)-ln2 >= (1/2)ln(1/delta),

    K>=v ln(1/delta)/8.                              (6)

For m=1, (6) is >=v ln2/4, completing item 2. Each of m,vm,vL is <=8K;
summing gives the lower constant 1/24 in (1). No constant depends on tau.

## Boundaries and scope

At m=0 no identification is needed and K*=0. At tau=0, m noiseless calls
identify with zero error; (1) is stated only for positive tau. At delta=0
and m>=1, finite-budget Gaussian transcripts are mutually absolutely
continuous, so exact identification is impossible. We use no expected-time
stopping convention. Known noise is used to choose q,T.

This finishes the uniform law IN THE TREE DICTIONARY. It says nothing by
itself about fixed low-dimensional smooth geometry. That is a different
experiment addressed in GEOMETRY.md, with all continuous actions available.
