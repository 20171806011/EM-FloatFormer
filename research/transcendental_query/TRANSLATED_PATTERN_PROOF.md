# Finite translates attain coefficient 7/8 for the e-2 query

## New positive result

In the unchanged exact-state, late-query, one-Gaussian-read experiment,
Q={0,1/2,1,e-2} has normalized optimal cache coefficient7/8. This is a
written operational theorem using the verified primary transcendence
measure below and the checked finite-cover/decoding kernels. It is NOT
an end-to-end Lean theorem. It is not a claim of an O(log log) additive
remainder at the limiting coefficient, or of uniform constants in degree.

For each FIXED integer d>=2 and each FIXED eta>0, the construction gives

    limsup_{epsilon->0} b_Q(epsilon)/log2(1/epsilon)
       <=7/8+(1+eta)/(4(d+1+eta)).                       (1)

For example, d=2,eta=1/2 gives55/56<1. Taking the infimum of these bounds
AFTER taking each all-scale limsup gives at most7/8. The inherited endpoint
lower bound supplies at least7/8. No precision subsequence or unproved
uniform choice d=d(r) is used.

This does not contradict the new rational-modular family converse or the
raw-box obstruction. The encoder below transmits a finite TRANSLATION
label instead of rational residues. Many translates cover holes in the
individual polynomial pattern; the cost of all their indices is counted.

## 1. The e-specific arithmetic premise is verified from a primary source

Ernvall-Hytonen, Matala-aho and Seppala, *On Mahler's transcendence measure
for e*, arXiv:1704.01374v3, Theorem1.1, bounds the exponent by d+O_d(1/log log B)
for integer polynomials in e of degree at most d and height B. Its theorem
has an explicit large-height condition for each fixed d. Consequently,
for every fixed d,eta>0, there are c>0 and N0 such that every nonzero
P in Z[X] of degree<=d and coefficient magnitudes<=4N satisfies

    |P(alpha)|>=c N^(-d-eta),      alpha=e-2, N>=N0.     (2)

Indeed apply the e theorem to P(X-2): translation preserves nonzeroness
and increases height by only a fixed d-dependent factor. Constants are
absorbed using an eta/2 slack. The primary source's bound is for e itself;
we do NOT substitute its different, weaker general estimate for e^a.
The Hata DOI was not accessible in this tool session; the verified newer
primary theorem suffices. Neither transcendence measure is formalized
in our Lean sources, and no new axiom is declared for it.

Primary source: https://arxiv.org/pdf/1704.01374 , Theorem1.1, PDF page2.

## 2. Original model and all parameter choices

L=ln2, s,v in[0,L], z in[0,1], density exp(s+v); F(s)=s+exp(s),
T_t=z-tF(s), epsilon=r^2, sigma=sqrt(r). Cache precedes t and fresh Z.
For each revealed t choose exactly one action a=t in[0,1], read
Y=v-t s+sigma Z, then decode. Risk is max_t E[error_t^2].

Set

    h=sqrt(sigma)/2, U=sqrt(2 ln(128/r^2)), Delta=r/32,
    H=16*(sigma+r+3sigma U), B=16h.

Retain only the standard coarse anchor j=floor(s/h) and sigma-step W bin,
where s0=jh,c=1+exp(s0),W=z-cv. These have O(1/(h sigma)) possibilities
and yield B_t=T_t+e_t+c sigma Z, |e_t|<=sigma,2<=c<=3. Write u0=F(s0).
Then 0<=F(s)-u0<=3h, including the last partial anchor.

Fix the c,d,eta in(2), choose

    S=(32/c) H N^(d+eta),
    N=floor([c(1-alpha) h/(64H)]^(1/(d+1+eta))).         (3)

For all sufficiently small r, N>=max(2,N0), H<=h and Delta<<H. Formula(3)
gives S N/(1-alpha)<=h/2. The finite scalar pattern

    G={S sum_{i=0}^{d-1} a_i alpha^i : a_i in{0,...,N-1}}

has N^d distinct points and lies in[0,h/2]. Let A subset Z be the rounded
pattern: each g is rounded to a nearest multiple Delta*a, ties upward.
The round map is injective: (2) gives scalar differences at least32H,
far greater than Delta. Thus |A|=N^d and A lies in a nonnegative integer
interval of length O(h/Delta). All parameters are global protocol constants,
not sample-dependent weights or side information.

## 3. Projection clusters survive fine-grid rounding

For two pattern pairs (gz,gf),(gz',gf'), twice their projected difference
at any t in Q equals S P(alpha), where P has integer coefficients of
magnitude at most4N and degree at most d. The factor2 clears the query1/2.
For t=alpha, multiplication shifts degree d-1 to d. Therefore their
unrounded targets are either IDENTICAL, or separated by at least16H.

Each rounded target differs from its original target by at most
Delta*(1+t)/2<=Delta. Equal-original-target pairs form a cluster of rounded
answers with diameter at most2Delta. Different clusters are separated
by at least16H-2Delta. The decoder may use actual t throughout; there is
no rational approximation, no forgotten zero-projection case and no need
to recover the individual pattern pair inside a cluster.

## 4. A finite set of translations covers every continuous source state

Partition z into blocks k=floor(z/B). Encode only k mod3, not k itself.
For the encoder's current block/anchor, round the two LOCAL real coordinates

    z-kB,          F(s)-u0

to the nearest multiples of Delta, obtaining an integer point x in

    R={0,...,ceil(B/Delta)} x {0,...,ceil(3h/Delta)}.

Each coordinate error is at most Delta/2. Let P=A x A. If A subset[0,J],
all translations x-a, x in R,a in P, lie in the integer rectangle

    V={-J,...,ceil(B/Delta)} x {-J,...,ceil(3h/Delta)}.

There is NO modular wrap. For every x in R, exactly |P|=N^(2d) distinct
v in V have x in v+P. Both |R| and |V| are O((h/Delta)^2).

Double counting gives a deterministic greedy cover: for any uncovered
U subset R there is a v covering at least |P| |U|/|V| points. After m
steps, at most |R|(1-|P|/|V|)^m points remain. In particular

    m <= ceil((|V|/N^(2d))*(ln|R|+1))
      <= C_(d,eta) (h/r)^2 N^(-2d) log(1/r)              (4)

translations suffice. Fix a lexicographic choice at each greedy tie, so
there is no shared random seed to transmit. Equivalently the probabilistic
union-bound proof gives the same finite existence result. The finite greedy existence theorem, incidence and shrinkage kernels are
checked in Lean. The identification of this particular integer rectangle
and polynomial pattern with its hypotheses is written and exercised on
a small explicit grid.

The source encoder picks the FIRST covering translation for its rounded
local x, and transmits its index. Consequently the full message is

    (s-anchor, W-bin, z-block colour, translation index).

A given message covers a whole collection of continuous source cells;
its action at a given t is the same a=t everywhere. Borel measurability
follows from finitely many floors/nearest-rounds and a finite first-cover
selection. No continuous source is replaced by the grid: rounding error
is bounded statewise and accounted for in the target risk.

## 5. Same-colour remote blocks do not confuse the single observation

For a received message, enumerate all source z-blocks of its colour and
all translated pattern points lying inside R. The true rounded local point
is among them. A candidate in block k has zq in[kB,kB+B+Delta] and
uq in[u0,u0+3h+Delta]. If k'>k has the same colour, k'-k>=3, so for every
t in[0,1] the projected target difference is at least

    2B-3h-2Delta=29h-2Delta.                             (5)

For small r this is greater than16H. Thus different blocks cannot create
new close clusters. The modulus3 costs only a constant number of bits;
it is not a substitute for sending a full block index for free.

Compute B_t from the ONE observation and choose the nearest candidate
true-t target; use any fixed tie order and clip to[-F(L),1]. On |Z|<=U,
B_t is within E=sigma+3sigma U+Delta of the true rounded target. Equations
(3),(5) and H=16*(sigma+r+3sigma U) give strict separation greater than2E
from every other cluster. The selected candidate therefore lies in the
true cluster. Its error from the original target is at most

    2Delta + Delta =3Delta.                             (6)

The first term is within-cluster spread; the second is source rounding.
Clipping cannot increase that error. Off the guard, squared error is at
most16. Since Pr(|Z|>U)<=r^2/64,

    E[error_t^2 | source] <=9Delta^2+16*r^2/64
                          =265r^2/1024<r^2.             (7)

This holds at EVERY source state and every t in Q, hence for the required
continuous-source risk. No query union bound or extra observation is used.

## 6. Rate, ordering of limits, and computational scope

Multiplying(4) by the coarse count and three colours gives

    N_messages <= C/(h sigma)*(h/r)^2*N^(-2d)*log(1/r).

For each fixed d,eta, N is a constant-factor multiple of
(h/H)^(1/(d+1+eta)); h=Theta(r^(1/4)),H=Theta(r^(1/2)sqrt(log(1/r))).
Taking logarithms proves(1), with an O_(d,eta)(log log(1/epsilon)) remainder
for that FIXED d,eta bound. The minimum admissible precision and constants
can grow extremely fast with d. We assert no practical gain at the small
fixtures and no O(log log) remainder for the limiting7/8 theorem.

This is an all-scale construction: for every fixed d,eta it works for ALL
r below a threshold, because(2) holds for all sufficiently large heights
and the floor in(3) costs only a fixed factor. Taking limsup first, then
d->infinity with eta=1/2 fixed, gives7/8. Endpoint lower bound gives the
matching limit. The runtime/table size of the globally fixed greedy cover
may be enormous; this ideal code optimizes sample cache bits, not compute.
No sample-dependent table or weights are free. The delivered small examples
verify the cover, clusters and actual one-read interface; they do not run
the asymptotic greedy table at theorem-scale parameters.

## 7. Extension and remaining arithmetic question

The same argument applies to any fixed finite Q subset Q(e) intersect[0,1].
Clear fixed rational coefficients and fixed rational-function denominators
in the projection differences. If their maximum numerator/denominator
degree is k, the relevant integer polynomial has degree at most d+k-1
and height O_Q(N). The same primary theorem then gives, for fixed d,eta,

    limsup b_Q/log2(1/epsilon)
       <=7/8+(k+eta)/(4(d+k+eta)).                       (8)

All fixed denominators and their actual nonzero values enter constants.
Let d grow only AFTER the limsup. This proves7/8 when endpoints are present,
and only the upper bound otherwise. Constant-only families are already
covered by the earlier rational theorem.

Thus transcendence alone does not restore coefficient1. Arbitrary fixed
finite REAL query sets remain open: an analogous quantitative multi-polynomial
separation premise has not been established for every such set. A finite
cover fixes raw pattern holes, but it cannot create the arithmetic gap
for free. NEXT_TASK.md isolates that remaining premise rather than declaring
arithmetic independence from the success of e.
