# A finite-response cut and a prospective test of memory

This note separates (i) the architecture-free lower bound for one specified
resource cut, (ii) an explicit witness, (iii) implications of measured law
closeness, and (iv) the measurements that would be necessary. No field data
are used. “Exact” here concerns the declared loss and access model.

## 1. Resource model and headline theorem

There are J independent packets Y_i, each uniform on 2L symbols (L >= 1).
Only one old label M with at most 2^m possibilities survives the cut.
The question Q=(i,t) arrives independently after sealing the label; i is
uniform, t can have any fixed distribution conditional on i. Truth B has
conditional mean g_it(Y_i), unaffected by the policy or its random coins.
Assume finite second moments. All results cover strictly noisy signed binary
truths with |g|<1. Cost is mean squared forecast loss in excess of a
full-record Bayes comparator that also does not know the verifier outcome:

    D(policy) = E[(g_Q(Y)-forecast)^2],   D* = inf D(policy).

The identity follows by expanding around the conditional mean. A paid
post-question interaction returns at most L distinguishable final transcripts
given M, Q, and fixed random coins. It may perform arbitrary adaptive
computation on the **whole** archive, not just on the queried packet. This
includes b binary trials with L=2^b, counting stop times as distinguishable
outcomes. The answer cannot otherwise depend on Y. So each old label and
question has a menu of at most L possible scalar forecasts. Neither the
labels nor the menus are prescribed. Randomization is allowed: fix the entire
independent tape, prove the lower bound and average. Extra public or hidden
state correlated with Y across the cut is NOT free. In particular, timing,
read failures or question routing cannot silently enlarge the menu.

Let c>0. Assume every question separates its 2L possible scalar means by at
least 2c. Define the normalized **total** penalty and old deficit

    A = J D*/c²,       d = J-m,       0 <= m <= J,
    G(x) = max(0, 2-2x, 3-4x, 4-8x).

Then, for all J,

    A >= max{G(2^-d), J-2^(m-1), J Phi(d/J)},                     (1)
    Phi(u) = 4p(1-p),   p in [0,1/2], h_2(p)=u.

The statement with G holds also with K non-power-of-two old labels at
argument K/2^J. No asymptotic assumption, policy search or oracle choice
enters these bounds. If each question admits a pairing of all its symbols
with within-pair gap exactly 2c, and arbitrary L-valued archive responses
are permitted, then

    A = d    if d in {0,1,2,3} OR m in {0,1,2}.                  (2)

In particular the **complete** integer memory curve is then known for
J<=6. At larger deficits, simply dropping d coordinates can be suboptimal.
A single common binary coloring splitting every selected minimum-gap pair
suffices for the sharp asymptotic results in §4. For a restricted probe
library these upper bounds require the indicated residual indices really
be available. Section 5 gives a case where one ordinary local sign works
even though the competing policies are granted global binary responses.

This is a law of **old persistent information versus paid response
cardinality**, not a bound on FLOPs, total peak workspace, arbitrary online
regret, unbounded repeated questioning or physical energy.

## 2. From arbitrary global replies to a binary cut

Fix a deterministic tape. For the lower bound pick one t_i at every i.
After proving a summed bound independent of the profile, average over the
t_i with the given marginals. This is a proof device, not a delivery of
extra transcripts. At each old label and coordinate, form the L potential
decisions. For each packet symbol take the distance from its scalar mean to
the nearest decision and assign it to such a center (ties fixed). Replacing
the actual loss by this local minimum can only help a policy, even when it
chooses replies as functions of the entire record.

**Residual pairing.** In any center group of size >=2 keep the two nearest
symbols. Their distances sum to at least 2c by separation. All surplus
symbols have distance >=2c since an open interval of length 4c cannot
contain three points separated by 2c. Send the surplus to groups with zero
or one retained symbol, making L pairs in total. This is a partition of
the symbols for the proof, not a policy. Every pair has sum of distances
>=2c. Equivalently sort absolute residuals, and pair smallest with largest,
second smallest with second largest, etc. To see this, each center accounts
for at most two marks in the nested windows distance <= r and distance
< 2c-r, counted with multiplicity, when 0<=r<c. If the sorted pairing
failed at distance r<c those windows would contain at least 2L+1 marks.
The checked form in Pairing.lean uses two half-open strips of length 2c.

Within each virtual pair assign one distance a positive sign and the other
a negative sign, so squared loss is preserved but opposite virtual signs
are now separated by at least 2c. Partition all (2L)^J records by

    (actual old label, vector of J virtual pair indices).

There are at most 2^m L^J cells. In each, records are uniquely represented
by distinct words of the binary J-cube. This bijectivity given the cell
holds even though the virtual pairing depends on M, each question and the
entire decoder menu. Distinct words with different bit i have signed
residuals at i separated by at least 2c. For any cell S of size s>0,
let H be the **ordered** sum of all pairwise Hamming distances. Variance
about the empirical mean bounds squared norm about zero from below. Thus

    sum_{y in S} sum_i loss_i(y) / c² >= 2 H / s
      = 4s sum_i p_i(1-p_i),                                  (3)

where p_i is the smaller marginal probability at bit i. The actual agent
never gets all these indices or any of the virtual signs.

The same reduction works for metric-valued targets with squared metric
penalty whenever the nested-window count holds for candidate centers:
separation plus at most two targets per open radius-2c ball is sufficient.
Separation alone need not imply that packing condition in higher dimensions.
For a vector-valued squared Euclidean forecast, the initial risk identity
still holds by orthogonal projection, but one must check this extra geometry.

## 3. Finite geometry, coding and a separate entropy bound

Here is a direct proof of the cube inequalities, so the constants can be
checked without extrapolating a small enumeration.

1. H >= s(s-1) by distinctness.
2. Split even and odd parities with sizes p>=q. Same-parity distinct
   distances are at least two; opposite-parity distances at least one.
   Thus H >= 2p(p-1)+2q(q-1)+2pq >= 3s²/2-2s.
3. Let e count opposite-parity distance-one edges. Distinct q-side words
   share at most two p-side neighbors: unit paths between them require
   distance two and can flip either differing bit first. Thus, on the p
   side, sum deg(deg-1) <= 2q(q-1). For integer degree k,
   k(k-1)>=4k-6. Consequently 2e<=3p+q(q-1)<=pq+p+q for q>=2, the last
   inequality by (p-q)(q-2)>=0. For q=0 or 1 the edge bound is immediate.
   Nonedge opposite-parity pairs have distance at least three, hence
   H >= 2p(p-1)+2q(q-1)+6pq-4e >= 2s²-4s.

Applying each line separately to (3), summing, then dividing by (2L)^J
gives G(2^-d). The middle facet matters when cell counts are non-dyadic.
The proof applies to any fixed-length binary word embedding, not just J.

For the small-memory bound, view S as a subset of a uniform J-cube of
signs X and let a=s/2^J. For v=E[X 1_S], symmetry gives
2v=E[X(1_S(X)-1_S(-X))]. Project along v/||v|| when nonzero; coordinate
orthogonality and Cauchy give 4||v||²<=2a. Thus the total squared conditional
bias within S is at most 1/(2a), and (3) is >= sJ-2^(J-1). Sum over the
cells to get J-2^(m-1). At m=0 the entropy bound below gives J exactly.

Let the cut key be K and virtual word U. Then
H(U|K)=H(Y|K)>=J-m bits since Y is uniform and at most m+J log₂ L bits
describe K. Subadditivity gives sum_i H(U_i|K)>=J-m, i.e. the average
binary entropy of the cell marginals is at least d/J. Phi is increasing
and convex: for 0<p<1/2 its derivative with respect to h_2(p) equals
4(1-2p)/log₂((1-p)/p), which increases with p by
u-1/u >= 2 ln(u) for u=(1-p)/p>=1 (differentiate). Endpoints follow by
continuity. Jensen in (3) gives J Phi(d/J).

**Witness.** On m selected packets store a fixed balanced half index each.
For a stored packet return its position within the indicated half (at most L
possibilities), hence exact prediction. On an omitted packet return the
minimum-gap pair index for this question and use its midpoint. The old
encoder is the **same** for every question, with no t-specific codebook
leaked across the cut. This costs dc²/J, proving (2) with the lower bounds.
If m>=J use J halves exactly. When only specific sensors exist, their
availability, timing and scratch cost must also be verified.

**Boundary on the access assumption.** With four outcomes
(-7,-1,1,7)/8, predicting from the leading physical sign gives excess
9/64; an arbitrary one-bit report isolating +7/8 and using -7/24 elsewhere
gives 13/96, smaller by 1/192. Here the middle gap is too small for
c=3/8 in (1). A correct physical-sign bound cannot be silently promoted to
a statement about all binary archive interventions.

## 4. A staircase invisible to a smooth first-order entropy law

For these upper bounds assume a common fair binary coloring P_i splitting
every chosen minimal-gap pair at packet i, independent of which question
will be asked. Equivalently, the union of the chosen matching graphs must
be bipartite: a 2-coloring gives the split, and a split itself is such a
coloring. Uniformity makes the P_i independent fair signs. Encoding the P
vector and returning the pair index makes each prediction its midpoint
plus c times the decoded sign estimate (or its negative according to the
question and pair). Thus an estimated color of zero costs one normalized
unit per symbol, and a wrong hard sign costs four. Any fixed codebook can
be ranked into a single m-bit label. Large codebook search, transient
workspace and online lookup complexity are not included in this resource
cut; the exact short parity witness in §5 needs no such search.

Write A_J for the optimum in (1) and allow d=d_J. The following regimes
are consequences, not a smooth extension from a numerical fit.

### 4a. Fixed d and arbitrary label density

If an n-bit color vector can be sent using K_n labels with
K_n/2^n -> x in (0,1], its normalized total penalty has limit G(x).
The lower bound is §3. For the upper bound, reserve a prefix of s bits
with s tending to infinity, s=o(n), and store it exactly. According to
the prefix value, use one of several suffix codes. Storing all but
0, 1 or 2 of the remaining bits gives pairs (label fraction, penalty)
(1,0), (1/2,1), (1/4,2). A fourth option uses a growing suffix block of
2^t-1 bits, t tending to infinity, with a radius-one Hamming code, storing
other suffix bits exactly. Its label fraction is 2^-t and penalty <=4.
Indeed the parity-check matrix has every nonzero t-bit column once.
The syndrome selects either no flip or one unique bit to flip and the
image is the kernel of size 2^(2^t-1-t). For uniform bits, shrinking
the corrected signs by 1-2/2^t gives total penalty 4(1-2^-t)^2, since
each word of the kernel has exactly 2^t equiprobable preimages.

The lower convex chain of these four limiting points is exactly G.
Split the 2^s prefix values between adjacent options, rounding toward
the lower label fraction. Concatenating their disjoint ordered label
ranges uses the **sum** of the suffix alphabet sizes, not their maximum
times 2^s. The prefix is recoverable from the range; no free mode flags.
For x=1 use a vanishing mixture as necessary. For x close to zero but
fixed, use the finite 2^-t endpoint before rounding. Hence the limit.
At d=4, J=15 the Hamming code has 2^11 labels and costs 225/64 rather
than 4; the converse is 7/2. For every fixed d>=3 the limit is
4(1-2^(1-d)). For d tending to infinity with d=o(log₂ J), a Hamming
block of size 2^d-1 fits and G(2^-d) tends to 4, so the limit is 4.

### 4b. Sparse layers: d/log₂ J -> beta > 0 noninteger

Let r=ceil(beta). Then

    lim A_J = 4 r.                                             (4)

Proof: in each virtual cell use minority coordinates (tie broken
arbitrarily). Cells with sum_i p_i(1-p_i)>=r already pay >=4r per row.
In the rest, declare coordinates with p_i>=delta dense,
delta=1/sqrt(log₂ J) for large J. There are at most 2r/delta such
coordinates, since p_i<=1/2. The other coordinates are rare and their
variance sum is at least (1-delta) times expected rare Hamming weight.
At most 2^(2r/delta) sum_{l<r} binom(J,l) words per cell have rare
weight below r. Across all cells their mass is at most

    2^-d 2^(2r/delta) sum_{l<r} binom(J,l) = o(1)

since r-1<beta. Equation (3) gives the lower bound. Split d into r
nearly equal integers t_i. The disjoint blocks of sizes 2^t_i-1 fit
in J since beta/r<1. Use the Hamming rule separately on each, preserving
all other bits, to achieve <=4r. No assumption of common virtual
coordinates across labels is used.

The binary entropy lower bound alone yields only 4 beta to leading
order here. The gap is a nonvanishing operational distinction, even
though the per-packet loss tends to zero. This is not the claim that an
experiment of fixed precision can resolve every such asymptotic step.

### 4c. First critical window is exact; higher windows are bounded

For fixed integer r>=1 let binom(J,r)/2^d -> x in (0,infinity). Then

    4r + G(x) <= liminf A_J <= limsup A_J
              <= 4r + G(x r!/r^r).                            (5)

In particular for J/2^d -> x the limit is exactly 4+G(x).
For example at x=3/8 it is 11/2. For r=2, x=1/2 the bounds are 9 and
10, not a proof of equality.

To prove the lower bound repeat §4b with the saturated cutoff r+1.
The low-variance cells have at most 2(r+1)/delta dense coordinates.
Records there with fewer than r rare changes have total mass u=o(1).
Let p be the total mass with exactly r rare changes in these cells;
v=1-u-p includes saturated cells and the remaining records. Rare
variance and saturated cells alone contribute at least
4(1-delta)(r p+(r+1)v). For the **dense** variance condition further
on the precise rare pattern. Conditional variance cannot exceed total
variance on average. Keep only the patterns of weight r. In every
slice the dense words are distinct, so §3 applies. There are at most
binom(J,r) slices per original cell. The dense contribution is at least

    max(0, 2p-2x_J, 3p-4x_J, 4p-8x_J),  x_J=binom(J,r)/2^d.

All slopes in p are <=4. Adding the two contributions gives at least
4r+G(x_J)-4(r+1)(delta+u). The last algebra is checked in
Cut.interfaceBound (Transition.lean).

The upper bound uses the radius-one **covering** result of
[Kabatiansky and Panchenko, 1988](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=717&wshow=paper):
for binary length b there are radius-one covers of size
(1+o(1)) 2^b/(b+1). No packing assertion or assertion about radius r>1
is needed. Reserve s=o(J) but s tending to infinity color bits. Split
the remaining coordinates into r nearly equal blocks and take the
product of unit covers, costing <=4r. Its cardinality B is
(1+o(1)) 2^(J-s) (r/J)^r. The residual label allowance for those s
bits, floor(2^(J-d)/B)/2^s, tends to x r!/r^r. Use §4a, or store all
s bits if the allowance exceeds 1. This proves (5). The all-length
upper bound relies on the cited covering theorem. Along block lengths
2^t-1 the explicit Hamming construction above needs no outside result.
If d/log₂ J -> r and x_J tends to 0 or infinity, the same sparse-layer
lower argument and respectively r+1 or r disjoint short Hamming blocks
give 4(r+1) or 4r. In the former case use the r-slice proof with
x_J -> 0; in the latter the r-layer counting proof suffices.

### 4d. Dense loss and the intermediate regime

If d/J -> h in (0,1), then A_J/J -> Phi(h). For p in (0,1/2) with
h_2(p)=h, take 2^m independent uniform codewords and choose the nearest
in Hamming distance. For any fixed z between p and 1/2 the probability
of missing every ball of radius floor(Jz) about a uniform record is at
most exp(-2^-d binom(J,floor(Jz))), tending to zero. Indeed
binom(J,k)>=2^(J h_2(k/J))/(J+1), by bounding the largest binomial
mass at success probability k/J from below by 1/(J+1). Some fixed
codebook has expected error fraction <=z+o(1). Use its sign estimate
scaled by 1-2p. The normalized average penalty is at most
4p²+4(1-2p)(z+o(1)); let z decrease to p. The matching converse is
(1). At h=0 or 1, coordinate dropping and (1) give the limiting
average directly.

If log₂ J << d << J then A_J ~ 4d/log₂(J/d). For the lower bound use
h_2(p) ~ p log₂(1/p) as p decreases to zero in (1). For the upper let
l=log₂(J/d), eta=sqrt(log₂ J/d), k=ceil((1+eta)d/l). Eventually
k<=d, hence log₂ binom(J,k)>=k log₂(J/k)>=(1+eta)d by the product
formula. The same random code misses with probability at most
exp(-2^(eta d)). Hard signs cost <=4k plus negligible failure loss.

## 5. A noisy pair with identical offline curves and different causal cost

Take fair independent signs (X_i,Z_i). Two equally likely orientations
have means g_0=aX_i+cZ_i, g_1=aZ_i-cX_i. Fix a>=2c>=0, a+c<1;
draw a signed bit B with this conditional mean. The truth remains
noisy even given the entire archive. For a positive c the four distinct
means have adjacent gaps 2c,2(a-c),2c. Returning the major physical sign
selects a minimum-gap pair. One common split bit per packet is X_i Z_i.
At m old bits store the last m parities. After the question, read X_i
or Z_i according to the orientation. Reconstruct the other sign if
its parity survived and otherwise use the midpoint. This is causal,
does not need an old copy of the raw query, and attains (2). If c=0
one major-sign read attains the full-record Bayes score at m=0.

For **any** question-blind statistic T generated from the archive, with
conditional means x_i=E[X_i|T], z_i=E[Z_i|T], the optimal average loss is

    1 - (a²+c²)/(2J) E sum_i (x_i²+z_i²).                      (6)

The cross terms cancel between the two orientations. Therefore the entire
menu of such Bayes risks, even for stochastic, jointly encoded or
multiread T, cannot distinguish W=(13/20,0) from R=(12/20,5/20).
This concerns optimized **averages**, not equality of the raw laws,
per-question risks, arbitrary frozen decoders or conditional moments.
For a single blind binary receipt, the sum in (6) has expectation <=1:
the centered L² space of the receipt is at most one dimensional, so
the sum is a sum of squared projections of orthonormal archive bits
onto a single direction. Reading one raw bit attains 1. Thus PRE has
the same optimal score even when allowed arbitrary blind binary maps.

By contrast, when J=3 and the question precedes the read, W has zero
excess at every m while R requires exactly (3-m)/48 excess for 0<=m<=3.
Equivalently, without old memory R needs a four-valued response for
zero excess but W needs just two values. The R lower bound even permits
one arbitrary binary function of the whole archive chosen **after**
the question and old message. The positive result uses one local sign.
It is precisely the intervention order and effective response alphabet,
not a small change to a fitted noise parameter, that distinguishes the laws.

### A separate exact-read corollary

More generally let packet j contain s_j fair bits and suppose every
positive-probability local question is injective in that packet's symbol.
With at most r binary replies per question and individually addressable
raw bits, zero excess requires and suffices for

    m >= sum_j max(s_j-r,0).

Indeed each old cell projects to at most 2^r possible values at each
packet, because their target means are distinct. A Cartesian product bound
on cell size gives the claim, even for replies computed on the full record.
Store the complementary bits and read the omitted ones after the question.
If only one question per packet is injective this zero-excess hard-cap
argument remains valid as long as its probability is positive.

With *every* question injective and packet probabilities w_j>0, the minimum
mean number of binary replies at any feasible old budget is the solution
of the fractional fill problem

    min sum w_j u_j,  0<=u_j<=min(r,s_j),  sum u_j>=sum s_j-m.

Fill cheapest positions first; integer capacities and integer m give an
integral optimum. The lower bound uses H(Y_j|M) <= expected replies for
each question at j (binary prefix trees with charged stopping patterns),
and the sum of conditional marginal entropies dominates the conditional
joint entropy. Fixed independent coins can first be conditioned on and
then averaged. Storing all but u_j raw bits attains it. This concerns
exact agreement with the noisy-truth **mean**, not exact prediction of
a randomized future event. Free timing side channels invalidate it.

## 6. From a measured mean to a sharp resource statement

The following inference does not assume that the true mean is one of two
templates. Use signed squared loss, J=3, one POST reply and the exact
access and question design. Let f be the deployment mean, possibly a
nonlinear function of all Y and Q. A candidate g is frozen before
deployment. Set D_g=E[(f-g)^2] over all 384 equally likely strata. A
controller predicting g exactly has true excess D_g. If D_g<=1/200
then under W the zero-old witness is below tau=1/192, and under R
the three-bit witness is below tau. No R policy with <=2 bits can
reach tau: otherwise its nominal excess would be at most
2(tau+1/200)<1/48, contradicting §5. This argument needs only the
squared triangle inequality; no union bound over controllers, observed
implementation errors or policy enumeration enters it.

### Deployment audit and prespecified error control

Calibration uses only the signed interaction B(g_W-g_R) to select a
candidate, not to certify it. At the templates its expectations are
+13/400 and -13/400, and values are in [-3/10,3/10]. By the
[bounded-sum inequality](https://doi.org/10.1080/01621459.1963.10500830)
the error in 2,048 independent calibration sessions at either exact
template is <= exp(-2704/225)<10^-5. The test below controls false
certification even if that selection was poor.

For S=384 and N=131072, let A_i=(Y_i,Q_i) now denote the entire
record-question stratum of session i, not an individual packet.
Let R_i=B_i-g(A_i), X_i=sqrt(S) R_i e_{A_i}, with e the coordinate
basis. The scorer uses the order-two cross-session statistic

    T = sum_{i != j} <X_i,X_j> / (N(N-1)).

For independent identically distributed sessions, E T=D_g. No sample
is paired with itself. The full proof below also covers deterministic
between-session drift for a **predeclared time-hidden pooled target**.

Condition on the calibration lock. Session i has mean f_i(A) and
m_i=E X_i=(f_i-g)/sqrt(S). Write bars for averages over i and let
D=||m_bar||², V=average ||m_i-m_bar||²<=1. All A_i are independent
uniform and sessions are independent. For the pooled version the
time index, arm schedule and any proxy for it must be hidden from
policies and the comparator, apart from the imposed resource cap;
the estimand for each cap is the policy applied uniformly to a random
session on the roster. The randomized balanced arm schedule is independent
of the roster. No performance claim is made for a policy adapting to time.
The common-law version uses V=0.

Expanding the statistic gives E T = D-V/(N-1). Put Z_i=X_i-m_i.
The linear part is (2/N) sum_i <Z_i,m_bar_{-i}>. Its variance is at most
16[D+V/(N-1)^2]/N since Cov X_i <= diag(E[R_i²|A_i=a]) <=4I and
the average squared leave-one-out mean is D+V/(N-1)^2.
The remaining centered sum is the same pair statistic on the Z_i.
Its covariance with the linear part vanishes; only equal or reversed
ordered pairs survive in its variance. For each pair the squared
inner product has expectation tr(Cov X_i Cov X_j), at most the sum
over strata of the products of their conditional second moments.
For each stratum the average off-diagonal product is at most the
squared average moment. This last average moment equals
1-f_bar²+(f_bar-g)² <= 1+(f_bar-g)², and its square is at most
1+6(f_bar-g)² since both means lie in [-1,1]. Hence

    Var T <= a D + b + e,
    a=16/N+12S/[N(N-1)], b=2S/[N(N-1)], e=16/[N(N-1)^2].

For the common-law version drop e. By the one-sided second-moment
inequality P(X-EX<=-u)<=v/(v+u²) for variance v and u>0 (apply Markov
to (X-EX-v/u)²), the probability of T<1/1000 when D>=1/200 is
at most

    (aD+b+e) / (aD+b+e+(D-1/1000-1/(N-1))²) < 1/25.

The fraction decreases for those D; exact.py checks the endpoint.
At D=0, the opposite-tail miss probability is at most
(b+e)/(b+e+10^-6)<43/1000. For a constant exact law across both phases,
calibration mistake plus statistical miss is below 0.04301, excluding
custody or implementation failures. There is one frozen candidate and
one trial, no optional stopping and no second-template rescue. A passing
U-statistic is a frequentist gate, not a posterior probability or an
exact estimate of the best physical device's memory.

**Nonidentifiability stress.** If one latent coin chooses W or R for a
whole run, the unconditional mean is their midpoint. Squared distance to
each is 13/800>1/200. Yet *conditional* on the coin the data look like
one exact law; without independent roots the same gate will usually pass.
Even independent coins for calibration and deployment, each constant
within phase, create this problem for an unconditional claim. Independent
time-varying means are not the same as dependent windows. Similarly, if
the time index is visible, a controller and comparator can condition on
it, so a pooled estimate is the wrong resource experiment. No parser
proves isolation, independence or absence of hidden memory.

## 7. What is borrowed and what is not established

The argument combines elementary binary dispersion and entropy bounds with
a policy-dependent pairing of residual distances. Average-distance/level-1
Fourier questions are studied in [Yu and Tan](https://arxiv.org/abs/1910.09416)
and [Yu](https://arxiv.org/abs/2504.02593). The unit syndrome construction
is classical [Hamming coding](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x).
The general finite-block lossy coding problem has distinct excess-distortion
criteria, e.g. [Kostina and Verdú](https://arxiv.org/abs/1102.3944).
No world-first claim is made. The remaining high critical-window gap in
(5), nonuniform sources, visible drift, correlated records, multistage
working memory and physically observed deployment remain open **in this
package**. Neither a codebook theorem nor a reproducible synthetic gate
answers them.
