# From a hidden one-event world to a scalar value curve

This note proves the general reduction behind [the closed-form family](README.md).
Its purpose is to isolate the assumptions making a resource frontier derivable
from the experiment. The sharp all-cut result in the companion note needs
additional structure; the present reduction alone does not minimize downstream
widths.

## 1. Primitive experiment and posterior

There are $T<\infty$ slots. The old calibration $X$ has a Borel law on a
compact interval. It is encoded once into at most $M$ labels. A finite flag
string $Y=y$ then has positive, affine probability $p_y(x)$ given $X=x$.
Flags are revealed one per slot, before its action. The $Q$ target signs
$Z_q$ are independent, fair and independent of $(X,Y)$. The one question
is revealed after all data have been converted to a terminal state. Use
the prior-mean, uniform-question squared prediction loss as in the companion
note. A paid read observes one sign using a channel in a finite menu, or
the controller can skip. At most $k$ paid reads on any path. Channel choice
may depend on **all observed signs and flags and the old message**, never
on hidden data. The clock and label convention are those of Section 1 of
the companion note.

Generate an iid fair background tape $R_1,\ldots,R_T$. For fixed $x,y,R$
choose at most one event index $j$ with probabilities
$w_j(x,y,R_{<j})\ge0$, summing to at most one on every tape (the remainder
means no event). In particular $w_j$ may depend on earlier signs but not
the current or later background signs. A paid read normally observes
$R_j$. At the event only, observed sign $s$ in channel $a$ has probability

$$
(1+s\,g_{j,a}(x,y,R_{<j})\cdot Z)/2,\qquad \|g_{j,a}\|_1\le1-\eta,\quad\eta>0.
$$

An unobserved event has no effect. Require each vector
$b_{j,a}=p_y w_j g_{j,a}$ to be affine in $x$ for fixed other arguments;
$p,w,g$ need not separately be constant. These conditions arise, for example,
from an affine mixture of two bounded one-event laws. The pair family is
a special case. The world is generated without reference to a particular
strategy.

Fix the controller's independent coins for a converse. Complete its tape
by putting background signs at every skip, but do not reveal any skipped
sign to it. Given old label $m$ let $u=E[X\mid m]$. With respect to the
uniform sign tape and counting measure on $y$, the completed transcript's
density at $y,s$ conditional on $Z,m$ is

$$
p_y(u)+\sum_{j\ {\rm read}} s_j\, b_{j,a_j}(u,y,s_{<j})\cdot Z.
$$

To verify this, first fix $X$. In summand $j$, the background signs before
$j$ are exactly the indicated signs, so the event weight and current
action are fixed before the overwritten sign. Summing out the original
background at $j$ introduces the stated likelihood multiplier. The later
background is unchanged. The no-event and skipped-event terms, and all
constant terms, add to $p_y$. Then average the affine coefficients over
the old cell. **Products** of signed terms would generally remain if
two slots could both be informative. In particular the following DP is
not obtained by applying this single-event formula twice.

For the **observed** transcript let $h$ be its string of past skip/sign
trits. Define $\bar b_{j,a}(u,y,h)$ by averaging $b_{j,a}$ over all
completions of the skipped past trits with fair signs. This averaging
happens *before squaring*. A fixed actual history accepts exactly the
possible fillings of its skip symbols, since the deterministic policy
cannot test a hidden sign; each coefficient only involves earlier slots,
so future skipped signs integrate out. The density for an observed path
is the displayed formula with these averaged coefficients, against its
reference mass $2^{-\#\mathrm{reads}}$. Marginalizing $Z$ gives simply
$p_y(u)$. Thus the observed signs are fair innovations under the target
marginal, even when the chosen observation times depend on earlier signs.
The Bayes forecast vector is

$$
\hat z=\frac1{p_y(u)}
      \sum_{j\ {\rm read}} s_j\,\bar b_{j,a_j}(u,y,h_{<j}).
$$

There is no target-posterior update required merely to determine the
distribution of the next sign under this marginal. Nevertheless, as
the example below shows, a sign can be vital for selecting the next slot.

## 2. Causal dynamic program and old-memory theorem

Fix a completed flag path for the quadratic calculation only. Each summand
in the forecast is a predictable coefficient times a fresh fair sign.
Orthogonality in expectation leaves the sum of squared coefficients.
At a node just after the slot-$j$ flag prefix $d$, with previous trits $h$,
the unnormalised reward for channel $a$ is therefore

$$
r_{d,h,a}(u)=\sum_{y\succeq d}
       \frac{\|\bar b_{j,a}(u,y,h)\|_Q^2}{p_y(u)}.
$$

Final smoothing appears **inside** the squares: a late pilot can change
how informative a past sign will eventually be. The controller sees the
prefix and integrates over, rather than observes, the suffix.

Let $V(d,h,k;u)$ be value at this node, and let
$W(d,h',l;u)=\sum_c V(dc,h',l;u)$ sum over possible **next** flags
(or be zero at the end). For zero budget return zero. Otherwise

$$
V(d,h,k;u)=\max\left\{
W(d,h0,k;u),\
\max_a\left[r_{d,h,a}(u)+
  \tfrac12\sum_{s\in\{-1,+1\}} W(d,hs,k-1;u)\right]\right\}.
$$

Here the trit 0 denotes a skip. Sum $V$ over possible first flags to
get $F_k(u)$. The absence of extra pilot probabilities in $W$ is
intentional: all terms are already in unconditional flag mass. A backward
induction gives an upper bound on gain for any causal policy, and
selecting a maximizing action achieves it. Channel labels can be recovered
by deterministic replay from $(m,d,h)$, so
$M\,|\mathcal Y_{1:t}|\sum_{j\le\min(t,k)}\binom tj2^j$ labels after slot
$t$ suffice. The same strategy supplies all query forecasts. Any lower
bound obtained here still holds if further storage caps are imposed; exact
attainment under smaller caps needs a separate argument.

This is a structural DP on flag and actually observed trit prefixes;
it can still be exponential in horizon, but never enumerates candidate
controllers. In the paired model, ranked coefficients and causal
recoverability remove even the need for this history DP. If a finite
predictive state summarizes the skipped-sign averaging and future
rewards, equal such summaries at the same clock and budget can also
share acquisition decisions. Forecast outputs still need the accumulated
evidence or equivalent labels; decision-state equality is not automatically
posterior equality.

Each elementary term $b^2/p$ is convex in affine scalar data with $p>0$:
it is the maximum over $t\in\mathbb R$ of $2tb-t^2p$. Hence $F_k$ is
convex. For finite alphabets and horizon it is continuous and piecewise
rational, with finitely many switch points: on each smooth piece each
comparison of rational functions either agrees identically or has finitely
many roots. This is an analytic description of the value of an opportunity
to measure, obtained without a preassigned strategy.

The best full-calibration gain is $E F_k(X)$ and the best $M$-label gain is

$$
\sup_{I_1,\ldots,I_m,\;m\le M}
       \sum_j P(I_j)F_k(E[X\mid X\in I_j]),
$$

over ordered interval partitions, with empty terms zero and a consistent
assignment of ties. To prove it for any soft assignment, choose a supporting
line to $F_k$ at each used centroid. Averaging those lines on the original
cells gives the original value. Assigning each $x$ to a largest line can
only help; duplicate lines may be merged and the upper envelope is ordered
by slope, so at most $M$ intervals suffice. Re-centering and reoptimizing
on them can only increase gain. Conditioning on independent coins cannot
violate this bound. On a compact domain the supremum is attained: slopes
of these piecewise rational supports can be uniformly bounded, the set
of touching affine supports with those slope bounds is compact, and the
integral of the pointwise maximum of $M$ such lines is continuous in their
coefficients. This argument also allows atoms on interval boundaries;
one may assign a tie to one deterministic interval without a loss.
The same support-line argument is classical in scalar quantization and
information design; it is **not** the claimed contribution on its own.

For a finite prior at sorted $x_1<\cdots<x_n$ with cumulative masses
$P_j$ and first moments $S_j$, interval optimization uses

$$
V_m(j)=\max_{0\le i<j}
\left\{V_{m-1}(i)+(P_j-P_i)
 F_k\!\left(\frac{S_j-S_i}{P_j-P_i}\right)\right\},
$$

with $V_0(0)=0$, $V_0(j>0)=-\infty$ and optional empty cells.
For a general real prior this is a mathematical finite-label claim;
it does not grant finite-bit representations for arbitrary real program
constants. The explicit even-cardinality paired construction has a
rational precision bound.

## 3. A nonmyopic probe and a sharp one-bit obstruction

Take no flags, three slots, two paid reads, and $X$ equally likely to be
$-1/2$ or $+1/2$. Choose the event slot with weights
$(4,5,3)/12$ if $R_1=+1$ and $(4,3,5)/12$ otherwise. The first weight
is constant, so predictability holds. Use distinct Walsh directions
$w_0,w_1,w_2$ as in the paired model. The event gains are
$g_1=(3+2x)w_0/32$, $g_2=w_1/8$, $g_3=w_2/8$.
There is just one orientation. All event observations are strictly noisy,
and the joint prior of all four answers is identical at both old histories.

In units of $1/9216$, skipping the first slot yields $16+16=32$:
the controller does not know $R_1$, so the remaining weights each average
to $4/12$ before squaring. Reading the first slot has immediate value
$(3+2u)^2$; then use slot 2 after a positive sign and slot 3 after a
negative one, gaining 25 rather than 9. Thus

$$
9216 F_2(u)=\max\{32,(3+2u)^2+25\}.
$$

* At $u=-1/2$, skip first and take both later: 32 versus 29.
* At $u=+1/2$, read first and follow its sign: 41 versus 32.
* Without the old bit $u=0$, read first: 34 versus 32. Its immediate
  value 9 is strictly less than either later slot's stand-alone 16.

The exact full-history gap at zero old bits is
$((32+41)/2-34)/9216=5/18432$. With one old bit the optimum is attained.
All choices at reached nodes are forced (apart from irrelevant actions
with no available budget). The only possible terminal vectors, in
Walsh units $1/96$, are $\pm4w_1\pm4w_2$, $4w_0\pm5w_1$, and
$-4w_0\pm5w_2$. These eight are distinct. Earlier positive-probability
histories at any given cut have disjoint sets of possible terminal
vectors. A common future tape rules out any merge; retaining only the
distinct prefixes attains label counts $(2,3,5,8)$ with the old bit and
$(1,2,3,4)$ without it. The comparison here concerns the **timing**
of a measurement, not merely changing an orientation.

## 4. Sharp continuous high-rate law

Suppose $P_X=f(x)\,dx+\nu$ on the compact interval, with continuous
nonnegative $f$ and a finite singular part $\nu$ (including arbitrary
atoms). For the same-budget optimal calibration gap $D_M$, with
sufficient downstream memory,

$$
\lim_{M\to\infty} M^2 D_M =
\frac1{24}\left(\int (f(x)F_k''(x))^{1/3}\,dx\right)^3.
$$

Use the ordinary second derivative on each smooth piece, ignoring switch
points. There is no curvature atom correction at a kink. Here is a direct
argument including zero curvatures.

Split at the finitely many breaks and a fixed fine mesh. For the lower
bound discard the singular part **after splitting each cell by measure
type**. Allowing that refinement cannot increase the Jensen loss.
Splitting at mesh points likewise only lowers loss, and leaves at most
$M+K$ nonempty continuous intervals for fixed mesh complexity $K$.
For length $l$ inside one smooth mesh block, its Jensen loss is at least
$(\inf f)(\inf F_k'')\,l^3/24$: Taylor's inequality and the minimum
unweighted centered integral $l^3/12$ give this bound. Hölder's inequality
for the sum of these cubics, followed first by $M\to\infty$ and then by
mesh refinement, gives the lower limit.

For an upper bound on the continuous part use equal subintervals inside
each mesh block, with counts asymptotically proportional to block length
times $((\sup f)(\sup F_k''))^{1/3}$. Give each zero-weight block one
cell. The upper Taylor bound and the fact that the conditional mean
minimizes the integrated squared error allow the geometric midpoint as
an upper comparison, giving the same constant with suprema. If all
weights vanish the upper bound follows by assigning one cell to each
such block, or taking the fine-mesh limit. Endpoint or one-sided
derivatives are taken on the block in question.

For $\nu$, reserve $\lfloor\alpha M\rfloor$ cells for fixed $\alpha>0$
and treat its null support separately; a measurable split is admissible
before interval improvement. For any $\varepsilon>0$ cover a compact
subset carrying all but $\varepsilon$ of $\nu$ by finitely many intervals
of total length at most $\varepsilon$. Split at kinks. Use half the
reserved cells on this cover, allocating proportional to lengths, and
the rest as a uniform mesh for the residual singular mass, again split
at kinks. The maximum widths are $O(\varepsilon/(\alpha M))$ and
$O(1/(\alpha M))$, respectively, for sufficiently large $M$. Bounded
piecewise curvature gives limsup contribution to $M^2D_M$ at most
$O((\varepsilon^2+\varepsilon)/\alpha^2)$. Let $\varepsilon\downarrow0$,
then $\alpha\downarrow0$. This covers even a singular continuous part;
in the atomic finite case one can simply give each atom its own cell.
A vanishing high-rate coefficient alone does **not** assert finite exact
attainability for singular priors.

On a smooth active piece, $(b^2/p)''=2(b'p-bp')^2/p^3$. Hence with full
density support, a curved active piece prevents finite exact calibration;
each term has nonnegative curvature and no cancellation can hide it.
If all active pieces are affine, splitting at their knots is exact.
For a density positive throughout the interval, the minimal exact
number is then the number of maximal linear pieces: crossing a genuine
slope change with positive mass on both sides gives strict Jensen loss.
For the paired example $F_k=C_{r,k}G$ and uniform density $1/2$, this
formula reproduces $C_{r,k}/192$.

## 5. Odd old cardinalities in the explicit paired example

For completeness take odd $M\ge3$ and define $j=\lfloor M/2\rfloor$.
Then $v_M=61/192-J/64$, where

$$
J=\min_{0\le u\le1/M}
 \left\{4u^2+\frac1{24}\left(
 \frac{(1-u)^3}{j^2}+\frac{(1+u)^3}{(M-j)^2}\right)\right\}.
$$

The unique minimizer is the interior zero of
$8u+((1+u)^2/(M-j)^2-(1-u)^2/j^2)/8$.
Use $j$ equal intervals on $[-1,-u]$ and $M-j$ equal intervals on
$[-u,1]$, or reflect.

To see this, interval optimality and strict convexity give $M$ nonempty
cells. Their means are ordered. After reflection if necessary put the
boundary between negative and nonnegative centroids at $-u$, $u\ge0$
(a zero mean can be assigned to either side). There are $l$ cells on
the shorter side and $M-l$ on the longer, both positive. The penalty
from using the wrong sign on $[-u,0]$ is $4u^2$ in the units of $J$.
The variance term is bounded below by the displayed cubic expression
with $l$ in place of $j$, and is attained for equal lengths within each
side when centroid signs agree. At the optimum, testing $u=0,l=j$
gives $4u^2\le1/[3(M-1)^2]$, hence $u<1/M$. For this $u$ the best
real-valued $l$ for the convex length expression is $M(1-u)/2$,
between $j$ and $j+1$. Of the two neighboring integers $j$ is no
worse, by comparing each denominator with its reflection. On the longer
side, $(1+u)/(M-j)>2u$ precisely under the just-established strict
bound, so the proposed centroids are consistent. The derivative is
negative at zero, positive at $1/M$, and strictly increasing. These odd
counts can require algebraic thresholds; the paired exact-label theorem
is explicitly for even $M$.

## 6. Prior art and limits

* [Lyu, Suen and Zhang, *Coarse Information Design*](https://arxiv.org/abs/2305.18020)
  address optimal interval-partitional information structures on a scalar
  state. Our ordered-envelope step is not a standalone novelty claim.
* [K. R. Varshney and L. R. Varshney, *Quantization of Prior Probabilities
  for Hypothesis Testing*](https://arxiv.org/abs/0805.4338) treat quantization
  under Bayes-risk loss and a high-resolution approximation. Here the old
  scalar changes access to observations rather than the prior on answers.
* [Arias-Castro, Candès and Davenport, *On the Fundamental Limits of
  Adaptive Sensing*](https://arxiv.org/abs/1111.4646) study adaptive linear
  measurements and lower bounds in a sparse-vector model. Its results are
  not directly about the single-transient conditional law used here.

The substantive combination tested here is the predictable one-event
likelihood, hidden-skips averaging, exact resource conversion and
optimality-forced live-state geometry. This is not an exhaustive
literature search or a priority assertion. Multiple informative events
can create products of signed likelihoods, and pilots that depend on
the actions can make the fixed-flag conditioning invalid. For example
two independent sign readings with common underlying binary target and
correlation $c\ne0$ have marginal sign product mean $c^2$, not zero.
The fair-tape isometry then cannot simply be reused.
