# UMT-1 / Pass 1: independent referee audit of the archive converse

**Verdict.** I found no counterexample or blocking proof gap in AR1K, the
AR1f lower bounds, or their AR5–AR8 proof chain under the stated binary
two-bank experiment. In particular AR1K does not need a fiber, a code
rate, a bound on column congestion, product posterior calibration on the
whole word, or an interchange of the length limit with the slack limit.
The proof gives existence, not numerical values, of its uniform constants.
I give two independent simplifications below: a stricter scalar inequality
certified with 14 polynomial coefficients and 4 corners, and a finite
version of posterior-capped thinning which avoids a compactness limit.

**Boundary.** I read Sections AR1, AR4.1–2, AR5–AR8 and the corresponding code
in `repro/check_archive.py`. Line references are to `stages/M2b_archive.md`
as reviewed (SHA-256
`62414B52F089E484ECA0BC97A283CBFC4360D41E5408491FF69BFE777D769E22`;
the working chapter is being revised concurrently). The reviewed checker
was `2910C4E7BCF47F9CD9917832230E5F6CFD8FFC2CA788623C18C2821784FD0E45`.
I compared the proof strategy with the unconditional small-record and
rigidity material in the local R304 closure, Sections S0–S4, S6–S7 and the opening of S8. No open
tail, adaptive first-constant claim, or conjectural limit was used.
I did not certify the constructions in AR4a–c, the all-length constants
in AR9, or the interruption theorem in AR10. No author files were edited.

## Scope clarifications that survive adversarial tests

1. **AR5, lines 478–498.** Say explicitly `$J_j,T_i\in\{0,1\}$` and
   `$P\to a$ uniformly if the common bias varies with the background`.
   “Binary centers and row marks” naturally means both are binary. A
   reading that permits unrestricted real marks is false: take an exact
   iid ideal product with one row per site, $f_i=X_i$ and
   $T_i=\theta+2(J_i-\theta)$. Every small record obeys AR5.2 since
   $\sum I(J_i;L)\le H(L)$ and Pinsker bounds squared conditional mean
   errors, but $G=-\theta(M-a)<0$. Even for binary marks, replacing
   AR5.2 by just the unconditional mean fails for the recovery statement:
   take all $T_i=J_1,\ f_i=X_1$. Then $G=0$ but the one-bit common record
   reveals all marks. To see why another low-entropy list cannot fix this,
   conditional on that list and $X_1$ the other independent sites have
   product KL at most the list entropy on average. A bounded-multiplicity
   selection of a positive fraction of them cannot all fit $X_1$ to
   vanishing error, by projection and Pinsker. A list with vanishing
   high-multiplicity tail would have just such a selection.
2. **AR6c and AR7, lines 1447–1456, 1532–1539.** Write “binary
   deterministic $f_i$” and “break ties and complete the bijection by a
   deterministic function of $W,H_V$ only.” This is already the choice
   the proof can and should make. Neither $H_U$ nor raw opposite labels
   can be given to the visible event in AR6.6.
3. **AR8c, lines 1859–1873.** Interpret $T_i(x)$ as the **set of distinct
   columns visited**, or prune repeated tests. A tree that reads $j$
   again only if the first result is 1 has different visit *counts*
   across a flip. Membership is invariant by first visit. The displayed
   formula uses membership, which is correct. My checker shows 128
   broken edge identities out of 1536 if one substitutes multiplicities.
4. **AR1K, lines 85–106.** For standalone reuse it is worth repeating
   that $D_{\rm dec}$ is for a depth-$k$ family on the opposite word,
   with only $W$, independent reader coins and the independent side/index
   free. The model above the theorem does impose this. An extra free
   label correlated with the target must be included in $W$ **before**
   charging all four costs. This is a pathwise, not an expected, cap.
   I checked the use of this same conditioning in FW4, not all of FW.

## AR1K first: independent reduction and flow audit

Write $\mathscr L$ for the unnormalized four costs. Negating the
uniform-neighborhood conclusion gives a sequence with parameters tending
to $(a,b)$, error $\le e_*-\gamma$, and
$k\mathscr L/n=o(\ln(e k))$. Passing to a subsequence either $k\to\infty$
or $k$ is bounded, in which case $\mathscr L/n\to0$ and one may enlarge
$k$ slowly while keeping the same error and ratio. No $k\le n$ is needed.
Reducing the background to maps and trees is legitimate: the references
are unchanged within each coarsened state, including for each fixed
value of the survivor. The four KLs can only fall by convexity.
This also handles arbitrary independent randomized readers by first
exposing a complete random strategy.

**Avoid a bad rate change.** The small quantity for the flow is at
$(p_0,q_0)$, not necessarily at $(a,b)$. The latter comparison can cost
$n\,O((p_0-a)^2+(q_0-b)^2)$, which need **not** be $o(n\ln k/k)$.
AR8d uses the moving rates for AR8c and changes to $(a,b)$ only for
the $o(n)$ requirements in AR6a–b. This distinction is essential.
AR1K uses only the full-batch version of AR6a–b and AR5.3 after AR8c,
not AR7, the AR8a–b thinning construction, the equality case of
AR5f, the original entropy constraint or the asymptotic archive upper
bound. In either direction $I(U;Z\mid W,V)=o(n)$ and
$H(C\mid W,I)=o(n)$ pay for the target comparison given $C,I,Z$.
Averaged error at the endpoints is at least $e_*-o(1)$ in each
direction, contradicting preservation of the *sum* of the two original
scores. There is no assumption that both original directions separately
beat $e_*$.

**Joint generator, AR8.3.** Conditional on $W,U,S$, and also conditional
on $D=(W,S,U_S)$ alone, the actual generator is exactly the same.
For $y=x^j$,
$w_j(x)e^{F(x)}=w_j(y)e^{F(y)}$ because the unvisited rows contribute
the same successes, and every visited row cancels from $F-L_j$ once.
For the moving product, $\partial_t\ln Q^t(x)=\sum_j c_j(x)$.
The moving-mass term of $(K-EF)'$ is
$\sum A\ln(B/A)$ and $\sum(B-A)=E\sum w_j c_j$. Thus
$(EF-K)'=\mathcal D_c-E\sum(w_j-1)c_j$, with the stated **minus**
sign. In the small background the reference is static with $c_j=0$.
At time zero some states can have zero mass; integrate first from
positive times, use full support there and continuity at zero. The
dissipations are nonnegative, so the improper integral is controlled.

**Drift and adaptive overlap.** The comparison replay law must choose
rows *before* reading bits; its independent choice probability is
$1-e^{-\mu/r}$. In the true replay only successful rows enter that
lottery. Conditional KL for a disabled sampled row is exactly $\mu/r$,
so the average additional charge is at most $n\mu$, even when rows
overlap completely. Conditional on the reference replay list, order
first visits, ignore repetitions, pad with zeros. At each new visit the
index is determined by the past and the new bit remains independent
with its own $Q^t$ bias. Its bounded centered $c_j$ has log mgf at most
$Cs^2$; iteration over at most $n$ visits gives AR8.4. Counting all
visits instead would lose both the centering and the length bound.

**Exponents and scales.** With $p$ the AR8c scale and
$T$ between the two little-oh endpoints, $K(0)=o(np\mu)$ and
$M(0)\le K_m+nr\ln2$. Before the first proposed crossing the drift
integral divided by $np\mu$ is at most
$C k^{-1/16}/(p\sqrt T)=o(1)$. Since $EF\in[0,n\mu]$, the crossing is
impossible. The reduced background costs $O(nr)$ and the integrated
two dissipations are $O(nr)$. Sampling is **not** independent after the
flow. The conditional comparison to independence costs
$I(S;X^t\mid W,U)\le K(t)$. The relative error in converting the
weighted score to the total score is
$$
 O(\sqrt{\mu/r}/p)=O(\sqrt{T k^{-1/16}}/p)
 =o(1)
$$
because $T=o(p\ln k)$ and $p\ln k\to\infty$. These estimates are in
expectation and do not require $nr$ or $np$ to diverge.

**Calibration by backward flows.** At the chosen deterministic time the
two projected forward arrays coincide. After division by the common
factor $P(y\mid D)w_j(y)\pi_1(y_j)$, the difference of backward
arrays equals exactly
$$
 \left[\frac{Q_{1,j}^t(1-y_j)}{Q_{1,j}^t(y_j)}
       -\frac{Q_{0,j}^t(1-y_j)}{Q_{0,j}^t(y_j)}\right]
 [P(J_j=1\mid D,y)-\zeta(y_j)] .
$$
Here the first subscript fixes the center bit. The slope stays away
from zero, the two ratios stay in a compact positive interval, and the
ideal posterior gives zero by Bayes' rule. This explains why the
square-root distance estimate controls posterior **squared** error.
The expected high-load count is $\le4nT/\ln k=o(np)$. Elsewhere
$k^{1/4}r/t_*=k^{-1/8}=o(p)$. Hiding $S,U_S$ preserves calibration
by Jensen because the ideal posterior has no dependence on them.
The reverse endpoint costs at most $n h(t_*)$, and the cross entropy to
the auxiliary product refresh is $O(nt_*\ln k)=o(np)$ since the mean
displacement is at most $nt_*$. Thus the motion and calibration
conditions hold simultaneously, without pretending that the actual
kernel is a product refresh.

## AR5: limiting projections, energy and selection

**Small records.** The rank compression at lines 547–554 is needed
when $m\downarrow0$. Put $s_0=\Pr(m_D>0)\le m$. Entropy of the nonfirst
rank indicator given $D$ is at most $s_0 h(r/s_0)\le m h(r/m)$.
The tail code proportional to $j^{-2}$ costs at most
$2E\ln N+O(r)$. This bound also applies after a background change;
coding a rank is what permits a record that is small **given** a
revealed subword to be used in the old projection space. One common
record for all rows, not a separate small record per row, is crucial.
For a bounded array the diagonal maximizing conditional mean is an
orthogonal projection since adjoining any second small record has zero
limiting squared gain. A failed small-record hypothesis along the
filter extracts an ordinary violating subsequence by filling in trivial
records elsewhere.

**Order of limits.** In AR5.4 average out the current mask indicator
before lower bounding by the conditioning on all pins. One cannot
condition on the actual current coin directly in the finite entropy
chain and claim equality. After removing the indicator the concavity
bound is legitimate; the diagonal pin entropy is
$m[h(\alpha)+\alpha\ln2]$. Only the original visible $f$ is used in
the small-$\delta$ contraction AR5.8: adding hidden pins to this
visible report without joint calibration would be invalid. In AR5.7
such records are instead justified by **joint** product comparison.
The inverse posterior is affine; at the limiting symmetric table its
second-derivative ratio is maximized at $a$ and equals $R$. The
comparison about a refreshed posterior has denominator diverging
relative to $(x-p)^2$ uniformly as the conditioning bias tends to
0 or 1. This proves the required vanishing contraction without a
whole-word product posterior assumption.

**Sparse centers and colors.** Given the other reports, the bias gap
$v_1-v_0$ identifies the center bias from the observation bias plus
conditional channel error. Summing squared errors for unrevealed sites
charges $K_c$ after conditioning on $Y$ and the revealed coordinates;
the missing-site probability yields precisely $1/(1-x-y)$.
Along $dx/dy=-C$, $Cp<\delta/2$, the denominator stays bounded below
by $\delta/2$. This is sufficient for a fixed sparse union of colors.
For substitution of group pairs, the conditioning in the intermediate
word retains the new destination groups already substituted and all
remaining source groups; omitted old sources and future destinations
are now from disjoint group pairs. The between-pairs KL bounds their
conditional information. Thus replacement really is projection onto
the final group word. Small labels need orthogonality only on their
pairwise unions; project the **entire** high-label sum onto $X$ first,
where all $(X,Z)$ pairs have joint product comparison. No tiny
per-label error is multiplied by an increasing number of colors
before the problem limit. The series argument uses $t<1$ and does not
lose a possible jump at 1 by assuming continuity.

**Derivative back to the physical coordinates.** At fixed refresh rate
the correct order is problem limit, $\alpha\downarrow0$, $z\downarrow0$.
The pinning lower bound uses a representing record *prior to* the
new coins. Its integrated additional squared gain is at most
$2H(A'\mid\mathcal B)$, negligible after division by $\alpha m$ at
fixed $\alpha$. Integrating in the mask rate uses only the endpoints
$z,2z$ and a relative error at most $2z$, so there is no exchange of
an ultralimit with differentiation. The average second sampling
derivative is controlled by convexity: for the mask KL polynomial $J$,
$[J'(2z)-J'(z)]/z\le J(1)/(z(1-2z))$. The ordered-pair conditional
informations pay the off-diagonal covariance squares. For the row
covariance, the inner limit of the unweighted pin prediction norm
averaged over $t$ is bounded monotone in pin intensity; the difference
between intensities $2\alpha$ and $\alpha$ tends to zero. This proves
the small-$\alpha$ Frobenius claim even when $E m_D^2/m$ diverges.

The nearly deterministic columns cannot be dropped merely because
they are few. For $p_j<\xi/4$ the posterior after a pin is at most
$3p_j$, so the convex tail penalty gains at least
$\operatorname{Cov}(g_i,Z_j)^2/(6p_j)$ on average, comparable to
$\Gamma_{ij}^2$. Integrating and using the remaining product KL bounds
these tails by $O(\xi m)$. For the spectral cuts, write
$A_\alpha=E\|\Sigma_g\|_F^2/m$ after the inner limit; one may take
$N=\sqrt{(1+A_\alpha)/\alpha}$ since $\alpha A_\alpha=o(1)$.
At fixed $z,\xi,\xi'$ the product of the two Frobenius norms divided
by $m$ is $O_z(\sqrt{\alpha A_\alpha})=o(1)$ by Cauchy. Let the
cutoffs decrease only afterward. This validates the operator-norm
requirement in AR5.12. In AR5.13 it matters that the row test family
is fixed by $D_t$ and that the ideal product is on the **remaining**
coordinates. The convex positive-part sum has downward squared
differences bounded by $C m_D\|L\|_{\rm op}^2$ at every point. The
entropy inequality and exponential tilt then cost, on average, at most
$C\sup\|L\|_{\rm op}\sqrt{m\,E D_{\rm rem}}=o(m)$. This addresses
concentration of the derivative on rare rows rather than assuming it
away.

## AR5e: independent scalar certificate and optional strengthening

I checked the original outward rounding, entropy root signs, interval
splits, moment inequalities and the two strict branches of AR5.16.
The existing 280 intervals and 171+253 accepted terminal rectangles
pass. A separate proof using `repro/check_audit_arcore.py` yields, with
$\lambda=1/200000$, the stronger product estimate
$$
 (U_0+\ell q)^2-v_\theta R[R t_q+(1-R)W_1]\ \ge\ \lambda |q-a|.
 \tag{AC1}
$$
Here and below this is a **limiting** estimate at the limiting bias,
not a sharp finite-error bound for the original archive.

For $q\ge a$, replace $W_1$ by $t_q$; the remaining quadratic is zero
at $a$ since $U_0+\ell a=c v_\theta$. Its derivative there exceeds
$\lambda$, and its second derivative is positive. For $q<a$, failure
implies the same gate $W_1\ge T=t_q-d(\widetilde G_1-G_2d)$ with
$\widetilde G_1=G_1+\lambda/[v_\theta R(1-R)]$. The negative-correlation
product coupling gives $W_1\le w(q)$, hence $0<d<.028$ still. No
regularity of the selector of a largest positive coefficient is needed:
all the following splits are on the independent product used for
$U_i^*$, before returning to the actual law.

Set $q=a-d$, $E=T-q^2$. The four polynomials
$$
 T-.82t_q,\qquad T-s/(4\cdot.65^2),\qquad E,\qquad
 E^2-1.61^2 q^2 t_q
$$
have all 14 Bernstein coefficients greater than $1/5000$ on
$[0,.028]$. Indeed for $\sum_{j=0}^n c_j d^j$ the coefficient at $i$ is
$\sum_{j\le i}c_j .028^j\binom ij/\binom nj$, by expanding each
monomial in the degree-$n$ Bernstein basis. This basis is nonnegative
and sums to one. The checker encloses each coefficient directly with
rational interval endpoints; it brackets both entropy roots independently
by endpoint signs. Thus the moment test in AR5e applies:
$x^2>.82$ and $[x^2(1-q)-q]/\sqrt{t_q}>1.61$. If all positive
normalized coefficients were $\le.65$, the third and fourth moment
bound would give at most
$\kappa[.65\sqrt{.82}+\sqrt{.18(1-.65^2)}]<1.59$.
The positive slope is therefore $>1/2$. The integer-difference
argument with a **shared** uniform seed in AR5.15 is valid for real
$F\in[0,1]$: projection onto the other bits and seed, plus the
centered selected bit, removes at least the original first-level
energy, leaving exactly $s\operatorname{Var}(F_1-F_0)$.

Use the notation of AR5.16 with $G'=\widetilde G_1-G_2d$ and put
$E_2=(1-a)(1+y)(1-d(1+y)/a)-G'$. The second split requires $E_2\le0$,
which still forces $y<.1$ by the two endpoints in $d$ and monotonicity
until $p+r=1/2$. The first split requires $D_*\le2s\sqrt{P_1P_2}$.
But
$$
 D_*+\tfrac75 E_2-s(68P_1+P_2/68)>1/5000
 \quad(0\le d\le.028,\ 0\le y\le.1).
 \tag{AC2}
$$
The expression is affine in $d$ for fixed $y$, concave quadratic in
$y$ for fixed $d$ (every $y^2$ term has nonpositive coefficient).
The checker tests just its four corners. The two necessary inequalities
contradict (AC2) by AM–GM, proving (AC1). Thus the scalar disjunction
does not rely on an accidental fit of an interval mesh. Localizing as
in AR5f also gives a limiting pointwise gap
$U_0+Hq-r\ge\lambda |q-a|$: subtract squares, use
$|r-\theta q|\le U_0+\ell q$ and $2(U_0+\ell)<1$.
No finite-dimensional modulus for the earlier small-record or
projection arguments follows from this calculation.

## AR5f–AR6: recovering names and passing to short batches

**Equality and low entropy are different assertions.** At equality,
$q=a,r=M\theta$ in the limiting row law. Equality in the energy bound
forces $b_1\to s$, $\langle|f-g|\rangle\to0$ and saturation of the
ideal unit-form bound. The moment test in the limit $x\to1$ forces
the largest positive coefficient to tend to 1. The actual covariance
then tends to $s$ by AR5.12, giving proximity to the selected binary
$Z_l$. The representation of $g$ for this step must use pins of the
original visible $f$, not an arbitrary hidden maximizing record.

For reuse tails, on a diverging multiplicity threshold $C$ the selected
values cost at most $m\ln2/C$ given $D_t$. Extend the revealed subset
to any fixed small sampling rate; the old projection plus this subset
still predicts $T,f,Tf$ within vanishing squared gain as that rate
decreases. On the high-reuse rows, replacing $f$ by its now-known value
would then make $E[(T-\theta)f]$ vanish there. Its contribution should
instead be $(M-a)\theta$ times their mass. This gives the contradiction
after the refresh limit. At any **fixed** cap, conditional KL and
two-site projections charge each physical site only boundedly many
times. One can replace $Z_l$ by $X_l$ using the joint $(X,Z)$ reference
before compressing the list. The two masks must be disjoint and the
refresh tape must not be public in the information bound. The color
trick genuinely pays for long addresses: for independently redrawn
lists after seeing their common string, either list separately remains
independent of the color table. Given both lists the independent-table
probability of equal strings is $2^{-d_H}$, yielding the stated distance
bound by the chain rule. Fixing the tapes by averaging joint loss plus
conditional entropy is legitimate only after this comparison.

**AR6a.** In the long-word telescope $T$ is randomized, not an
invertible report. Conditional on $U$, $T$ is independent of $(V,I)$.
This gives
$\sum I(I;V_j\mid F_j,U)=H(I\mid U)$ and
$\sum I(V_j;U\mid F_j,I)\le I(U;V\mid I)$.
For the two complementary mixed orders,
$\sum[H(T_j\mid F_j)-H(V_j\mid F_j)]=H(T)-H(V)$; subtracting
$H(T\mid V)-H(V\mid T)$ proves the auxiliary identity needed to bound
$\sum E_j$ by $\sum R_j$. The comparison constant 48 is safe because
$2/(.05\cdot.95)<48$. Tiny $S$ cannot simply be dropped: there may
be arbitrarily many such long positions. In the large-$p$ branch of
the rare argument, $I(I;T_j\mid F_j)\ge Sd/64$ and
$49\le d/128$, so $E_j\ge Sd/128$ covers $P_j\le2Sd$ at the
claimed factor 256. In the other branch
$\operatorname{Var}(x\mid F_j)\ge S/(64\rho)$ gives the corresponding
$Q_j$ bound. On the complement of the rare states the mass is $O(m)$
with an enormous but fixed constant, so entropy continuity there is safe.

On the short side the second AR6.3 inequality uses the **full**
conditional flip KL, not just residual information. The posterior
swaps and variance calculation leave $r=0,1,1/2$ by strict concavity.
The second state estimate is $U,T$-measurable; conditional expectation
of $Z_i$ given $U,T$ equals $E[I_i\mid U]$. Separation by $b>0$
makes the final $C$ independent of order and deterministic from $D,U$.
The random suffix argument uses the shortest
$\max(1,\lfloor\gamma m_D\rfloor)$ sizes, a factor at most $2/\gamma$
even for one-row batches. Replacing the $U_i$ channel by a fresh flip
in $L_2$ is valid before and after giving $C$ because its extra cost
is at most $H(C\mid D,I)$. Then $L_1-L_2=-H(C\mid D,I)$ and
$L_2\le cL_1+o(m)$ give both fair-product conclusions.

**AR6b–c.** The mark conversion uses
$a-e_*=2cU_0/M$ and the active conditional target mean $b+cI_i$;
independence of $U_*,I_*$ is not required. The maximizing report
argument is indispensable: an additive $o(m)$ information defect cannot
simply be used as a pointwise SDPI. For example, if $X=Y$ is a common
rare bit with vanishing entropy and $m=1$, a global additive inequality
holds trivially, yet the information ratio of the bit itself is 1.
Refining the optimal report just in one positive-probability state
gives the needed **exact** slope .594 there. The one-hot and rare-coin
tests then give AR6.5–6. When selecting rows, enlarge to $D_1$ only
for the conditional comparisons; the short **marginal** is estimated
given $D_0$. The bijection changes just $|S|$ long flip rates. Changing
all $n$ rates here could cost $O(n\varepsilon)$ and spoil the proof.
On redrawing the list given the hidden data, both records together
cost $o(m)$ entropy. At fixed multiplicity cap the two-site channel
tensor has uniformly bounded inverse since both determinants tend
to $c>0$. Thus distinct retained column choices disagree on their
centers with probability $2\theta(1-\theta)$ in row aggregate, up to
$o(m)$; both choices must fit the same mark, proving the required
agreement. The report $H_U$ can be simulated from $Y_0$ and independent
coins, not given to the visible decoder.

## AR7–AR8b: disappearing improvement and two-sided transfer

The relevant scales can **vanish**. They are expectations, not
deterministic minimum row counts. On $O(D_*)$ positions with bounded
multiplicity, a product comparison of cost $o(D_*)$ gives total mean
error $O(\sqrt{D_*\,o(D_*)})=o(D_*)$. For events chosen after seeing
one endpoint, first disintegrate in that order: the opposite reference
bits still have uniformly $o(1)$ mismatch probability, including in
reverse. An event chosen from both words simultaneously need not have
that property. The opposite endpoint can be added at the separately
charged information cost in lines 1558–1560.

The hidden $\pi$ uses $W,U$ and is not a legal forward public matching.
Its **inverse** is a legal reverse pairing. Expanding the copy loss
gives the term $4n(S-S_0)\ge2\mathcal K'/\Delta$, not a single
$n(S-S_0)$. The error charged on $F_\pi$ is absorbed since
$\mathcal K\le\sqrt\varepsilon C_0$. The disagreement count between
$\pi$ and $\sigma$ is $O(D_*)$ by the two-column product comparison;
switching the paired rates then costs only $O(\varepsilon D_*)$ beyond
the KL terms. On small batches the same copy loss from either end
gives AR7.5. On the full bank this estimate is **not** used indiscriminately:
the reciprocal small edges cancel exactly; only the nonreciprocal or
non-small boundary needs AR7.5. Nonreciprocity and provisional
duplicates are controlled by the simultaneous-one conflict margin
$a-e_*-.01>a^2+.02$ using two distinct target columns of bounded
multiplicity (disjoint pairs suffice for duplicates).

For negative changes $U_i\ge J_j-1_{F_i}$, so calibration gives
$-(2p_1-1)x+2z$. Positive changes give $-cy+2c\sum\Pr(R_i,f_i=1)$
by the short flip comparison and the two one-endpoint mismatch bounds.
This proves the signs in AR7.6 after subtracting the copy charge.
On the reciprocal part $F_i$ is the reverse $R_j$; on the boundary
$N_i$ one must first **drop** the negative-change restriction and use
AR7.5 on that boundary, not on the visible change event. The hidden
event $G_i$ is then measurable from $Y_0$ and independent coins given
the own report. The first cutoff $t_1$ fixes the allowable boundary
mass; only afterward can $\xi$ be chosen and then the much smaller
$t_2$ for AR6.6. The weights $.57,1.43$ sum to 2 and leave all three
strict negative margins checked independently. If positive mass
remains at mismatch scale zero it is the atom of the **mismatch-weighted**
measure, not a count of small rows, that forces the contradiction.
The final redraw of $\sigma^0$ preserves the forward $F$, not
necessarily the reverse event. The extra information is $o(C_0)$,
so the two different selected raw columns would contradict the same
conflict test. This suffices because minimizing $\pi$ can only improve
on a conditional random draw.

For AR8b the post-thinning cap is available from both endpoints,
including after conditioning on the hidden pairing. A disagreement in
either score forces a disagreement on the visited path or paired
column from **either** end. Charge only the nonzero endpoint scores;
$2(k+1)d_0\le4\alpha$. The calibrated posterior estimate costs
$O(\mathcal K/s_0)=o(B_0)$, not $O(\mathcal K/s_0^2)$: the two reverse
mismatch probabilities are $O(s_0)$ and separated by $\Omega(s_0)$,
so one factor $s_0$ is recovered from the square-root comparison.
This proves $k\mathcal K\gtrsim B_0$, hence the first AR1f bound.
If the second failed then $k\varepsilon=o(p^2\ln(e k))$ and the
first implies both $k\to\infty$ and $p\ln k\to\infty$; AR8c applies
to the unmodified $(a,b)$ references by AR4.1. The copy score changes
by at most the Hamming displacement because the same hidden bijection
is used on the two words. For fixed positive $\eta$, the definition
via liminf permits choosing a sequence with $p\ge\eta/2$ **before**
using the finite bounds. The basic bound forces
$\ln(e k)\gtrsim\ln(1/\varepsilon)$, which supplies the lower side
of AR1. Nothing here resolves the remaining logarithmic gap.

## Optional finite replacement for AR8a

The terminal-arrival/compactness argument in lines 1743–1764 is sound.
There is a short alternative giving exact caps at a finite cutoff and
even a summed constant 10 instead of 12. Use the same natural times
and inspections. For $m'\in[N,2N]$ stop immediately **after inspections
but before natural arrivals at $m'$**. The residual posterior of every
unprocessed member is then at most $d_0$ with the full history, hence
also given $L,A$ by averaging the indicator of $E\setminus A$.

For the KL comparison, condition on $L,E$ and defer unrevealed times.
An inspected true member at $h\le m'$ has unused time uniform on
$[h,4N]$ in integers; redraw it uniformly on $[h,m']$, as before.
For each still-unprocessed true member the time is uniform on
$[m',4N]$; redraw it uniformly on $[m'+1,4N]$. Neither change affects
the stopped history: inspection removes the member before its natural
arrival, and the last natural batch is never examined. Conditional on
the history these unused times are independent, by deferred sampling.
Thus the deformed times $\le m'$ give **exactly** the reported $A$;
the undeformed times give the reference independent thinning. By
data processing the extra KL beyond the inspection sum is at most
$$
 n\ln\frac{4N-m'+1}{4N-m'}\le n/(2N).
$$
Averaging the inspection coefficients over the same cutoffs costs at
most $4(1+\ln4)J_0$. For finitely many problems let $J$ be their
summed cost; if $0<J<\infty$, take $N>2\max n$ with
$N J\ge2\sum n$. Some common cutoff has total cost at most
$[4(1+\ln4)+1/4]J<10J$. If $J=0$ ordinary independent thinning works;
if infinite the cost bound is vacuous and $A=E$ works. The exact cap
does not rely on a limit in $N$. This optional strengthening is not
needed by the reviewed proof.

## Replay and limitations

Executed in this workspace with assertions enabled:

    python -B -X utf8 repro/check_archive.py
    python -B -X utf8 repro/check_audit_arcore.py

Both passed. The new script has no project imports or external data.
In addition to the independent scalar **interval proof** and transfer
signs, it tests all six long and both short orders of a 256-state law
with a genuinely randomized compressed center; a correlated
all-or-none subset at nine finite inspection cutoffs; and all 1536
directed edges and 648 projections of an overlapping, early-stopping,
repeated-query example with non-product current laws depending on the
sample. Entropy residuals enclosing zero are consistency tests, not
proof by numerical equality. The flow slope, replay centering and
edge balance checks use rational identities. These witnesses do not
prove the asymptotic statements, an effective $c_\gamma$, sharp
adaptive constants or the open critical-window logarithm.
