### G11. Delay uncertainty: a converse for searching with an informative archive

An unknown integer part of delay is not just another coordinate in a small smooth group chart. At analog precision, does unbounded sample amplitude make its acquisition free? The answer depends on the order of the *record length* and *delay range* limits. We give a matching order also for the crossover.

Use (13z) with any of the three exteriors, $0\le U=U_n=o(n)$, and write
$$
 D=1+\lfloor U\rfloor,\quad L=\log n,\quad
 B_\Delta=1+\log(1+\log(1/\Delta)),\quad B_0=+\infty .
$$
Use $\log^+ t=\max(0,\log t)$, and define
$$
 \mathcal A_n=
 1+\log^+(D/L)
 +\log\left(1+\frac{\log D}{1+\log^+(L/D)}\right)
 +\frac{\log D}{B_\Delta}. \tag{13ab1}
$$
The mesh may vary with length. As in G10 fix tolerances **before** taking length large. Allow a worst-path budget $k_n$ on each length, not an average query cost. The rate and risks have the same $o_n(1)$ convention as in W.

**Theorem G11 (lower bound).** In W's regime, every sequence achieving the two caps satisfies, eventually along its achieving lengths,
$$
 k_n\ge c(m_*+\mathcal A_n).
 \tag{13ab2}
$$
Constants here depend only on $R,s,\tau_0$; either ADC or analog is allowed. G12 supplies the matching upper bound with G10's strict margin and gain hypotheses.

The term $m_*$ follows by the zero-offset restriction and W. If it failed infinitely often at fixed tolerances the bounded depths on that subsequence would contradict the W lower bound in closure. One might hope to get the remaining terms by saying a good estimator must identify the delay. This is **not assumed**. For very small local excess there is a shortcut: use (13o) at an integer delay to force a hit on the measurement of the requested symbol (simulate missing boundary symbols separately). But its coefficient can be smaller than the desired range of excesses. We instead average a signed, noisy simulation over possible delays. It works even when the decoder inspects the entire compressed index before searching and never explicitly reports a delay.

#### A signed Gaussian simulation with a controlled second moment

Use a uniform random $d$ from $0,\ldots,D-1$ as the true delay, $g=1,\phi=\omega=0$. It is independent of the source, index and tape. At address $a$ the true signal is the symbol at $a-d$ with periodic reduction, zero exterior, or independent exterior, respectively. Write $X^{\mathrm{ext}}$ for this source array, with each period represented once. In the calculation below condition on this array, the tape, index and question. Pad any tree to exactly $k=k_n$ distinct visits by discarding repeats and adding unused probes after stopping. We need only consider $1\le k<n$, since W excludes zero in this regime and the claimed lower bound is $o(n)$ for fixed tolerances.

Put $g_0=v-b-\tau_0>0$. Under the zero-offset full cap, W1 implies that for small $h_*$ and large $n$ the best risk with the same archive and the **entire** matched record $Y^{2s}=X+N$ with independent variance-$2s$ noise is at least $v-g_0/8$. Indeed W1 gives this at some $s+\delta\le 2s$ and adding independent noise cannot improve it. The argument uses $h_*$ because a full reader can simulate the local one. Even giving the independent exterior and extra independent noises for it cannot improve this risk.

We construct estimates from this worse record. For every candidate $d$ simulate the same tree at its physical addresses, returning the shifted $Y^{2s}$ (for exterior, the appropriate signal plus independent variance-$2s$ noise), plus a fresh independent perturbation of variance $s$ per visit, with the actual ADC applied **last** if present. The $2s$ noises are common by underlying source position across all candidates, including the zero exterior if used. The extra perturbations are integrated out separately for each tree. Given the conditioning background, along one path the $k$ pairs of noises $(N_i,E_i)$ are iid with respective variances $2s,s$. This follows by induction on fresh visits; although the means depend on the path, the next pair is unexposed. Set $w=3s$. We will weight the output by a real polynomial of the $E_i$ so that the innovation law of $(N_i+E_i)$ effectively has variance $s$ rather than $w$.

Here are the details, including the conditioning cost of this inversion. For $Z$ standard proper in $\mathbb C^k$ use
$$
 F_z(Z)=(1-z)^{-k}\exp\{-z\|Z\|^2/(1-z)\}
 =\sum_{j\ge0} P_j(Z) z^j
$$
near zero. This is the density ratio of variance $1-z$ to one for $0\le z<1$. Direct Gaussian integration gives
$$
 E F_z(Z)F_{z'}(Z)=(1-zz')^{-k},\qquad
 E P_j(Z)P_\ell(Z)=1_{\{j=\ell\}}\binom{k+j-1}{j}.
$$
The coefficient identities follow by differentiating at zero, allowed by Gaussian integrability with a slightly reduced exponent. For any fixed $0<a<1$, $E F_a P_j=\binom{k+j-1}{j}a^j$ by the same argument, and $E F_a^2=(1-a^2)^{-k}$. Thus the squared residual from the first $m+1$ terms at $a$ equals $\sum_{j>m}\binom{k+j-1}{j}a^{2j}$ by expanding the geometric series in $k$ factors. Furthermore
$$
 E[F_z(E/\sqrt s)\mid (N+E)/\sqrt w=Z]=F_{sz/w}(Z)
$$
by changing the variance of $E$ under the weight and adding $N$. Equating coefficients in expectation against arbitrary bounded test functions proves the corresponding conditional identities for $P_j$.

Take $a=1-s/w=2/3$, $m=\lceil C_0 k\rceil$, and use the signed weight
$$
 K(E)=\sum_{j=0}^m (aw/s)^j P_j(E/\sqrt s).
 \tag{13ab3}
$$
For any fixed $a<a'<1$ the conditional weight's squared error from $F_a(Z)$ is at most $(a/a')^{2m}(1-a'^2)^{-k}$. Make its square root at most $\delta_0 e^{-k}$ for any required fixed $\delta_0>0$ by increasing $C_0$. Also $E K^2\le e^{C_1 k}$ by the orthogonality formula, bounding the binomials by $2^{k+j}$. $C_1$ can depend on $\delta_0$. The construction involves finite polynomials, not a positive kernel claiming a reversal of data processing.

Clip the original prediction to a fixed disk of radius $M$ by W3, with increase in base MSE at most $g_0/8$ up to $o_n(1)$. For candidate $d$ let $f_d$ denote that prediction on the simulated trajectory. For fixed background the trajectory is a function of the innovation vector, so
$$
 Z_*=\frac1D\sum_{d=0}^{D-1} E_E[K(E) f_d\mid Y^{2s},W,J,\text{exterior data}]
$$
is an available statistic. In this formula $E_E$ means integrate over the extra perturbations only, and the exterior data include the exterior $2s$ noises. Its conditional mean given the background (averaging the common noises too) differs by at most $M\delta_0 e^{-k}$ from the mean of the **clipped true prediction** averaged over delay and true noise. This uses the preceding $L^2$ error and the innovation representation, not a nonadaptive path likelihood. Jensen makes that latter mean at least as good in mean squared error as the randomized prediction, conditional on the background. We next control the conditional variance of $Z_*$.

#### A collision test

For two independent proposal simulations using independent uniform delays and **independent** noise arrays, let $p$ be the conditional probability that the two shifted address sets intersect, in the underlying array. Then
$$
 \operatorname{Var}(Z_* \mid \text{background})\le 2M^2 e^{C_1 k}\sqrt p.
 \tag{13ab4}
$$
Here variance of a complex scalar uses squared modulus. To see this expand the conditional second moment with shared $2s$ noises and subtract the same expansion with independent copies. Draw the first simulation and assign its visited noises to the common array. Run the second with independent noises at fresh positions, substituting shared noises on overlap. The two versions agree until a hit. This gives the required coupling since the first path leaves the other coordinates fresh. The independent perturbation vectors $E,E'$ (one each per path) may be kept fixed across the coupling. Their weights have product second moment at most $e^{2C_1 k}$. Cauchy–Schwarz on the hit event proves (13ab4).

Consequently there is a sufficiently large fixed $A$ such that $p\le e^{-Ak}$ on a background event of probability $1-o_n(1)$ is impossible for an achieving sequence. Indeed clip $Z_*$ itself to the same disk. Its $L^2$ distance to the conditional mean of the clipped true prediction is at most
$$
 M\delta_0 + \sqrt{2}M e^{(C_1/2-A/4)k}+o_n(1)
$$
by nonexpansion and boundedness on exceptional backgrounds. Choose $\delta_0$ small, **then** $A$ large. By the root MSE triangle inequality this would give risk strictly below $v-g_0/8$ on the degraded record. No variance bound on a rare exceptional background is needed.

For the following estimates fix the first shifted set of at most $k$ positions. In the independent second simulation each possible path of raw returned values specifies an ordered unshifted address list *without knowing $d$*. At most $k^2$ of the $D$ candidate delays can translate this list to hit the first set, since a pair of positions specifies at most one delay (also modulo $n$ for $D<n$). This applies even with arbitrary source-dependent index information in the fixed background. Densities of the unrounded innovation proposals along any such path are products of variance-$w$ Gaussian factors with the appropriate means. We bound the mass of these paths in three ways. The constants below may depend on $A,w$.

**1. ADC envelope.** For a complex label $b'$ take the supremum $q(b')$ of its probability over all Gaussian means with variance $w$. Then $\sum q(b')\le (2+2T_\Delta/\sqrt{\pi w})^2$: sum the density bound times each ordinary interval length on each axis, with one for each overflow. Thus
$$
 p\le k^2 e^{C k B_\Delta}/D.
$$
This forces $k\ge c\log D/B_\Delta$ by (13ab4), with small bounded terms already covered by $k\ge1$. The cutoff, not the logarithm of the cell count, controls this cost.

**2. Adaptive analog amplitude.** This and the next bound also apply to rounded paths by using analog values in the path calculation and rounding inside the rule. With probability $1-o(1)$, for **every** physical address $a$,
$$
 \sum_{d=0}^{D-1}|X^{\mathrm{ext}}_{a-d}|^2\le C(D+L).
$$
Indeed the terms for one address are independent exponentials of mean one or zero constants. Their moment generating functions at $1/2$ are at most two; take a union over $n$ addresses. On this event, for the next fresh proposal at any fixed physical address, the sum over delays of its second moments is at most $C_w(D+L)$. Use this for each possible prefix, before integrating the prefix density. Let $V_0=1$, take thresholds
$$
 T_i^2=C_w' e^{(A+5)k}(1+L/D)V_{i-1},\qquad V_i=V_{i-1} T_i^2/w,
 \quad 1\le i\le k .
$$
The probability of first leaving the disks $|y_i|\le T_i$ at step $i$ is at most $e^{-(A+5)k}$: bound the prefix density by $(\pi w)^{-(i-1)}$, integrate over the product of prefix disks, use the second-moment bound and sum over the uniform delays. Inside all disks the hit count gives $k^2 V_k/D$. In particular
$$
 p\le k e^{-(A+5)k}+k^2 V_k/D,\qquad
 \log V_k\le C_A 2^k(k+1+\log^+(L/D)).
$$
The last bound follows by iterating the affine recursion in $\log V_i$. For the collision requirement not to be violated, necessarily
$\log D\le C_A' 2^k(k+1+\log^+(L/D))$.
Divide by $1+\log^+(L/D)$ and use $1+k\le 2^k$ to obtain the third term in (13ab1). This estimate explicitly permits successive adaptive readings to target ever rarer, higher amplitudes.

**3. A range larger than the available rare stretches.** Suppose $D>L$ and $k\le c_*\log(D/L)$ with $c_*$ small. We show the forbidden small collision probability. For any ordered list of $k$ distinct physical addresses call a delay bad if the corresponding sum of $k$ shifted squared signal magnitudes exceeds $Hk$. For fixed list and delay the probability is at most $\exp[-(H/2-\log 2)k]$. Two delays use independent source entries if their shifted lists are disjoint. The conflict graph on delays has degree at most $k^2$, since each coincidence specifies a difference. If there are at least $r$ bad delays, greedily retaining a vertex and removing its neighbors yields at least $\lceil r/(1+k^2)\rceil$ mutually disjoint bad delays. Equivalently, to bound the chance of many bad delays it suffices to exclude any independent subset of size
$$
 j=\left\lceil D e^{-Hk/8}+C L\right\rceil .
$$
For $j\le D$ a union bound over those subsets costs at most
$$
 (eD/j)^j e^{-(H/2-\log 2)kj}\le e^{-Hkj/4}
$$
for sufficiently large $H$ (use $\log(j!)\ge j\log j-j$ from the integral). For $j>D$ exclusion is automatic. Union over at most $n^k$ lists proves that, except on a source event of probability $o(1)$, **every list** has at most $(1+k^2)j$ bad delays. The same bound holds for every shorter distinct prefix at the same threshold $Hk$, by completing it to length $k$.

Along a proposal trajectory the probability that the *noise* energy exceeds $Hk$ is at most $2^k e^{-Hk/(2w)}$ by independence of the fresh innovations. Before a first crossing of signal energy $Hk$, the observed prefix therefore has squared norm at most $4Hk$ unless there is this noise exception. For a prefix of length $i-1$, the next address is determined by that prefix. At most $(1+k^2)j$ delays can cause a signal crossing at the next observation. The volume of the complex $l$-ball of squared radius $4Hk$ times the density bound $(\pi w)^{-l}$ is
$(4Hk/w)^l/l!\le(C_w H)^k$ for $0\le l\le k$, by integrating the Gaussian in radial coordinates or by repeated disk integration, and $l!\ge(l/e)^l$. Thus the probability of a first signal crossing, summed over the steps, is at most $k(C_w H)^k(1+k^2)j/D$ plus the noise exception. With no crossing and no noise exception the final hit count applies in that same ball. Hence
$$
 p\le 2^k e^{-Hk/(2w)}
 +(C_w H)^k\left[k(1+k^2)\big(e^{-Hk/8}+(CL+1)/D\big)+k^2/D\right].
$$
First choose $H$ sufficiently large relative to $A,w$ (the volume grows only as a power of $H$ per visit). Then choose $c_*$ sufficiently small so $D/L\ge e^{k/c_*}$ absorbs the remaining terms including the polynomials in $k$. This gives $p\le e^{-Ak}$ on the high probability source event, a contradiction. This proves the second term in (13ab1).

All these inequalities are uniform in the decision rules. If any required lower bound failed along a subsequence, the clipped simulation on that subsequence would contradict W1. Taking the maximum, equivalently the sum up to a constant, proves (13ab2). $\square$
