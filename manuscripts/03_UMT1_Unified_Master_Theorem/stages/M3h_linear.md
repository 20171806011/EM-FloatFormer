## Theorem II-D. One shared parameter vector: rank, leakage and archive cost

A transcript-indexed table is not the only way to implement a protected correction. We now require one update vector chosen **without seeing the record**, applied to a fixed feature map at every site, with a single Euclidean budget. In this model a change can be impossible for lack of rank even when the mean response space of ED3 is large. We will obtain an exact rank law for leakage, a substitution into the shared-cap theorem, and an explicit finite-length minimum-memory law. In particular one need not count an independently trainable parameter for every leaf.

### SL1. Locked features and simultaneous exact protection

Use $n$ site experiments. A site is a question index, not a latent row. Site $i$ has its actual frozen record $Z_i$ and a scalar target $T_i$ of modulus one, real or complex. No coupling of the site experiments on a common probability space is required. Examples are the sign in FW1 times the frozen vote, and that product times the frame in GX1. Take all expectations for a site under its own specified law, including any public tape and question-side randomness. An operation may not change that law. We require the old outputs to remain pointwise unchanged, implementable by an immutable branch.

For this chapter $Z_i$ is the observed record, not FW1's latent calibration sign. $D$ counts editable real parameters, not paid loss; $b$ denotes a response cap, not the AR1 endpoint. Take $D$ real parameters **after** exact linear protections have been eliminated as in ED1. The initially zero revision output at site $i$ becomes
$$
 F_i(Z_i)h,\qquad h\in\mathbb R^D,\quad
 \|h\|_2\le\rho,\qquad \|F_i(z)\|_{\rm op}\le\sigma,
 \qquad b=\rho\sigma ,
$$
where $\rho,\sigma>0$ and complex output is a real Euclidean plane. For every $z$, $F_i(z)$ is a real-linear map into $\mathbb R$ or $\mathbb C$. Its dependence on $z$ may be nonlinear. The measurable feature maps are fixed at design time, the same for all requests. Only $h$ depends on the request; it cannot depend on the archive word, label, tape, observations or hidden truth. In particular a request is not a second input to $F_i$. The features have access to the original reader's record, no additional stream. They must be pathwise equivariant when required: we use actions fixing each site, scalar sign actions or orthogonal actions on the output, with equivariant versions of the posterior means. This last hypothesis holds by the finite symmetry formulas or the explicit kernels in the physical constructions. On invariant null sets the maps may be set to zero. Our sufficiency statements design the features; an arbitrary preassigned matrix need not attain them.

Let $m_i=E(T_i\mid Z_i)$, $X_i=|m_i|$ and use
$$
 h_c(x)=x^2-(x-c)_+^2,\qquad
 a_i=\min\{c\in[0,1]:E h_c(X_i)\ge u_i\},
 \qquad 0<u_i\le1 ,
$$
where a missing minimum is $+\infty$. For each nonempty set $S\subseteq\{1,\ldots,n\}$ of size at most $s$, $1\le s\le n$, and every choice $y_i=\pm1$ on $S$, require
$$
 E|y_iT_i-F_i(Z_i)h|^2\le1-u_i\quad(i\in S),\qquad
 F_j(z)h=0\quad(j\notin S)
$$
on the preserved records. Use all records for pointwise protection, or all almost surely; the criterion is the same. There is such a design if and only if
$$
 \boxed{\quad D\ge n,\qquad \sum_{i=1}^s a_{(i)}^2\le b^2,\quad} \tag{SL1}
$$
where $(i)$ is the order of decreasing $a_i$. When all complex polarities $|y_i|=1$ rather than just the two signs must be served at **every** site (all complex scalar sites, with commuting frame rotations), replace $D\ge n$ by $D\ge2n$.

**Proof.** Under a pointwise bound $c$, radial clipping of $m_i$ to that ball is the optimal predictor and gives improvement $E h_c(X_i)$ over zero. For each singleton, the response under the chosen update must be nonzero on its own site. These $n$ vectors are linearly independent by testing the responses at each site. For arbitrary complex polarities consider the real-linear functional with complex values
$$
 h\ \mapsto\ E[\overline{T_i}\,F_i(Z_i)h]
$$
on the parameter subspace null at all other sites. Its image must be the whole plane: otherwise a unit polarity orthogonal to it has no possible positive gain. Two directions realizing a real basis at each site give $2n$ independent directions by the same test.

For any fixed $S$, average its choices $h_y$ over independent fair **requested** signs. Write $h_i=E_y y_i h_y$. Then $\sum_{i\in S}\|h_i\|^2\le E_y\|h_y\|^2\le\rho^2$ by expanding $E_y\|h_y-\sum y_i h_i\|^2$. Convexity of squared error gives $E|T_i-F_i h_i|^2\le1-u_i$. Hence $\sigma\|h_i\|\ge a_i$. Apply this to the $s$ largest requirements. It also applies to sign choices inside the complex request set.

Conversely set $f_i$ to $m_i$ clipped at $a_i$. Use one real coordinate per site, the row $F_i h=(\sigma/a_i)f_i h^{(i)}$ and update $h^{(i)}=y_i a_i/\sigma$ on $S$, zero elsewhere. For complex polarities take two real coordinates as one complex coordinate and use complex multiplication. All requirements, including the operator bound, are immediate. Each coefficient is computed from the ordinary record by a fixed map. A frozen branch can preserve an entire old serialization; the proof is not inferring byte equality from an expected risk. $\square$

### SL2. Substitution for a pointwise cap, and a finite heterogeneity bound

If the $X_i$ have identical laws and $u_i=u$, then at $D\ge n$ (two polarities) SL1 is exactly the unit-target disk test with
$$
                    \lambda=\min(1,b/\sqrt s). \tag{SL2}
$$
In particular the $s=1$ construction works for **any** laws with all the requested individual risks feasible at cap $b$. For the label and read experiments FW1, GX1, SC1 and FI1, assume the uniform independent site query and permutation symmetry of the full experiment. This includes exchangeable auxiliary marks or an equivalent simulation that preserves their access restrictions, not just source independence of a side tape. Then a pointwise-cap design meeting a *mean* squared risk target for each polarity yields one meeting all **individual** targets at the same cap: use an independent uniform public permutation on site indices before running the design, undone on the queries. Permute both banks, marks and calibration positions consistently. Conditional on the permutation the transformed experiment has its original law, the label cap and path costs do not change, and the equipped policies remain sound when conditioned on that permutation. The laws of the posterior magnitudes, now averaging over the permutation, agree across sites. One may always replace the terminal report by its optimal clipped posterior without changing the frozen protocol. In this paragraph policies and frozen votes must not be redesigned after the request, the edited target before polarity is fixed by the service, and the clipped posterior must be permitted by its symmetry requirements. These conditions hold in the achievability constructions above. In converses the relaxed posterior bound always applies.

Thus at $s=1$ with the public permutation and $D\ge n$ the single-update restriction gives exactly the same minimum rates as the corresponding pointwise problem for the unrestricted equivariant posterior models just described. At arbitrary $s$ this is an exact equality **within site-symmetric designs**. One cannot assume a random permutation preserves a pre-existing association between feature scale and update direction. The following quantitative relaxation avoids making that assumption.

For any SL1 design with common $u$, even with unequal sites, the best mean improvement using a pointwise cap $\lambda$ from SL2 is at least
$$
     \frac1n\sum_i E h_\lambda(X_i)\ \ge\
          u\left(1-\frac{s-1}{n}\right). \tag{SL2a}
$$
At most $s-1$ indices have $a_i>\lambda$ (none at $\lambda=1$). This proves the bound. In particular the same threshold is recovered in the large-block limit with $s=o(n)$ at points of left continuity in the demanded gain, when the reduced radius is held fixed. More precisely, for fixed $u>0$, fixed $\lambda$, and a sequence of these permutation-invariant protocols with public permutations allowed, let $r_n(v)$ be the infimum rate at gain $v$ with the pointwise cap, and $\tilde r_n$ the rank-sufficient, exactly protected optimum at gain $u$. Then
$$
             r_n(u(1-(s-1)/n))\le \tilde r_n\le r_n(u).
$$
If the limiting $r(v)$ exists at and just to the left of $u$ and is left continuous there, comparison at any fixed $v<u$ proves the assertion, with no exchange of two nonuniform limits.

**SL2b (a public shuffle need not preserve simultaneous editability).** For $n=s=4$, $u=1/4$, $D=4$, $b=19/16$, use fair signs. At one site reveal with probability $64/247$, otherwise erase. At the other three take binary symmetric measurements of crossover $1/4$. The first magnitude is one on revelation and zero otherwise, the others are always $1/2$. Their least caps are $13/16,1/2,1/2,1/2$ since $(64/247)h_{13/16}(1)=1/4$ and $h_{1/2}(1/2)=1/4$. The sum of the four squared caps is exactly $(19/16)^2$, so SL1 is feasible. At the uniform cap $b/\sqrt s=19/32$ the mean gain is strictly smaller:
$$
           \big[(64/247)h_{19/32}(1)+3/4\big]/4<1/4 .
$$
After uniform public shuffling a simultaneous locked design would require this uniform-cap gain by SL2, hence fails. This distinguishes a given acquisition experiment from optimization over new acquisitions.

### SL3. Sharp leakage law for insufficient edit rank

Now use **one selected site and two polarities** at a time, a common required gain $0<u\le1$, and $1\le D\le n$. Keep the immutable branch, but replace exact protection of the other, initially zero, revision outputs by the worst-singleton budget $\mathcal L\ge0$
$$
 \sum_{j\ne i} E|F_j(Z_j)h_{i,y}|^2\le \mathcal L,\qquad y=\pm1.
$$
This is a sum, not a mean; targets are still tested **at every site**. The quantity charged is the actual squared perturbation on each other site's record distribution, not its signed average. Let $d_i^2$ be the least possible $E|f_i|^2$ subject to a record-measurable prediction with
$$
 |f_i|\le b,\qquad E|T_i-f_i|^2\le1-u .
$$
If this is infeasible no locked design works. Otherwise $d_i>0$, and a minimizer is
$$
 f_i=\operatorname{clip}_{b}(c_i m_i),\qquad
 0<c_i\le1,\qquad 2 E\operatorname{Re}(\overline m_i f_i)-E|f_i|^2=u.
$$
Indeed the left hand side varies continuously and nondecreasingly from zero to the pointwise optimum. For $c_i<1$ the stated map maximizes gain minus $(c_i^{-1}-1)$ times energy by completing a square. At $c_i=1$ the gain maximizer is unique almost surely by strict convexity of squared error. These observations prove minimality including endpoint ties.

A necessary condition on every design, with no homogeneity assumption, is
$$
                 \sum_{i=1}^n \frac{d_i^2}{d_i^2+\mathcal L}\le D .
                 \tag{SL3}
$$
If the $d_i$ are identical, equal to $d_*$, it is also sufficient. In that case the exact minimum leakage is $(n/D-1)d_*^2$. Equality includes the hard protection case $D=n$, where the constructed off-site response is identically zero.

**Proof of the lower bound.** Take the update $h_i$ for positive polarity and denote $g_i=F_i h_i$, $\gamma_i=(E|g_i|^2)^{1/2}\ge d_i$. In the real inner product of the site's squared-integrable responses put
$$
 C_{ji}=E\operatorname{Re}(\overline g_j F_j h_i)/\gamma_j .
$$
This matrix factors through the same $D$ parameters. It has diagonal $\gamma_i$, and squared column norm at most $\gamma_i^2+\mathcal L$ by Cauchy–Schwarz. Let $\Pi$ project orthogonally onto its column space. Testing column $i$ against $\Pi e_i$ gives $\Pi_{ii}\ge\gamma_i^2/(\gamma_i^2+\mathcal L)$. Sum and use $\operatorname{tr}\Pi\le D$. One cannot replace the matrix by separate projections chosen for each requested index.

**Construction.** Choose $n$ real unit vectors $v_i$ in $\mathbb R^D$ satisfying $\sum_i v_i v_i^\top=(n/D)I_D$. For completeness take the columns of $D$ orthonormal real Fourier rows on $n$ equally spaced sites and scale by $\sqrt{n/D}$. Use frequency pairs $\sqrt{2/n}\cos(2\pi ji/n),\sqrt{2/n}\sin(2\pi ji/n)$ for $1\le j<n/2$, the constant row $1/\sqrt n$ for an odd count and, if needed for $D=n$ even, the alternating row $(-1)^i/\sqrt n$ with the constant and all pairs. The finite geometric sum gives orthonormality, and every squared column length before scaling is $D/n$. Use
$$
 h_{i,y}=y\rho v_i,\qquad F_j(Z_j)h=f_j(Z_j)\langle v_j,h\rangle/\rho .
$$
The norm bound is pointwise, the intended prediction is exact, and $\sum_{j\ne i}|\langle v_j,v_i\rangle|^2=n/D-1$ proves attainment. In SL3 the ordered collection of singleton updates is a design, not a simultaneous application of all the updates. $\square$

### SL4. A rank threshold for the whole experiment

Put $V_i=E|m_i|^2$, $\bar V=n^{-1}\sum_i V_i$. Define
$$
 \begin{aligned}
 B_D&=\begin{cases}
 +\infty,&D=n,\\
 \mathcal L D/(n-D),&D<n,
 \end{cases}
 &c&=\min\{b,\sqrt{B_D},\sqrt u\},\\
 a&=(u+c^2)/(2c)\quad(c>0),&
 a&=+\infty\quad(c=0).
 \end{aligned}
$$
Every SL3 design necessarily satisfies
$$
                    \bar V\ge a^2 . \tag{SL4}
$$
When $b\ge1$ this is sufficient in the permutation-invariant models of SL2, with public symmetrization allowed and equivariant posterior implementation. Specifically an arbitrary admissible **acquisition and archive** giving this mean can be symmetrized and fitted with features and updates without any additional labels or reads. The converse does not need symmetrization, covariance of an optimizing report, or independence of the observations across tasks.

**Proof.** By Cauchy–Schwarz, $u\le2\sqrt{V_i}\,d_i-d_i^2$. In particular $V_i\ge u$ and
$$
 d_i^2\ge t(V_i),\qquad t(v)=(\sqrt v-\sqrt{v-u})^2,\quad u\le v\le1.
$$
For $\mathcal L>0$ the function $t(v)/(t(v)+\mathcal L)$ is decreasing and convex. In the interior, $q=\sqrt{v(v-u)}$, $t'=-t/q$ and $t''=t(1+(2v-u)/(2q))/q^2\ge 2t/q^2$, so $(t+\mathcal L)t''\ge2(t')^2$. Continuity handles $v=u$, and the singleton interval $u=1$ needs no differentiation. Equation SL3 and Jensen therefore give $t(\bar V)\le B_D$. If $\mathcal L=0$ we must have $D=n$ and there is no energy restriction from leakage. The pointwise bound implies $t(V_i)\le b^2$, hence $t(\bar V)\le b^2$. Since $t(v)\le u$, simultaneous inversion of these bounds gives SL4, also when $a>1$ or $c=0$. The convexity here is in **posterior power**, not in update energy.

For sufficiency permute the sites as in SL2, so each new $V_i$ equals $\bar V$. Use
$$
          f_i=\sqrt{t(\bar V)/\bar V}\,m_i .
$$
The multiplier is at most one, so $b\ge1$ suffices even if the posterior is sometimes certain. Energy is $t(\bar V)$ and gain is exactly $u$. Apply SL3's construction. It is also sufficient without permutations if all powers were already equal. $\square$

**SL4a (exact transfer).** For $b\ge1$ the SL3 rate optimum in the preceding symmetric protocols is the rate optimum with the original unit disk but demanded squared gain changed from $u$ to $a^2$. Indeed the best mean gain of the unrestricted unit-disk posterior is precisely $\bar V$. Taking infima on the two sides of SL4 proves the assertion, including an empty feasible set. For $D<n$, $0<B_D<u$ the increased requirement is
$$
                a^2-u=\frac{(u-B_D)^2}{4B_D}. \tag{SL4a}
$$
For $B_D\ge u$ there is no charge. Thus the allowable off-site regression and the rank can enter a *rate* lower bound even though neither enters the source alphabet.

For instance, keep QC1's paid target, priors and known-frame assumptions at a fixed $\beta$, impose the SL3 constraint on the revision and use $b\ge1$. In the asymptotic fixed-menu calculation, for $B_D\uparrow u$ from below,
$$
 R_{\rm add}\sim
 \frac{\Phi''(z)}{32 w D_*^2 u^2}(u-B_D)^4 . \tag{SL4b}
$$
This follows by substituting SL4a for $\eta$ in QC2a at $\lambda=1,\Delta=0$. Here $D_*$ is QC1's tangent coefficient, **not** the number of editable coordinates. For a fixed finite $n$ the label count is integral. The meaning of SL4b is first the limiting menu cost at each chosen $B_D$, then the approach to the contact, or the menu term itself. One can keep $B_D$ fixed as $n$ changes by choosing $\mathcal L$ accordingly. In QC3 the same substitution, whenever $\eta\le\beta^2/10$, gives the matching finite-depth and pilot orders for the corresponding schedules, with $a_K$ evaluated at $a^2$. Unlike SL1, these are guarantees with a **positive** tolerance for changes on other revision outputs if $D<n$. They do not permit any change on the frozen primary or calibration branches.

### SL5. Sharp minimum memory at every rank, with a deterministic finite correction

Take $n$ iid fair signs $T_i$, observed at encoding. The delayed reader uses only the label and independent or public randomness, with no additional measurements. An old immutable sign prediction must have mean reliability at least $x\in[0,1]$ (error at most $(1-x)/2$) for a uniform independent index. In addition require gain $u\in(0,1]$ for each requested site as above. The following single formula applies in either of two cases:

* **Many simultaneous exact corrections** as in SL1, $D\ge n$, signs as polarities. Put $c=\min(b/\sqrt s,\sqrt u)$.
* **One correction with bounded regression** as in SL3, $1\le D\le n$. Put $c=\min(b,\sqrt{B_D},\sqrt u)$, including $b<1$.

Let
$$
 z=\max\{x,(u+c^2)/(2c)\},
$$
using $+\infty$ if $c=0$. If $z>1$ the task is impossible; if $z=1$ it requires and admits $2^n$ labels. For $0<z<1$ the minimum count satisfies
$$
 \boxed{\qquad
 \ln N_n^*= n\Phi(z)+\tfrac12\ln n+O(1).
 \qquad} \tag{SL5}
$$
The constants are uniform for $z$ in any compact subinterval of $(0,1)$; even $D,s,b,u,x,\mathcal L$ may move subject to this condition. The converse admits stochastic encoders, private coins and public tapes. The upper bound uses neither a public permutation nor encoder randomization. It even meets the old reliability requirement at every site individually.

**Necessary posterior power.** Here $m_i$ is the posterior mean given the label and public tape; additional reader randomization cannot increase its second moment. The old task implies $\bar V\ge x^2$ by $x\le n^{-1}\sum E|m_i|$ and Cauchy–Schwarz. In the leakage case SL4 gives $\bar V\ge z^2$. In the simultaneous case the least squared cap at each site satisfies $a_i^2\ge t(V_i)$ by the energy inequality of SL4. The average of all squared caps is no greater than that of the largest $s$. Thus $t(\bar V)\le b^2/s$ by convexity of $t$, again giving $\bar V\ge z^2$. This proves impossibility and, at equality $z=1$, each requested sign is determined by the label and tape. Exact storage with the features below attains this endpoint.

**Converse at finite length.** Fix an interior $z$. Write $\theta=\operatorname{atanh}(z)/(2z)$ and $J_0=\theta z^2-\Phi(z)$. For every real $v\in[-1,1]$,
$$
             \ln\cosh(2\theta v)-\theta v^2\le J_0 .
$$
On $[0,1]$ the derivative has the sign of $\tanh(2\theta v)-v$, positive before $z$ in the interior and negative after it, since $\operatorname{atanh}(v)/v$ increases. Evaluation at $z$ gives $J_0$, strictly positive by comparison to zero. On the specified compact sets it is uniformly positive. For a fixed public tape and a proposed label with posterior vector $v$ define
$$
             S_v=\theta\sum_i(2v_i T_i-v_i^2).
$$
The unconditional expected score of the **assigned** label, integrated over public tapes and encoder choices, is $\theta n\bar V\ge\theta n z^2$. For each *fixed* vector the fair-word moment bound just proved gives
$$
              \Pr(S_v\ge t)\le C n^{-1/2}\exp(nJ_0-t)
$$
by the interval proof of GE9: here the coefficients $2\theta v_i$ are bounded and each log-moment term is at most $J_0$, or at most $J_0/2$ when the absolute coefficient is sufficiently small. The independent fair-sign mixture in that proof is used under each fixed-vector tilt, not conditional on the actual label. Union over labels, integrate the upper tail above $n\theta z^2-1$ and use the expectation bound. This gives $1\le C e N_n^* e^{-n\Phi(z)}/\sqrt n$.

**Deterministic simultaneous accuracy on all coordinates.** There is a deterministic code of $O(\sqrt n\,e^{n\Phi(z)})$ sign reproductions $\widehat T$ with
$$
                    E[T_i\widehat T_i]\ge z\quad\text{for every }i. \tag{SL5a}
$$
We give the argument since centering only the *average* correlation over coordinates would not suffice. Draw $N=\lceil C_1\sqrt n\,e^{n\Phi(z)}\rceil$ independent uniform sign vectors. Choose the first maximizing agreement score $T\cdot \widehat T$ if its score is at least $nz+4-J$, $J=\lfloor\ln n\rfloor$, otherwise choose a fixed all-plus fallback with its own label.

For each fixed input and $0\le j\le J$, a single random vector has probability at least
$$
              c_1 n^{-1/2}\exp[-n\Phi(z)+c_2 j]
$$
of scoring at least $nz+4-j$, with uniform positive constants. Take the first attainable lattice value $n v$ at or above this threshold. Its probability is at least $e^{-n\Phi(v)}/(4\sqrt n)$ by the modal binomial estimate in GE9. On the slightly enlarged compact interval, $\Phi'$ is bounded above and bounded below by a positive constant, and $v\in[z+(4-j)/n,z+(6-j)/n)$. This gives the bound. Thus the probability of a miss at level $j$ is at most $\exp[-C_1 c_1 e^{c_2 j}]$. The expected positive shortfall of the selected reproduction below $nz+4$ is at most
$$
 \sum_{j=0}^{J-1}\exp[-C_1 c_1 e^{c_2j}]
    +(2n+4)\exp[-C_1 c_1 e^{c_2J}]
$$
by summing the tail at the unit thresholds and bounding everything else by $2n+4$. For large enough fixed $C_1$ and all sufficiently large $n$ this is below one. By coordinate symmetry, the expectation over lists of each $R_i=E_T[T_i\widehat T_i]$ is at least $z+3/n$.

For a fixed vector the proportion of inputs exceeding or attaining the **lowest** admitted score $nz+4-J$ is at most
$$
 p_n=\exp[-n\Phi(z)+(J-4)\Phi'(z)].
$$
Indeed apply the exponential moment bound with coefficient $\Phi'(z)$ to the sum of signs. Changing a single list entry affects the winner only when the old or new entry meets this cutoff; hence it changes $R_i$ by at most $4p_n$. Expose independent entries in order and subtract successive conditional expectations. Each centered increment is bounded in absolute value by $4p_n$ (average over the unexposed entries), and distinct increments are orthogonal by conditioning on the later one's past. Consequently $\operatorname{Var}(R_i)\le16 N p_n^2$, exponentially small uniformly in the specified range. Chebyshev and union over $n$ indices show that some list gives SL5a. All choices in the realized encoder are deterministic. Small exceptional lengths can use exact storage by increasing the constant uniformly.

Use $\widehat T_i$ as frozen vote and $y_i c\widehat T_i$ as the intended revised output at a requested site. Its gain is at least $2cz-c^2\ge u$. In SL1 use $s$ or fewer signed coordinate updates of amplitude $\rho/\sqrt s$ and row multiplier $c\sqrt s\,\widehat T_i/\rho$. In SL3 use the frame in that proof with $f_i=c\widehat T_i$. The pointwise bound follows from the definition of $c$ and the leakage is $(n/D-1)c^2\le\mathcal L$. This proves SL5. $\square$

**SL5b (the actual cushion).** For $0<x\le z<1$ in a common compact subinterval the no-revision count obeys the same law at $x$ by exactly the two score bounds above. Thus the extra **total** log-cardinality required in either model is
$$
               n[\Phi(z)-\Phi(x)]+O(1).
$$
At fixed parameters (fixed $b/\sqrt s$ or fixed $b,B_D$ as appropriate), this per-site increment vanishes precisely at $x\ge\sqrt u$ and, in the simultaneous case, $b\ge\sqrt s\,(x-\sqrt{x^2-u})$, or, in the leakage case, both $b$ and $\sqrt{B_D}$ at least $x-\sqrt{x^2-u}$. The meaning is an asymptotic price, not a decision that the two optimal integer counts must be identical. With moving parameters one must instead inspect the difference $\Phi(z_n)-\Phi(x_n)$; it may tend to zero while positive at every length. For $x=0$ the baseline needs just one label. For $D<n$ and $\mathcal L=0$ no finite archive can supply even the singleton service with $u>0$. These are three different consequences of a *specified* response geometry, none a universal strictly positive threshold.

### SL6. A joint bank consequence without a response-table hypothesis

Include the independent bank service of FW1, with the same public tape, a fixed primary cap $k$, both endpoints in FW4's noncritical neighborhood and $D_{\rm dec}\le D_{\rm target}=b_{\rm bank}+\tau\le e_*-\gamma$, $q\le D_{\rm target}$, where $b_{\rm bank}$ is AR1's endpoint. Use iid fair calibration signs as in SL5 (no fresh calibration signal or frame in this corollary). The archive may mix all sources. The site record includes the frozen bank transcript. Require the old sign reliability $x$, and take the requested unit target to be that calibration sign multiplied by the frozen bank vote. No new probes are made after the vote. Use either set of SL5 rank and risk requirements. For $z$ in its compact interior regime the minimum total rate is
$$
          r_{\rm pair}(p,q)+\Phi(z)+\Theta_\gamma(f_n(k)), \tag{SL6}
$$
where the comparison constants may also depend on the compact set. The realizations are invariant through the clean cell presentation of FW1. No separate labels are assumed in the converse.

Indeed the vote is known, so the conditional mean of the product has exactly the same magnitude as that of the sign. The power argument of SL5 works on the actual records. Providing both banks can only increase each posterior second moment by conditional Jensen. If the enlarged posterior sign magnitudes are $m_i'$, then
$$
 \frac1n H(M\mid S,R)\ge \frac1n\sum_i E\Phi(m_i')\ge \Phi(z),
$$
where $S$ denotes both banks, $R$ includes any independent presentation tape used by the encoder as in FW1, and reader coins cannot further change the posterior given this background. The first inequality is GE1's conditional-information bound. For the second, $v\mapsto\Phi(\sqrt v)$ is increasing and convex because its derivative is $\operatorname{atanh}(\sqrt v)/(2\sqrt v)$ with the endpoint limits. Apply FW4's primary entropy and AR1K argument with this charge in place of its menu bound. It uses only the primary data and the endpoint and deployed errors, so gives the additional lower term in SL6. For the reverse bound concatenate FW5's bank code with SL5's deterministic reproduction. For the remaining small effective depths, storing both banks exactly costs a bounded rate absorbed by $O(f_n(k))$. In the feature multiply each site's $\widehat T_i$ by its observed vote; the pointwise norms, gain and leakage calculation are unchanged. The $O(\ln(e n)/n)$ excess for the secondary word is absorbed by $f_n(k)$. This proves SL6 without assigning the isolated half-log coefficient to the joint problem. With genuinely useful paid calibration and unknown frame, use the different substitution SL4a, not the no-signal formula SL6.

### SL7. A sharp finite witness and an antipodal bound

For any fair-sign archive without extra observations, even stochastic with public tapes,
$$
                       2n\bar V\le N . \tag{SL7}
$$
At a fixed public tape let $p_m(X)$ be the conditional probability of label $m$, with mean $w_m$. The signs $X_i$ are orthonormal functions under uniform measure. Their coefficients against $p_m$ are unchanged on replacing it by its odd part $[p_m(X)-p_m(-X)]/2$. Subtract the orthogonal projection onto the signs and expand the nonnegative residual square. This gives
$$
 \sum_i (E[X_i p_m(X)])^2
 \le E[(p_m(X)-p_m(-X))^2]/4\le w_m/2
$$
since the two probabilities lie in $[0,1]$. Divide by $w_m$ on positive labels, sum and average over the tape. This proves SL7. For example a single stored sign at any length attains the inequality. Unlike the half-log law this is a pointwise, all-length restriction.

Take the singleton model of SL5 with $D=n/2$ at even lengths, $b=1$, $\mathcal L=1/16$, $u=1/4$, $x=1/2$. Then $c=1/4$, $z=5/8$. The extra asymptotic storage over the protected task is
$$
 .079757579441796 < \Phi(5/8)-\Phi(1/2) < .079757579441797
$$
in nats per sign, by the log series of FW8. At $n=4$ the **exact** old and revised label counts allowing public randomness are three and four. For the old task, the optimum total Hamming distance over the sixteen equiprobable inputs to a pair of votes is 20, and to a triple is 16. For two centers at distance $j$ the minimum distance averaged over the cube is $(4-j)/2+E\min(B,j-B)$ for $B$ binomial with $j$ fair trials. This is at least $5/4$ by checking $0\le j\le4$. For three centers at least thirteen words have distance at least one; the exact total 16 is obtained by minimizing
$$
 \sum_{a=0}^{15}\min\{|a|,\ |a\oplus i|,\ |a\oplus j|\},
 \qquad 1\le i<j\le15
$$
with four-bit weights. This finite minimum of 105 integers, attained at $(1,14)$, is verified in `repro/check_linear.py`. Translation fixes the first center at zero. Randomization cannot improve a mean minimum: optimize every bit report given its label first, and use the nearest remaining command at each word.

The new task needs $\bar V\ge25/64$, so SL7 requires at least four labels. Store one bit and the majority sign of the other three. Use these as the four-bit vote, with a public uniform cyclic permutation to equalize positions. The individual correlation is $(1+3/2)/4=5/8$. Use SL3 with $f_i=\widehat T_i/4$, two orthogonal directions each repeated twice. This gives gain $1/4$ and total off-site perturbation $1/16$ for every singleton and both polarities. The example spends **one real edit vector per requested correction**, not a different vector per realized sign word.

