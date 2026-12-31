## Theorem III. Quotient reads, gauge acquisition and the circle limit

Throughout this chapter the additive noises are mutually independent proper complex standard Gaussians, jointly independent of all latent signs, phases, offsets, private symbols, queries and initial algorithmic tapes. Each new pilot has fresh such noise. Statements about shifted Gaussian segments are conditional on the actual carrier and frequency. Each finite experiment uses finitely many windows. A shift or unknown frequency shared by windows is not independent noise.

The answer depends on **what a port returns**. In EQ1–EQ4 the delayed loss is on an invariant bit. In EQ5–EQ6 it also tests an absolute frame. In EQ7–EQ9 it tests a private symbol relative to a shared noisy reference. The three experiments differ even though all use phase symmetry. In particular, the sample length in EQ9 is not the read depth in AR1.

Here $C_M=\{\exp(2\pi i j/M):0\le j<M\}$, $M\ge2$, and $\mathbb T=U(1)$. Haar measure means uniform probability. A proper complex standard Gaussian $W$ has density $\pi^{-1}\exp(-|w|^2)$; independent real components have variance $1/2$. Thus $\Pr(|W|\ge r)=e^{-r^2}$ by polar integration. In this chapter $M$ is a group order, not an archive message. Write $a,b,\Lambda,\delta_*,g_n,K^*$ as in AR1. Bit costs and logarithms in nats are not interchanged.

### EQ1. Local simulation and exact transfer at a noisy quotient

**Experiment.** There are two length-$n$ banks of fair independent signs $Z_i$ (one index $i$ ranges over both banks). In the lift the cells are $O_i=f_i(Z_i,T)$, where the tape $T$ is independent of all signs and may be common across cells. Each $Z_i=\pi_i(O_i)$ almost surely, by a measurable invariant of a single cell under the specified group action. The encoder sees the cells, and one read returns one cell of the surviving bank, the *same* draw as at encoding. The erased side, row, cardinality restriction per public tape, and worst-path budgets are those of AR1. The sign requested is $S_i=Z_i F_i$, where $\Pr(F_i=-1)=\beta\in[0,1/2)$ and the flip vector is independent of the joint tuple of $Z,T$, algorithmic randomness and the independent side/row query. Mutual independence between flips is not needed. Set $\kappa=1-2\beta$. In particular the requested sign can be the quotient itself.

**Claim.** The region of simultaneous **upper bounds** on bit errors at any list of depths for one archive is the ordinary binary region transformed coordinatewise by
$$
                 D\longmapsto \beta+\kappa D.                 \tag{EQ1}
$$
This holds with arbitrary overlap and adaptation, including if the physical architecture must have invariant archive, addresses and sign outputs. For $2^n$ labels, relative to endpoints $a_\beta=\beta+\kappa a,\ b_\beta=\beta+\kappa b$ one has
$$
 \inf g_{n,\beta}=\kappa\inf g_n,\qquad
 K_\beta^*(\varepsilon,\tau)=K^*(\varepsilon/\kappa,\tau/\kappa).
$$
Thus both critical bounds, the noncritical law and the finite-length theorem transfer with their own quantifiers. Each fixed binary interruption tree lifts path by path. In particular an AR3 schedule on a binary archive gives the same overhead on its canonical lift: there the extra marks supply no information beyond the queried signs, even conditionally on the stored index and the binary public tape.

**Proof.** A physical reader can project at each address and use any binary algorithm. Conversely a binary encoder and all its readers may share $T$ for free, synthesizing $O_i$ only when they know $Z_i$. A simulated path never requests more signs than physical cells. The simulated algorithms can ignore any extra information on the tape. For every prediction $\widehat Z_i$, condition only on the full sign word, cell tape, algorithmic coins, side and row. The index and prediction are measurable there, while the requested flip still has probability $\beta$ of being negative. Averaging gives $\Pr(\widehat Z_i\ne S_i)=\beta+\kappa\Pr(\widehat Z_i\ne Z_i)$. This proves both inclusions without assuming conditional independence of cells given the message. Source-independent analog randomness does not enlarge a finite list of binary strategy types at fixed length. If a whole cell costs $l$ scalar probes and partial probes are allowed, the scalar minimum lies between the cell minimum and $l$ times it: simulate one whole cell at the first partial probe, or buy all $l$. Full access for the endpoint then means $l\cdot n$ scalar probes.

For either group, take a pair $(u,u z)$ with $u$ uniform in the group and $z$ one of two distinct group elements carrying the bit. The relative product is exact and phase-free. This does **not** reduce a general quotient of an entire stream to single-port invariants. For instance with cells $U,UZ$, independent fair $Z\in C_2$ and Haar $U$, neither individual orbit contains any bit, but the joint orbit contains it perfectly. A group and a dimension alone give no universal read law.

**Risk, evidence and editing on the canonical lift.** At any reached history let $p$ be the chance the requested $Z_i$ is $+1$. The chance for $S_i$ is $T_\beta(p)=\beta+\kappa p$. The decrease in Bayes bit risk for every continuation is multiplied by $\kappa$; so are the net gains if the read costs are also so scaled. For a posterior $q$ after a further transcript, the pointwise information comparison is instead
$$
 r_l D(q\Vert p)\le D(T_\beta(q)\Vert T_\beta(p))
       \le\kappa^2 D(q\Vert p),\qquad
 r_l=\frac{\kappa^2 l(1-l)}{\beta(1-\beta)+\kappa^2 l(1-l)}
 \quad(p,q\in[l,1-l],\ 0<l<1/2).
$$
Indeed the divergences as functions of $q$ vanish with first derivative at $p$, and their second-derivative ratio is $r_q$, largest at $1/2$. Integrate twice. The upper bound extends to the boundary by limits; if $p$ is deterministic the posterior is unchanged almost surely. Averaging gives the conditional mutual-information bounds. The factors are sharp by symmetric small posterior splits about interior points tending to the indicated extrema (each split is realized by taking the indicated conditional Bernoulli laws). Thus a common linear price conversion for *both* losses is not automatic.

If the editable parameters are exactly those of the binary rule, with the front end and tape law fixed, every preserved and target mean-error difference scales by $\kappa$. Scaling the corresponding tolerances by $\kappa$ leaves the feasible parameter changes, and hence the minimum norm for the edit, identical. The same pointwise action constraints pull back through a surjective quotient. Equality of serialized data requires a specified unchanged serialization; it does not follow from equality of mean errors. These claims concern the actual lifted architecture, not arbitrary edits of a front end.

The EQ1 affine edit comparison is between fixed rules evaluated under the specified flip law, or edits preserving that law conditional on the editor's information. It is not a guarantee on a reference slice selected by revealing the flip itself.

### EQ2. Gaussian quotient cells, including a carrier-frequency ramp

For each independent latent fair sign $S$ use $l=2$ or $4$ complex measurements
$$
 Y_j=\sqrt{\gamma}\,s_j e^{i(\theta+t_j\Omega)}+W_j,\qquad
 s_0=S,\quad s_j=1\ (j>0),\quad \gamma>0 .
$$
All noises are independent; the phases and frequencies may be shared or random, independent of signs and noise. For a pair take simultaneous branches $t_0=t_1=0$ and $c=(1,-1)$. For four equally spaced times $0,1,2,3$ take $c=(1,-1,-1,1)$. Define
$$
 Z=\operatorname{sgn}\operatorname{Re}
 \left(\prod_{c_j=1}Y_j\prod_{c_j=-1}\overline{Y_j}\right)
$$
with fixed tie rule. Both $\sum c_j$ and $\sum c_jt_j$ vanish. Thus this is exactly invariant even under an unknown linear phase ramp, hence also under the finite subgroup. It is a hard quotient statistic, not a claim that one bit parametrizes the whole orbit.

**Claim and proof.** The statistic is a binary symmetric channel with independent flips across cells, even after averaging the common nuisance. Indeed rotating the noises separately to the signal frames leaves their joint law unchanged, and the product acquires just the factor $S$. Ties have probability zero since, given the other nonzero samples, the remaining projection has a density. The output signs are fair and independent of the flip pattern, so for a front end exposing **only** $Z$ to storage and reads, EQ1 applies to the *latent* targets. For a raw front end with the *statistic* as target, EQ1 applies with $\beta=0$: sample the common nuisance first, and for each sign value pre-sample a cell from its conditional law given that value and the nuisance. The sign law does not depend on the nuisance, and conditional cells factor. Such independent tables can for example be obtained by rejection until the prescribed fair sign occurs. No claim of a hard-statistic reduction is made for **raw** access and **latent** loss together.

For the pair,
$$
                       \beta_2=\tfrac12 e^{-\gamma}.             \tag{EQ2}
$$
Under $S=1$, the sum and difference divided by $\sqrt2$ are independent complex Gaussians with means $\sqrt{2\gamma}e^{i\theta},0$ and unit noise variance (unitary change of variables). Error means the central squared magnitude exceeds the other. Its probability is $\mathbb E e^{-|\sqrt{2\gamma}+W|^2}=e^{-\gamma}/2$ by completing the square. If each pair has an independent Haar circle carrier, this statistic is also the raw MAP rule. The two likelihoods after integrating the carrier are proportional to $I_0(2\sqrt\gamma\,|y_0\pm y_1|)$ with common prefactor; $I_0$ is strictly increasing on positive arguments. Here and below
$$
 I_j(x)=\frac1{2\pi}\int_{-\pi}^{\pi}e^{x\cos t}e^{-ijt}\,dt
 =\sum_{h\ge0}\frac{(x/2)^{2h+j}}{h!(h+j)!},\qquad j\ge0 ,
$$
by multiplying the two exponential power series in $e^{it}$ and $e^{-it}$, absolutely summable for fixed $x$.

For both choices of $l$, if $f(t)=\int_0^\infty \pi^{-1}r e^{-r^2-\gamma+2\sqrt\gamma r\cos t}\,dr$ is the angle density of $\sqrt\gamma+W$, then
$$
 \beta_l=1-\int_{-\pi/2}^{\pi/2}f^{*l}(t)\,dt
 \ \le\ l e^{-\gamma\sin^2(\pi/(2l))},\qquad 0<\beta_l<1/2,
$$
where convolution is circular with ordinary angle measure. Indeed $f$ is positive, even and strictly decreasing on $[0,\pi]$. Convolution preserves these properties: write one density as an integral of indicators of centered arcs by integrating its level sets. For the other density $g$, the integral over $[x-a,x+a]$ has derivative $g(x+a)-g(x-a)<0$ when $0<x,a<\pi$, because $\cos(x+a)<\cos(x-a)$. This proves the strict inequalities. To err, some phase perturbation must have absolute size at least $\pi/(2l)$; the distance from $\sqrt\gamma$ to that boundary ray is $\sqrt\gamma\sin(\pi/(2l))$. Take the Gaussian tail and a union bound.

### EQ3. A sharp reverse information contraction from sensor error

Let $S$ be a fair sign, $Y$ any observation, $\beta$ its optimal prediction error, and
$$
 \alpha=1-2\beta=\mathbb E|\mathbb E[S\mid Y]|,\qquad
 c(\alpha)=\max\{\alpha,\ln2/\ln(2/\alpha)\},\quad c(0)=0.
$$
For every finite message $L$ formed from $Y$ by a kernel independent of $S$ given $Y$,
$$
                   I(S;L)\le c(\alpha) I(Y;L).                 \tag{EQ3}
$$
The factor is the best possible given only $\beta$, not necessarily the best for a particular sensor. For independent pairs $(S_i,Y_i)$ with the same or smaller $\alpha$ it holds for the full vectors and **any joint encoder**, also conditionally on an independent public tape. All observation spaces here can be taken standard Borel.

**Proof.** Set $X=\mathbb E[S\mid Y]$. Chords of the exponential on $[-1,0],[0,1]$ and $\mathbb E X=0$ give
$$
 \mathbb E e^{tX}\le 1-\alpha+\alpha\cosh t
              \le(\cosh(ct))^{1/c},\qquad c=c(\alpha)>0 .
$$
For the second inequality the right minus left **logarithm** vanishes at zero, is even, and its derivative for $t>0$ has the sign of
$$
 (1-\alpha)\sinh(ct)-\alpha\sinh((1-c)t).
$$
If $c\ge1/2$ this is nonnegative by $c\ge\alpha$ and increase of $\sinh x/x$ (its series has positive coefficients). If $c<1/2$ the ratio of the two hyperbolic sines decreases from $c/(1-c)$ to zero: $x\coth x$ increases since $\sinh x\cosh x>x$. Thus the log difference has its infimum at zero or infinity; its limit at infinity is $\ln(2/\alpha)-(\ln2)/c\ge0$. This includes equality at the crossover $\alpha=1/2$. At $\alpha=0$ the posterior is constant, and at $\alpha=1$ the claim is ordinary data processing.

For a law $Q$ of $Y$ absolutely continuous with respect to its true law $P$, keep the posterior kernel $S\mid Y$ fixed. Exponential tilting gives $D(Q\Vert P)\ge t\mathbb E_Q X-\ln\mathbb E_P e^{tX}$ by nonnegativity of KL against the tilted law. Multiplying by $c$ and optimizing $ct$ proves
$$
 D\big((1+\mathbb E_Q X)/2\ \Vert\ 1/2\big)\le c D(Q\Vert P).
$$
Indeed the supremum of $u x-\ln\cosh u$ is attained at $\tanh u=x$ for $|x|<1$ and tends to $\ln2$ at either endpoint. Apply this to $P_{Y\mid L}$ and average.

For the vector case, conditional on $Y_{<i}$ the previous signs are independent of $(S_i,L)$. Independence across pairs, data processing and the one-cell inequality give
$$
 \begin{aligned}
 I(S^N;L)&=\sum_i I(S_i;L,S_{<i})
 \le\sum_i I(S_i;L,Y_{<i})\\
 &=\sum_i I(S_i;L\mid Y_{<i})
 \le c\sum_i I(Y_i;L\mid Y_{<i})=c I(Y^N;L).
 \end{aligned}
$$
Conditioning on the previous observations leaves the current pair law unchanged and the remaining randomness is a channel from $Y_i$. This argument also applies separately for each tape.

For sharpness take $Y$ equal to the sign with probability $\alpha$, otherwise a marked erasure independent of it. Tilt the two revealed masses to $\alpha(1\pm t)/2$ leaving the erasure mass unchanged. With $J(t)=D((1+t)/2\Vert1/2)$, the divergence ratio is $J(\alpha t)/(\alpha J(t))\to\alpha$ as $t\to0$ since $J''(0)=1$. Concentrating instead on a revealed plus gives $\ln2/\ln(2/\alpha)$. Each ratio is approached by mutual informations: assign a rare flag with probability $s\,dQ/dP$ given $Y$, $s\downarrow0$. The unflagged conditional law differs from $P$ by $O(s)$, so its divergence is $O(s^2)$ both before and after the kernel (use $\ln x\le x-1$ on the finite support). The flagged contributions are exactly $s$ times the indicated divergences. At $\alpha=0$ the numerator is zero for all channels, and at $1$ the sign itself realizes equality.

### EQ4. A sensor-dependent redundancy cushion with matching active reads

For the constructive invariant claim, a symmetric hard statistic here and below means a **pathwise invariant per-cell** binary statistic giving a binary symmetric channel. If it is not MAP, use its actual crossover in the construction and the MAP error in the converse. Distributional symmetry alone would not imply invariance of a realization.

There are two independent banks of $n$ independent copies of $(S,Y)$ as in EQ3. The encoder and reads have **raw** access to $Y$, never to $S$; one probe reveals one cell of the surviving raw bank, and the target is the erased latent sign. Independent public randomization is allowed. Let $m=n+\lfloor un\rfloor$ bits be available, $u\ge0$. Use the **clean** AR1 thresholds $a,b$ for $g_n$ and the same length-limit definition of $K^*$ with this experiment, writing $K_{\rm raw}^*(\varepsilon,\tau;u)$. Here $u$ counts added bits per bank position and $\varepsilon$ is endpoint distortion slack. Put $s=\varepsilon+u$.

**Converse.** Every archive satisfies, with $c=c(1-2\beta)$ from EQ3,
$$
 \Lambda g_n\ge \ln2\,(1-cm/n),\qquad
 \frac{n g_n+(m-n)/2}{m}\ \ge\ \inf g_m^{\rm clean}.            \tag{EQ4a}
$$
Consequently $g_n\le\varepsilon$ requires $\Lambda\varepsilon/\ln2+c u\ge1-c$. In particular for $\beta\le1/4$ one has $c=1-2\beta$: the concave function $\alpha\ln(2/\alpha)$ equals $\ln2$ at both $1/2$ and $1$. For $0<\beta\le1/4$, zero endpoint slack requires $u\ge 2\beta/(1-2\beta)$. Also $D_k\ge\beta$ at every depth, even with unlimited storage, by access to the entire raw observation vector as a comparison.

**Matching regime.** Suppose a hard decision of Bayes error $\beta$ is an invariant binary symmetric channel, as for the independent Haar-pair sensor in EQ2. For every fixed $0<\xi<\delta_*$, uniformly for sufficiently small $s>0$ and $0\le\tau\le\delta_*-\xi$,
$$
 \begin{array}{ll}
 K_{\rm raw}^*(\varepsilon,\tau;u)\gtrsim_\xi s^{-1}\ln(1/s)
      &\text{for every sensor as above},\\
 K_{\rm raw}^*(\varepsilon,\tau;u)\lesssim_\xi s^{-1}\ln(1/s)
      &\text{if }\beta\le bs/8\text{ and the symmetric hard decision exists}.
 \end{array}                                                       \tag{EQ4b}
$$
The upper bound only needs a symmetric statistic of error $\le bs/8$, whether or not MAP. The lower bound allows all algorithms, even nonequivariant ones. The upper bound uses a pathwise invariant archive and reader. Thus the extra rate for zero clean slack is $\Theta(\beta)$ as $\beta\downarrow0$, in the sense of constants that suffice for finite asymptotic read depth and constants below which even endpoint feasibility fails. For independent Haar Gaussian pairs, the SNR threshold is $\gamma=\ln(1/s)+O(1)$ in **linear** SNR units. This is a model-dependent positive cushion, not a universal one.

**Proof of the converse.** Condition throughout on the public tape, or average the following conditional bounds over it. With $L$ the message and subscripts naming the two banks, EQ3 in triangular order gives
$$
 I(S_1;L)+I(S_2;L\mid Y_1)
 \ \le\ c[I(Y_1;L)+I(Y_2;L\mid Y_1)]\ \le\ c m\ln2 .
$$
The same holds exchanging the banks. In particular the left entropy cost is $2n\ln2-H(S_1\mid L)-H(S_2\mid L,Y_1)$, **not** the expression with $S_1$ substituted for $Y_1$ after conditioning on $L$. Side information and the archive need not be conditionally independent. For each binary prediction of error $p$, the corresponding conditional entropy is at most $h(p)$ by writing the error bit given the prediction. Sum over bits, average over directions, use concavity and the tangents at $a,b$:
$$
 (2n-cm)\ln2\le n[h(D_0)+h(D_n)]
             \le n[\ln2+\Lambda g_n].
$$
If measurable infima are used, take arbitrarily close decision rules before passing to the bound.

For the second inequality of (EQ4a), simulate the raw cells given the clean signs by public random tables independent of the signs, one draw for either possible sign in each cell. The clean reader can reproduce each requested $Y$ by probing just its own sign. Append $m-n$ ignored fair signs to each bank and guess them arbitrarily. The index fits exactly the clean $m$-bit budget and the weighted distortion bound follows for every depth. For a sequence with $g_n\le\varepsilon$ and limiting depth-$k$ error $\le b+\tau$, this gives a clean subsequence at slack $\le s$ and excess $\le\tau+u/2$. The integer $k$ is fixed before this subsequence, and $m\to\infty$. Apply AR1 with gap at least $\xi/2$. This proves the read converse, including if no raw solution exists.

**Proof of achievability.** Use the hard signs, which are independent fair signs. Their latent distortion is $\beta+(1-2\beta)D$. If $\varepsilon\ge u$, take an AR1 archive with endpoint slack $\varepsilon/2$ and depth $O(\varepsilon^{-1}\ln(1/\varepsilon))$ giving limiting depth error $\le b$. With probability $\lambda=\beta/b$ instead encode coordinatewise XOR of the two hard words. This uses $n$ bits, has zero-read error $1/2$, and one read suffices for exact hard recovery. Use a public coin independent of the data. For all large lengths on the chosen subsequence the mixed zero-read error is at most
$$
 \beta+a+\varepsilon/2+\lambda/2\le a+\varepsilon,
$$
and the full-read error is at most $\beta+(1-\lambda)(b+\varepsilon/2)\le b+\varepsilon$. The limiting depth error is at most $\beta+(1-\lambda)b=b$. Here $\beta\le b\varepsilon/4$; the XOR mix matters when $\tau=0$.

If $u>\varepsilon$, choose an AR1 subsequence of lengths $n'$ at slack $bu/4$ and depth $O(u^{-1}\ln(1/u))$ with limiting error $\le b$. Set $n=\lfloor n'/(1-u)\rfloor$. Store **both** hard signs at each of the $n-n'$ additional positions. This uses $n+(n-n')\le n+\lfloor un\rfloor$ bits. The added fraction $\lambda=1-n'/n$ is at least $u/2$ for large $n$. For $z=a,b$ the corresponding endpoint is at most
$$
             \beta+(1-\lambda)(z+bu/4)\le z
$$
since $\beta\le bu/4$. The limiting depth error is $\le b$ as well. The constructions use no rate or error credit from the unknown raw posterior confidence.

**Finite length.** At $u=0$ and with the symmetric MAP hypothesis,
$$
 \max\{\inf g_n^{\rm clean},(1-c)\ln2/\Lambda\}
 \le\inf g_n^{\rm raw}\le \inf g_n^{\rm clean}+\beta.             \tag{EQ4c}
$$
The upper bound uses any clean archive on the hard signs. In particular for $\beta=O(1/n)$ the leading $\ln n+O(1)$ law after multiplication by $n\Lambda$ is unchanged. For $n\to\infty$, $\beta\to0$, the minimum extra rate at $\varepsilon=0$ for the **two endpoints** is
$$
                  \Theta\big(\beta+(\ln n)/n\big).
$$
Indeed (EQ4a) and AR2 give both lower orders (if $u\ge1$ the bound is immediate). For the upper bound choose $C$ such that for every $n'\in[n/2,n]$ a clean archive has $g_{n'}\le C\ln n/n$ by AR2, and store both hard signs at $t=\lceil(n\beta+C\ln n)/b\rceil$ positions. Eventually $t\le n/2$. On the rest use that clean archive; each endpoint $z$ is at most $\beta+(1-t/n)(z+C\ln n/n)\le z$. This last construction asserts no finite-$n$ optimal adaptive constant.

### EQ5. What a finite label can and cannot store about a frame

For a compact abelian phase group here take $G=C_M$ or $\mathbb T$, and $d\ge1$ independent frame coordinates. An **exactly equivariant** finite label for $\mathbb T^d$ has trivial group action. Indeed any element has an $N!$-th root, and any permutation of $N$ labels raised to $N!$ is identity. Consequently an absolute phase in a free orbit cannot be returned equivariantly from that label alone. The statement assumes the decoder has no transforming side input, including no transforming random tape. With an equivariant randomized output kernel on the invariant labels its output law is translation-invariant, hence uniform: equal translates give equal probabilities to congruent grid boxes and approximation by boxes fixes the law. A fixed refusal symbol is of course possible.

For a Haar frame jointly independent of the entire free side experiment and the initial tapes, drop exact equivariance and require coordinatewise angular errors at most $r<\pi$ on $\mathbb T^d$. The probability of success from $N$ labels is at most $\min(1,N(r/\pi)^d)$, as each decoded point covers that Haar volume. Fix independent tapes first. A grid of $\lceil\pi/r\rceil^d$ labels suffices for sure success when $r>0$. At $r=\pi/B$, integer $B\ge2$, the bound is attained for every $N$ by using any $\min(N,B^d)$ grid boxes. This grid is **not** a finite equivariant representation of the continuous group. On $C_M^d$ with exact recovery the corresponding volume is $M^{-d}$ and the full $M^d$-label action is equivariant. If each of $J$ different invariant symbols must also be recovered without error for every frame, $JM^d$ labels are necessary and sufficient by injectivity on these pairs. These are storage statements, not pilot counts.

### EQ6. Adaptive alignment tax and an additive cut with quotient reads

Let a frame $v\in G^d$ be Haar, independent of all quotient-side data, archive and tapes. Only after archiving, each pilot read at a chosen $j$ returns $\sqrt\lambda\,v_j+W$ with fresh noise, $\lambda>0$. A joint policy may interleave these reads and other independent-of-frame ports adaptively, with path cap $K$. Equivalently all nonpilot data and randomness can be pre-sampled independently of $v$ and pilot noise. This independence holds, for example, if a common frame multiplies payloads whose individual unknown Haar phases already absorb it. It need not hold when an absolute reference was archived. Success means exact recovery on $C_M^d$, or every angular error $\le r$ on $\mathbb T^d$ with $0<r\le\pi/3$. Let failure probability be at most $\eta\in(0,1/4]$, either Haar-averaged or worst-frame. Define
$$
 (r_0,h,w)=
 \begin{cases}
 (\pi/M,2\pi/M,1/M),&G=C_M,\\
 (r,3r,r/\pi),&G=\mathbb T,
 \end{cases}
 \qquad C=4\lambda\sin^2(h/2).
$$
Here $w$ is the one-coordinate coverage of a single guess. Write $N_j$ for the number of pilot reads of coordinate $j$, $N=\sum_j N_j$.

**Pilot-only theorem.** Every joint policy satisfies
$$
 \mathbb E N\ge d\max\{1-\eta/(1-w),\ D(1-\eta\Vert\eta/d)/C\}.
$$
A pilot-only policy suffices with
$$
 N=d\left\lceil\frac{\ln(d/\eta)}{\lambda\sin^2 r_0}\right\rceil .
$$
In particular the optimal worst-path pilot-only cap has order
$d(1+\ln(d/\eta)/(\lambda\sin^2 r_0))$ with absolute comparison constants. For exact $C_M$ this is a quadratic resolution cost at fixed SNR, not a dimension-only rule.

**Proof.** A coordinate not sampled is still Haar given the history: couple the entire randomness first and vary only that coordinate up to the first use. Thus $\Pr(N_j=0)(1-w)\le\eta$. For the information bound write $v^{(j)}$ for the frame with coordinate $j$ rotated by $h$. With $P_v$ the law of the experiment including the pre-sampled nonpilot data,
$$
                    D(P_{v^{(j)}}\Vert P_v)=C\,\mathbb E_{v^{(j)}} N_j.
$$
Indeed the conditional density ratios multiply up to the cap, padding stopped paths with fixed symbols. A pilot contributes only at $j$, where expanding the squared Gaussian residual and taking expectations gives squared mean displacement $C$. Consider the event of success for $v^{(j)}$. Averaging over uniform $j$ and Haar $v$, its probability under the shifted laws is at least $1-\eta$, and under the base laws at most $\eta/d$: the $d$ success regions are pairwise disjoint and all exclude the base success region. Retain the random $(v,j)$ for the divergence calculation, then project to this event. Change variables by Haar translation in the expectation on the right. Binary KL increases in its larger argument and decreases in its smaller one, proving the bound. Since $D(1-\eta\Vert\eta/d)\ge(1-\eta)\ln(d/\eta)-\ln2\ge\ln(d/\eta)/4$, this is the claimed order.

For the upper bound average the stated number of pilots per coordinate and take the phase, rounding to the nearest root for $C_M$. Error requires noise magnitude at least $\sqrt\lambda\sin r_0$ in an averaged observation. Use the radial tail and a union bound. One-sided ties in circular order and refusal at zero sum make the estimator equivariant even on exceptional observations, with refusal counted as failure. At zero reads a deterministic equivariant phase output is not needed.

For $d=1$ the exact minimum cap is the smallest positive $p$ with
$$
 \Pr\{|\arg(\sqrt{p\lambda}+W)|>r_0\}\le\eta.
$$
Giving all $p$ observations dominates stopping earlier. Conditional on their sum the Haar posterior is proportional to the exponential of a cosine centered at its angle. A centered arc maximizes its probability by the decreasing-density argument of EQ2; on a finite group a nearest root is MAP. The resulting risk is constant over the frame, so also minimax. This probability lies between the real standard normal upper tail at $\sqrt{2p\lambda}\sin r_0$ and $e^{-p\lambda\sin^2 r_0}$: crossing one bounding half-plane suffices for error. For fixed $r_0,\lambda$ the minimum is asymptotic to $\ln(1/\eta)/(\lambda\sin^2 r_0)$ as $\eta\downarrow0$, since integrating the normal density on $[x,x+1/(1+x)]$ gives a lower bound of order $e^{-x^2/2}/(1+x)$. Exact continuous recovery ($r=0$) has zero success at any finite cap by absolute continuity of the posterior.

**Truncation theorem.** For $0<q<1$ set $U_q(t)=\max\{x\in[q,1]:D(x\Vert q)\le t\}$. For every integer $p\ge0$,
$$
 \Pr(N\le p)\le \zeta_p :=
 \min\{1,\ \eta+\min(w^{(d-p)_+}, U_{\eta/d}(Cp/d))\}.            \tag{EQ6}
$$
To see this, stop a copy immediately *before* it would request its $(p+1)$-st pilot and emit a failure flag there. The event used above is now success for the shifted frame **without** the flag. Its base probability is still at most $\eta/d$ on averaging. The projected divergence is at most $Cp/d$. Even when the shifted probability is smaller than $\eta/d$, it is bounded by $U_{\eta/d}(Cp/d)$. On every completed history using $\le p$ pilots at least $(d-p)_+$ coordinates remain independent Haar, giving the other upper bound on success without the flag. Add the original failure probability.

Apply this to EQ4 when the $K$ operations are quotient cells or pilots, the endpoint constraints concern the same bit archive, and a phase report is required **in addition** to the bit error bound. Put $D_{\rm joint}$ for its mean latent bit error. Then at the same finite length and for the same archive, for $0\le p<K$,
$$
                 D_{K-p-1}\le D_{\rm joint}+\tfrac12\zeta_p .
$$
Simulate the frame and pilots with an independent tape and answer by a fair guess if a further quotient probe would exceed $K-p-1$. Such an abort occurs only on a path originally using $\le p$ pilots. It adds at most $1/2$ conditional error there. In EQ1 this penalty improves to $\kappa\zeta_p/2$ by the independent flip. Pilot simulation without truncation already gives the ordinary quotient converse. The truncation statement uses worst-path budgets and does not subtract an **average** pilot count from a worst-case quotient budget.

In particular fix $0<\xi<\delta_*$, $\eta\le\xi/4$ and $\tau\le\delta_*-\xi$. Take
$$
 p_1=\left\lfloor d D(\xi/2\Vert\eta/d)/C\right\rfloor,\qquad
 p_2=d-\left\lceil\ln(2/\xi)/\ln(1/w)\right\rceil,\qquad
 p=\max(p_1,p_2).
$$
Then $p<K$ for every admissible policy: for $p_1$ use the strict larger binary divergence at $1-\eta$, and for nonnegative $p_2$ use the unseen-coordinate bound on success. Also $\zeta_p\le3\xi/4$ by the corresponding term in (EQ6). Thus with the same asymptotic convention as EQ4 the joint cap obeys
$$
 K\ \ge\ p+1+\Omega_\xi(s^{-1}\ln(1/s)).
$$
Indeed truncation still leaves a fixed positive gap in (EQ4b); zero residual probes would also allow one, impossible for small $s$. Now $p+1\gtrsim_\xi d(1+\ln(d/\eta)/(\lambda\sin^2r_0))$: $p_2+1$ gives the linear term for large $d$ and $p_1+1\ge1$ covers bounded $d$; the positive ratio $D(\xi/2\Vert q)/\ln(1/q)$ has positive limit $\xi/2$ at zero and positive minimum for $0<q\le\xi/4$. Conversely concatenate the EQ4 upper construction and the pilot policy. Hence under the stated symmetric-sensor small-noise hypothesis the **sum** of the two read scales is achievable and necessary in order, with an explicit additive converse even for interleaving. This conclusion is not a pilot tax on invariant-only tasks.

### EQ7. Harmonic visibility is a property of the observation experiment

We now give the encoder the complete collection of noisy old windows, and give the delayed decoder **only** a cache index and the query. Let the carrier $e^{i\Theta}$ be Haar on $G_0=\mathbb T$ or $C_L$, private symbols $S_i$ be Haar on $G_i=\mathbb T$ or $C_{M_i}$, and the real carrier-frequency offset (CFO) $\Omega$ have characteristic function $\chi(u)=\mathbb E e^{iu\Omega}$. All are independent. The pilots and payloads, at arbitrary real times, are
$$
 Y_l=\sqrt{\Gamma_l}e^{i(\Theta+t_l\Omega)}+W_l,\qquad
 Z_i=\sqrt{\gamma_i}e^{i(\Theta+\tau_i\Omega)}S_i+W'_i
$$
with positive finite energies and independent standard complex noises. Assume at least one pilot. Put $H(\mathbb T)=\{0\},\ H(C_M)=M\mathbb Z$ and $x_i=\tau_i-t_1$. Use the additive subgroup of the reals
$$
 \mathcal L=\sum_l(t_l-t_1)\mathbb Z
           +\sum_i x_i H(G_i)+t_1H(G_0).
$$
There is no topological closure in this definition.

**Harmonic criterion.** For every positive integer $h$, the posterior moment $\mathbb E[S_j^h\mid Y,Z]$ vanishes almost surely if and only if
$$
                    \chi(u)=0\quad\text{for every }u\in h x_j+\mathcal L.       \tag{EQ7}
$$
For $h=1$ this characterizes zero optimal full-observation cosine utility with arbitrary unit actions. If actions are the same finite alphabet as the symbol, optimizing cosine has positive gain whenever the moment is not almost surely zero: the best projection is positive for $M_j>2$, and for $C_2$ the posterior moment is real. For exact $M_j$-way classification the full-observation gain over a uniform guess is zero iff **all** tests for $h=1,\ldots,M_j-1$ vanish.

**Proof.** In the likelihood for each observed angle $\beta$ and radius $r$, drop the positive factor independent of the state. The remaining exponential at noiseless phase $\psi$ has series
$$
 e^{2\sqrt\gamma r\cos(\psi-\beta)}
 =\sum_{k\in\mathbb Z} I_{|k|}(2\sqrt\gamma r)e^{ik(\psi-\beta)}.
$$
It is absolutely summable by EQ2. In the numerator for the conjugate moment, let $n_l$ be pilot orders, $v_i$ payload orders. Haar averaging retains exactly
$$
 v_i\in h\,\mathbf1_{i=j}+H(G_i),\qquad
 \sum_l n_l+\sum_i v_i\in H(G_0).
$$
After eliminating $n_1$ the CFO arguments $\sum n_l t_l+\sum v_i\tau_i$ are exactly the indicated coset, since every remaining integer choice is free. At strictly positive radii the other factors in each coefficient are strictly positive. Different index tuples have different angle monomials, whose coefficients can be extracted by multiplying by their conjugates and integrating over independent uniform angles. The denominator and observation density are strictly positive. Thus a single nonzero coefficient precludes almost-sure vanishing; conversely all zero coefficients give zero. Unit action optimization returns the modulus, and finite Fourier inversion by the geometric sum characterizes the uniform posterior. The maximal posterior class probability is at least $1/M_j$, with equality only at uniformity.

For $\Omega$ uniform on $[-\omega,\omega]$, $\omega>0$, the zero set is $(\pi/\omega)(\mathbb Z\setminus\{0\})$. With circle carrier, pilot time zero, local $C_M$ and payload times $\pi/\omega,M\pi/\omega$, both isolated first-harmonic sinc factors vanish. Yet only the first target is blind: the second has the bridge
$$
 \mathbb E\,[\overline S_2 Z_2\overline Z_1^{\,M}Y_1^{M-1}]
 =\sqrt{\gamma_2}\gamma_1^{M/2}\Gamma_1^{(M-1)/2}>0 .
$$
Independence and circular symmetry kill all positive analytic noise powers. With pilots at $0,2\pi/\omega$ and one $C_4$ target at $\pi/\omega$, the first harmonic is blind but the second is visible. Exact classification can improve while cosine cannot. Also a finite **carrier** group need not behave like a circle: a $C_2$ carrier, one pilot at $\pi/(2\omega)$ and one continuous target at that time plus $\pi/\omega$ let the coset reach zero, whereas a circle carrier would not.

**Posterior cache envelope and stability.** For query probabilities $\pi_j$ independent of the experiment write $u_j=\mathbb E[S_j\mid Y,Z]$. An $N$-label cache with actions $a_{kj}$ constrained to the stated compact unit alphabets has optimal cosine gain
$$
 \max_a\ \mathbb E\max_{k\le N}
       \sum_j\pi_j\operatorname{Re}(\overline a_{kj}u_j).
$$
Choose the smallest maximizing row, measurable by finitely many comparisons; conditioning shows no randomized encoder can exceed it. The maximum exists by compactness and bounded convergence. The posterior is invariant under the common carrier action by change of variables. For an estimated posterior $\widehat u$, every fixed score changes by at most $E=\sum\pi_j|\widehat u_j-u_j|$. Comparing the maximizing rows twice bounds true score regret by $2E$; if the best-to-second margin exceeds $2E$ the selected row is unchanged. These are pointwise inequalities, not solely expected ones. A visible first moment with unit-circle actions has positive gain from one bit for that query alone: one of its real or imaginary projections has positive expected absolute value, and two antipodal actions realize it. The bounded loss here is $1-\operatorname{Re}(\bar a S)$.

**Raw-window distinction.** A related synchronization identity concerns a *known candidate slot*, not the posterior sieve. For unit-modulus known preamble $p_j$ and samples $\sqrt\gamma\,p_j e^{i(\theta+j\Omega)}+W_j$, multiply by $\overline p_j$ and sum over each of $B$ disjoint length-$l$ segments, dividing each sum by $\sqrt l$. Each resulting noise is independently standard complex Gaussian; the squared mean moduli sum to
$$
 \gamma Bl\left|\frac1l\sum_{j=0}^{l-1}e^{ij\Omega}\right|^2
 =\gamma Bl\left|\frac{\sin(l\Omega/2)}{l\sin(\Omega/2)}\right|^2 ,
$$
using the geometric sum and continuous extension. Twice the total squared magnitude is the sum of squares of $2B$ independent variance-one shifted real normals, with total squared shift twice the displayed quantity. At a zero the statistic has exactly its noise-only law. For $|\Omega|l\le\pi$ the retained fraction is at least $4/\pi^2$ by concavity of sine on $[0,\pi/2]$ and $|\sin t|\le|t|$. This recovers the coherent-null and segmented-energy calculation without extrapolating to an entire overlapping search or to real-time latency.

### EQ8. Exact rate on private phase alphabets and a uniform circle comparison

Set $\Omega=0$, $G_0=\mathbb T$, one pilot of energy $\Gamma>0$ and $m$ equal-prior targets with common energy $\gamma>0$, independent symbols and actions in $C_M$ or all in $\mathbb T$ (subscript $\infty$). The requested index is uniform and jointly independent of the source, observations and all algorithmic randomness. Denote the EQ7 gain by $G^0_{M,m,N}$ or $G^0_{\infty,m,N}$. Write
$$
 d_{M,g}(z)=
 \frac{\sum_{u\in C_M}u e^{2\sqrt g\,\operatorname{Re}(\bar u z)}}
      {\sum_{u\in C_M} e^{2\sqrt g\,\operatorname{Re}(\bar u z)}},
 \qquad
 d_{\infty,g}(z)=e^{i\arg z}\frac{I_1(2\sqrt g |z|)}{I_0(2\sqrt g |z|)}
$$
with zero value at the origin. These are the posterior means in a single noisy alphabet experiment by expanding the Gaussian likelihood and using EQ2. Both are equivariant under the corresponding alphabet. Write $\mu_g=\mathbb E |d_{\infty,g}(\sqrt g+W)|$.

**Circle formulas.** The absolute private phases $e^{i\Theta}S_j$ are independent uniform and independent of the pilot phase by conditional translation. Thus
$$
 u_j=\overline{d_{\infty,\Gamma}(Y_1)}d_{\infty,\gamma}(Z_j).
$$
With one pilot at zero but general independent CFO, the same change of variables introduces just the factor $\overline{\chi(\tau_j)}$. At zero CFO the full gain is $\mu_\Gamma\mu_\gamma$. With $A_j=|d_{\infty,\gamma}(Z_j)|$ and independent uniform angles $T_j$ independent of the amplitudes,
$$
 G^0_{\infty,m,2}=\mu_\Gamma\mathbb E\left|m^{-1}\sum_j A_j\cos T_j\right|,
 \qquad
 G^0_{\infty,1,N}=\mu_\Gamma\mu_\gamma\,\frac N\pi\sin(\pi/N).
$$
Indeed conditional on the pilot its phase can be absorbed into the independent uniform angles. For two rows use $\max(x,y)=(x+y+|x-y|)/2$; both mean scores vanish. The coefficient of each independent symmetric projection inside the absolute difference can be increased to $2$, since averaging over its sign gives $\max(|x|,c|t|)$ at coefficient $c\ge0$. Antipodal rows attain this. For one target the integral of the best cosine over a gap of size $h$ between successive actions is $2\sin(h/2)$. Concavity and total gap $2\pi$ give equal spacing.

**Finite alphabet: an axis oracle costs asymptotically nothing at fixed $M$.** Give the encoder the line $e^{iM\Theta}$, choose any measurable $M$-th root $T$ of it, and put $H=e^{i\Theta}/T$. Conditional on the line, $H$ and the products $H S_j$ are independent uniform $C_M$ variables. The oracle moments are
$$
                  \overline q D_j,\qquad
 q=d_{M,\Gamma}(\bar T Y_1),\quad D_j=d_{M,\gamma}(\bar T Z_j).
$$
The marks $D_j$ are iid, independent of $q$. Root choice cancels in the product. To attain the oracle gain up to $o(1)$ as $m\to\infty$ for fixed $M$, substitute a root of the phase of $\sum Z_j^M$. The average tends to $\gamma^{M/2}e^{iM\Theta}$ in mean square by conditional independence, circular noise and finite $2M$-th moments. The root closest to the true one therefore converges in probability, and the product is unchanged by picking any root. Each $d_{M,g}$ is $2\sqrt g$-Lipschitz: its real two-dimensional derivative is $2\sqrt g$ times a covariance matrix of unit vectors, of operator norm at most one. Hence the average score-mark error is bounded by twice the root error times $\sqrt\Gamma |Y_1|+\sqrt\gamma\,m^{-1}\sum |Z_j|$. The latter has bounded second moment, and bounded root error tends to zero in mean square. Apply EQ7 stability to any codebook size. If the sum vanishes choose invariant fallback marks zero. This argument makes no uniform claim in $M$.

**Exact linear-rate envelope.** For $N=N_m$ with $(\ln N_m)/m\to R\in[0,\infty)$ the limiting gain is
$$
 \begin{aligned}
 \lim_m G^0_{M,m,N_m}
   &=\mathbb E_q F_q(R),&
 F_q(R)&=\inf_{\lambda>0}\frac{R+L_q(\lambda)}{\lambda},\\
 L_q(\lambda)&=\mathbb E_D\ln\left[\frac1M\sum_{a\in C_M}
        e^{\lambda\operatorname{Re}(\bar a\bar qD)}\right] ,
 \end{aligned}                                                    \tag{EQ8}
$$
for finite fixed $M$, with $q,D$ as in the oracle. For the circle, use the same infimum with $L_q(\lambda)=\mathbb E\ln I_0(\lambda |q| A_1)$ and $q=d_{\infty,\Gamma}(Y_1)$. By scaling $\lambda$, the circle limit equals
$$
      F_\infty(R):=\mu_\Gamma\inf_{\lambda>0}
             \frac{R+\mathbb E\ln I_0(\lambda A_1)}{\lambda}.
$$
For $M=2$ the real posterior is $\tanh(2\sqrt g\,\operatorname{Re} z)$, and the same scaling gives the factor $\mathbb E|q|$ times the infimum with $\mathbb E\ln\cosh(\lambda D)$. For a binary good/bad routing error gap $\Delta$, signed gain converts to error reduction by multiplication by $\Delta/2$.

**Proof of the envelope.** Condition on $q$. For a mark $D_j$, the exponential moment $Z_j(\lambda)$ inside the logarithm is obtained by averaging its action over Haar measure. For any *fixed* action the same moment results by multiplying the mark by a random group element. Independent such multipliers preserve the joint mark law. Conditional on the original marks the log of a sum of exponentials bounds the largest score times $\lambda$, and Jensen applied to the multipliers gives expected score per target at most
$$
            \frac{\ln N+\sum_j\ln Z_j(\lambda)}{m\lambda}.
$$
Average and take the infimum after the limit (or use the resulting bound for each $q$). For achievability draw all $N$ rows independently with independent uniform actions. Given marks, tilt the law of one row by the product of exponentials divided by their $Z_j(\lambda)$. The tilted mean per target tends in probability over the marks to $L'_q(\lambda)$, and $m^{-1}\sum\ln Z_j\to L_q(\lambda)$, by independence and boundedness for fixed $\lambda$. The conditional variance of the average score is at most $1/m$. On typical marks, a fixed small interval about $L'_q(\lambda)$ thus has untilted probability at least
$$
 \tfrac12\exp\{-m[\lambda L'_q(\lambda)-L_q(\lambda)+e]\}
$$
for any $e>0$ by choosing the interval and typicality errors sufficiently small. If $\lambda L'_q-L_q<R$, the chance that none of the rows succeeds tends to zero by $(1-x)^N\le e^{-Nx}$. The conditional lower limit is therefore at least $L'_q(\lambda)$ for each such $\lambda$.

To verify optimization, $L_q(0)=L'_q(0)=0$, and $L_q''$ is an expected tilted variance, strictly positive at every finite argument unless the projection is almost surely constant over the actions, in which case all scores vanish. Thus $\lambda L'_q-L_q$ increases continuously from zero. At a crossing with $R>0$ the infimum is $L'_q$ there, approached from below. Without a crossing it is the limiting derivative at infinity, since $L_q(\lambda)/\lambda$ is the average of the derivative. For $R=0$ let $\lambda\downarrow0$ and use the zero expected score of a fixed row. All normalized rewards are bounded, so the conditional comparison integrates over $q$. The **same** random codebook experiment works without decoder knowledge of $q$; some deterministic codebook does at least as well in expectation. This proves (EQ8); in particular $F_\infty(R)>0$ for $R>0$ by the strict variance argument.

**Uniform no-CFO limit.** For all $m,N$ and $M\ge2$,
$$
 \left|G^0_{M,m,N}-G^0_{\infty,m,N}\right|
 \le \frac\pi M\left[3+2\sqrt{\Gamma(1+\Gamma)}
              +2\sqrt{\gamma(1+\gamma)}+2\gamma\right].          \tag{EQ8u}
$$
To see this, couple a Haar unit vector $U$ to its nearest root $U_M$ with displacement $\le\pi/M$. In the normalized tilted mean defining $d$, interpolate $U_t=(1-t)U+t U_M$ both in the numerator and the exponent $2\sqrt g\operatorname{Re}(\overline U_t z)$. Its derivative is the tilted mean displacement plus a covariance of $U_t$ with the derivative of the exponent. Cauchy–Schwarz gives
$$
 |d_{M,g}(z)-d_{\infty,g}(z)|\le (\pi/M)(1+2\sqrt g |z|).
$$
The circle map is also $2\sqrt g$-Lipschitz by the same covariance proof. Replacing both oracle factors by circle maps yields the observable product $\overline{d_{\infty,\Gamma}(Y_1)}d_{\infty,\gamma}(Z_j)$; its expected discrepancy is at most $(\pi/M)(2+2\sqrt{\Gamma(1+\Gamma)}+2\sqrt{\gamma(1+\gamma)})$ by second moments. This also bounds the distance to the true unassisted posterior by conditioning. Next couple the actual private symbols by nearest roots using the same carrier, pilot and noises. The circle proxy changes by at most $2\gamma\pi/M$. Finally rounding actions costs at most $\pi/M$. Take maxima using EQ7; each comparison is uniform in the codebook. The same comparison holds for the oracle. Thus the joint limit $m,M\to\infty$ here needs no growth condition relating them.

### EQ9. A noncommuting circle limit: a sharp acquisition scale with CFO

For the **iterated** limits in this section take $N=N_m$ independent of $M$ with $\ln N_m/m\to R\in(0,\infty)$. The simultaneous limit theorem allows the broader joint rate condition stated in it; that condition alone would not fix the rate along a row with $M$ held constant.

This is a different experiment from EQ8u. The pilot of energy $\Gamma>0$ is at time $0$. For each $t=0,1,\sqrt2$ there are $m$ independent private symbols in $C_M$ observed at that time, with common energy $\gamma>0$. The carrier is circle Haar, $\Omega$ uniform on $[-\pi,\pi]$, and all independence conventions are as in EQ7. The query index is independent of the source, observations and algorithmic randomness and uniform among the $m$ symbols at **time 1 only**; the other two groups are available to the encoder, not extra pilots. Actions are in $C_M$. Denote the optimal $N$-label gain by $G_{M,m,N}$. In the all-circle experiment the gain is identically zero for every $m,N$ by (EQ7).

Put $R_\gamma=|\sqrt\gamma+W|$ and define the harmonic power and normalized acquisition budget
$$
 v_k=\mathbb E\left[\left(\frac{I_k(2\sqrt\gamma R_\gamma)}
                              {I_0(2\sqrt\gamma R_\gamma)}\right)^2\right],
 \qquad A_{M,m}=\frac{m v_M}{M^2}.
$$
As $k\to\infty$ at fixed $\gamma$,
$$
 v_k\ \sim\ 2\sqrt\pi\,(\gamma k)^{1/4}
       e^{3\gamma/2-2\sqrt{\gamma k}}\,\frac{\gamma^k}{k!}.       \tag{EQ9a}
$$

**Theorem.** Along every sequence $M,m\to\infty$ with $\ln N/m\to R\in(0,\infty)$ and fixed positive energies,
$$
 \begin{aligned}
 G_{M,m,N}\longrightarrow0
        &\quad\Longleftrightarrow\quad A_{M,m}\longrightarrow0,\\
 G_{M,m,N}\longrightarrow F_\infty(R)
        &\quad\Longleftrightarrow\quad A_{M,m}\longrightarrow\infty .
 \end{aligned}                                                     \tag{EQ9b}
$$
On any compact subinterval of $0<A_{M,m}<\infty$, the gain stays bounded away from both zero and $F_\infty(R)$ for large $M,m$. EQ9 alone does not identify the interior profile; see [CL3](#cl3) and [CL7](#cl7). Constants below may depend on $\Gamma,\gamma$ and, for the positive-rate lower bound, on $R$. The factor $M^2$ beyond the inverse harmonic power is an alias-resolution cost for this particular time geometry.

#### Harmonic power and a uniform angular comparison

For a single group of private symbols at noiseless common phase $\phi$, averaging the symbol makes the radius law independent of $\phi$, with squared radius density $e^{-x-\gamma}I_0(2\sqrt{\gamma x})$ for $x>0$ by polar integration. Write $a_k(r)=I_k(2\sqrt\gamma r)/I_0(2\sqrt\gamma r)$. Relative to this radius law times a uniform angle $\theta$, the observation density is
$$
 p_\alpha(r,\theta)=1+2\sum_{l\ge1}a_{lM}(r)\cos(l(M\theta-\alpha)),
 \qquad \alpha=M\phi .
$$
In particular $B(Z)=a_M(|Z|)e^{iM\arg Z}$ has mean $v_M e^{i\alpha}$ and second absolute moment $v_M$. All $0\le a_k\le1$ by their integral formulas.

We prove (EQ9a). Let $X$ have density $e^{-x}x^k/k!$ on $x>0$, and put
$$
 B_k(x)=\sum_{j\ge0}\frac{(\gamma x)^j k!}{j!(k+j)!}.
$$
Then $1\le B_k(x)\le e^{\gamma x/(k+1)}$ and
$$
 v_k=e^{-\gamma}\frac{\gamma^k}{k!}
       \mathbb E\left[\frac{B_k(X)^2}{I_0(2\sqrt{\gamma X})}\right].
$$
By integration $X$ has mean and variance $k+1$ and moment generating function $(1-t)^{-(k+1)}$ for $t<1$. Hence $X/k\to1$ in probability, $(X-k)/\sqrt k$ is bounded in probability, and $B_k(X)\to e^\gamma$ in probability by the series bounded on $X\le2k$ by the summable series for $e^{2\gamma}$. Further $I_0(t)\sim e^t/\sqrt{2\pi t}$ by substituting $z=\sqrt t\,\theta$ in the integral: $1-\cos\theta\ge2\theta^2/\pi^2$ on $[-\pi,\pi]$ gives an integrable Gaussian majorant, and the limit integrand is $e^{-z^2/2}$. The Gaussian integral follows by squaring and polar integration.

Divide $B_k(X)^2/I_0(2\sqrt{\gamma X})$ by $2\sqrt\pi(\gamma k)^{1/4}e^{-2\sqrt{\gamma k}}$. The result differs from
$$
             e^{2\gamma}\exp[-\sqrt\gamma(X-k)/\sqrt k]
$$
by a term tending to zero in probability: use $\sqrt X-\sqrt k=(X-k)/(\sqrt X+\sqrt k)$. This convergence of the difference holds in mean as well. Indeed the normalized quantity is bounded by a constant times
$$
 ((1+X)/k)^{1/4}\exp(2\gamma X/(k+1))
                      \exp(2\sqrt\gamma\,|X-k|/\sqrt k).
$$
Each factor has bounded sixth moments for large $k$: the first by the second moment of $X/k$, the others by the displayed moment generating function and $-\ln(1-z)=z+O(z^2)$, splitting the absolute value into two signs. Hölder thus bounds the second moment of the product and likewise that of the comparison expression. Cauchy–Schwarz on the small exceptional event proves convergence in mean. Finally $\mathbb E\exp[-\sqrt\gamma(X-k)/\sqrt k]\to e^{\gamma/2}$ by the second-order expansion of the same generating function. This proves (EQ9a).

For all sufficiently large $M$, uniformly in $\alpha$ and real $u$,
$$
 \int\big(\sqrt{p_{\alpha+u}}-\sqrt{p_\alpha}\big)^2
                   \le C_\gamma v_M u^2 .                       \tag{EQ9c}
$$
All integrals here use the reference radius-angle law. On $r\le M/(12\sqrt\gamma)$ the series in EQ2 gives $a_k(r)\le(\sqrt\gamma r)^k/k!$, and $k!\ge(k/e)^k$ by summing $\ln j$ against its integral. Thus $a_{lM}\le(1/4)^{lM}$ and $p_\alpha\ge1/2$. Squaring the derivative in $\alpha$ of $\sqrt p$ and integrating over the angle by orthogonality bounds the contribution by $C\sum_{l\ge1}l^2 v_{lM}\le C'v_M$. The last comparison follows from (EQ9a): the ratio of consecutive $v_k$ tends to zero, so the tail from $2M$ even after a factor $k^2$ is $o(v_M)$. On the remaining radii use the original positive Gaussian mixture: each component log derivative in $\alpha$ has absolute value at most $2\sqrt\gamma\,r/M$, and so does their mixture. Its contribution to the squared root-density derivative is bounded by $\gamma M^{-2}\mathbb E[R_\gamma^2\mathbf1_{R_\gamma>M/(12\sqrt\gamma)}]$. This is $O(e^{-c_\gamma M^2})$ by the Gaussian tail and Cauchy–Schwarz, hence $o(v_M)$ by (EQ9a) and $M!\le M^M$. Integrate the derivative along the shift and use Cauchy–Schwarz. This proves (EQ9c) without dividing by a uniformly positive density in the tails.

For densities $f,g$ let $H^2=\int(\sqrt f-\sqrt g)^2$ and affinity $J=\int\sqrt{fg}=1-H^2/2$. Affinities multiply for products, so $m$ observations have squared distance at most $m H^2$. Moreover $\int|f-g|\le2H$ by Cauchy–Schwarz. We use both comparisons.

#### Aliases force blindness below the scale

Let $P_j+Q_j\sqrt2=(1+\sqrt2)^j$, $j\ge1$. These are positive integers by expansion; $Q_1=1,\ Q_2=2,\ Q_{j+2}=2Q_{j+1}+Q_j$, so consecutive denominators have ratio at most $3$, and $|P_j-\sqrt2 Q_j|=(1+\sqrt2)^{-j}\le1/Q_j$. Write $A=A_{M,m}$. If $A\to0$, choose one such $Q$ within a factor three below $M\max(M^{-1}, A^{1/6})$. Put $h=2\pi Q/M\to0$.

For any decision rule and a specified target at time 1, let $g(v)$ be the conditional expected complex score $\mathbb E[\bar a S\mid\Omega=v]$, defined by the channel for all real $v$; $|g|\le1$. Compare $v+h$ with $v$ by rotating every time-1 symbol by $e^{-ih}\in C_M$. All observations outside the $\sqrt2$ group then have the same law, and the target itself picks up $e^{-ih}$. Conditional on the carrier, the $\sqrt2$ group changes its normalized phase by $2\pi(\sqrt2 Q-P)$ modulo $2\pi$. By (EQ9c) and the product comparison,
$$
              |g(v+h)-e^{-ih}g(v)|
                      \le C\sqrt{m v_M}/Q .
$$
This holds for every rule, without a cache restriction. Partition $[-\pi,\pi]$ into $L=\lfloor 2\pi/h\rfloor$ successive intervals of length $h$ and a remainder. On the $l$-th full interval, iterating the inequality gives the first interval's score times $e^{-ilh}$ with error at most $l C\sqrt{m v_M}/Q$ (number from zero). Since $|\sum_{l=0}^{L-1}e^{-ilh}|\le\pi/2$ for $0<h\le\pi$ by the geometric sum and $2\pi-Lh<h$, the averaged absolute complex **mean** is bounded by
$$
 C'\left(Q/M+\sqrt{m v_M}\,M/Q^2\right)
             \le C''(M^{-1}+A^{1/6}).
$$
This proves the zero-gain implication and also covers fixed $m$ as $M\to\infty$. The estimate bounds the modulus *after* averaging $v$, not the mean modulus.

#### A harmonic product obtains strictly positive gain

Suppose $A\ge a_0>0$. Choose $j$ with $(1+\sqrt2)^{j-1}< M\le(1+\sqrt2)^j$. With signs chosen from the conjugate identity above there are integers $p,q$ of absolute size at most $C M$ satisfying
$$
           \lambda_M=M(p+\sqrt2 q)\in[1/(1+\sqrt2),1].
$$
Use respectively $r_0=-p-q,\ r_1=p,\ r_{\sqrt2}=q$ as powers. From at most the first $\lfloor m/2\rfloor$ observations of each group with $r_t\ne0$, make $|r_t|$ disjoint equal batches of size $\lfloor\lfloor m/2\rfloor/|r_t|\rfloor$, discarding leftovers. The size is at least $m/(4|r_t|)$ for large $M$, since $m\ge a_0 M^2$. In each batch average $B(Z)/v_M$, conjugating if $r_t<0$. Conditional on carrier and frequency, every factor has unit-modulus mean and second absolute moment at most $1+4|r_t|/(m v_M)$. Their independent product $B_*$ therefore satisfies
$$
 \mathbb E[B_*\mid\Theta,\Omega]=e^{i\lambda_M\Omega},\qquad
 \mathbb E[|B_*|^2\mid\Theta,\Omega]\le
        \exp(4\sum_t r_t^2/(m v_M))\le e^{C/A}.
$$
For each unused time-1 target the observable $T_j=Z_{1,j}\overline{Y_1}\overline{B_*}$ obeys
$$
 \mathbb E[\overline S_{1,j}T_j]
 =\sqrt{\gamma\Gamma}\,\frac{\sin(\pi(1-\lambda_M))}{\pi(1-\lambda_M)}
 \ge c_{\gamma,\Gamma}>0,\qquad
 \mathbb E|T_j|^2\le (1+\gamma)(1+\Gamma)e^{C/A},
$$
using the continuous value at zero. By conditional expectation and Cauchy–Schwarz the posterior satisfies $\mathbb E|u_j|\ge\mathbb E|u_j|^2\ge c' e^{-C/A}$. Choose four actions nearest the four cardinal directions. For $M\ge8$ the best projection is at least $\cos(3\pi/8)|u_j|$. Store the best action for each of $\min(\lfloor m/2\rfloor,\lfloor\log_4 N\rfloor)$ unused targets; take a fixed action elsewhere. This fits the label constraint and covers a positive asymptotic fraction for $R>0$. The posterior rule is invariant; the harmonic product is a witness to observability, not an additional stored real variable. We obtain $G_{M,m,N}\ge c_R e^{-C/A}$ on such sequences, proving the converse of the zero-gain assertion.

#### Alignment above the scale and a strict deficit at bounded budget

Give an oracle the line $e^{iM\Theta}$ and the frequency. After derotation the target marks are exactly those in EQ8, and auxiliary groups add no information about the residual sign or root $H$: multiplication by $H$ preserves their product-uniform alphabets independently. The oracle gain differs from $G^0_{\infty,m,N}$ by $O(1/M)$ by EQ8u. To approach it without the oracle, average $B(Z)/v_M$ in each group and normalize to unit modulus. Conditional on the nuisance each estimate of $e^{iM(\Theta+t\Omega)}$ has expected chord error $\le2/\sqrt{m v_M}$, since projection to the unit circle at most doubles distance to a unit target. Use ratios with the group at zero and fit $\widehat\Omega\in[-\pi,\pi]$ by minimizing maximum chord error to
$$
              v\longmapsto (e^{iMv}, e^{i\sqrt2 M v}).
$$
The smallest minimizer is measurable: minima over compact subintervals are limits of countable dense evaluations, and equality of such a minimum with the overall minimum tests whether a minimizer lies there. Use a fixed invariant fallback if a group sum is zero, a null event since each summand has a continuous angle and positive modulus almost surely. The fitted pair differs from the true pair in expected maximum chord distance by at most $C/\sqrt{m v_M}$ by triangle inequality.

For $v,v'\in[-\pi,\pi]$ let $x=M|v-v'|/(2\pi)\le M$ and $\delta$ the pair distance. Distances of $x,\sqrt2 x$ to integers are $\le\delta/4$ by the sine chord bound. If the nearest integer $k$ to $x$ is zero then $|v-v'|\le\pi\delta/(2M)$. Otherwise $1\le k\le M$, and for the integer $l$ nearest $\sqrt2 k$,
$$
 \frac1{4M}\le\frac{|2k^2-l^2|}{\sqrt2 k+l}
       =|\sqrt2 k-l|\le(1+\sqrt2)\delta/4 .
$$
Here $2k^2=l^2$ is impossible by repeatedly dividing both integers by two. It follows that $|v-v'|\le C M\delta$ in all cases. Consequently $\mathbb E|\widehat\Omega-\Omega|\le C/\sqrt A$. Use the EQ8u observable circle product on the target after derotation by $\widehat\Omega$. Relative to true derotation the mark changes by at most $|\widehat\Omega-\Omega|$ by exact equivariance of the circle map. Relative to the oracle this adds to the previous $O(1/M)$ approximation. Selecting the best row under these marks therefore gives
$$
             G_{M,m,N}\ge G^0_{\infty,m,N}-C/M-C/\sqrt A
$$
by EQ7. The same argument with the estimated line as well as frequency gives convergence to the finite-$M$ oracle for each fixed $M$ as $m\to\infty$: use a root of the normalized group-zero estimate, then the bounded second-moment and Lipschitz proof in EQ8 with the angle error also tending to zero. Hence taking $m\to\infty$ first at fixed $M$ and then $M\to\infty$ gives $F_\infty(R)$, whereas the reverse order gives zero.

For strict loss at bounded $A$, take the largest Pell denominator $Q\le M/2$ and $h=2\pi Q/M\in[\pi/3,\pi]$. Reveal the line to the encoder. Pair the prior intervals $[-\pi,-\pi+h)$ and $[-\pi+h,-\pi+2h)$ by translation by $h$, revealing the lower member $v$ but not the branch within each pair; reveal the exact frequency elsewhere. The paired mass is $h/\pi$. Given a pair and line, the pilot and the groups at 0 and 1 have the same distribution under the two branches. Indeed, with branch $b'\in\{0,1\}$ the target symbols in the signal frame are $H e^{ib'h} S_j$, again iid uniform independent of $H,b'$. Only the $\sqrt2$ group distinguishes the branches, with densities $f,g$ conditional on the line and pair, independent of these other observations. By (EQ9c) its affinity satisfies
$$
 J(f,g)\ge (1-C v_M/M^2)^m\ge e^{-C' A}
$$
for large $M$. For posterior branch probability $z=g/(f+g)$ under their equal mixture,
$$
 \mathbb E[z(1-z)]=\tfrac12\int\frac{fg}{f+g}
                 \ge J(f,g)^2/4,\qquad
 1-|1-z+ze^{-ih}|\ge2\sin^2(h/2)z(1-z),
$$
the first by Cauchy–Schwarz and the second by squaring.

In the oracle posterior $\bar qD_j$ of EQ8, using the lower member to derotate, the branch uncertainty multiplies **every** target mark by $1-z+ze^{-ih}$. Conditional on the line, pair, pilot and $z$, the $D_j$ are iid with the same law as in EQ8. Couple each to a circle mark by nearest-root coupling and the tilted-mean bound of EQ8u; the mean absolute discrepancy per mark is $O(1/M)$. For circle marks a common phase is irrelevant by rotational invariance. Thus for any $N$-row codebook the conditional expected maximal score is at most
$$
       |q|\,|1-z+ze^{-ih}|\,G^0_{\infty,m,N}/\mu_\Gamma+O(1/M).
$$
Here $\mu_\Gamma>0$ by the positive Bessel series, and division removes the independent mean pilot amplitude in the circle formula. The marks are independent of the pilot and branch data in this frame, $\mathbb E|q|=\mu_\Gamma+O(1/M)$ by the same coupling, and off the paired set the multiplier is one. Averaging gives
$$
               G_{M,m,N}\le (1-c e^{-C A})G^0_{\infty,m,N}+O(1/M)
$$
with $c,C>0$. Together with the alignment lower bound and the positive-rate limit in EQ8 this proves (EQ9b), including its converse implications by subsequences. No inference here gives a universal continuum law for arbitrary pilot times, common clocks, channel memory, hard quantizers or additive phase noise.

#### A finite-scale check

At $\gamma=1$ the outward enclosures include
$$
  0.00608<v_4<0.00627,\qquad
  1.007\cdot10^{-6}<v_8<1.035\cdot10^{-6},\qquad
  2.67\cdot10^{-16}<v_{16}<2.74\cdot10^{-16}.
$$
These are powers, not gains or critical constants. For $b_k(x)=\sum_{j\ge0}x^j/[j!(j+k)!]$ the integrand defining $v_k$ is $e^{-1-x}x^k b_k(x)^2/b_0(x)$. On $[0,100]$ the certificate uses width $1/64$ bins, evaluating increasing factors at opposite ends for numerator and denominator. The exponential mass is differenced at endpoints. After term 42 each series tail is no larger than its last retained term since the ratio is below $1/2$. Beyond the bins the original squared ratio is at most one, and $\Pr(|1+W|>10)\le e^{-81}$. As a cross-check, for $Z=1+W$, $1=\mathbb E Z^k=\mathbb E[R_1^k a_k(R_1)]$ by circular noise and the conditional angle law. Thus $v_k\mathbb E R_1^{2k}\ge1$ by Cauchy–Schwarz; expanding $(1+W)^k(1+\bar W)^k$ and using $\mathbb E|W|^{2j}=j!$ gives $\mathbb E R_1^{2k}=k!\sum_{j=0}^k\binom{k}{j}/j!$.

**Verification boundary.** The exact and interval checks in `repro/check_quotient.py` exercise finite instances of the quotient transform, information contraction, coding budgets, gauge comparison, harmonic classes, cache and phase calculations, moment identities and alias controls. They are not asymptotic proofs, a receiver implementation or a formalization in a theorem prover.


### EQ10. A uniform Gaussian affinity and a resolved error window

Use the EQ9 experiment. Write $H^2$ with the unhalved convention in EQ9, and $J_1$ for the one-observation affinity. At fixed $\gamma>0$ we have, **uniformly in $\alpha,u$** as $M\to\infty$,
$$
 H^2(p_{\alpha+u},p_\alpha)=(2+o(1))v_M\sin^2(u/2),\qquad
 J_1^m=\exp\{-(1+o(1))m v_M\sin^2(u/2)\}. \tag{EQ10}
$$
At multiples of $2\pi$ both identities are read exactly, not as a ratio. The second error is relative in the exponent and does not assert additive convergence of the exponent when $m$ is large.

**Proof.** In the central region $r\le M/(12\sqrt\gamma)$ used in EQ9, both densities relative to the fixed reference equal $1+O(4^{-M})$ uniformly. Thus the denominator $(\sqrt p+\sqrt{p'})^2$ in the squared-root difference identity is $4(1+O(4^{-M}))$. Angle orthogonality gives the exact angular average
$$
 E_\theta (p'-p)^2=8\sum_{l\ge1}a_{lM}(r)^2\sin^2(lu/2).
$$
The $l=1$ term integrates over this region to $8(v_M-o(v_M))\sin^2(u/2)$ by the radial tail bound. The rest is $o(v_M)\sin^2(u/2)$ since $|\sin(lu/2)|\le l|\sin(u/2)|$ and $\sum_{l\ge2}l^2v_{lM}=o(v_M)$ by the consecutive ratio in EQ9a. On the discarded radii reduce $u$ to $[-\pi,\pi]$. The same mixture derivative calculation bounds their contribution by
$$
 \pi^2\gamma M^{-2}\,E[R_\gamma^2 1_{\{R_\gamma>M/(12\sqrt\gamma)\}}]\sin^2(u/2)
 =o(v_M)\sin^2(u/2),
$$
since $u^2\le\pi^2\sin^2(u/2)$ there. This proves the first equivalent. Substitute $J_1=1-H^2/2$ and expand its logarithm for the second. As a separate check, for *every* $M$ testing the mean difference of the mark $B$ against $\sqrt{p'}-\sqrt p$ by Cauchy–Schwarz gives $v_M\sin^2(u/2)\le H^2$, since $\int |B|^2(\sqrt{p'}+\sqrt p)^2\le4v_M$.

**EQ10a (exponential window).** Under EQ9's positive-rate hypothesis, if $A\to\infty$ but $A=o(\ln M)$, then
$$
       G^0_{\infty,m,N}-G_{M,m,N}=\exp(-\Theta(A)). \tag{EQ10a}
$$
The comparator is the **same finite $m,N$ no-CFO circle gain**, not its limiting value. Here is a proof with constants.

For the paired oracle take the largest Pell $Q\le M/2$ with numerator $P$. Then $Q\ge M/6$, and $|P-\sqrt2 Q|=1/(P+\sqrt2 Q)$ implies
$M|P-\sqrt2 Q|\le 6/(2\sqrt2)+o(1)$.
At shift $u=2\pi(\sqrt2 Q-P)$ the squared product affinity is at least $\exp[-(9\pi^2+o(1))A]$. The paired mass is at least $1/3$, $\sin^2(h/2)\ge1/4$, and the expected posterior variance is at least the squared affinity divided by four. Thus the deficit comparison in EQ9 yields
$$
 G^0_{\infty,m,N}-G_{M,m,N}
 \ \ge\ G^0_{\infty,m,N}\exp[-(9\pi^2+o(1))A]/24-O(1/M).
$$
This lower bound also verifies the strict gap for each bounded range of $A$.

For the other direction, condition on the carrier and frequency. Each centered real or imaginary part $X$ of $B$ has $|X|\le2$, $EX^2\le v_M$. For $|t|\le1/2$, $E e^{tX}\le\exp(t^2v_M)$ by $e^x\le1+x+x^2$ on $[-1,1]$ (sum the absolute remainder from the quadratic term). For each of the six means use the two signs of $t=1/(64M)$ to bound deviations exceeding $v_M/(32M)$. By independence within each group and a union bound, all six pass except with probability at most $12e^{-A/4096}$. On the good event normalization, taking ratios, and least-maximum-error fitting give maximum fitted chord discrepancy $\delta\le8\sqrt2/(32M)$. As $8\sqrt2(1+\sqrt2)<32$, this excludes the nonzero-nearest-integer case in EQ9's inverse. Thus $|\widehat\Omega-\Omega|\le\pi\delta/(2M)$ there. The unconditional bound $E\delta=O((mv_M)^{-1/2})$ still holds by the mean-square estimate. On the exceptional set use $2\pi$ instead. The proxy and codebook comparison now gives
$$
 G^0_{\infty,m,N}-G_{M,m,N}
 \ \le\ O(1/M)+O(1/(M\sqrt{m v_M}))+O(e^{-A/4096}).
$$
In the stated window the polynomial remainders are negligible, and the comparator tends to the strictly positive $F_\infty(R)$. This proves the claim. The $O(1/M)$ comparison alone cannot resolve very small deficits. The sharper Gaussian reduction of [CL1](#cl1) gives access both to the interior window and to the two contributions in [CL5](#cl5), under the growth assumptions stated there.
