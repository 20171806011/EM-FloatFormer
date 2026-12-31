# UMT-1 / Pass 3 — blind panels and the noisy circle window

**Verdict.** BL1–BL3 pass with the strong-blindness qualification on the paid formulas. The distinction from mere target blindness is essential, including at exact TC. The finite obstruction is valid; in fact its fourth power can be replaced by a **quadratic** one. A nonempty finite class can lose an entire interval of the continuous risk frontier at the last information level. The pass-2 uniform affinity and exponential window pass, including the doubled exponent for the squared affinity. Below I also give separate reviewer extensions: the quadratic obstruction, an endpoint gap, and a two-scale bound for the circle deficit. None is needed to validate the reviewed results.

**Boundary.** I used only the following local stage texts for the main comparisons, with M1 and BK8 for conventions. SHA-256 entries in that order:

| Stage | SHA-256 |
|---|---|
| M1c_blind.md | 17D99B2C01F9E010DEAA6A40C8D50629BE35CD2CC65551C81C9919C89E34534C |
| M1a_transfer.md | A420B776881F8D4ADBBDBB243D28DFA4B474D1F4D4C0BD0D5253E74CDA3BE76C |
| M3_quotient.md | DAD27BBBB76AA94DAAF27AA31EFD7574A5E30D2783DCB4BC4F3411EA84C91B49 |
| AUDIT_pass2_circle.md | D0AC311A1429D797F83F9BD367948D8E7B8DF4A68D863CC566A34EF7CD2DB74B |

## 1. BL1–BL3: what must be held fixed

1. Spell out the lift condition as $P(T=\cdot\mid Y)=x^J$ a.s., **not only** $P(T=\cdot\mid J)=x^J$. Otherwise BL1 has the extra term $I(T;Y\mid J)$: the constant tag with fair-bit XOR in two independent columns is already a counterexample to the weaker reading. With the intended condition the chain rule relative to $p\otimes\prod_iP_{Y_i}$ gives BL1 even for infinite divergence; $s\le H(p)$ is finite. In the finite construction every $d-1$ columns given the sum have mass $q^{1-d}$ per word, so the likelihood ratio to product for the full observation is $qw_j/n_j$. The excess is $D(w\Vert n/q)$, not its reverse. The rounding estimate follows by bounding that KL by $\sum_j(w_j-n_j/q)^2/(n_j/q)$. A missing independent Haar summand gives a truly uniform sum on the circle. The paired representation adds independent marks **per port**; reusing one raw mark across pairs could create extra TC. The diameter statement concerns factors at the true supported history, and a last-step ratio is exactly the ratio of the posterior-to-prior factors.
2. For the paid claims there are only these $d$ ports, independent controller coins, fixed positive charges per port and enough horizon for all remaining distinct reads, or else no way to complete. This is not a result for a random interruption hazard, a history-dependent price menu, or a reader with a free correlated record. Conditioning on any adaptive prefix after fixing the coins just restricts the observed coordinates on that branch. Under strong blindness the tag weights remain $w$ almost surely. Induction therefore gives the optional value $[g-\sum c_i]_+$, $g=s$ or $\Delta$, over remaining ports, and zero if completion cannot fit. Use optimized log values (suprema if strictly positive reports are required at posterior zeros). The sentence about a test refusing to begin should mean an **optimal** forced-horizon test with the option of stopping at the root. Arbitrary tests need not optimize. Arbitrary duration at fixed TC does not promise profitability at a fixed price bounded below as $d$ grows.
3. For affine-independent posteriors, $P(J=\cdot\mid Y_S)=w$ on every strict subpanel follows from uniqueness of the barycentric representation of $p$. Joint independence of $(T,J)$ from that subpanel follows by conditioning the full posterior kernel. The finite equivalence in BL2 is existential over **some** finite sizes: a prescribed $q$ need not admit all weights with denominator up to $(q+1)!$. Conversely a common denominator is a sufficient alphabet size, not necessarily minimal.
4. In the interior approximation proof, for a mixture with $b$ breaks in its step function at most $b/q$ mass changes under cell averaging. KL is bounded by $\ln(1/\min_t p_t)$ and Bayes loss by $L$. Thus the information increase $\epsilon(s_{\rm hi}-s)$ can strictly exceed the averaging error even if it tends to zero. The subsequent contraction has parameter $\lambda\ge s/s'$, tending to one; it preserves the mean, convex feasibility and rational weights, **not** rational coordinates. This proves the exact-budget density assertion, not endpoint attainment. At $\delta=s$ with strong blindness, the attainable finite laws are exactly the finite-support laws of rational weights meeting the mean, domain and information constraints. At $s_{\max}=0$ the constant posterior suffices. At a triggered STOP the criterion using the supremum is valid even without attainment; at a triggered strict CONTINUE equality of the infimum and the price depends on attainment. These assertions are for a nonempty class and the indicated trigger, not unconditional biconditionals when the trigger fails.

### Negative control and a strict-continuation boundary

Let $\alpha=1/\sqrt2$, $D$ be Bernoulli with parameter $\alpha$, $U,V$ independent fair bits independent of $D$, and take columns $(D,U),V$. On $D=1$ let $T=U\oplus V$, otherwise let it be a fresh fair bit. Each column is independent of $T$, the columns are independent unconditionally, and $\delta_Y=s=\alpha\ln2$. Yet the posterior tags $0,1/2,1$ have weights $\alpha/2,1-\alpha,\alpha/2$, all irrational. With unit error and prices $1/8,1/4$ the all-or-nothing expression gives zero; buying the first column and completing only on activation earns $\alpha/4-1/8>0$. This attacks neither BL2 nor BK8. It shows why “all such lifts” in the last paragraph of BL3 must refer to **strongly blind** lifts.

For that same prior, information and error loss, the entropy chord forces $\Delta\ge\alpha/2$, with equality only at the just-displayed law. Hence no finite **strongly** blind lift at exact TC attains the lower boundary. At total decision price $\alpha/2$ and total information price below $s$, every such finite lift strictly benefits from completion, though its infimum gain equals price. For an explicit approach take $\beta>\alpha$ rational decreasing to it, give total mass $\beta$ equally to $r,1-r$ and the rest to $1/2$, choosing $h(r)=(1-\alpha/\beta)\ln2$ on the lower half. These are exact-information finite lifts with gain $\beta(1/2-r)>\alpha/2$ tending to that bound. The upper edge can likewise fail: at prior $1/3$, put $r=(2-\sqrt2)/4$ and $s=h(1/3)-h(r)$. Strict Jensen in DR3 forces the upper-gain posterior to have folded error $r$ everywhere. Its high-state weight $1/2-\sqrt2/6$ is irrational, and those two posteriors are affinely independent.

## 2. Stronger finite obstruction without trimming

BL2's original slice proof passes: unconditional TC is the TC of the remaining ports $R$, plus $I(U;R)+I(V;R)+I(U;V\mid R)$. On a slice no worse than average, write $P$ for the joint law of $U,V$, $u,v$ for its marginals and $\tau=\|P-u\otimes v\|_{\rm TV}$. Let $A$ be the membership matrix of one tag of weight $w$. The conditional probabilities equal $w$ on every supported row and column. Replacing a row conditional by $v$, or a column conditional by $u$, and averaging gives
$$
 \sum_i u_i|(Av)_i-w|\le\tau,\qquad
 \sum_j v_j|(u^\top A)_j-w|\le\tau .
$$
This works with arbitrary assignments at joint null entries. The original proof's deletion of masses below $\sqrt\tau$ costs at most $q\sqrt\tau$ per opposite marginal in TV. Testing the retained column mixture below and the row mixture above gives the asserted game-value interval; a full-rank vertex and the determinant expansion suffice. There is no division by zero at $\tau=0$.

**Reviewer strengthening.** Put
$$
 B_q=\max_{1\le r\le q}\left\lfloor\frac{\sqrt{r(r+1)^r}}{2^{r-1}}\right\rfloor,\qquad
 D'_q=\max_j\operatorname{dist}\big(w_j,\{i/k:i,k\in\mathbb Z,\ 0\le i\le k,\ 1\le k\le B_q\}\big).
$$
Then, under the hypotheses of BL2,
$$
                      \delta_Y-s\ \ge\ (D'_q)^2/2.
$$
One may instead use $D_q$ with the original factorial cutoff.

**Proof.** For each column choose the sign of $(u^\top A)_j-w$, either sign on equality. Intersect the polytope $a\in\Delta,\ 0\le b\le1$ with the closed half-spaces where $(a^\top A)_j-b$ has those respective signs. Express $(u,w)$ as a convex mixture of its vertices $(a,b)$, equivalently by moving in each available null direction to the two endpoints until active constraints have full rank. Because each absolute value stays on one linear piece,
$$
\begin{aligned}
 E|b-w|&\le E\sum_j v_j|(a^\top A)_j-b|
                    +E\sum_i a_i|(Av)_i-w|\\
        &=\sum_jv_j|(u^\top A)_j-w|+\sum_i u_i|(Av)_i-w|
          \le2\tau .
\end{aligned}
$$
At a vertex with $0<b<1$ and $r$ positive entries of $a$, retain the sum equation and $r$ independent active columns on this support. The matrix has first row $(1,\ldots,1,0)$ and remaining rows $(A_{\cdot j}^\top,-1)$. Its determinant has absolute value at most $(r+1)!$. For a sharper bound double every lower row and subtract the first, then halve the last column. The determinant scales by $2^{r-1}$, and its new magnitude is at most $\sqrt r(\sqrt{r+1})^r$: successive orthogonal projections of the rows off their predecessors preserve volume and can only decrease lengths. Cramer's rule proves the denominator bound. Endpoints are integers. Some vertex is within $2\tau$ of $w$; repeat for every tag. Finally $\delta_Y-s\ge2\tau^2$. $\square$

**Order and cardinality test.** For two ports take $u=v=(1,1,1,2)/5$. Mark the off-diagonal entries of the leading $3\times3$ block and the bottom-right corner. The mark has probability $w_0=2/5$ on every row and column under product. It is attainable with four symbols each but not three ($B_3=3$). To shift the probability to $w$, reweight product on the mark by $w/w_0$ and elsewhere by $(1-w)/(1-w_0)$. This preserves both marginals and the constant conditional mark probabilities. Take the target to be the mark. Then $\delta_Y-s=d(w\Vert w_0)\le(w-w_0)^2/[w_0(1-w_0)]$ by $\ln x\le x-1$, and $D'_4=|w-w_0|$ near $w_0$. Thus for fixed $q=4$ no smaller exponent than two can hold uniformly with a positive constant.

## 3. At maximum information the finite class can be nonempty but separated

Choose a transcendental $\rho\in(2,3)$ (integer polynomials are countable and each nonzero one has finitely many roots). Set $b=1/4$, $d_0=b/(\rho-1)$, $a=b+\rho d_0$, $c=b-d_0$, and take $p=(3/8,b,3/8)$. Use the compact convex hull of
$$
             (a,b,c),\quad(c,b,a),\quad(b,a,c),\quad(b,c,a).
$$
They are permutations of one positive probability vector, and $p$ is the midpoint of the first two. Strict concavity of entropy forces all maximizers of information to use these points alone. The mean equations give precisely the weight vectors
$$
  (1/2-t/\rho,\ 1/2-t,\ t/\rho,\ t),\qquad 0\le t\le1/2 .
$$
The two actions with losses $\mathbf1_{\{T=2\}}$ and constant $b$ give gain $td_0$. At $\delta=s_{\max}$ every such value is attained by circle ports. Only zero is attainable by finite strongly blind ports by rationality, and that value is attained by a two-residue sum.

Even **mere target blindness** admits only zero in this example. Equality forces the unconditional product. In any positive slice fixing all but two ports, write $A,B$ for the two disjoint zero-one matrices of tags three and four. The second-coordinate mean constraint in every row and column gives
$$
 K(\rho)v=0,\qquad u^\top K(\rho)=0,\qquad K(x)=xA-B .
$$
Every minor vanishing at $\rho$ is the zero polynomial. Therefore the rank stays constant near $\rho$: keep a nonsingular maximal minor and note that all larger minors vanish identically. For rank zero the claim follows immediately. Otherwise keep the free entries of $v$ fixed and solve the pivot equations to extend $v$ to a differentiable right null vector $v(x)$ nearby. Differentiating and testing against $u$ gives $u^\top A v=0$, hence $u^\top Bv=0$ too. This holds on every slice. Thus the last-information endpoint can lose even **closure**, not just a rational representation of an isolated optimizer. This counterexample uses a general compact convex domain, not necessarily a likelihood-ratio polytope.

## 4. Pass-2 uniform Hellinger equivalent and exponential window

Use exactly EQ9's independent private symbols and noise, positive fixed energies, uniform independent index among time-1 targets, one pilot at zero, uniform CFO on the specified interval, and $R_m=\ln N/m\to R\in(0,\infty)$. Write $A=mv_M/M^2$, $G_*=G^0_{\infty,m,N}$ and $G=G_{M,m,N}$. The benchmark is finite in $m,N$ and has **no CFO**. The corresponding circle experiment with CFO is blind and is not the benchmark.

* With the unhalved distance $H^2$ the central-disk angular squared-density difference is $8\sum_{\ell\ge1}a_{\ell M}^2\sin^2(\ell u/2)$: the $\ell$-th cosine difference contributes $16a_{\ell M}^2$ times the shift sine squared times an angle average $1/2$. The radical denominator is $4(1+O(4^{-M}))$. After removing $\sin^2(u/2)$ the higher orders cost at most the sum weighted by $\ell^2$, negligible by EQ9a. On the tail use the derivative in **normalized** phase, hence the squared factor $\gamma/M^2$, and shortest representative $|u|\le\pi|\sin(u/2)|$. The exponential radial tail is negligible relative to $v_M$ even at arbitrarily small nonzero shifts. Thus $H^2/(2v_M\sin^2(u/2))\to1$ uniformly away from exact zeros in the sense of taking the supremum over all nonzeros. At zero shifts $H^2=0$. Since $J_1=1-H^2/2$, $-\ln J_1^m=(1+o(1))m v_M\sin^2(u/2)$ uniformly as a **relative exponent**, not an additive expansion.
* In the paired oracle $h=2\pi Q/M$ changes the time-1 signal-frame symbols by $e^{ih}$, so the original target posterior picks up $e^{-ih}$. The distinguishing group sees normalized shift $u=2\pi(\sqrt2Q-P)$; there is no extra $M$ or additional pilot factor. With largest Pell $Q\le M/2$, $M/Q\le6$ and $P/Q\to\sqrt2$. The **squared** product affinity therefore has negative log at most $(9\pi^2+o(1))A$. In fact consecutive Pell ratios tend to $1+\sqrt2$ by the conjugate formula, so $M/Q\le 2(1+\sqrt2)+o(1)$, improving $9\pi^2$ to $C_0=(3+2\sqrt2)\pi^2$. Paired mass $\ge1/3$, $\sin^2(h/2)\ge1/4$ and posterior branch uncertainty $E[z(1-z)]\ge J_1^{2m}/4$ give the asserted $1/24$ deficit. The amplitude projection is common to all queries; there is no multiplication by the codebook size.
* For each of the six centered real coordinates of the harmonic marks, variance is at most $v_M$, modulus at most two. The two-sided bound at threshold $v_M/(32M)$ follows from $e^x\le1+x+x^2$ on $[-1,1]$ and the moment parameter $1/(64M)$, since $1/(64\cdot32)-1/64^2=1/4096$. The total exceptional probability is at most $12e^{-A/4096}$. Normalization, ratios and a minimum-maximum fit cost factors $2,2,2$ in chord distance, giving $\delta\le8\sqrt2/(32M)$ on success. Since $8\sqrt2(1+\sqrt2)<32$, the nonzero-integer case of EQ9 is impossible there. The full searched interval matters in the inverse. Reuse of the target samples in the fit is legal because the proxy error is pointwise.

These facts prove the pass-2 window $A\to\infty,\ A=o(\ln M)$ as written: the $O(1/M)$ comparison is negligible in the lower estimate there, and $G_*$ converges to a strictly positive limit. They would not by themselves justify an exponentially small signed deficit at all larger budgets.

## 5. Additional reviewer result: the local phase term beyond the alias window

Here is a stronger check separating unresolved aliases from ordinary local angle error. Under the preceding EQ9 hypotheses, for $M,m\to\infty$ and $A\ge1$, put $\xi_M=(M!)^{-1/4}$. There are constants $c,C>0$ (depending on the fixed energies and limiting rate) such that eventually
$$
\begin{aligned}
 c\left(e^{-(C_0+o(1))A}+\frac{1}{A M^4}\right)-C\xi_M
 &\le G_*-G\\
 &\le C\left(e^{-A/4096}+\frac{1}{A M^4}+\xi_M\right).
\end{aligned}
$$
Consequently the exponential order extends to $A\to\infty,\ A=O(\ln M)$. For $A/\ln M\to\infty$ with $\ln A=o(M\ln M)$ the deficit is $\Theta(1/(A M^4))$. Neither statement gives a critical profile or an exact exponent. This is a separate analytical extension, not an inference from numerical affinity.

### 5.1 Removing the first-order alphabet comparison error

For $g=\gamma,\Gamma$ let $v_k(g)$ have the EQ9 definition at energy $g$. In one independent uniform-root Gaussian experiment write $p_M$ for the observation density relative to the circle reference, and $n_M=p_M d_{M,g}$. In the angle series the orders of $p_M$ are $0\bmod M$ and those of $n_M$ are $1\bmod M$, with coefficients $a_{|k|}(r)$ at order $k$ by averaging the root powers. At order 1 the term is $d_{\infty,g}$. Hence
$$
\begin{aligned}
 \int|p_M-1|&\le 2\sum_{\ell\ge1}\sqrt{v_{\ell M}(g)},\\
 E_M|d_{M,g}-d_{\infty,g}|
 &\le \int|p_M-1|+\sum_{\ell\ge1}\sum_{\sigma=\pm1}
                         \sqrt{v_{\ell M+\sigma}(g)} .
\end{aligned}
$$
Here one integrates against the reference in the first line, and uses $|n_M-p_M d_{\infty,g}|$ for the second; no small-denominator division occurs. By EQ9a and the consecutive ratio bound, these errors are at most $\eta_M=\exp[-\tfrac12 M\ln M+O(M)]$. Also $m^{-1/3}=O(\xi_M)$ since $m\ge M^2/v_M$. In these comparisons $\ln M!=M\ln M+O(M)$ follows by bounding the log sum by integrals.

### 5.2 A paired oracle even when the target observations help test the branch

Grant the encoder the line and a lower frequency $v$ of an equal-weight pair $\Omega=v+bh$, $b=0,1$, revealing exact frequency off pairs. Let $T$ be a root of the line, $q=d_{M,\Gamma}(\overline T Y_1)$ and $z=P(b=1\mid\text{all oracle data})$, set to zero off pairs. Define $D_j=d_{\infty,\gamma}(\overline T e^{-iv}Z_{1,j})$ with $v=\Omega$ off pairs. Conditional on branch and line the transformed symbols are independent uniform roots independent of the residual carrier root. By EQ8 the exact known-branch posterior is $\bar q d_{M,\gamma}(\overline T e^{-i(v+bh)}Z_{1,j})$. Replacing the second factor and then averaging branches gives
$$
                 \bar q(1-z+ze^{-ih})D_j
$$
with mean absolute error per coordinate at most $\eta_M$ by the tower property. This is true **even if $z$ uses the target observations**. For a fixed action codebook write
$$
 W=|q|\max_{k\le N}\left|m^{-1}\sum_j\overline a_{kj}D_j\right|,\qquad 0\le W\le1.
$$
The expected score for this codebook is at most
$$
               E W-2\sin^2(h/2)E[Wz(1-z)]+\eta_M .
$$

Uniformly over codebooks $EW\le G_*+O(\xi_M)$. Indeed, within each branch the common rotation in $D_j$ can be removed under the modulus. The pilot magnitude is independent with expectation $\mu_\Gamma+O(\eta_M)$. Replacing the independent root-mixture observation laws by circle laws one coordinate at a time costs at most $2\eta_M$ in total: subtract a constant in each integration and use oscillation at most $2/m$ in that coordinate. For circle marks, the maximum modulus is the maximum over a common phase of the maximal real score. At each fixed phase this score has expectation at most $G_*/\mu_\Gamma$ by rotational invariance. Its variance is at most $4/m$ by successively revealing the independent marks: the conditional expectation martingale has orthogonal increments bounded by $2/m$. On a grid of $\lceil m^{1/3}\rceil$ phases, the expected largest centered deviation in absolute value is at most the square root of the sum of these variances. The phase discretization costs at most $\pi/m^{1/3}$. This proves the claim without giving a phase to the decoder.

For the Pell pairs of §4, $W$ has the same distribution on and off the pairs and is independent of the branch posterior on paired histories, since only the auxiliary group distinguishes them. Thus the argument in §4 gives the exponential lower term with additive error $O(\xi_M)$.

For the **local** comparison use $h=b_0/(M\sqrt{mv_M})$ with a fixed small $b_0>0$. Pair adjacent intervals of width $h$ over the prior, leaving mass at most $h/\pi$ unpaired. Conditional on the pair and line, only the groups at $1,\sqrt2$ change law, with normalized shifts $Mh,\sqrt2Mh$. By EQ9c and multiplication of affinities their joint TV is at most $\sqrt{3C_\gamma}\,b_0$. Put $F=F_\infty(R)>0$ and choose $b_0$ so that this bound is at most $F/8$. On a pair the mixture satisfies $E|z-1/2|={\rm TV}/2$ and $E(z-1/2)^2\le{\rm TV}/4$. If $EW\ge F/2$, then
$$
 E[Wz(1-z)]\ge\big(EW-\Pr(\text{unpaired})-F/8\big)/4\ge F/16
$$
eventually. Otherwise there is already a constant gap since $G_*\to F$. Thus the deficit is at least $c h^2-O(\xi_M)$, and $h^2=b_0^2/(AM^4)$. Taking half the sum of the two lower bounds proves the combined lower estimate. Randomized strategies do not evade the comparison, since one can fix their independent tape.

### 5.3 Feasible rounded rows with second-order phase loss

Rounding one optimal row coordinatewise via a worst-case chord estimate would be too expensive. Instead construct a codebook under a real-score tilt while controlling its imaginary score. Denote the circle payload amplitude by $a=|d_{\infty,\gamma}(\sqrt\gamma+W_{\rm noise})|$ and set
$$
 L(\lambda)=E\ln I_0(\lambda a),\qquad P(\lambda)=\lambda L'(\lambda)-L(\lambda).
$$
$P$ increases strictly from zero by the positive tilted variance. It is unbounded: $L(\lambda)/\lambda\to Ea$ by the Bessel asymptotic and bounded convergence. If $P\le K$, integrating $(L/\lambda)'=P/\lambda^2$ to infinity would give $\lambda Ea-L\le K$, contradicting $t-\ln I_0(t)\to\infty$ at $t=\lambda a$, a.s. positive amplitude, by nonnegativity and truncation. Thus choose fixed $0<\lambda_-<\Lambda$, $\Lambda\ge1$, with $P(\lambda_-)<R/2$ and $P(\Lambda)>2R$.

Let $\epsilon=\max(m^{-1/3},2e^\Lambda\Lambda^{M-1}/(M-1)!)=O(\xi_M)$ and solve
$$
 P(\lambda)=R_m-(4\Lambda+3)\epsilon
$$
on this compact interval, possible eventually. Form proxy marks
$$
 V_j=e^{-i\arg Y_1}d_{\infty,\gamma}(e^{-i\widehat\Omega}Z_{1,j})
$$
with the feasible EQ9 fit, using fixed invariant fallback on null histories. Their phases need not be independent, but their amplitudes are iid with the law of $a$ by rotation invariance of the independent noises. Draw $N$ rows of iid uniform $C_M$ actions. Given the marks, for one coordinate put $X+iY=\bar a_{\rm act}V_j$ and tilt the action by $e^{\lambda X}$. For each of the three expectations of $e^{\lambda X},Xe^{\lambda X},Ye^{\lambda X}$ before normalization, replacing circle by roots costs at most $\epsilon$: truncate the exponential through degree $M-2$, since powers including either linear factor have angular order at most $M-1$ and their two Haar averages agree. The Taylor remainder bounds both tails. Each normalizer is at least one by Jensen. Thus the log normalizer differs by at most $\epsilon$ and each tilted mean differs by at most $2\epsilon$ from the circle value. The circle means are the derivative of $\ln I_0(\lambda|V_j|)$ and zero.

Except with probability $O(1/(m\epsilon^2))=O(\epsilon)$ over amplitudes, the empirical circle log normalizer and its derivative differ from $L,L'$ by at most $\epsilon$ by bounded variances. On these amplitudes the product tilt puts probability at least $1-2/(m\epsilon^2)\ge1/2$ on a row with
$$
              |\bar X-L'|\le4\epsilon,\qquad |\bar Y|\le3\epsilon,
$$
where bars here denote row averages. Undoing the tilt gives that event uniform-row probability at least
$$
 \tfrac12\exp\{-m[P(\lambda)+(4\Lambda+2)\epsilon]\}
             =\tfrac12 e^{-m(R_m-\epsilon)} .
$$
Hence failure of all rows costs at most $\exp(-e^{m\epsilon}/2)=O(\epsilon)$. Choose the first passing row, or a fixed fallback. This uses only the observed proxy marks and the known codebook. There is a deterministic codebook at least as good as the random average.

At true derotation the complex score is rotated by $\widehat\Omega-\Omega$. Its real part is at least $L'-7\epsilon-(\widehat\Omega-\Omega)^2/2$ on success by $1-\cos x\le x^2/2$ and the imaginary bound. Multiplying by the pilot magnitude $|d_{\infty,\Gamma}(Y_1)|$, taking expectations and using §5.1 for both exact oracle factors shows
$$
 G\ \ge\ \mu_\Gamma L'-O(\xi_M)-\tfrac12 E|\widehat\Omega-\Omega|^2 .
$$
The extra oracle information is used only to **evaluate** the feasible score. Conditional on the pilot, factor out its magnitude from the circle score and absorb its phase into the iid circle marks. The EQ8 Jensen bound at this very $\lambda$ then gives $G_*\le\mu_\Gamma(R_m+L)/\lambda\le\mu_\Gamma[L'+(4\Lambda+3)\epsilon/\lambda_-]$ at finite $m,N$. Finally the three normalized group estimates have individual mean squared chord error at most $4/(m v_M)$. Taking ratios and fitting costs at most $8$ times the sum of their squared errors for $\delta^2$, so $E\delta^2\le96/(m v_M)$. The inverse on the good event of §4 and the bound $2\pi$ otherwise yield
$$
 E|\widehat\Omega-\Omega|^2
         \le 24\pi^2/(A M^4)+48\pi^2 e^{-A/4096}.
$$
This proves the upper bound. All comparisons are normalized per target; none uses joint TV convergence of $m$ separate root observations to the circle law.

## 6. Independent exact replay

The companion checks both command lines, no sibling imports, active assertions:

    python -B -X utf8 repro/check_review_blind.py
    python -B -s -S -X utf8 repro/check_review_blind.py

    PASS BL1-BL3 EQ9 | 728 cylinders; 1022 active systems; 120 chambers; exact-budget tests; M=96 uniform affinity and tilted-row checks

For BL, the finite KL identity is compared as rational coefficients of $\ln(\text{prime})$, not by overlap of decimal intervals. The script solves the full three-port risk recursion at three price scales, enumerates active binary-column systems through support four, decomposes sign chambers by exact two-sided null directions, and tests joint null cells and the four-symbol witness. The attainable vertex values of the enumerated systems including endpoints are the fractions of denominator at most four together with $2/5,3/5$, **not** all fractions through five. The strict-continuation approach uses bisection with the positive series for $-\ln x$ after dyadic scaling; at $y=(1-x)/(1+x)$ the omitted tail is at most $2y^{37}/[37(1-y^2)]$. The rational endpoint grid checks barycentric identities only, not transcendence.

For the phase check use $\gamma=1,M=96$ and cut at radius $22$. Cauchy–Schwarz in EQ9's moment identity gives $v_M\ge v_{\rm lo}=[M!\sum_{j=0}^M\binom Mj/j!]^{-1}$. For $k\ge96$, the gamma representation gives $v_k\le e^{-1}(1-2/(k+1))^{-(k+1)}/k!<9/k!$ by $-\ln(1-t)\le t/(1-t)$ and $e<3$. Hence $\sum_{\ell\ge2}\ell^2v_{\ell M}\le72/(2M)!$ by bounding the factorial tail with ratio at most $1/2$. On the disk $|p_\alpha-1|\le 2(22^M/M!)\cdot97/75=\epsilon_0$ by the positive series. Beyond it the probability is at most $t=(3/8)^{441}$ and the unnormalized second moment at most $2(441+2)t$, using $|W_{\rm noise}|>21$ and its exponential squared modulus. For every nonzero shift modulo $2\pi$ the ratio $H^2/(2v_M\sin^2(u/2))$ lies between
$$
 \frac{1-t/v_{\rm lo}}{1+\epsilon_0},\qquad
 \frac{1+72/[(2M)!\,v_{\rm lo}]}{1-\epsilon_0}
           +\frac{10(441+2)t}{M^2v_{\rm lo}}.
$$
Both this ratio and $-\ln J_1/(v_M\sin^2(u/2))$ differ from one by less than $2\cdot10^{-21}$, using $x\le-\ln(1-x)\le x/(1-x)$ for the latter. For $P=41,Q=29$, $u=2\pi(29\sqrt2-41)$, this gives
$$
               27.0335399125< -2m\ln J_1/A <27.0335399126 .
$$
The script encloses $\pi/4=\arctan(1/2)+\arctan(1/3)$ by alternating series, $\sqrt2$ by integer squares and the sine by alternating powers. It also checks the Laurent-order cutoff for uniform tilted rows and sample finite constants, not the performance of an instantiated large random codebook. The finite checks do not replace the general proofs.
