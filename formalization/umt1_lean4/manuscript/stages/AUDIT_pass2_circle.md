# Pass 2: adversarial audit of the circle lift and protected inverse

**Verdict.** I could not break the displayed EQ1–EQ9 or ED0–ED3 conclusions under the model with exogenous independent queries, independence from all observable data of each EQ1 flip, and the stated restrictions on the editing architecture. I did find a literal conditioning step which can be false for correlated flips, and a marginal-uniform interpretation of the query which would destroy the blind limit. Both have short repairs below. The phase transition survives; this report gives a stronger uniform Hellinger equivalent, an exponential convergence window, and new certified finite checks. These extra results are not premises of the reviewed claims.

I read the EQ and ED proofs and author checks before reading the earlier referee reports. I also checked the EQ interfaces of GX1–GX4b and SC1–SC4, including ordered allocation. I used AR1–AR3, AR1K and the FW statements at their declared interfaces, not an independent recertification of the long archive proof. This is a local mathematical review, not an assertion about the external M01 manuscript or a physical implementation. No external file or tool-generated data entered the checks. The only new companion code is `repro/check_review_circle.py`.

## Version boundary

SHA-256 of the reviewed stage texts and of the executable sources (raw file bytes, not rendered extracts). I rechecked the updated GX notation and side-tape exclusion, SC neighborhood and protocol text, and updated SC finite comparison. The SC5–SC6 extensions appeared during this pass; my comments on them concern the stated interfaces.

| File | SHA-256 |
|---|---|
| M3_quotient.md | 6C95FB066F25B77002ABA7521088C1336D8EAB7DF88A0E54DDD16AE998583A10 |
| M2a_edits.md | 09A0D046BC22F30BAB9D8918B4E024EC39914805A8751E1A59B6A9734E6C1790 |
| M3b_physical_joint.md | D3668A8732279AB17B32B370AD46C8D8996B0B997E03DDBBD905CF6786025DD9 |
| M3c_shared.md | 2E98CD67A841421D19F3A1E556580264586061C0831FE55646F84642542CA31E |
| check_quotient.py | 95E8BC3A6BE8C03A5459B6ADD7B6C0382192B853F4131E7CD68CBD406B9C7A4D |
| check_edits.py | FF3A35FA65F1BFDB91433F0780E1C3C14EA15EB59B961A9DF9F37329DBF438D8 |
| check_physical.py | 1CB4327AC900D0DC7FB823FECDA7B2005E8DA3500B58AC6848DB2F2E2BDDA740 |
| check_shared.py | FDE279BB1DD68959AD56D9107B96F8A23501E3F1485BC787C2C3C862309BBA4F |
| umt_exact.py | D0716C3BEE0AAC686B9E7794F1012DA38A7948840D67351DF68A3EA3D854C901 |
| check_review_circle.py | E6C6464E7795DAA89658A81920F663D065C3001F00D67A57B91381B4E90931DD |

## Issues and precise repairs

1. **EQ1, lines 11, 24: narrow the conditioning, not necessarily the class.** Independence of the whole flip vector from the sign word, cell tape and algorithm coins does not impose mutual independence of flips. For $F_1=F_2$ a single exogenous flip with probability $1/8$ of minus, conditioning on *all underlying variables except* $F_1$ reveals $F_1$ via $F_2$. The claimed conditional law under that literal proof step fails. Instead put $\mathcal D=\sigma(Z,T,R,\text{other algorithm coins},\text{side},\text{row})$ and require $P(F_i=-1\mid\mathcal D)=\beta$ for each $i$. Condition only on $\mathcal D$. The requested index and action are then measurable, so the conditional error is $\beta+(1-2\beta)1_{\{\widehat Z_i\ne Z_i\}}$ at that index. This also suffices for reached histories and truncation with independent simulation coins. Mutual flip independence is unnecessary. This repairs the proof without changing the intended law. The later caveat about edits selected by revealing flips is correct.
2. **EQ8–EQ9, lines 303, 377: inherit explicitly the independent-query convention of EQ7 line 287.** Add, e.g., “The requested index is uniform on the indicated targets and jointly independent of the source, all observations and all algorithmic randomness.” If “uniform” meant only marginally, let the index maximize $\Re S_i$ with ties broken uniformly. Exchangeability gives exact uniformity but even a one-label constant action $+1$ earns $E\max_i\Re S_i$. For two $C_4$ symbols this is $3/8$ by exact enumeration, and for iid circle symbols it tends to one: every arc about one of fixed positive length is hit with probability tending to one. With $M,m\to\infty$ the same holds since the root fraction in each fixed arc is eventually bounded below. The all-circle zero and even the $A\to0$ implication would be false. This is **not** a counterexample to EQ7's stated independent cache problem. The previous iterated-limit issue is repaired by EQ9 line 375.
3. **EQ5–EQ6: keep joint independence, including tapes.** Read “no side input correlated with it” and “independent-of-frame ports” as joint independence of the entire potential nonpilot experiment (not merely each marginal) and all initial coins from the frame and future pilot noises. EQ6's pre-sampling formulation does say this. For $C_2$, $T$ and $Tg$ with $T$ independent Haar are separately uniform given $g$; together they identify it for free. Similarly one cannot treat a shared raw carrier as independent observation noise in EQ3–EQ4. No change to the displayed bounds with the stronger reading.
4. **GX4a line 185: continuous-energy versus integer count.** The fixed-$M$ threshold with bounded remainder is a boundary in the energy variable $x=P\Gamma\sin^2(\pi/M)$, before rounding. If quoting the *smallest attainable* energy on a grid of pilots, add at most $\Gamma\sin^2(\pi/M)$ at the round-up; that need not be $O_M(1)$ for varying $\Gamma$. SC3 gives the count including rounding. GX2's bound at $s_g=0$ uses the zero estimator; there is no division by zero. No defect in the fixed-parameter inversion.
5. **Verifier scope (repaired).** The earlier SC check with SHA-256 prefix 4677D4C69D07 picked the smallest upper endpoint of the intervals, then compared against endpoints of the allocation range. This was not in itself a strict comparison to all interior competitors. The updated author script and the independent check now compare all of them, cancelling identical log terms exactly when a capped length repeats. In particular the gap from $j=4$ to $5$ at $n=4,t=100$ is $2^{-96}$, smaller than the standalone log error in my first attempt; interval overlap is not equality. All 15 declared minimizers are indeed strict. This illustration is not a Gaussian MMSE computation.

## EQ1–EQ4: conditioning and conservation

The simulation is an inclusion of **upward closed** error regions. A binary reader aware of the simulated cell tape can outperform a particular physical reader for a fixed message. That is harmless in the converse; the other direction uses projection. For a canonical lift the label is computed from the signs and binary coins, so the extra marks have no conditional predictive content given the exposed signs and those coins. This is where the interruption assertion lives. The KL curvature ratio for the independent flip is
\[
 \frac{\kappa^2 q(1-q)}{\beta(1-\beta)+\kappa^2 q(1-q)} .
\]
Its maximum is $\kappa^2$ and the lower constant requires the interior interval. Simultaneous raw and latent access is not inferred from a hard quotient.

The pair and ramp products kill the constant and linear phase coefficients separately. Rotating the noises to their signal frames preserves their **joint** exogenous law; conditioned on the common nuisance the flip law is constant and factors across cells. The pair sum/difference has mean energies $2\gamma,0$ under a plus sign; integrating the exponential tail of the central channel gives $e^{-\gamma}/2$. For the longer product the strict arc monotonicity uses the sign of $\cos(x+a)-\cos(x-a)=-2\sin x\sin a$ before integration over level sets. This also proves the strict error bound when the elementary union bound exceeds one.

In EQ3 the convex chord replacement is in a moment-generating function, not an experiment ordering. For $c<1/2$, the sign of the derivative of the log gap can change only from positive to negative since $\sinh(ct)/\sinh((1-c)t)$ decreases. At infinity the gap is $\ln(2/\alpha)-(\ln2)/c$. For $c\ge1/2$ the derivative is nonnegative by $c\ge\alpha$. This verifies both branches. Reweighting while retaining the true kernel and optimizing the log-cosh conjugate proves the one-cell bound. The rare-flag construction is honest for $s\le 1/\max(dQ/dP)$ on the finite erasure experiment. In the vector argument $S_{<i}$ is independent of $(S_i,L)$ **conditional on $Y_{<i}$**, not conditional on $L$. The latter could be badly false. No differential entropy of raw observations is needed.

**An exact simultaneous stress test for EQ4 and GX3.** Use bit notation. Let $X,Y$ be fair and $I,J$ their independently corrupted hard bits with crossover $1/8$. Attach iid fair raw marks $R,T$ and use an independent fair calibration bit $Z$. The one joint label is
\[
 L=(R\oplus J,\ T\oplus I,\ Z\oplus RT),\qquad
 O_1=(I,R),\quad O_2=(J,T).
\]
Given either pair of hard signs, and hence given the latent signs, the label is uniform. Thus $I(X,Y;L)=0$. Given either raw survivor and the label one reconstructs the opposite hard bit, the opposite mark, and $Z$ exactly. Both triangular costs are $\ln2-h(1/8)>0$, while $I(O_1,O_2;L)=2\ln2$ and $H(L\mid O_1,O_2)=\ln2$ is all used by calibration. The code in this example illustrates an information inequality, not endpoint feasibility at the nominal AR rate. It demonstrates simultaneously why replacing a raw survivor by its latent sign and dropping the conditional label cost are both unsafe.

The two triangular inequalities each cost at most $cI(O;L\mid R_{\rm public})$; averaging directions and using a separate tangent at each endpoint gives $\Lambda$, not twice this factor. The simulated potential tables are independent of all clean signs before conditioning on $L$. Every requested raw cell is generated on its own sign probe, including for an adaptive tree. Appending $m-n$ uninformed positions gives clean endpoint excess at most $[ng_n+(m-n)(1/2-z)]/m$ at endpoint $z$. This is the correct direction for (EQ4a). The liminf uses just a subsequence with a fixed integer depth. In the first upper branch $\beta\le b\varepsilon/4$ gives $\beta+\lambda/2\le\varepsilon/2$, with $\lambda=\beta/b$. The XOR lottery is needed even at zero deployed excess. In the second, $n=\lfloor n'/(1-u)\rfloor$ implies $n-n'\le\lfloor un\rfloor$ and $(n-n')/n\to u$ at fixed $u>0$. The two-sign reserve covers both endpoints. The finite-length conclusion uses AR2 for all remaining lengths, not a depth guarantee for its finite minimizers.

## EQ5–EQ6: interleaving rather than a deterministic allocation

A homomorphism from the torus to a finite permutation group kills every element by taking an $N!$-th root. This rules out a deterministic equivariant free-orbit decoder on a finite label alone, not a nonequivariant finite-resolution code. Covering a Haar cube gives precisely the single-point volume bound in EQ5; a randomized equivariant kernel on invariant labels instead has uniform output.

For the likelihood cut retain the pre-sampled **nonpilot** data and initial tapes, never the future pilot noises. Conditional density ratios along the true path multiply up to the cap; an observation at the shifted coordinate contributes the squared complex mean displacement $4\lambda\sin^2(h/2)$ to conditional KL. Under the shifted laws the expected counts need not equal the counts at the corresponding unshifted frames. Averaging over the retained $(v,j)$ and then changing variables separately at each $j$ does give $C E N/d$. Success sets of the $d$ shifts are mutually disjoint and exclude base success, so the projected base probability is at most $\eta/d$. The truncation event is shifted success **without** the flag; its shifted probability averaged in the same way is exactly $\Pr(\text{success},N\le p)$. Unseen coordinates have their joint product law on each completed cylinder; discovering which coordinates went unseen does not disclose their values. These facts prove the two terms in the minimum. For $d=1$ the centered arc maximizes the posterior and crossing a bounding half-plane gives the stated Gaussian lower tail, including the antipodal binary case. Exact circle recovery has zero probability under any finite cap.

Truncating the quotient reader at $K-p-1$ can abort only on a path which would have spent at most $p$ pilots. A fair guess adds at most $1/2$ error on that event. At the selected cut $\zeta_p\le3\xi/4$, hence the new depth requirement retains a gap at least $5\xi/8$. The strict KL comparison at $1-\eta$ works because $\eta/d<\xi/2<1-\eta$. For the linear-in-$d$ comparison use $p_2$ only if nonnegative; $\sin(3r/2)\le(3/2)\sin r$ makes the remaining circle constants uniform. None of this subtracts an average pilot count from a worst-path cap.

### Exact test with unquantized Gaussian likelihood and adaptive addresses

The independent script uses $d=2$, $G=C_4$, $\lambda=9/2$ and total cap 3. Rotate the noisy samples by $\pi/4$ to give two real means $\pm 3/2$ and independent real variances $1/2$. Let $p$ be the one-axis sign error, $q=1-p$. Integrating the Gaussian series gives $0.01694<p<0.01695$. The pilot policy uses the quadrant, but the KL check also integrates the continuous data **inside** each quadrant.

The independent banks have three bits each. Store $L=X\oplus AY$ with rows of $A$ given by the supports $12,13,123$ (one-based). Its inverse has supports $123,23,13$. Thus from either side the requested bit is a known label function plus a survivor parity on two or three bits. Conditional on the label neither zero nor one read gives any advantage; the script checks all counts. Call a weight-two row light, of probability $2/3$. Probe first at the coordinate selected by $L_1$.

* On a light row and first quadrant 0 take two survivor reads, recover the bit, use the quadrant estimate and guess root zero at the unobserved coordinate.
* Otherwise if the first quadrant is 1 take one bank read and then a pilot at the other coordinate. In all other cases take the other pilot and repeat one address selected by its quadrant. Use the latest estimate at each coordinate, and guess a fixed bit on these branches.

The Haar pilot-count masses are $1/6,1/4,7/12$ for $1,2,3$. Success is $q^2/24+(5/6)q^4>4/5$, and $D_{\rm joint}=5/12$. At truncation $p_{\rm cut}=1$,
\[
 D_{3-1-1}=1/2=D_{\rm joint}+\tfrac12\Pr(N\le1).
\]
So the factor $1/2$ before replacing the probability by its bound really is needed for this comparison. This policy need not itself be equivariant: the converse covers all policies.

For a coordinate shifted by one quadrant exactly one real mean changes sign. Write $a=3/2$ and $b=e^{-a^2}/(2\sqrt\pi)$. Orient the changed real axis so the shifted mean is $a$. The full log density ratio for the real value $x$ is $4ax$. Conditional on a hit or miss of the corresponding sign bit the means of $x$ are $a+b/q$ and $a-b/p$ by integrating the normal density. If $H,B$ count hits and misses on this changed axis, the expected continuous log ratio on the path conditional on its quadrants is
\[
 9(H+B)+4ab(H/q-B/p).
\]
For the quadrant-only data it is $(H-B)\ln(q/p)$. The path weights are polynomials of degree at most six in $p$. The identities $E[pH-qB]=0$, $E(H-B)=(q-p)E(H+B)$, the path-law normalizations, truncated counts and averaged shifted success probabilities are therefore polynomial identities of degree at most seven. The program checks eight distinct rational points, not merely an approximation at the true $p$. Its 4,096 tests cover four cutoffs, both first addresses, both row types, all 16 frames and two shifts. The actual stopped KL equals $9 E N_j$; the quadrant-only per-sample divergence is strictly below 4. This catches the error of substituting the quadrants' KL for the continuous measurement cost. In a separate low-SNR case $C_4,d=3,\lambda=1/64,\eta=.001,\xi=.04$ the script verifies $5<96D(.02\Vert1/3000)<6$, so $p_1=5,p_2=0$ and $\zeta_5<.021$ even with no unseen-coordinate advantage.

## EQ7–EQ9: the phase transition

**Harmonics.** Use the conjugate numerator so the payload orders are $h1_{\{i=j\}}+H(G_i)$. Eliminating the first pilot gives exactly $h x_j+\mathcal L$. Absolute summability at fixed positive radii permits coefficient extraction; two integer tuples with the same CFO argument do not cancel because their angle monomials differ. A continuous characteristic function would also vanish on the closure of a zero coset, but passing to a closure is unnecessary. The example with a bridged target, the second-harmonic-only example and the finite carrier example all pass. The coherent null for a known slot is conditional on the actual shift; it is not a statement of independence after averaging it out.

**Rate.** In the axis oracle the pilot root $H$ and transformed payload symbols $HS_j$ are product-uniform conditional on the line. The mark multipliers in the converse may be sampled independently *per column*, not per codebook row. This is enough for Jensen because the sum of exponentials is linear before the logarithm. In the achievability argument the iid random codebook law is the same for every $q$, so integrating a conditional lower limit does not give the decoder pilot side information. At a finite crossing, approach from below to retain strict tilted-rate slack; without a crossing the derivative limit is the Cesàro limit of the derivative. Zero-rate and zero-score cases are separate. In the no-CFO uniform comparison one controls the mean per-coordinate mark discrepancy, not joint total variation between whole experiments. The proxy product is measurable without the oracle. Taking conditional expectations contracts the discrepancy. The costs for rounding the private phase and the action are respectively $2\gamma\pi/M$ and $\pi/M$.

**Harmonic power.** In the gamma representation the prefactor is $e^{-\gamma}\gamma^k/k!$, not its square. The two $B_k$ contribute $e^{2\gamma}$ in probability. Taylor expansion of the centered gamma transform gives
\[
 e^{\sqrt{\gamma k}}(1+\sqrt{\gamma/k})^{-(k+1)}
     \longrightarrow e^{\gamma/2}.
\]
The square root in the Bessel denominator produces precisely this centered tilt, rather than a deterministic replacement $X=k$. The sixth-moment estimates in EQ9 give a uniform $L^2$ bound by Hölder and justify replacing the difference in mean. The resulting net factor is $e^{3\gamma/2}$. The root-density derivative bound uses a Fourier calculation only on the central radii and a Gaussian mixture log derivative elsewhere. Its tail is exponentially small in $M^2$ and hence negligible relative to $v_M$. The detailed independent comparison below checks the factor of two and the dependence on the shift.

**Blindness.** Fixing a rule while shifting $\Omega$ by $h=2\pi Q/M$ requires rotating the time-1 symbols by $e^{-ih}$, not its inverse. Integrate the target itself jointly with the unchanged pilot and time-1 observations; condition only on the carrier to compare the two marginalized auxiliary laws. This yields the one-step discrepancy $O(\sqrt{mv_M}/Q)$ uniformly even for an uncompressed rule. The geometric sum of the unit phase weights over full intervals has modulus at most $\pi/2$ for small $h$ since the discarded angular length is $<h$. The accumulated comparison error is $O(\sqrt A M^2/Q^2)$. Choosing a Pell denominator within a factor 3 below $M\max(M^{-1},A^{1/6})$ handles even the sub-unit scale. The resulting bound is on the modulus **after** CFO averaging. There is no blind posterior claim at any finite alphabet in this experiment.

**Positive witness.** With the appropriate conjugate sign, the Pell pair gives $p+\sqrt2q=(1+\sqrt2)^{-j}$ and $M(p+\sqrt2q)\in[1/(1+\sqrt2),1]$. Its three assigned powers sum to zero. For $A\ge a_0>0$, $m\ge a_0M^2$, so the disjoint halves and all batch floors are valid for large $M$. The product second moment is bounded by $\exp(4\sum r_t^2/(m v_M))$. Independent unused targets and pilot then give the positive sinc correlation with finite second moment, hence a lower bound on $E|u_j|$ by conditional Cauchy–Schwarz. Four rounded directions have maximal half-gap at most $3\pi/8$ for $M\ge8$. At rate $R>0$ a positive fraction of targets fits the cache. No complex-valued auxiliary record is transmitted.

**Inverse and paired oracle.** The inverse uses the nonzero-integer obstruction $|2k^2-l^2|\ge1$ on the full $[-\pi,\pi]$ domain, not a local slope at zero. The same targets may be used in fitting the CFO and choosing a row because mark comparison is pointwise. In the paired experiment $He^{ib'h}S_j$ are conditionally product-uniform independently of $H,b'$. This leaves only the $\sqrt2$ group for classifying the hidden branch. The multiplier $1-z+ze^{-ih}$ is shared by every target, and its random phase drops out for circle marks even for a fixed codebook. The expected pilot magnitude factors by independence. Paired mass at least $1/3$, $\sin^2(h/2)\ge1/4$, and $E[z(1-z)]\ge J^2/4$ imply an overall amplitude deficit at least $J^2/24$, for the product affinity $J$. This proves strict separation at bounded budget. Each “only if” follows by taking a violating subsequence; monotonicity of optimal gain in $A$ along different alphabets was never assumed.

### Independent strengthening: uniform affinity and an exponential window

This is additional mathematics in the EQ9 model, not a universal formula. Write $H^2$ with the unhalved convention in EQ9, and $J_1$ for the one-observation affinity. At fixed $\gamma>0$ I obtain, **uniformly in $\alpha,u$** as $M\to\infty$,
\[
 H^2(p_{\alpha+u},p_\alpha)=(2+o(1))v_M\sin^2(u/2),\qquad
 J_1^m=\exp\{-(1+o(1))m v_M\sin^2(u/2)\}.
\]
At multiples of $2\pi$ both identities are read exactly, not as a ratio. The second error is relative in the exponent and does not assert additive convergence of the exponent when $m$ is large.

**Proof.** In the central region $r\le M/(12\sqrt\gamma)$ used in EQ9, both densities relative to the fixed reference equal $1+O(4^{-M})$ uniformly. Thus the denominator $(\sqrt p+\sqrt{p'})^2$ in the squared-root difference identity is $4(1+O(4^{-M}))$. Angle orthogonality gives the exact angular average
\[
 E_\theta (p'-p)^2=8\sum_{l\ge1}a_{lM}(r)^2\sin^2(lu/2).
\]
The $l=1$ term integrates over this region to $8(v_M-o(v_M))\sin^2(u/2)$ by the radial tail bound. The rest is $o(v_M)\sin^2(u/2)$ since $|\sin(lu/2)|\le l|\sin(u/2)|$ and $\sum_{l\ge2}l^2v_{lM}=o(v_M)$ by the consecutive ratio in EQ9a. On the discarded radii reduce $u$ to $[-\pi,\pi]$. The same mixture derivative calculation bounds their contribution by
\[
 \pi^2\gamma M^{-2}\,E[R_\gamma^2 1_{\{R_\gamma>M/(12\sqrt\gamma)\}}]\sin^2(u/2)
 =o(v_M)\sin^2(u/2),
\]
since $u^2\le\pi^2\sin^2(u/2)$ there. This proves the first equivalent. Substitute $J_1=1-H^2/2$ and expand its logarithm for the second. As a separate check, for *every* $M$ testing the mean difference of the mark $B$ against $\sqrt{p'}-\sqrt p$ by Cauchy–Schwarz gives $v_M\sin^2(u/2)\le H^2$, since $\int |B|^2(\sqrt{p'}+\sqrt p)^2\le4v_M$.

**Consequences for the gain.** Under EQ9's positive-rate hypothesis, if $A\to\infty$ but $A=o(\ln M)$, then
\[
       G^0_{\infty,m,N}-G_{M,m,N}=\exp(-\Theta(A)).
\]
The comparator is the **same finite $m,N$ no-CFO circle gain**, not its limiting value. Here is a proof with constants.

For the paired oracle take the largest Pell $Q\le M/2$ with numerator $P$. Then $Q\ge M/6$, and $|P-\sqrt2 Q|=1/(P+\sqrt2 Q)$ implies
$M|P-\sqrt2 Q|\le 6/(2\sqrt2)+o(1)$.
At shift $u=2\pi(\sqrt2 Q-P)$ the squared product affinity is at least $\exp[-(9\pi^2+o(1))A]$. The preceding $1/24$ deficit comparison yields
\[
 G^0_{\infty,m,N}-G_{M,m,N}
 \ \ge\ G^0_{\infty,m,N}\exp[-(9\pi^2+o(1))A]/24-O(1/M).
\]
This lower bound also verifies the strict gap for each bounded range of $A$.

For the other direction, condition on the carrier and frequency. Each centered real or imaginary part $X$ of $B$ has $|X|\le2$, $EX^2\le v_M$. For $|t|\le1/2$, $E e^{tX}\le\exp(t^2v_M)$ by $e^x\le1+x+x^2$ on $[-1,1]$ (sum the absolute remainder from the quadratic term). For each of the six means use the two signs of $t=1/(64M)$ to bound deviations exceeding $v_M/(32M)$. By independence within each group and a union bound, all six pass except with probability at most $12e^{-A/4096}$. On the good event normalization, taking ratios, and least-maximum-error fitting give maximum fitted chord discrepancy $\delta\le8\sqrt2/(32M)$. As $8\sqrt2(1+\sqrt2)<32$, this excludes the nonzero-nearest-integer case in EQ9's inverse. Thus $|\widehat\Omega-\Omega|\le\pi\delta/(2M)$ there. The unconditional bound $E\delta=O((mv_M)^{-1/2})$ still holds by the mean-square estimate. On the exceptional set use $2\pi$ instead. The proxy and codebook comparison now gives
\[
 G^0_{\infty,m,N}-G_{M,m,N}
 \ \le\ O(1/M)+O(1/(M\sqrt{m v_M}))+O(e^{-A/4096}).
\]
In the stated window the polynomial remainders are negligible, and the comparator tends to the strictly positive $F_\infty(R)$. This proves the claim. It gives neither a limiting profile at $A\asymp1$ nor an equivalent for a signed difference when $A$ is too large for the $O(1/M)$ comparison to resolve it.

## New finite circle certificates

The independent checks use stdlib integers and fractions only. They do **not** compute with the author's interval library, previous replay files, special functions, or simulated samples. Earlier numerical ranges appear only as final comparison assertions, not inputs to the enclosures. The following explains the error controls needed to interpret the output.

### One Taylor model for EQ9 powers and GX2 frame loss

For $s>0$, $b_j(u)=\sum_{l\ge0}u^l/[l!(l+j)!]$, put
\[
 f_{k,s}(x)=e^{-s-x}(s x)^k b_k(sx)^2/b_0(sx).
\]
Integrating over $x\ge0$ gives $v_k(s)$, and $1-v_1(32)$ is the circle frame MMSE at effective pilot SNR 32. The checks use $s=1$, $k=4,8,16$ and $s=32$, $k=1$. Beyond $x=144$ the integral is bounded by the tail of $|\sqrt{s}+W|$, at most $(3/8)^{121}$ and $(3/8)^{40}$ respectively, by $e>8/3$.

Use panels $x=c+h t=(n+b t)/(8s)$, $-1\le t\le1$. Choose dyadic $b$ so $H=4h$ satisfies $H\min(s,\sqrt{s/c})\le1/2$. This follows from $b=1$ or $n\ge8b^2$; exact coverage is checked as the subintervals are produced. For $B(x)=b_0(sx)$,
\[
  B'(x)/B(x)=s b_1(sx)/b_0(sx)\le\min(s,\sqrt{s/x})
\]
by the series and $I_1/I_0\le1$. Hence $B(c+H)/B(c)\le e^{1/2}<5/3$ (for the last strict inequality sum the exponential series through degree two and bound the tail by a geometric series). To bound the sum of absolute Taylor coefficients weighted by $4^i$, expand $1/B(c+h t)$ using the geometric series in $[B(c+h t)-B(c)]/B(c)$. The absolute coefficient sum for this argument is at most $2/3$. Other than the exponential $e^{-ht}$, all remaining numerator factors have nonnegative coefficients. Using $(s x)^k b_k(sx)^2\le B(x)^2$ and $e^{-s-c}B(c)\le1$, the weighted absolute sum for the whole integrand is at most
\[
 e^{-s-c+H}\frac{B(c+H)^2}{2B(c)-B(c+H)}
 \le(25/3)\,3^{\lceil H\rceil}.
\]
Thus discarding degrees $>D$ costs at most $2h(25/3)3^{\lceil H\rceil}4^{-(D+1)}$ per panel, including its width. This bound uses a convergent majorant for the reciprocal, not a heuristic derivative estimate.

For implementation set $q=8s$. Use $b_j'=b_{j+1}$, first evaluating the two largest needed orders at $n/8$ by positive series with subsequent ratios at most $1/2$; then recurse down using $b_j=(j+1)b_{j+1}+(n/8)b_{j+2}$. The coefficient for order $k$, degree $i$ is $b_{k+i}(n/8)(b/8)^i/i!$. The coefficients of the square divided by $b_0$ are enclosed by signed triangular division with strictly positive constant denominator. For the remaining polynomial-times-exponential factor write
\[
 T_i=q^{k+i}i!\,[t^i]\,x^k e^{-ht},\qquad
 T_0=n^k,\quad T_{-1}=0.
\]
Differentiating gives $n T_{i+1}=b[((k-i)q-n)T_i-b q i T_{i-1}]$. The integers are exact by direct binomial expansion. The program verifies the exact divisions in this recurrence, uses a common denominator containing the least common multiple of $1,\ldots,D+1$, integrates even powers via $2/(i+1)$, and encloses $e^{-s-c}$ by outward powering of alternating bounds for $e^{-1/q}$. All signed grid divisions are directed. The two runs use $(D,\text{decimal grid digits})=(74,226),(38,176)$.

The following are strict bounds: if the middle column is $B$, then $B<10^{38}v_k(1)<B+1$. The last column, for these fixed energies, is the **first integer $m$ with $m v_k/k^2\ge1$**, not an operational gain threshold.

| $k$ | $B$ | first such $m$ |
|---:|---:|---:|
| 4 | 617520252837844074326974543670794724 | 2592 |
| 8 | 102112152180636859183272319341373 | 62676184 |
| 16 | 27024553679337374560624 | 947286689865795270 |

The independent GX comparison is
\[
     0.015752203963310<\Delta_g(32)<0.015752203963311.
\]
The power and frame enclosures are strictly inside their corresponding author and earlier referee enclosures.

### A uniform finite Hellinger certificate, not a shift grid

For $\gamma=1,M=16$, use radius 8 as the split in the uniform comparison above. On the 128 intervals of width $1/16$ through radius 8, bound $a_{16}$ by upper-end numerator and lower-end denominator in the positive series, to term 32 and one final term as upper tail. For higher harmonics $\sum_{k\ge32}8^k/k!\le2\cdot8^{32}/32!$. Therefore $|p_\alpha-1|\le\epsilon=1/800$ on the entire central disk for **all** $\alpha$. For $k\ge32$ the gamma representation, $B_k(X)\le\exp[X/(k+1)]$ and $I_0\ge1$ give
\[
 v_k\le e^{-1}(1-2/(k+1))^{-(k+1)}/k!
 \le e^{-1+2(k+1)/(k-1)}/k! <9/k!.
\]
Hence $\sum_{l\ge2}l^2v_{16l}\le18\cdot32^2/32!=L$. With $t=(3/8)^{49}$ the radial tail probability is at most $t$ and $E[R_1^2 1_{\{R_1>8\}}]\le102t$ since $|W|^2$ is exponential, $R_1^2\le2(1+|W|^2)$, and the tail implies $|W|>7$. For $\sin(u/2)\ne0$, the script certifies
\[
 .998<\frac{1-t/v_{16}}{1+\epsilon}
 \le\frac{H^2}{2v_{16}\sin^2(u/2)}
 \le\frac{1+L/v_{16}}{1-\epsilon}
      +\frac{10\cdot102t}{2\cdot16^2v_{16}}
 <1.002.
\]
Zero shifts have zero distance. For $P=7,Q=5$, the shift $u=2\pi(5\sqrt2-7)$ is the actual paired-branch normalized shift. With $m_*=947286689865795270$, outward powering gives
\[
 3\cdot10^{-6}<J_1^{m_*}<4\cdot10^{-6},
 \qquad .52<J_1^{\lfloor m_*/20\rfloor}<.55.
\]
Here $\pi=16\arctan(1/5)-4\arctan(1/239)$ by tangent addition, bounded by alternating rational series. The square root is bracketed by integer square roots and the sine by alternating powers on $[0,1]$. These inequalities concern affinity of two frequency branches, not success probabilities or the full cache gain.

## ED0–ED3: protected edit geometry

**ED0 and ED1.** The sign word itself determines the directions needed by the revised head, so there is no independent innovation cost. The original answers and all other revised scores remain frozen; the example is not an update to an output simultaneously required to remain identical. Zero conditional entropy of the word given label and independent seed requires at least $2^n$ labels. The extra observed invariant bit in the revised ED0 really splits one supported label per tape; a public coin alone would not. This defeats a universal positive redundancy threshold, not a claim about a fixed restricted architecture with a genuinely new hidden innovation.

For a homogeneous exact protection the kernel parameterization and orthogonality give the stated minimum norm. The support of the image of its budget ball in a unit direction $s$ is $\rho\|K_e^\top s\|$, including value zero if $s$ is a missing direction. The rank formula is a test for full **target** rank, not injectivity on the kernel. With a true protected chart at zero, the derivative of the reduced map is identity, so the contraction construction yields the claimed local right inverse. Conversely bounded amplification along each ray yields a kernel solution by a convergent scaled subsequence. The infimum need not hold on any positive neighborhood: take $C(u)=u_3-u_1^2$, $T(u)=(2u_1,u_2+u_2^2+u_3)$. Then $\sigma=1$, yet the local inverse of $(0,y+y^2)$ for small negative $y$ has amplification $1/(1+y)>1$ tending to one. Merely replacing the exact protected chart by its linearization would be unsafe.

**ED2.** I tried to produce a corner of $d(r)$ at a minimizer $r>0$ that would prevent choosing one adverse model for every edit. In full row rank the common-multiplier argument rules this out: contact differences lie in the nullspace of $D_0^2+\lambda I$, so *every* contact obeys the same equation. Then $\|D_0 z\|=|\lambda|r/\delta$ for each maximizing unit normal inside the ellipsoid. Outside, projection is unique; the boundary has one outward normal. At $r=0,b=0$ choose the smallest support direction for the right derivative. Appending $\epsilon I$ in the singular case is used only to compare two scalar extrema; it would not be sound to infer uniform compactness of a family of adverse functions in varying dimensions, and the proof does not do that. The projected fixed-point argument uses $J^\dagger$ only on its image, hence maps into the required ball even when the kernel is nontrivial. The finite-dimensional fixed-point proof supplies the needed topological step. For $\rho=0$ use the stated singleton convention.

In particular the input-dependent error-ball interpolants for $v_-,v_+$ need not be a **single** adverse function for $v_*$. The latter uses the common normal found above. For a uniform tolerance $\tau$, the constraint $g(r)\le\tau$ is necessary before reserving a residual ball of radius $\tau-g(r)$; hence robust delivery uses $h_{r_\tau}$ whereas retuning uses $h_\rho$. There is no interchange of the model and edit choices.

### Two independent hard tests of the saddle

Take $J=\operatorname{diag}(2,1,1,1)$, $b=(12/13,0,0,0)$, $\rho=1$, $\eta=9/11,L=4/11$. Write $\delta=11/13$. Exactly
\[
 \|Ju-b\|^2-\delta^2=\|u\|^2-1+3(u_1-8/13)^2.
\]
The internal center $b$ has an entire sphere of nearest boundary contacts with $u_1=8/13$. For $v=(8,10,2,1)/13$ and every signed permutation of the last three coordinates put $z=(Jv-b)/\delta$. The 48 checked normals satisfy $J^\top z=(13/11)v$ and $\|z\|=1$. The admissible model
\[
 F(u)=Ju-z\{\eta v^\top u+L\|u\|^2/2\}
\]
satisfies $z^\top(b-F(u))=2/13+(2/11)\|u-v\|^2$, with residual vector $(2/13)z$ at $v$. This single function is the required lower witness. The fixed-point upper bound at $r=1$ equals $g(1)-\delta=2/13$. Possibility uses the unperturbed map. For robust delivery use $\|Ju-b\|\ge12/13-2\|u\|$ until radius $6/13$, where $g'<2$; above it use monotonicity of $g$. The vector $(6/13,0,0,0)$ attains equality. Thus
\[
 v_-=0 < v_*=2/13 < v_+=774/1859 .
\]

For a rank-deficient example let $J(u_1,u_2)=(u_1,0)$, $b=(1,4/5)$, $\rho=2,\eta=1/5,L=1$. The possibility witness $Ju+(0,(2/5)\|u\|^2)$ hits at $(1,1)$. Let $z=(3/5,4/5)$, $w=(2/5,0)$. The adverse function $Ju-z(u_1/5+\|u\|^2/2)$ has projected shortfall $29/25+\|u-w\|^2/2$. The robust action $w$ costs exactly $29/25$ including its uncertainty. Thus $v_-=0<v_*=v_+=29/25$. The two examples exercise different branches; neither replaces the sphere proof.

**ED3.** Even at $\zeta=0$ the zero protected fiber is nonempty and a separator above its optimum has positive score coefficient by comparison with the best point there. For scalar leaves with radii $(1,1,1/2)$, protection $(u_1+u_3,u_2+u_3)$ and score $3u_1+4u_2$, the dual choice $(3,4)$ gives $7/2+5\zeta$. It is attained by $(1/2+3\zeta/5,1/2+4\zeta/5,-1/2)$ throughout $0\le\zeta\le5/8$.

ED3a uses a per-leaf norm and one frozen transcript. With probability vector $(1/4,3/4)$ and posterior means $(-1/3,1)$, an unrestricted scalar unit interval per leaf gives radius $5/6$. A single Euclidean unit budget across the table gives $\sqrt{82}/12$, while preserving the mean gives $1/3$ by the fractional median rule. The bit gain is $1/12$. These quantities must not be identified. In ED3b the cap-active case multiplies the larger tangent slope by a nonpositive difference, so the inequality has the printed direction. For a resolved prior bypass the infinite derivative and use $r_w=0$. The chord construction mixes conditional experiments at a common fraction; the upper-gain construction implements the clipped folded errors context by context. Observing the independent mixing coin makes the intervening information and gain averages linear. The fixed resolved sign in the pooling counterexample correctly closes the earlier ambiguity.

## GX and SC interfaces; replay

The updated GX proof correctly conditions on the actual full pre-pilot record. Giving the full *remaining* pilot allocation is a comparison for a resource cap, not a free extension in a paid-pilot objective. Disk clipping preserves equivariance, including at zero posterior mean. The primary sensor cut charges $H(M\mid O,R)$ before contracting $I(O;M\mid R)$; the alternate depth cut may expose the simulated tables for the primary comparison but still prices the original calibration transcript. The two excess charges combine by a maximum, hence by a sum only up to constants. In GX2 the classification lower bound uses half-chord $v$ and Gaussian argument $\sqrt{2s_g}\,v$, consistent with the component variance $1/2$. In the continuous case nearest-angle risk minus posterior risk is $E(1-V)^2=O(s_g^{-2})$, so the leading constant $1/2$ survives. GX4b correctly uses convexity of the **derivative** on the long branch rather than extrapolating $1-2\chi>0$.

For SC the quantile is taken on completed panels and the primary truncation is on all paths. If the small-excess premise applies, $\Pr(A^c)<\gamma$ and maximality gives $\Pr(A,N>j)<\gamma/2$, including the endpoint. The additional error is at most $3\gamma/4$ and the reference must be valid at $\gamma/4$; the updated SC1 says so. The *same* $j$ forces a pilot charge on a set of mass at least $\gamma/2$ with $b_f\ge5/19$. This is a different argument and ordering from EQ6. SC4's lower estimate also requires positive stop mass, at least $2w/3$, and the support slack on stops. A disk penalty alone could disappear by moving the stop bias. Combining the two squares via $(z-\lambda)_+\le |z-m|+(m-\lambda)_+$ yields the claimed order. Rounding up the stop fraction and the stop bias is harmless because clipped Bayes loss is nonincreasing in the posterior magnitude. The achievability presumes the per-record disk is implementable; a shared smaller parameter space need not inherit it.

**Later SC5 and SC6 interfaces.** The new SC5 mass identity follows by expanding $g'$ into the stop quadratic difference, the read increment, and the change of mass. The linear deviation in the stopped bias is $2z[a'-(z-t)(v-w)]$, which fixes the sign of $v-w$. The read bonus at small radii is nonnegative, not identically zero; the low posterior magnitude $(\beta-b)/(1-\beta b)$ contributes exactly the positive-part correction with probability $(1-\beta b)/2$. The supporting-line proof charges this term rather than discarding it. No exact known-frame endpoint in SC5 is transferred unchanged to finite noisy pilots.

For SC6 the common support denominator really is $[(11/15)^2+1-9/25]\beta^2=(53/45)\beta^2$. The elementary bounds in that section imply $1/20<\chi<1/10$ and $\alpha>\beta$. Since $J\le\beta^2$ in the small-excess branch, the inequality $2vJ\ge w^2(z-t)^2$ supplies **constant** positive stop mass even when the old linear argument degenerates. Thus the radius square remains charged. On every completed panel the sign magnitude is at least $2\beta/5$; consequently the quantile forces a pilot charge on the scale $\delta\Delta$, not $\Delta$ unweighted. The upper split compensates for the clipped loss using
\[
 \frac{z^2/64+(z-\beta)^2}{z^2-\beta^2}=5/28.
\]
The no-panel alternative grants zero capacity and needs its own frame accuracy; with $\Delta\le1/8$ it gives $(13/9)\beta^2>u$. Uniform rounding is credible here because the stop fraction is bounded below and its nominal shell fraction stays uniformly near the interior, *not* near zero. Finally $x_t=2t+O(\beta^3)$ yields $(z-2t)^2/\beta^2=4/225$. This supports the new scale on the stated ordered, small-sensor-error, realizable-disk upper branch; no new claim for freely interleaved panel observations follows.

The author's four scripts ran successfully with active assertions, exit status zero and empty stderr under Python 3.12.7 with the flags below. The new script has no imports from them and refuses optimization. It also passed in isolated-site mode. Author power bins and Poisson-mixture survival upper/lower signs are consistent; their overlap tests are consistency tests, not proofs of equalities. Prior EQ pass fixes to sustained cells and distinct witness/alias denominator names are present.

```text
python -B -s -S -X utf8 repro/check_quotient.py
python -B -s -S -X utf8 repro/check_edits.py
python -B -s -S -X utf8 repro/check_physical.py
python -B -s -S -X utf8 repro/check_shared.py
python -B -s -S -X utf8 repro/check_review_circle.py
python -B -X utf8 repro/check_review_circle.py
```

Both invocations of the independent script returned:

```text
PASS ED EQ GX SC | protected saddle, raw conditioning, uniform Gaussian affinity; A>=1 cutoffs [2592, 62676184, 947286689865795270] | stopped Gaussian checks 4096
```

This is an assertion-enabled numerical and algebraic cross-check, not a mechanized proof of arbitrary stopping trees, a certification of an empirical receiver, or a closed-form critical profile.
