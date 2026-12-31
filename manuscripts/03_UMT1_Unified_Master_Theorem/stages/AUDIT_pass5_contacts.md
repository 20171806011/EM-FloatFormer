# Pass 5 · Independent review of GE8, GE9, QC4a and QC5

**Disposition: accept the four results in the stated experiments.** No blocking mathematical error found. In particular GE9 handles *both* mean constraints, and QC5 is a maximal **ratio of excess rates**, not a universal penalty in total bits. The compactness in GE9 cannot be omitted, even if the endpoint itself is deleted. Verification uses the staged text (not unfinished upstream work).

| Snapshot | SHA-256 |
|---|---|
| `stages/M2e_faces.md` | `E70C0B39313CC5A8E07DBE0021C8CC68DC748B18FE750EFD92D9FC1244FF5DE7` |
| `stages/M3e_tangent.md` | `F63FB7C462960157616FB55DFED4E77ABA031EC7E6DCC80A3D5351AD3640AD76` |
| `stages/M3d_interleaved.md` | `1AEA22927831E15FAC084E7E14089C62C70062C0A3371E89BAAB88DD8BFB331C` |
| `stages/M3c_shared.md` | `1CA7C2EEFBF31723BCAB95E1B760EFA16EDA3699FB60466E15D20BD8696964F9` |
| `stages/M3b_physical_joint.md` | `F4D720D44887BFF85BE4DB8C97A0B64FD627997FD6EF0BD34FB7B801B44E7F0F` |
| Independent `repro/check_referee_contacts.py` | `159147C6543304C93E98421CC8318DFBA3F9F0AF9442A4AB8DB7FB23E795D75B` |

## 1. One-sided response and moving multiplier

I recomputed GE8 by using the probability $v$ of the positive command. On a two-command solution with signed posterior means $p,-q$, mean zero gives $vp=(1-v)q$. In the upper active branch the old constraint forces $vp=r/2$; substituting the edited gain gives $p=\lambda^2/(2\lambda-r)$, which is admissible inside the high-radius branch. In the old-slack branch one has $v=B/(2\lambda p-\lambda^2)$ instead. Thus $q=Bp/(2\lambda p-\lambda^2-B)$ with a strictly negative derivative over the displayed interval. These calculations identify *candidates*, not a two-atom assumption for the converse.

For $P=\operatorname{atanh}p$ and $Q=\operatorname{atanh}q$ the derivative of $\ln\cosh$ is increasing. Hence $2(\ln\cosh P-\ln\cosh Q)/(P+Q)$ increases strictly in $P$ and decreases strictly in $Q$ at $P>Q>0$. It vanishes on the diagonal and tends to $2$ at fixed finite $Q$ as $P$ tends to infinity. In the upper branch $p$ decreases strictly with $\lambda<r$, $q$ increases strictly, and the transition occurs strictly *before* $p=1$ as the radius falls. In the lower branch the root is unique, and below $p_0$ whenever the latter is in range. This is the direction needed for old reliability to improve. At $\lambda_0$ the elementary bound $B\le h_\lambda(1)E|m|/2$ forces full revelation. At $\lambda_c$ the old price is zero but the old inequality still holds with equality.

The signed Lagrangian can be nonconvex at zero. Its derivative above $\lambda$ is strictly increasing with zero at $p$, hence negative at $\lambda$. Below $\lambda$ the derivative is convex since the second derivative of the Lagrangian is increasing. With negative value at the right endpoint, it cannot switch from negative to positive on this last interval. Thus only $0$ can compete on the positive half against $p$. The values are respectively zero and $-J(q)<0$. The negative half has a unique minimum at $-q$ with the same value. Complementarity proves the global bound on **all** posterior mixtures, including arbitrary mass at zero. For $\lambda\ge r$, the old Bayes optimum itself is feasible.

For $r=3/5$ I obtain
$$
 0.40717269402559 < \lambda_c < 0.40717269402560 .
$$
The independent program checks 1,799 grid points on seven support problems (including $\chi>1/2$), and enumerates all 4,140 partitions of the eight equiprobable three-letter words. For deterministic labels, no tape and no side observations, the resulting **exact** minimum counts at the old task and the radii
$$
 1/5,\ 201/1000,\ 1/4,\ 1/3,\ 2/5,\ 9/20,\ 1/2,\ 7/12,\ 3/5,\ 1
$$
are respectively $4$ and $(8,8,6,4,4,4,4,4,4,4)$. Each cell uses its own optimal vote and edit, not idealized contact probabilities. This is a useful example where a positive asymptotic increment does not force a larger integer count at every length.

## 2. Checking the half-logarithm

**Converse.** Conditional on a public tape independent of the source, each label specifies vote and response vectors. Even if their selection is stochastic, deterministic optimal values conditional on the record weakly improve both criteria, since they do not compete. The fresh uniform word used to count the score tail of one fixed vector must not be conditioned on selection of that vector. With
$$
 t_i=\alpha a_i+2\chi b_i-\nu,\qquad S=\sum_i(t_i X_i-\chi b_i^2),
$$
the pointwise support inequality gives $\ln E e^S\le nJ(q)$ and $\mu-R=J(q)$ for $\mu=\alpha r+\chi B$. Either at least half of the $|t_i|$ are bounded below, or the lost log-moment is uniformly linear in $n$. In the former case the product tilt still gives probabilities bounded away from zero and one uniformly on the compact radius set. Randomly thinning out fair independent signs leaves linearly many except on probability $O(1/n)$. Conditional on the rest, every interval of length $c$ gives an antichain because inclusion of a new plus changes the score by at least $2c$. The maximal equal-size layer has probability $O(n^{-1/2})$ by the product bound in GE9. Summing the geometrically decreasing factors on undoing the tilt proves the uniform tail. For $b=n\mu-1$ the inequality $E\max_j S_j\le b+\int_b^\infty\Pr(\max_j S_j>x)\,dx$ yields the claimed lower count. No independence of score vectors or cap on tape entropy is needed.

**Construction.** With $a=v(1+p)$ and $b=v(1-p)$, the command-channel likelihood increments for mismatched commands are $\ln(1-q)$ and $\ln(1+q)$; the two differences on selecting the positive command are exactly the stated $c_+,c_-$. Thus the type correction to $e_0$ has the minus sign in GE9. Each favorable strip has order $\sqrt n$ disjoint count pairs. The factor $n^{-1}$ in the forward probability of a pair comes from *two* independent binomials, leaving $n^{-1/2}$ for the strip. The fixed constant in the quadratic exponential can be chosen before $A$: all terms containing $A$ in each deviation are already bounded by a constant times $l$. Hence $l^2/n=O_A(n^{-1/3})$ suffices after $A$ is fixed. The argument takes expectations of the first successful level using individual failure probabilities, not an unjustified independent sampling of levels. Balancing $d-d_0$ by sign works because every successful word has both choices with absolute difference at most $\sqrt n/4$ and **every word has the same mass**. The other residual then has mean $O(1)$ by the bounded likelihood strip. Exact storage on $O(1)$ independent positions covers both total deficits. The extra benefit is uniformly positive exactly because the compact set stays above $\lambda_0$.

**Negative control on uniformity.** Take $\lambda_n=\lambda_0+n^{-2}$ eventually. Any feasible posterior then has $E|m|\ge r^2/h_{\lambda_n}(1)$, whence $(1-E|m|)/2\le 1/(r^2n^2)$. By concavity of binary entropy $R(\lambda_n)\ge\ln2-h(1/(r^2n^2))$ for large $n$. Thus $nR(\lambda_n)\ge n\ln2-O(\ln n/n)$, whereas $\ln N_n^*\le n\ln2$. A half-log lower gap with a uniform bounded remainder fails along this sequence of strictly interior radii. The text does **not** claim otherwise.

**Bank boundary.** I read the last paragraph as importing FW1/FW4's joint assumptions, in particular $q_{\rm bank}\le D_{\rm target}\le e_*-\gamma$, both endpoint bounds and the small AR1K neighborhood. The lower bound uses the same entropy identity with the *actual* conditional sign posterior and the same four primary KL terms, not a product decomposition of an arbitrary label. The construction alone uses a product. The deterministic correction $O(\ln(en)/n)$ is absorbed in $f_n(k)$. Proximity of the endpoints alone, absent the deployment target, would not justify an AR1K invocation. I recommend spelling out the deployment inequality in this interface sentence.

## 3. Finite witness for the two-strip calculation

The new verifier tests a complete instance of the counting argument, not just representative bins. Use $r=3/5,\lambda=1/2$, so
$$
 p=5/8,\quad q=15/26,\quad v=12/25,\quad a=39/50,\quad b=9/50.
$$
Let $n=4096$, $T=j-n/2$, $|T|\le256$, and $l=16+T^2/256+g$ for each integer $0\le g\le16$. Every side of every strip contains at least eight pairs. The program checks all **17,442** sides, **139,910** pairs: the count ranges, both strict/inclusive floor inequalities and the forward divergence bound with
$$
 U=\frac{(50e-39j)^2}{39\cdot11j}+
   \frac{(50d-9(n-j))^2}{9\cdot41(n-j)}.
$$
At $g=4$ it verifies $l-U\ge16$ throughout. Indeed the forward mass of each pair is at least $\exp(-U)/(8n)$ by applying the variance-at-mode and KL bounds on the two binomials. Undoing the likelihood gives expected occupancy at least $\exp(16)/64$ on **each** side of each typical word for a list of $\lceil64\exp(nR)\rceil$ entries. Since $(8/3)^{14}/64>4097$, independence over list entries and a union bound over at most $2^{4097}$ sides give a single list covering them all. This is a finite **existence** argument, not a stored list.

The atypical probability is at most $2e^{-32}<2^{-31}$. On the typical words balance $d-d_0$ as in GE9, so its unnormalized signed mean has magnitude at most $16/2^n$. Since $E l=24$ at $g=4$, $4/3<c_+<3/2$, $|c_-|<3/2$ and $|(D_+-D_-)/c_+|<1$, the unconditional deviations in the two counts are bounded by
$$
 D_d=16/2^n+n\,2^{-31},\qquad
 D_e=(24+3/2+(3/2)16/2^n)\,3/4+2n\,2^{-31}.
$$
The realized vote and gain totals equal $2(e-d)+n-2j$ and $(3e-5d)/4$. Thus $2(D_e+D_d)<100(2/5)$ and $(3D_e+5D_d)/4<100(39/200)$ suffice to cover both possible shortfalls by **100** exact positions. This gives a deterministic existence check at length 4196 with at most $2^{100}\lceil64e^{4096R}\rceil$ labels. It does not replace the asymptotic proof.


## 4. Explicit tangent neighborhood

I independently get the full $0<e\le1/64$ window. Write $y=z-t$. Since $y\in[\beta-t,\beta+t]$,
$$
 7\beta/5 < 2\sqrt{\beta^2-t^2}
 \le y+(\beta^2-t^2)/y \le 2\beta .
$$
The last inequality is equivalent to $(y-\beta)^2\le t^2$. The variance deficit satisfies $\Delta\le w e^2$, and the clipping loss differs from the worst clipping by at most $2z(z-\lambda)_+\Delta\le ed/384$. Next,
$$
 0\le A'-A=(\eta+\beta^2\Delta)/C\le(30/13)e^2\beta,\qquad
 2z-H'(z)\le2z\Delta+2(z-\lambda)_+\le3e\beta.
$$
So the slope at $z$ exceeds $4\beta/3$ and is nondecreasing. Since $m-z\le3e^2\beta/4$, one has $m<.801$; the mean slope lies between $D_*-4e\beta$ and $D_*+2e^2\beta$. Lower and upper bounds on $(m-z)D_*/d$ follow respectively from $1/384+2e<1/16$ and $12e<1$. On the full window $\Phi''(m)<3$, hence $\chi\le(27/16)e^2<2e^2$, $\alpha\ge m(1-2\chi)>\beta$. Also
$$
 \frac{\Phi''(m)}{\Phi''(z)}-1
 \le\frac{2(.801)(3/4)(3/5)}{1-(.801)^2}e^2<3e^2,\qquad
 v/w\ge 1-(3/4)(30/13)e^2 .
$$
The upper Taylor product is controlled by $19e+24e^2+48e^3<1$, the lower one by $1/8+2e<1/4$. These are one-sided endpoint checks of monotone polynomials, valid on the interval rather than at sampled radii only. For the aside on high-bias reads, the even extension of $H$ has 2-Lipschitz derivative. A posterior martingale step from $m$ to a signed mean of second moment $g_1(m)$ therefore improves squared benefit by at most $g_1(m)-m^2\le\beta^2$. At $m>\beta$ its reliability drops by $\beta-t$, so the indicated price inequality excludes it. At $m\le\beta$ the read-zero comparison applies directly.

I get the stated open intervals of width $10^{-12}$ for $z,C_\lambda,C_g$ separately. I also checked the mixed ratio using four strengths $3/5,1/10,1/257,2^{-20}$, two normalized deficits $1/64,1/512$ and four amplitude laws at each. Along with the known frame, the checks use a two-point amplitude with low state $0,1-e/3$ or $1-e/2$ and high state $1$. The low mass is chosen for $\Delta=we^2/4$ and the demand for the exact normalized deficit. The examples include clipping of both states and clipping of only the high state. They test the independent-amplitude algebra, not a claim that these laws are the Gaussian pilot law.

## 5. Largest ordering penalty

The two formulas compared have a common nonnegative additive term and a common cap $\min(\delta,\cdot)$; these cannot increase the upper ratio since $B_{\rm ord}\ge B_{\rm free}>0$. For the circle, halving the cap changes $f_n$ and the GX2 order by bounded factors (use $j=0$ at $L=1$). For $C_M$ and $j=\lfloor N/(8k\mathcal A)\rfloor$, $j>0$ implies $j\ge N/(16k\mathcal A)$, while $j=0$ implies $N<8k\mathcal A$. At bounded $x\le2$ the frame ratio is bounded even in the crossover $x'\le1\le x$ because $x'\ge7x/8$. At $x>4\ln(e+Q)$, $Qe^{-kx'}\le1$ and no ratio of exponentially small numbers is needed. On the rest of the high-energy region the ratio is bounded up to constants by $\exp(kxj/L)\le\exp(T/(2\mathcal A))\le\sqrt{e+T}\le3\mathcal A$. This proof needs **uniform** constants in GX2a, not a separate asymptotic for each fixed group.

For the lower ratio, only unbounded $T$ needs a construction. Then $Q,N\to\infty$, the group is finite and $kx\sim\ln Q$ at the balancing equation. At $\lambda=1$ the target for $\eta=0$ is bounded away from $z^2$ in relative units: $u/z^2\le w+(1-w)(10/11)^2<1$. Thus $\Delta(L)=o(1)$ implies feasibility and removes the weak-frame charge. In particular the denominator really has order $f_n(L)$, also if $K\gg L$. Because $T\le\ln(e+N)$, the integer split $j_*=\lceil4N\ln T/T\rceil$ satisfies $j_*/N\to0$ and $\ln j_*\sim\ln N$. The loss term for $j>j_*$ is bounded **below** by that at $j_*$ by Bayes monotonicity; the latter still has $x'\to\infty$ and $kxj_*/L\ge2\ln T$. The cap $\delta$ cannot destroy the lower bound as $\mathcal A/Q\to0$. For bounded $T$ take large enough SNR and the common comparison constants. The proof does not assume that the SNR yielding a large gap works uniformly across blocklengths; the supremum is taken for each set of other parameters.

The program checks 66 choices of blocklength, cap, contact power and resolution, including $L=N^2$ and the circle. For 13 high-energy instances it isolates the balancing root and verifies the proposed integer split, the exponent inequality and a two-sided comparison of the bank term to $\mathcal A f_n(L)$. These are finite checks of the proof's proxy expressions, not numerical Gaussian integration or tests of universal constants.

## 6. Reproducibility and editorial notes

The independent certificate imports only the Python standard library. It encloses logs by shifting the argument to $[1,2]$ and evaluating $\sum_{j\ge1}(1-1/x)^j/j$ with separately rounded lower and upper powers at a $2^{-240}$ grid. The tail after 240 terms is less than a grid unit; if the upper power is already at most one unit the geometric tail is likewise at most one unit. Square roots use integer rounding. Bisections require strict midpoint signs and the count-strip floors are tested on both sides.

`python -B -s -S -X utf8 repro/check_referee_contacts.py`

`PASS contacts | 1799 support points, 4140 partitions, 17442 strips/139910 pairs, margin 16, 32 clipped laws, 66 schedules/13 high-energy splits`

Two clarifications recommended in addition to the bank interface noted above: (i) QC1's phrase “In QC1–QC4 only” should include QC4a and the tangent side of QC5, which explicitly invokes QC3. (ii) In GE8, slack refers to the *posterior Bayes reliability inequality*, not to a claim that every implementation chooses an optimal old vote if permitted to waste its slack. Neither ambiguity changes the formulas or the proof. No result here resolves a zero-reserve interleaving law or a one-table global norm constrained edit across hidden sites.
