## 6. Keeping the comparison threshold fixed

The gap in Theorem P is measured at an input-dependent rational $r$. Even an arbitrarily small **fixed** error in either direction in compressing the rate would not preserve equality. We give an exact scaling argument instead.

**Theorem F (fixed rational section).** Fix **any** rational $r_0>0$. The test can be mapped to a rational table with budget $1/4$ and $R_J\ge r_0$, attaining $r_0$ exactly when $v=1$. The input is transitive, with unrestricted numbers of questions and actions. As in P, the source is the full test, not a finite sample of its models.

### 6.1 A passive action and a new buffer

Keep the main letters and questions of §3, of input size $M_0=q^{4+l}T$, and replace only the buffer and normalization. Use
\[
 h=2^{14}qB+\lceil4r_0\rceil,\quad
 Z_b=2^{1-h}/Z_s,\quad p_0=(Z_b-2^{-2h})/(1-2^{-2h}).
\]
Use the cyclic construction of §3.3 with zero fraction $p_0$ (with $N$ any multiple of its reduced denominator), positive cost **$2h$**, and let $d_b=2h(1-p_0)2^{-2h}/Z_b$. Here $0<p_0<Z_b$, $2^{-h}<Z_b<2^{1-h}$, and $d_b<1$. Put
\[
 C_s=lk-\log Z_s,\quad C=B+C_s,\quad C_b=-\log Z_b,\quad
 P_0=C+C_b=B+lk+h-1,\quad
 r_a=C_s-d_s,\qquad r_f=P_0-B-d_s-d_b.
\]
Note $0<r_a< B$ and $r_f=r_a+C_b-d_b>r_0$. $C_s,C_b$ need not be rational separately, but $P_0,r_f$ are rational.

Allow the active action (main response and buffer guess, prices added) or one extra passive action costing $P_0$ on every input. This is not an arbitrarily powerful refusal: its exact price is part of the table. Divide all prices by $4(P_0-r_0)$, thus specifying budget $1/4$. Indeed $2qB+2h\le 4(P_0-r_0)$ and the row minimum is zero. In unscaled units the Bayes loss is
\[
 \min(P_0,\ g_{\rm main}+g_b).
\]
For $v=1$ the proof of §3.5 on active coordinates achieves rate at most $r_f$ at budget $B+d_s+d_b=P_0-r_f$. On a rational fraction $r_0/r_f$ use these codes, elsewhere the passive action, repeating to clear denominators. This yields $R_J\le r_0$. No limit of approximate-budget codes is needed.

### 6.2 A penalty for disagreeing on when to be active

Consider any feasible family with the uniform counting law. Denote its main and buffer words by $X,Y$, and set
\[
 s=\log(M_0N)-\tfrac1n\log|\mathcal B|-r_0 .
\]
For each main word $x$ in the projection and coordinate $i$, let $p$ be the law of $Y_i$ given the **entire** $x$. Put
\[
 b_p=g_b(p),\quad l_p=H(p)-\log(NZ_b),\quad
 \theta_i(x)=[b_p\le h],\quad H_0=h/8 .
\]
The Gibbs bound gives $l_p\le b_p$ and $l_p\le C_b$. Some translate of the zero set has mass $1-b_p/(2h)$ (an optimal guess). Separating it from the rest gives
\[
 C_b-l_p=\log N-H(p)
 \ \ge\ (1-b_p/(2h))\log(1/p_0)-1
 \ \ge\ (1-b_p/(2h))C_b-1 .
\]
Thus when active $C_b-l_p\ge(h-1)/2-1$, and when passive $b_p-l_p\ge b_p(1-C_b/(2h))-1\ge h/2-1$. In the latter case also $b_p-l_p\ge C_b-l_p$ since $b_p>h>C_b$. For every $0\le g\le2B$, writing $\theta=\theta_i(x)$ and $J_p=(1-\theta)(C_b-l_p)/4$, it follows that
\[
 \begin{split}
 g+b_p &\ge l_p+C+\theta(g-C)+(1-\theta)H_0+J_p,\\
 P_0 &\ge l_p+C+\theta(g-C)+\theta H_0+J_p .
 \end{split}
\]
For the first inequality in the passive case average the two lower bounds on $b_p-l_p$; $h/4-1/2\ge C+H_0$. In an ensemble of posteriors on main words with mean the law of $X$, lift each by the actual conditional law of $Y$. Inside a posterior, use $g=g_{\rm main}$ of its current marginal and $\bar\theta_i=E[\theta_i(x)]$ under that posterior. Concavity of $g_b$, then the two estimates, then the minimum over branches give
\[
 E\sum_i\{\bar\theta_i(g_i-C)+H_0\min(\bar\theta_i,1-\bar\theta_i)\}
       +\Gamma\ \le\ H(X)-n\log M_0+ns, \tag{6.1}
\]
where
\[
 \Gamma=\sum_i H(Y_i\mid X)-H(Y\mid X)+
          \tfrac14 E\sum_i(1-\theta_i(X))(\log N-H(p_i(X)))\ge0 .
\]
Indeed the expected sum of $l_p$ is $\sum_i H(Y_i\mid X)-n\log(NZ_b)$. This is a per-label bound for the actual minimum. It does **not** assume that a decoder's choice of mode is independent of the question string.

### 6.3 From arbitrary masks to a raw-dependent mask

For each raw word $R$ let $S_i(R)$ be the more probable bit of $\theta_i(X)$ conditional on $R$, with ties fixed. Use the two-copy construction of §4.2 conditional on that $R$. At positions with $S_i=1$ use its signal and tag couplings; at the other positions take conditional independence at each step. For the ordinary tag steps we now specify a low-correlation coupling. With both maxima $\le1/4$, reserve $p_j p'_k/2$ on $j\ne k$. The residual row and column masses at a common symbol sum to at most $5/16$, below the remaining total of at least $1/2$; the off-diagonal argument of §4.2 completes the coupling. For standardized real functions $f,g$ the expected squared difference under this coupling is at least half of its off-diagonal expectation under independence. The independent total is two and its diagonal part is at most
$2\sum_j p_j p'_j(f_j^2+g_j^2)\le1$.
Thus the correlation is at most $3/4$; replacing $g$ by $-g$ bounds the opposite sign. The history argument of §4.3 now applies to **all** main fields conditional on $R$, with bound $3/4$.

Let $p_i^{\rm diff}$ be the conditional probability of disagreement of the two copies of $\theta_i$. If the less probable bit has conditional probability $m_i$, then
$p_i^{\rm diff}\ge 2(1-3/4)m_i(1-m_i)\ge m_i/4$.
In (6.1) under the pair ensemble the penalty contributes $(H_0/2)p_i^{\rm diff}$ and replacing $\bar\theta_i$ by $S_i$ in its other term costs at most $2B m_i\le8B p_i^{\rm diff}$. Since $H_0/2-8B\ge1$, the inequality still holds with the replacement and penalty $p_i^{\rm diff}$. At active positions bound $g_i$ from below by the tag and signal charges of §4.2, while at passive ones it drops out. At an active position the identity
\[
 \log T-B+\sum_\ell\log Z_\ell+C=\log T+lk
\]
is exact. At inactive positions simply bound each scalar entropy by its log alphabet size. Rearranging (6.1) gives
\[
 ns\ge \Gamma+4nk-H(R)+\sum_{\rm active} E L+
       \sum_{\rm passive} E(\log|\text{alphabet}|-H(p))+
       \sum_i E p_i^{\rm diff}. \tag{6.2}
\]
The active and passive sums include the corresponding indicators inside expectation, and the passive conditional entropy is that of one side, equivalently the average of the two in expectation. This proves $s\ge0$ and hence $R_J\ge r_0$.

### 6.4 Near equality forces common active positions

We make the estimates effective. In the construction one may choose **any** rational $r_t\in[r_0/2,r_0]$, leaving $h$ and the raw table fixed. The newly emitted table divides all costs by $4(P_0-r_t)$; the normalized budget is still $1/4$, its raw equivalent is $P_0-r_t$, and the time-sharing fraction becomes $r_t/r_f$. These are different tables, not competing equalities for a single table. In the preceding formulas then use $s=\log(M_0N)-\log|\mathcal B|/n-r_t$. Write $D_1$ for any integer upper bound on the bit length of $M_0N$, so $\log(M_0N)\le D_1$. Suppose $s\le u^2$, $0<u\le1$.

By (6.2), $E\sum_i|\theta_i(X)-S_i(R)|\le4ns$. The total entropy deficit of the main law from uniform is at most $ns+(lk+\log T) E\sum_i S_i$ by charging active steps their full log alphabet sizes. The buffer deficit $n\log N-H(Y\mid X)$ is at most $4ns+\log N(E\sum_i S_i+4ns)$ by $\Gamma$ and this mask disagreement bound. Adding the two deficits gives $n(r_t+s)$. Hence
\[
 n^{-1} E\sum_i S_i\ \ge\ (r_0/2-(5+4D_1)u)/D_1. \tag{6.3}
\]
This is the use of a **positive** target rate.

Repeat §4.3 with correlation $3/4$ (the factor $2$ for the mode estimate becomes $4$). We obtain, at expected Hamming cost at most $n(l+9)u$, an ideal main word with:

* uniform independent raw slots and an independent seed determining a coupled true raw word $R$, thus also $S_i(R)$;
* conditional on this raw data and seed, independent noise around deterministic centers on active positions, independent uniform signals on passive ones, and independent uniform tags everywhere.

Indeed the signal TV sum is bounded by $n(\sqrt l+1+4)u$: the three contributions are pooled ordinary active and passive divergences, at most $nu^2$ for exceptional steps, and $4nu^2$ for mode changes. Tags cost at most $2nu$ and raw at most $2nu$. The conditional entropy bound as in §4.3 gives
\[
 H(X)\le n\log M_0-r_a E\sum_i S_i+nS_a(l+5)u .
\]

Use the all-Latin coupling on the uniform raw slots and independent seeds. Couple ideal errors across roles on active fields by the disjoint-error rule (draw the role index among all $q$, ignore its error if passive, and use independent uniforms for passive fields). Use distinct uniform tags. Lift to the true main law. Replacing the averages of $\theta_i$ in (6.1) by the corresponding $\bar S_i$ costs at most $4ns(2B+H_0)$. Replacing the remaining main prices by the ideal probe lower bounds costs at most $2Bqn(l+9)u$. Therefore
\[
 E\sum_i[\bar S_i(H_i-B-d_s)+H_0\min(\bar S_i,1-\bar S_i)]\le n E_0u,
 \quad E_0=1+S_a(l+5)+4(2B+H_0)+2Bq(l+9).
\]
Here $H_i$ is the probe height. Where all roles are active the expected first term conditional on the raw and seed tuples is nonnegative by §5.2. Where none is active the terms vanish. At a mixed coordinate the penalty is at least $H_0/q$ and the first term is at least $-2B$. Since $H_0/q>2B+1$, there are at most $n E_0 u$ mixed coordinates in expectation.

For the first two roles, each mask bit is the same Boolean function of a uniform raw word and a seed. The largest nonconstant eigenvalue in §5.1 is at most $(q-1)^{-2}$. Thus their disagreement probability is at least $2(1-(q-1)^{-2})p_i(1-p_i)$ with $p_i=\Pr(S_i=1)$. The sum is at most $n E_0 u$. Rounding the $p_i$ to the nearer endpoint gives a **single deterministic subset** $S$ with $E|S\triangle S(R)|\le2n E_0 u$. By (6.3), for
\[
 u\le u_0=\min\left(1,\frac{r_0}{4(5+4D_1)},\frac{r_0}{16D_1 E_0}\right)
 \quad\text{we have}\quad |S|/n\ge c=r_0/(8D_1)>0 .
\]

### 6.5 Extraction on the active subset

For arbitrary probe couplings of the uniform raw slots on $S$, take all other raw slots independently across roles and absorb them into each role's independent seed. Use the ideal signal noises on $S$ and uniform signals elsewhere, with the usual disjoint errors and distinct tags on $S$. Compared with the raw-dependent model this costs at most $2nE_0u$ more edits per role as follows. Extend the center functions on $S_i(R)=0$ by the fixed symbol zero **before** testing any directions. In each role separately, conditional on its full raw and seed data, couple this forced model back to the earlier ideal one, preserving all unchanged positions and tags, redrawing all signals at a changed site by the earlier rule. This works by the conditional product law and costs at most one unequal main letter, **not** one edit per scalar, at each changed site. Finally lift by the earlier kernel to the true main law, retaining the same seed and hence the same true raw word. Cross-role disjointness need hold only for the forced words being tested. In (6.1) first discard the penalty. Move $r_a E\sum S_i$ from the entropy bound to the left, replacing it by $r_a|S|$ at cost $\le 2BnE_0u$. Replace the weights in the other term by the deterministic mask at cost $\le 2Bn(4s+2E_0u)$. On $S$ use the probe heights, at total cost $\le 2Bqn(l+9+2E_0)u$. Combining, with room to spare, gives
\[
 E\sum_{i\in S}(H_i-B-d_s)\le n E_2u,\qquad
 E_2=E_0(1+8B+4Bq).
\]
All constants use only one-role expected edits, hence apply to every direction. This is (4.4) on the shorter length with right side $(E_2/c)u$. By linearity of §5 in that right side (the coefficient of $u$ in (4.4) was at least one), we obtain
\[
 1-v\le L_F\sqrt{s}, \qquad
 L_F=\max(1/u_0,\ L_* E_2/c).
\]
For zero deficit take $u\downarrow0$; for larger deficit use $1-v\le1$. Counting all labels proves, simultaneously for $r_t\in[r_0/2,r_0]$,
\[
 R_J\ge r_t+((1-v)/L_F)^2,\qquad
 v=1\ \Longrightarrow\ R_J=r_t.
\]
This proves Theorem F with an effective, generally very small, gap. $\square$

### 6.6 A finite-length trap

In fact $(\log K_n)/n>r_t$ for **every finite** $n$ in F, even if the source has a perfect finite model. If a nonempty feasible label had $s=0$, (6.2) would give $\Gamma=0$ and $\theta_i(X)=S_i(R)$ almost surely; by (6.3) some active coordinate has positive probability. Zero conditional total correlation means that each conditional buffer law given $x$ is a product (expand its divergence to that product). Since it is uniform on its fiber, each marginal is uniform on its support, by fixing any positive choices of the other coordinates. No such marginal is the strictly positive, nonuniform Gibbs law for an optimal guess. Thus $l_p<b_p$. In the pair ensemble at an active site both types are active, so the first branch in §6.2 is strictly above the lower bound with zero disagreement penalty by this strict Gibbs inequality; the passive branch exceeds it by at least $H_0$. The minimum is strict on a positive mass of sites, making (6.1) and then (6.2) strict, a contradiction. Counting the finitely many labels proves the assertion. This does not assert a uniform positive gap or strictness for an information relaxation.
