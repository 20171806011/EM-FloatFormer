# Pass 4: binary greedy — sharp two-probe comparison, including the endpoint

**Disposition.** Section 5 of the pass-3 scaling audit is sound. Its cutoff can be **replaced** by the exact alphabet-uniform cutoff $3/4$, including equality. This report independently derives it. There is a computer-assisted compact part of the proof: `repro/check_review_greedy.py` proves the scalar exchange lemma on closed intervals with directed rational bounds. It is not a sampling argument. The tail comparisons are analytic with a finite one-dimensional inequality also checked there. No unfinished results about greedy policies are used.

## 1. Independent review of the supplied argument

I inspected the Bellman chapter through BK6 and the pass-3 scaling audit, in particular the adjustment of the frozen output reference. In BK1 a continuation kernel can be extended by reference conditionals on the omitted coordinates because the tree is observation-adapted. The required support conventions at log-score limits are in place. The two BK2 optimizations differ: one law must face every draw of the randomized policy. In BK3 the finite residual is conditioned on the actual history, not the original product posterior. Using it repeatedly is legitimate only in telescoping sums or in expectation at a single depth as in BK5. The pathwise conditional row comparison in BK4 gives a valid upper bound on a single continuation under that budget. The second BK6 upper bound charges the first read separately at the actual current gain; later mixtures must remain frozen. I found no grade-changing defect in those steps or the BK5c–d lower construction, including the worst-tie convention in the zero-diameter example.

For pass 3, let $f(x)=x\ln(x/q)-x+q$, $d(x)=d(x\Vert q)$ denote, respectively, the linearly corrected one-coordinate KL integrand and binary KL. Then $f''/d''=1-x$, and two successive integrations by the positive weights $d''$ and $|d'|$ show $f/d$ decreases on each side of $q$, with the same limiting value at $q$. Hence the supremum is $q/[-\ln(1-q)]$, proving the directional share bound directly from Bayes' rule. The sum over the two states is at most $1/\ln 2$ by the power integral in the report. In the two-read row bound, use the same first address for both states, and at most one further address for each; these are maxima for a proof, not a clairvoyant policy. For $r'_i=(1-l)\bar r_i+l r_i$ the excess likelihood is at most $1/l$ times the old envelope, and convexity in the denominator gives both the directional and the old-mixture estimates without charging any $e$ twice. Empty retained sets use the mark only. The $X$ of that report tends to $1+1/\ln2$, yielding exactly its stated lower range by the two-step recurrence. Substituting the true output marginal *without* mixing can indeed introduce holes. The report's strict cutoff leaves room for all three approximation steps. The stronger result below does not rely on that cutoff.

## 2. Exact cutoff and scope

In BK5d keep the finite binary target, at least two ports, horizon two, zero prices and any maximizing greedy tie choice. Then
$$
 E_c(d_0,\pi,B)=
 \Theta_c\!\left(d_0[1+\min\{B,\ln(1/\pi),\ln(1/d_0)\}]\right),
 \qquad 0<c\le 3/4 .
 \tag{GR1}
$$
For every fixed $c>3/4$ this order fails even for a sufficiently small **fixed** positive prior floor and sufficiently large **fixed finite** diameter, uniformly as $d_0\downarrow0$. Under conditional independence the infimum of $G_2/O_2$ for $O_2>0$, with no restriction on priors or diameter, is $3/4$. This is not a claim that the same infimum holds with a prescribed prior or prescribed diameter.

The proof starts with a pointwise comparison of **two entire binary-input channels at a changed prior**. Merely comparing the number of selected addresses or transferring product-law values up to a fixed relative error loses the endpoint.

### GR2. Binary exchange lemma

For a finite binary-input channel $W$ write $I_W(x)$ for its mutual information at prior $P(T=1)=x$. Suppose $0<p<1$ and two channels $G,C$ satisfy $I_C(p)\le I_G(p)$. For every $0\le x\le1$,
$$
 D_*(x):=d(x\Vert p)+4I_G(x)-3I_C(x)\ge0 .
 \tag{GR2}
$$
It is strict except when $x=p$ and $I_G(p)=0$.

**Reduction to scalar channels.** It suffices to treat $p<x<1$: interchange the states for the other side. At the endpoints or at $p$ the assertion follows directly. Among experiments of given information $g=I_G(p)$, the **largest** $I_W(x)$ is obtained by detecting state zero without false positives and the **smallest** by detecting state one without false positives, with appropriate probabilities. A channel of lesser information at $p$ can be brought to $g$ by an independent lottery, observed by the user, replacing the channel by a perfect one on some draws. This cannot reduce its information at $x$.

To verify the two extremizers, write $\nu$ for the distribution of the channel's posterior $z$ at $p$. Its mean is $p$ and $\int h(z)\,d\nu=h(p)-g$. At the other prior the remaining entropy is $\int f(z)\,d\nu$, where
$$
 A=x/p,\quad B'=(1-x)/(1-p),\quad D(z)=Az+B'(1-z),\quad
 f(z)=D(z) h(Az/D(z)).
$$
The ratio $f''/h''=AB'/D(z)$ strictly decreases. For $0<g<h(p)$ the two experiments have support $\{0,v\}$ or $\{w,1\}$ with $0<w<p<v<1$ (existence also follows from the entropy formulas below). Subtract a linear combination of $1,z,h(z)$ agreeing with $f$ at $0,v$ and tangent there at $v$. The three coefficients exist uniquely since $h(v)-v h'(v)>0$. The residual second derivative has exactly one zero in $(0,v)$: at least one by Rolle applied twice using the tangency, at most one by the ratio. Its signs are minus then plus. On the convex piece the residual is nonnegative by its zero tangent, on the concave piece by its endpoints. This proves the minimum remaining entropy at $\{0,v\}$. Interpolating at $w,1$ with tangency at $w$ gives the opposite signs of the residual value and the maximum at $\{w,1\}$. The cases of zero and full information follow directly.

Put
$$
 u(t)=\ln(1+t),\quad \ell(t)=\ln(1+1/t),\quad L(t)=t\ell(t),
 \qquad F(t)=u(t)+L(t)
$$
with $F(0)=L(0)=0$. Let $r=(1-p)/p$, $s=(1-x)/x\le r$, $y=s/r$. Write $a,b\in[0,1]$ for the respective non-detection probabilities in the two extremizers, so
$$
 F(ar)=bF(r/b)=F(r)-g/p.
$$
Both sides increase continuously from zero to $F(r)$ in their own probability, using $F'=\ell$, $\partial_b[bF(r/b)]=u(r/b)$, and zero at $b=0$. At prior $x$ their information divided by $x$ is, respectively,
$$
 A_s=F(s)-F(as),\qquad B_s=F(s)-bF(s/b).
$$
These formulas just multiply the ambiguous output's entropy by its mass. In particular $A_r=B_r=d_*=g/p$. Since $d(x\Vert p)/x=u(r)+s\ell(r)-F(s)$, it remains to prove
$$
 \frac{D_*(x)}x\ \ge\ 
 U:=T-3A_s+4B_s
 =u(r)+s\ell(r)+3F(as)-4bF(s/b)>0,\qquad
 T=u(r)+yL(r)-F(yr),
 \tag{GR2a}
$$
unless $s=r$ and $g=0$. When $b=1$, $U=T$ and strictness follows from KL. When $b=0$ the channels are perfect and $U=T+F(s)$. For later use we will prove $U>1/16$ when $r\ge256$ and $1/8\le b\le3/4$.

**Ratio bounds.** For $0<b<1$, the two ratios $P=A_s/d_*$, $Q=B_s/d_*$ have the following representations as weighted averages:
$$
 \begin{array}{c|c|c|c}
  &\text{function of }t&\text{interval}&\text{weight}\\ \hline
 P& L(yt)/L(t)&[ar,r]&\ell(t)\,dt\\
 Q& u(yt)/u(t)&[r,r/b]&u(t)t^{-2}\,dt
 \end{array}
$$
Integrate $F'$ for the first; for the second integrate $\partial_b[bF(s/b)]$ and substitute $t=r/b$ with the integration variable in place of $b$. Both functions in the table are increasing in $t$ for $0<y<1$. Indeed the logarithmic derivatives with respect to $\ln t$ of $L,u$ are respectively $1-1/[(1+t)\ell(t)]$ and $t/[(1+t)u(t)]$, both decreasing by $\ell(t)<1/t$, $u(t)<t$. Thus the averages increase when either interval endpoint increases. Both increase with $r$ and $y$, and at fixed $r,y$, $P$ increases with $b$ while $Q$ decreases with $b$; here $ar=F^{-1}(bF(r/b))$ increases in both arguments. At $b=1$ use the limiting ratios $L(s)/L(r),u(s)/u(r)$. In particular
$$
 P\le L(s)/L(r)\le1,\qquad Q\ge u(s)/u(r)\ge y .
$$
This proves $U\ge T$ at $y\ge3/4$ (and $U=d_*$ at $y=1$). The value $s=0$ needs no estimates.

**Small $r$.** If $r\le1/64$, set $v=\ln(r/s)$. Since $Q/P\ge\ell(r)/\ell(s)$, either $U\ge T$ or, using $A_s\le F(s)\le s(1+\ell(s))$,
$$
 \begin{aligned}
 U/s &\ge u(r)/s+\ell(r)-4(\ell(s)-\ell(r))(1+1/\ell(s))\\
     &\ge (64/65)e^v+4-5v>0 .
 \end{aligned}
$$
Here $u(r)\ge r/(1+r)$, $\ell(r)\ge\ln65>4$, and $\ell(s)-\ell(r)\le v$. The minimum on the last line is at $v=\ln(325/64)<5/3$.

**Large $r$.** Let $R=256$, $r\ge R$. If $b\le1/8$, then $4bF(s/b)\le F(8r)/2\le[u(r)+\ln8+1]/2<u(r)$. For $b\ge3/4$ put $z=u(s)/u(r)$. If $z\ge3/4$ use $Q\ge z$. Otherwise $d_*\le(1-b)u(r/b)\le [u(r)+\ln(4/3)]/4$ and
$$
 U\ge u(r)(1-z)-1-(3-4z)d_*
 \ge u(r)/4-1-(3/4)\ln(4/3)>0 .
$$

For the middle interval $1/8\le b\le3/4$, use
$$
 \ln(1+e t)\le F(t)=1+\int_0^1\ln(t+v)\,dv\le1+\ln(t+1/2).
$$
The lower inequality is Jensen for the convex function $\ln(t+e^z)$ at $z=\ln v$ with mean $-1$, and the upper one is concavity of $\ln$. Define
$$
 V=b(1+\ln(R/b))-1,\qquad
 W=(1-b)\ln(R/b)-b(1+b/(2R)).
$$
Both are positive. $V$ increases with $b$ and $W$ decreases. From $F(ar)=bF(r/b)$ and the last display,
$$
 \ln(ab)\ge(1-b)(\ln b-\ln r-1)+\ln(1-e^{-V}/2),
 \qquad eab/2\le e^{-W}/2 .
$$
For the first use $ar\ge\exp[b(1+\ln(r/b))-1]-1/2$. For the second use $e ar\le\exp[b(1+\ln(r/b+1/2))]$ and $\ln(1+b/(2r))\le b/(2r)$.

Put $X=eas$, $D=eab/2$, $\kappa=4b/3$. Weighted arithmetic–geometric mean applied to $(X+D)+(1-D)$ gives
$$
 \ln(1+X)-\kappa\ln(X+D)\ge h(\kappa)+(1-\kappa)\ln(1-D)
$$
including $\kappa=1$ by continuity. Substituting both bounds for $F$ into GR2a and using $\ln(1-z)\ge-z/(1-z)$ gives, with $J(v)=1/(2\sum_{j=0}^{12}v^j/j!-1)$,
$$
 \begin{aligned}
 U &\ge \ln r+4b\ln(ab)+3\ln(1+X)-4b\ln(X+D)\\
 &\ge (1-2b)^2\ln R
   +4b[(1-b)(\ln b-1)-J(V)]
   -(3-4b)J(W)+3h(4b/3)>1/16 .
 \end{aligned}\tag{GR2b}
$$
The final strict rational inequality is certified on the 160 closed intervals $[i/256,(i+1)/256]$, $32\le i<192$. Take the smaller endpoint square, the most negative product using the right multiplier and left bracket, the largest $3-4b$ and the right endpoint for $W$, and the smaller endpoint entropy by concavity. No interval straddles $1/2$.

**Compact range, complete interval certificate.** For $r\in[1/64,256]$, $0\le y\le3/4$, $0\le b\le1$, test on a closed box with endpoint subscripts $-,+$ the inequality
$$
 T(r_-,y_+)>
 d_*(r_+,b_-)
 \left[3P(r_+,y_+,b_+)-4Q(r_-,y_-,b_+)\right]_+ . \tag{GR2c}
$$
This suffices by the average monotonicities. Indeed $T(r,y)=r\int_y^1(t-y)/[t(1+rt)]\,dt$ increases with $r$ and decreases with $y$, and $d_*=\int_b^1u(r/v)\,dv$ increases with $r$ and decreases with $b$. At the upper corner for $P$ one needs only an **upper** bracket on $ar$; bisect $[0,r]$ at most 13 times comparing $F(ar)$ with $bF(r/b)$, discarding neither half on an uncertain comparison. If rounding would divide by an uncertain denominator, use $L(yr)/L(r)$. All other ratios are obtained by direct division of the stated function differences, using the limiting ratios at $b=1$.

Here is full subdivision pseudocode. Initial boxes have $r$ endpoints $2^i,2^{i+1}$ for $-6\le i<8$ and the entire indicated $y,b$ intervals.
~~~text
cover(box):
    if directed lower bound in (GR2c) is strictly positive: accept
    else bisect the axis with largest of the following (first in a tie):
      ((r+ - r-)/(r+ + r-))*min(1,3*(1-b-))
      ((y+ - y-)/y+)*min(1,(3/2)*(1-b-))
      (b+ - b-)
    cover each closed child
~~~
The checked cover has **9,638 leaves, maximum depth 16**, and total volume $(256-1/64)3/4$. In both GR2b and GR2c the verifier uses the grid $1/S$, $S=10^{20}$. For $1\le z\le2$, floor $S$ times the exact sum $2\sum_{j=0}^{22}[(z-1)/(z+1)]^{2j+1}/(2j+1)$ and add two grid units for the upper endpoint. The omitted tail is bounded by $2(1/3)^{47}/[47(1-1/9)]<1/S$. Reduce any other rational argument by inversion and powers of two; add each log interval with its sign. Round products by nonnegative rational weights on this grid outwards, add or subtract endpoint bounds exactly and compare ratios as exact fractions. The verifier computes each accepted box independently of the box count, checks the volume and rejects exhaustion of the recursion allowance. This completes the pointwise proof. $\square$

**Product consequence.** In a conditionally independent experiment suppose the optimal tree's first address $A$ differs from the greedy root $G$. Add a second unused read if needed since gross information cannot decrease. At outcome $a$ write $x=P(T=1\mid A=a)$ and $C=C(a)$ for its second address. The optimal gain is $I_A(p)+E I_C(x)$, and greedily starting at $G$ and then choosing optimally is at least as good as reading $G,A$, of gain $I_A(p)+E I_G(x)$. Since $E d(x\Vert p)=I_A(p)$, GR2 proves $3O_2\le4G_2$. If the first addresses agree, greedy is already optimal.

### GR3. Stability of the exchange lemma at its sharp constant

Assume $0<p\le1/2$, by interchanging states if necessary. Put $L_0=\ln(1/p)$ and $L_b=\min(B,L_0)$, with $B$ a bound on the two-sided log-likelihood diameter of the original one-column channels. For an actual continuation after a first outcome, the rows may have changed. Denote candidate changed rows of either channel $i=G,C$ by $V_i^t\ll W_i^t$, write $x_1=x$, $x_0=1-x$, and put
$$
 r_i(q)=(1-q)W_i^0+qW_i^1,\qquad
 l_{it}(q)=\ln(W_i^t/r_i(q)),\qquad
 K_i=\sum_t x_t D(V_i^t\Vert W_i^t).
$$
Only positive-mass terms are evaluated. Set $c_C=0$, $c_G=1/2$. The following inequality holds for either role, even if the two roles use the same channel, for each fixed $\epsilon>0$ with an absolute finite constant depending only on $\epsilon$:
$$
 \left|\sum_t x_t(E_{V_i^t}-E_{W_i^t})
       [l_{it}(x)-c_i l_{it}(p)]\right|
 \ \le\ \epsilon D_*(x)+C_\epsilon(1+L_b)K_i .
 \tag{GR3}
$$
Here $D_*$ uses only the **original** channels at $x$. The correction $l_{Gt}(p)/2$ is essential to this proof. Its expectation difference will cancel across all first outcomes.

**An elementary score estimate.** If $V\ll W\ll R$ and $W/R\le e^L$, $L\ge0$, then
$$
 |(E_V-E_W)\ln(W/R)|
 \le \epsilon D(W\Vert R)+C_\epsilon(1+L)D(V\Vert W) . \tag{GR3a}
$$
Use BK1 on both signs with log-MGF parameter $\eta=a_\epsilon/(2+L)$ and the BK5 comparison $d^+\le(1+\epsilon')d^-$, which requires only this upper ratio. Jensen gives $d^-\le D(W\Vert R)\le d^+$. Choosing $\epsilon'$ small proves the claim, including holes. Decompose
$$
 l_{it}(x)-c_i l_{it}(p)=(1-c_i)l_{it}(p)-\ln(r_i(x)/r_i(p)).
$$
Each ratio on the right is at most $e^{L_b}$, by the prior floor or the original diameter. Apply GR3a to the first term separately under each row, and to the second under the changed and original mixtures at $x$. The latter KL change is at most $K_i$. The reference KLs are bounded since
$$
 \sum_t x_t D(W_i^t\Vert r_i(p))=I_i(x)+D(r_i(x)\Vert r_i(p)),
 \qquad D(r_i(x)\Vert r_i(p))\le d(x\Vert p).
$$
Consequently GR3 follows wherever $D_*(x)\gtrsim d(x\Vert p)+I_G(x)$, since $3I_C(x)\le d(x\Vert p)+4I_G(x)$. We next isolate the only region where this last uniform comparison can fail.

**Conditional information profiles.** For $f(q)=-q\ln q$, let $F_1=f(x)/f(p)$, $F_0=f(1-x)/f(1-p)$. Every nonzero binary-input channel profile satisfies
$$
 \min(F_0,F_1)\le I_i(x)/I_i(p)\le\max(F_0,F_1).
 \tag{GR3b}
$$
Indeed $I_i$ vanishes at both ends and
$$
 -I_i''(q)=\sum_z (W_i^1(z)-W_i^0(z))^2/r_i(q)(z).
$$
Any such profile is the integral of its negative second derivative against $\min(q,t)[1-\max(q,t)]\,dt$, evaluating the derivative at $t$. This follows by integration by parts on $(0,q),(q,1)$, since the endpoint derivative singularities here are at most logarithmic. For $x>p$ the ratio of kernels at $x,p$ is increasing in $t$ (constant outside $[p,x]$). The curvature ratio to that of $f$ is increasing and to that of $f(1-\cdot)$ decreasing, because each summand multiplied by $t$ increases and multiplied by $1-t$ decreases. Comparing weighted averages gives the bracket: for two increasing functions the covariance is nonnegative by integrating the product of their differences against two independent draws. For $x<p$ reverse the monotonicities of the kernel ratio. Degenerate zero profiles vanish identically.

When $p$ stays bounded below, $D_*\gtrsim d+I_G$ follows by GR3b near $x=p$ and compactness away from $p$, using strictness of GR2a. More explicitly, away from $x=p$ the lower bound from the two extremal channels is positive and continuous in $(p,x,g)$ including $x=0,1$, by their continuous entropy parametrization and the bound $I_i(x)\le h(x)$. Near $x=p$ both ratios tend uniformly to one.

It remains to analyze sufficiently small $p$. For $p^{9/8}\le x\le p^{7/8}$ both ratios are in $[7/8,9/8]$ times $x/p$, since $1-z\le f(1-z)/z\le1$. Hence $I_C(x)\le (9/7) I_G(x)$. For $x<p^{9/8}$, $h(x)=o(p)$ uniformly and $d(x\Vert p)\ge p-x-x\ln(p/x)\ge p/2$, using the usual limit at zero. This leaves $x>p^{7/8}$.

**Rare state normalization.** For each channel under its row $W_i^1$, put
$$
 Z_i=\min\{1,\max(0,\ln(W_i^1/W_i^0)/L_0)\},\qquad
 t=\ln(1/x)/L_0\in[0,7/8),\qquad a_*=E Z_G .
$$
A zero denominator gives $Z_i=1$. In this paragraph expectations of each $Z_i$ are under its own original state-one row. Uniformly on the indicated range,
$$
 \frac{I_i(x)}x=L_0 E\min(Z_i,t)+O(1),\qquad
 \frac{I_i(p)}p=L_0 E Z_i+O(1),\qquad
 \frac{d(x\Vert p)}x=L_0(1-t)+O(1).
 \tag{GR3c}
$$
For the first identity, write $l=\ln(W_i^1/W_i^0)$. At $l\ge0$, $l_{i1}(x)$ differs from $\min(l,\ln(1/x))$ by at most $\ln 2$ by bounding the denominator by twice its larger term in the form $1-x+xe^l$ (it is also at least one). At $l<0$ the error is at most $-l$ and $E\exp((-l)_+)\le2$. The state-zero contribution lies between zero and $-(1-x)\ln(1-x)\le x$. This proves the first two identities and the same elementary bound gives the third.

The root comparison gives $E Z_C\le a_*+O(1/L_0)$. Therefore
$$
 \frac{D_*}{xL_0}\ge
 F_*(t,a_*)-O(1/L_0),\qquad
 F_*(t,a)=1-t+4ta-3\min(a,t).
$$
Here $\min(Z,t)\ge t Z$ and $E\min(Z,t)\le\min(E Z,t)$. On $0\le t\le3/4$ the minimum in $a$ is $(1-2t)^2$ at $a=t$, and on $3/4\le t\le7/8$ it is $1-t$. Thus except when
$$
 2/5\le t\le3/5,\qquad 3/10\le a_*\le7/10 \tag{GR3d}
$$
there is a fixed positive lower bound on $F_*$. This again gives $D_*\gtrsim d+I_G$ by GR3c.

**At the critical exchange.** On GR3d, $B\gtrsim L_0$ by $I_G(p)/p\le B+1$ for finite $B$ and GR3c. In GR2a the extremizer parameter satisfies $b=1-a_*+O(1/L_0)$, since $F(r)-bF(r/b)=(1-b)L_0+O(1)$ uniformly for $b\in[0,1]$ by the same integral bounds for $F$ and boundedness of $b\ln b$. Hence $b\in[1/8,3/4]$ for all sufficiently small $p$, and **GR2b gives $D_*\ge x/16$**. This is the margin needed to retain the endpoint.

Write $m_i=\min(Z_i,t)$. Retaining both nonnegative gains of the preceding $F_*$ comparison (up to an $O(1/L_0)$ error), we obtain
$$
 (t-1/2)^2+|a_*-t|+E(m_G-t Z_G)+E(t-m_C)
 \ \lesssim\ D_* /(x L_0).
 \tag{GR3e}
$$
Indeed the normalized expression equals
$$
 F_*(t,a_*)+4 E(m_G-t Z_G)+3(\min(a_*,t)-E m_C)+O(1/L_0).
$$
The third term is at least $-O(1/L_0)$. In GR3d,
$F_*\ge(1-2t)^2+(3/5)|a_*-t|$ by its two linear slopes. Also $t-E m_C\le |a_*-t|+\min(a_*,t)-E m_C$. The error is absorbed by the margin just proved.

For state zero use GR3a at $x,p$ separately: originally $D(W_i^0\Vert r_i(q))\le-\ln(1-q)\le2q$ at these small priors $q=x,p$. Thus these contributions cost at most any prescribed small multiple of $x$ plus a fixed multiple of $K_i$.

For state one the scores, up to adding constants and uniformly exponentially integrable remainders, are
$$
 X_C=L_0(m_C-t),\qquad X_G=L_0(m_G-Z_G/2).
$$
In fact the remainders have absolute value at most $(3/2)(\ln2+(-l)_+)$ by the proof of GR3c, giving $E e^{|\mathrm{remainder}|/2}\le4$. For any such remainder $Z$,
$|(E_V-E_W)Z|\le\epsilon+C_\epsilon D(V\Vert W)$: for $|\eta|\le1/4$ expand the exponential with absolute remainder at most $\eta^2 Z^2 e^{|Z|/4}$, uniformly bounded in expectation after dividing by $\eta^2$, then use the two signs in BK1. Its weighted error thus costs an arbitrarily small multiple of $x$ plus a fixed multiple of $K_i$.

Finally $|X_i|\le L_0$ and $E X_i^2\lesssim L_0 D_* /x$ by GR3e: use $(t-m_C)^2\le t-m_C$ and
$(m_G-Z_G/2)^2\le2(m_G-tZ_G)+2(t-1/2)^2$. For $\eta=e_0/L_0$, $0<e_0<1$, use $e^v\le1+v+2v^2$ at $|v|\le1$ and BK1 on both signs to get
$$
 |(E_V-E_W)X_i|\le 2\eta E_W X_i^2 + \eta^{-1}D(V\Vert W).
$$
Multiply by $x$ and take $e_0$ small, recalling $L_0=O(1+L_b)$ here. Combining these estimates with $D_*\ge x/16$ proves GR3 on GR3d and completes it everywhere. $\square$

### GR4. Completing the endpoint proof and proving sharpness

Use the **actual** posterior $x$ after an optimal first column $A\ne G$, the actual second choice $C=C(A)$ of that optimal policy, and the unconditional one-column channels $W_C,W_G$. Let $V_i$ denote the conditional channels at that history. Chain rule gives
$$
 I_{V_i}(x)-I_i(x)
 =\sum_t x_t(E_{V_i^t}-E_{W_i^t})l_{it}(x)
    +K_i-D(\textstyle\sum_t x_t V_i^t\Vert r_i(x)).
$$
The last two terms together are in $[0,K_i]$ by data processing. The correction in GR3 for $G$ averages to zero over $A$, by the fixed $(T,Y_G)$ marginal (and $G$ does not depend on $A$). No such cancellation is assumed for $C(A)$. Both $E K_G$ and $E K_C$ are at most the root conditional total correlation $\delta$ by BK3: the root step spends zero, and the next addressed row costs at most the residual. Apply GR3 with $\epsilon=1/8$ to obtain
$$
 3E I_{V_C}(x)-4E I_{V_G}(x)
 \le E[d(x\Vert p)-D_*(x)/8]+O((1+L_b)\delta).
$$
Since $E d(x\Vert p)=I_A(p)$, the same two orders $A,C(A)$ and $G,A$ as in the product proof yield
$$
 G_2\ge \tfrac34 O_2-O((1+\min\{B,\ln(1/p)\})\delta).
 \tag{GR4}
$$
If $A=G$ then the final greedy step optimizes the same problem. A tie in the greedy root therefore causes no difficulty. For the three-way minimum in GR1, $p$ was the rarer state, so $\ln(1/p)\le\ln(1/\pi)$. If $p<d_0$ one also has $O_2\le h(p)\le d_0(1+\ln(1/d_0))$. Otherwise $\ln(1/p)\le\ln(1/d_0)$. Combining gives the upper side including equality at $3/4$. BK5d's lower construction works for every fixed $c>0$ and needs no change.

**Upper barrier, every fixed horizon.** For any fixed $k\ge2$ choose odds $r=(1-p)/p>1$. Provide $k$ conditionally independent decoys, each revealing $T$ with probability $1/k$ and otherwise returning an erasure, and $k$ conditionally independent test columns (all $2k$ independent given $T$). Each test detects state zero with probability $1-r^{-1/k}$ and makes no false detection. A test has gain divided by $p$ equal to
$F(r)-F(r^{1-1/k})<(\ln r)/k<F(r)/k$, since $tF'(t)=L(t)<1$ and $F(r)>\ln r$. Thus greedy uses the decoys on every still informative path, achieving
$$
 G_k=[1-(1-1/k)^k]h(p).
$$
Reading all test columns leaves residual entropy $pF(1)=2p\ln2$, because no detection leaves equal posterior weights. Therefore
$$
 1-(1-1/k)^k\le G_k/O_k\le
 \frac{1-(1-1/k)^k}{1-F(1)/F(r)}
 \longrightarrow 1-(1-1/k)^k .
 \tag{GR4a}
$$
For $k=2$ this proves sharpness. For any fixed $c>3/4$ first fix finite $r$ so that the ratio is strictly below $c$. Mix a small positive amount of input-independent uniform noise into each column separately, preserving conditional independence. The strict gap between decoys and tests persists on all-erasure paths by continuity, and the total possible contribution from the other paths tends to zero as the mixing tends to zero (after a nonerasure their limiting posterior is certain). Equivalently, every subsequential limit among the finitely many greedy trees uses decoys on the positive-probability informative paths of the original experiment. Information of each fixed tree and of the optimum is continuous in these finite tables. Thus a fixed smoothed experiment with finite diameter and fixed positive prior floor has $cO_2-G_2>0$ even at zero TC. This proves all claims of GR1 without requiring infinite likelihood ratios or a zero-probability state for the failure above the cutoff. $\square$

### GR5. Quantitative bounds for arbitrary horizons (not a sharp constant claim)

For $k\ge2$ let $E_{c,k}$ have the same meaning as BK5d at horizon $k$, over arbitrary finite numbers of ports at least $k$, still with a binary target. Put $L_*=\min\{B,\ln(1/\pi),\ln(1/d_0)\}$ and $\rho_k$ as in BK5a. For each fixed $k$ and
$$
 0<c<\rho_k(1+(k-1)17/16),\qquad
 E_{c,k}=\Theta_{c,k}(d_0(1+L_*)).
 \tag{GR5}
$$
The upper constant can be made uniform in $k$ for every fixed $c<1-e^{-16/17}$. At zero TC we have
$$
 G_k\ge \rho_k(1+(k-1)17/16)\,O_k
$$
even with holes. The upper barrier $1-(1-1/k)^k$ from GR4a leaves an unresolved interval for $k\ge3$. For the lower penalty with moving horizons, one has $E_{c,k}\gtrsim_c d_0(1+L_*)/(1+\ln k)$ at every fixed $c>0$ when $k\le d_0^{-1/2}$, and the decoy lower bound $c d_0$ without this restriction.

**Averaged change of prior.** For *any* random posterior $X$ on $[0,1]$ with mean $p\in(0,1)$, write $R(X,p)=\max(F_0,F_1)$ from GR3b. Then $E R(X,p)\le17/16$. To see it, take $p\le1/2$ by reflection. For a number $0\le z\le1$ put $a=\ln(1/p)$ and $b=f(1-p)/p$. The maximum of $-q\ln q-u q$ over all positive $q$ is $e^{-1-u}$. Hence subtracting $(z/p)(X-p)$ from each ratio gives
$$
 E R(X,p)\le\max\left\{
 z+\frac{e^{(1-z)a-1}}a,\quad
 z+\frac{e^{zb-1}-zb}{p b}
 \right\}.
$$
At $p\le1/512$ use $z=1$, $1-p\le b\le1$ and $e^{b-1}\le b+(1-b)^2/2$. The first excess is at most $3/(8\ln512)$, the second at most $p/[2(1-p)]$, both below $1/16$.

For the rest an exact certificate covers $[1/512,1/2]$ with 660 closed intervals, maximum bisection depth ten. At a candidate interval test a common $z$. In the first expression take the larger of the two endpoint values over the enclosure for $a$ (log-convexity of $e^{(1-z)a-1}/a$). In the second use the smallest $b$ since $e^{t-1}-t$ decreases on $t\le1$, and separately the smallest endpoint $p b=f(1-p)$ by concavity. The function $b$ decreases because its derivative is $(p+\ln(1-p))/p^2$. Use the log grid described after GR2c. For a nonpositive exponent $-v$, start at grid integer $S$ and successively multiply by $\lfloor Sv\rfloor/(Sj)$ rounding down for $j=1,\ldots,12$. Divide $S$ by the sum of all thirteen integers for a rational upper bound on $e^{-v}$. For each interval seek a usable $z$ by up to 14 bisections on $[0,1]$, initially testing the midpoint. Increase $z$ if the first exponent may be positive or the first upper bound is below the second; otherwise decrease $z$. The search need not be optimal: accept only if **both** certified upper bounds are below $17/16$, or else bisect the prior interval and recurse. Thus the check certifies the continuum, not a prior grid.

**Application to adaptive acquisition.** At a positive starting history $h$ write $p$ for the local state-one posterior, $U_i^t$ for the current rows, $W_i^t$ for the original ones, $g$ the maximal current one-step gain, $R(h)$ as in BK3. Degenerate posteriors have zero gain. A descendant posterior $X$ at a fixed later depth has mean $p$, keeping stopped paths constant. The current rows $U$ held fixed would give at most $R(X,p)g$ on **any** single address at that descendant by GR3b. In the product case $R(h)=0$, they remain the actual rows. Thus $V_r(h)\le[1+(r-1)17/16]g$.

For general laws, let $l\in(0,1)$ and at the later depth use the address-wise probability reference
$$
 r'_i=(1-l)\sum_t X_t U_i^t+l r_i,\qquad r_i=\sum_t p_t W_i^t ,
$$
with $p_t,X_t$ denoting the two state probabilities. This reference is predictable at the descendant, not an output law selected separately by each hidden state. Use a cap $L=B$ when finite, or $L=\ln(1/\theta)$ retaining both states only if their masses at $h$ are at least $\theta$. In the latter case otherwise use the entire mark entropy $h(p)$, as there are only two states. At retained starts $W_i^t/r'_i\le e^L/l$. Apply BK4's one-step inequality at the actual descendant row $V^t$ and BK5's score comparison to the row $U_i^t$:
$$
 D(V^t\Vert r'_i)
 \le (1+1/\eta)D(V^t\Vert W_i^t)+
 C[D(U_i^t\Vert r'_i)+(1/\eta-1)D(U_i^t\Vert W_i^t)],
 \qquad C=\frac{1+\eta}{1-\eta}e^{2\eta(L+\ln(1/l))}.
$$
The first KL charges sum in expectation to at most $R(h)$ by BK3; the last charges without coefficients are also at most $R(h)$ since the start-state functions are fixed and each address is used at most once. For the middle term use convexity in the reference. The first, weight $1-l$, pays at most $(r-1)(17/16)g$ before weighting, by averaging the prior-change bound. For the weight $l$ term, take the $r-1$ largest nonnegative scores $D(U_i^t\Vert r_i)$ separately in each state and then their union. Extending both states on this union and applying BK5's mixture identity costs at most $2(r-1)g+R(h)$ before weighting. Thus, including the first read evaluated exactly,
$$
 V_r(h)\le H(M_h)+[1+(r-1)C((1-l)17/16+2l)]g
            +[1+(1+C)/\eta]R(h).
$$
Here $M_h$ is either constant or the rare-state mark. At fixed $l$ choose $\eta=a_\epsilon/(2+L+\ln(1/l))$ so $C\le1+\epsilon$. The BK5a prefix recursion and BK5d prior cutoff apply without change, with the displayed coefficient at $r=k$ in place of $4(1+\epsilon)$. First take $l,\epsilon$ sufficiently small, then choose the prior-mark parameter $t$ small if needed. The budget mark uses $\theta=d_0/2$. For the uniform statement use $\rho_k(1+(k-1)X)\ge1-e^{-1/X}$ for $X\ge1$. This proves the upper estimates.

**A lower family also allowing growing horizons.** For bounded $L_*$ use a noisy parity pair and $k-1$ independent decoys as in BK5d. For large $L_*$ suppose $2\le k\le d_0^{-1/2}$. Choose an integer $d=\lceil\max(3,4/c)k\rceil$, let $p=\max(\pi,k d_0)$ and put $L=\min(B,\ln(1/p))\ge L_*/2$. In the BK5d selector construction replace the amplitude by
$$
 s=\frac{d_0}{4p(1+\ln d)},\qquad
 e=s/[d(e^B-1)],\qquad r=s/(1-e)
$$
with $e=0$ if $B=\infty$. The same diameter calculation applies; $s\le1/(4k)$ and $r\le2s$. Hence conditional TC is at most $p d r h(1/d)\le d_0$ since $d h(1/d)\le1+\ln d$. With the selector revealed, only $Y_J$ informs the target; the full information $O_k$ is already attained in two reads and is at least $ps(L-\ln4-1)$ as in BK5d.

Greedy reads only indicators on the all-zero path. Indeed after $m<k$ zeros the posterior is $q=p(1-mr/d)/(1-pmr/d)\le p$. Conditional on state one the selector has relative weights $(1-r)$ on the tested sites and one elsewhere before normalization against uniform; in state zero it stays uniform. The selector gain is at most
$$
 q\,\frac{(m/d)(1-m/d)r^2}{(1-mr/d)^2}
 \le16 q k s^2/d\le 4q s/d
$$
by comparison with the uniform law and the quadratic KL bound. An untested indicator has success probabilities $e,e+s'$ with $s'=s/(d-mr)\ge s/d$. Since $e/s'\le 2e^{-B}$, the same binary entropy increment proof as in BK5d gives at least $q s'(L-\ln6-1)$, strictly larger for large $L$ uniformly in $k$. This verifies the zero path for every greedy tie convention.

Fix its $k$ distinct addresses as a set $S$. A stronger observer can simulate greedy by seeing $J$ first. If $J\in S$, supply all indicators. If $J\notin S$, supply $Y_S$ and reveal the remaining indicators only when $Y_S$ has a hit; otherwise the greedy path is known entirely. Conditional on $J\notin S$ and the actual $J$, the first replies are independent false positives, independent of the target and remaining indicators. Their hit probability is at most $k e$. Thus
$$
 G_k\le (k/d+k e)O_k\le(2k/d)O_k\le(c/2) O_k.
$$
This proves the moving lower bound and the fixed-$k$ version. For fixed $k$ and $k>d_0^{-1/2}$, $L_*\le 2\ln k$ and the decoy lower bound already suffices with constants depending on $k$. $\square$

## 3. Reproducibility and integration notes

I recommend appending Section 2 as an independent strengthening rather than silently replacing BK5d's simpler proof. In a merged manuscript rename the Section 2 heading as GR1; GR2 through GR5 already have proof headings. GR1–GR4 depend on the compact and large-$r$ finite interval certificates, **not** on the 660-interval prior-profile check in GR5. The latter is needed only for the separate higher-horizon estimate. Treat the absence of an exact best factor for $k\ge3$ separately from the now-sharp worst-case two-probe factor. The performance bounds use total correlation under the actual prior, not a pointwise conditional bound at all reached nodes.

I ran both `python -B -X utf8 repro/check_review_greedy.py` and `python -B -s -S -X utf8 repro/check_review_greedy.py`. Both returned:

~~~text
PASS GR1–GR5 | 160 tail intervals, 9638 compact boxes (depth 16), 660 profile intervals (depth 10), 17500 ordered pairs, 36 row perturbations, 174 selector histories, 6 barrier checks
~~~

The scalar and profile interval covers are complete inequality certificates with analytic tail arguments as specified above. The ordered channel pairs, KL decompositions, exact marginal cancellation, finite rare odds, and selector-history comparisons are **additional** finite cross-checks only. In the selector test the implemented upper comparison is the conditional selector's chi-square bound. The large-odds checks use $1+n\ln2\le F(2^n)\le1+n\ln2+2^{-n-1}$ from the integral formula; the convergence proof is analytic. The scripts use only the standard library and checked integer or rational operations. I did not edit author chapters or use an upstream unpublished result.
