# Approximate causal composition: when the order of the very same evidence changes its price

## 1. Operational benchmark for any finite horizon

All sets in this section are finite. A residual experiment $P$ specifies, for each current physical action $a$, a receipt kernel $p_a(x)$ and residual $P_{a,x}$. At depth zero a late query $q$ gives an evaluation mark with distribution $p_q(y)$. A binary auditor chooses a common action, branches on the actual noisy receipt and repeats; at the end it chooses the query and a binary test of the mark. Choices may use its whole observed transcript, never the experiment's identity. A mark can include the true outcome used to score an answer; the plant need not reveal that mark to the agent making the answer. We allow adaptive late queries in this benchmark, so fixed late queries are covered. A problem requiring a query fixed *before* the reads can have smaller distance.

For two such residuals $P,Q$ and nonnegative masses $u,v$ define recursively
\[
 G_0(P,Q;u,v) = \max_q\sum_y(up_q(y)-v q_q(y))_+ ,
 \qquad
 G_{r+1}(P,Q;u,v)
 =\max_a \sum_x G_r(P_{a,x},Q_{a,x};u p_a(x),v q_a(x)).
\]
The common $a$ sits *outside* the sum. The evolving pair of likelihood masses cannot in general be reset to equal weights at each child.

**Operational theorem.** $G_r$ is the largest signed difference $uP(T)-vQ(T)$ over common binary tests $T$. At a leaf mark the positive coordinates; at a node choose one maximizing action and attach the maximizing child tests. Every test is bounded by this recipe by induction, and this gives attainment. Independent randomization cannot improve the supremum. Complementation implies $G(P,Q;u,v)=G(Q,P;v,u)+u-v$; insertion of a third measure under the same test gives a triangle inequality with arbitrary common middle mass. In particular $d(P,Q)=G(P,Q;1,1)$ is an operational pseudometric. With priors $u+v=1$ the optimal probability of a wrong binary discrimination is $u-G(P,Q;u,v)$: call a positive test $P$. For a fixed continuation with payoff in $[0,1]$, the score change is at most $d$ (threshold the payoff and integrate). Thus the excess of any one candidate against any common reference changes by at most $2d$. A supremum over a shared reference class and an infimum over a shared constrained controller class preserve this bound. The factor two is sharp: two actions of equal mean $1/2$ in the second plant have Bernoulli means $1/2-d,1/2+d$ in the first, and the candidate keeps using the first action.

If at each stage $i$ every matched history and available action has conditional row TV at most $\eta_i$ (including a final bound for the query rows), then
\[
 G(P,Q;u,v)\le u-\min(u,v)\prod_i(1-\eta_i).
\]
Indeed $\sum_x\min(up_x,vq_x)\ge\min(u,v)\sum_x\min(p_x,q_x)$ and $1-\mathrm{TV}=\sum\min$. Induction gives the displayed common-prefix bound. This controls perturbations for a **specified common continuation** or a common feasible family; it does not certify an implementation with bounded memory.

**Why a list of scalar errors is not a sufficient statistic.** Even independent rows with identical ordered TV sequence can produce different final TV. For $R\ge2$, $\eta=1/R$, $\delta=R^{-3}$ compare $R$ identical traces of the ternary row pair
\[
 p=(1-\eta-2\delta,\eta+\delta,\delta),\quad q=(p_1,p_3,p_2)
\]
(using one-based coordinates) with $R$ copies of the symmetric binary row with probabilities $(1\pm\eta)/2$ of a one, splitting its other symbol equally into two. Every entry is positive. The first total TV is at least $1-(1-\eta-\delta)^R-R\delta$ by checking whether symbol two ever appears; the preceding upper bound squeezes it to $1-e^{-1}$. The binary affinity is $\sqrt{1-\eta^2}$; multiplying affinities and applying Cauchy–Schwarz to $(\sqrt P-\sqrt Q)(\sqrt P+\sqrt Q)$ bounds the second TV by $\sqrt{1-(1-\eta^2)^R}\le R^{-1/2}$. So not even a function of the ordered TV list approximates both up to an absolute multiplicative factor. The upper bound is a supremum even within strict positivity for prescribed $0<\eta_i<1$, by sending each exceptional baseline $\delta_i$ to zero. The product-TV obstruction is known; see §8. The next statements address a different question: **even if the complete optimal testing risk and every local signal channel are known, what does their arrival order cost to implement?**

## 2. Strictly noisy experiment and the two criteria

Fix $n\ge1$, $N=2^n$ and $2n+1$ reads. The schedule $\pi$ is a public interleaving of $n$ digits of $X$ and $n$ digits of $Y$, preserving most-to-least significant order within each stream. A final tie signal $T\in\{-1,1\}$ comes last. The late question asks for one of two hidden binary targets $H\in\{-1,1\}$ and $V\in\{0,1\}$. The same controller must handle both. Stage-dependent transition tables and a public clock are free; past receipts, action logs, old states and scratch registers do **not** survive between reads. The next physical command is a function of the current label. This is a persistent-label theorem, not a bound on table size, arithmetic time, update locality or energy.

### Margin class

Under correct routing let $z=2(x-y)+t$. Suppose the joint distribution of $H,X,Y,T$ satisfies, with constants $a,A,c,C>0$ and $\kappa>0$ independent of $n,\pi$,
\[
 \frac{a}{N^2}\le p(x,y,t)\le\frac{A}{N^2},\qquad
 \operatorname{sign}\mathbb E[H\mid x,y,t]=\operatorname{sign} z,
 \quad c(|z|/N)^\kappa\le |\mathbb E[H\mid x,y,t]|
       \le C(|z|/N)^\kappa,\qquad |\mathbb E[H\mid x,y,t]|<1 .
\]
The $(x,y,t)$ range is $\{0,\ldots,N-1\}^2\times\{-1,1\}$. No independence of its digits is required. These assumptions are nonempty for every $\kappa$: take uniform mass and conditional mean $\operatorname{sign}(z)(|z|/N)^\kappa/2^{\kappa+1}$. Sampling $H$ first and then the finite word conditional on $H$ by chain disintegration gives a causal noisy source. It needs no observation of the future question, nor a hidden real number inside the controller.

### Genuine common feedback

The first read has a fixed command. Each of the first $L=2n$ reads also carries a cue $Z_i$ from a fresh independent fair hidden beacon $W_i$ through a binary symmetric channel with crossover $1/4$. The next command $a_{i+1}$ is a bit. If it equals $Z_i$, the next canonical digit (or $T$) is read as generated; otherwise the instrument returns an independent fair replacement instead. One may generate canonical signals internally in their scheduled order, including unobserved ones; these are *noisy observations of H*, not noiseless target bits. The public output has full support conditional on either target and the beacons for every fixed command sequence. Given the canonical pre-noise record one can simulate any garbled policy with independent coins. In particular an incorrect route really degrades the primary sensor, not merely an auxiliary score.

Independently $V$ is fair. At the final read the instrument returns $D$ with
\[
 \Pr(D=V\mid W,a)=\frac9{16}+\frac1{4L}\sum_{i=1}^L {\bf 1}\{a_{i+1}=W_i\}.
\]
A running integer count suffices. Conditional on the observable trajectory and the controller coins, the hidden beacon matches its cue with probability $3/4$: the other observed signal symbols and route choices depend on the beacon only through that cue. Marginally $D$ is fair even conditional on the canonical record, all cues and commands. It reveals nothing further about $H$ or the beacons. With $k$ cue disagreements the posterior success of answering $D$ is exactly $3/4-k/(8L)\ge 5/8$. The best common full-history policy follows each cue, gives $D$ for $V$ and $\operatorname{sign} z$ for $H$. It has $V$ risk $1/4$, and the minimum possible $H$ risk by the preceding garbling simulation. This reference knows neither the hidden variables nor the late question early. To attain its $V$ risk, all routes and the $V$ answer are therefore forced, almost surely. Strict support makes this every observable path for deterministic policies. Even without the $V$ criterion, throwing away the last tie signal increases $H$ risk when $X=Y$, a positive-probability event.

**Average excess** compares the probability of a wrong $H$ answer to that reference. We initially require exact $V$ performance. **Pathwise excess** is the largest, over full observed records under correct routing, of the conditional probability of a wrong $H$ answer minus its full-history conditional minimum. This is a posterior regret, *not* an indicator of unlucky hidden noise. We still require exact $V$. When the candidate randomizes, the risk averages over its independent coins **inside** each record before taking the largest such value. Because routing is forced, the coins are independent of the observable record. Counting a public independent randomness tape as free only strengthens the lower bounds; no such tape is needed for the upper bounds. We do not grant an addressable random-tape head that can carry information across the cut.

## 3. The schedule is a geometric memory profile

Write $(i_s,j_s)$ for the numbers of $X,Y$ digits consumed at cut $s$ before $T$. Define
\[
 d_b(\pi)=\max_{s=1}^{2n}|\min(i_s,b)-\min(j_s,b)|,\qquad 0\le b\le n.
\]
This counts the largest number of unresolved leading digits at resolution $b$. It is nondecreasing and $1$-Lipschitz in the integer $b$. Let $B$ count the ceiling of the log base two of the maximum number of simultaneously available stage labels, including the routing cue and a terminal label for the two answers. Terminal capacity four suffices.

**Theorem.** For $0<\varepsilon<1$, in the margin class,
\[
 \begin{aligned}
 B_{\rm avg}^*(\varepsilon)&=d_{b_{\kappa+1}}(\pi)+O(1),\\
 B_{\rm path}^*(\varepsilon)&=d_{b_{\kappa}}(\pi)+O(1),\\
 b_\gamma&=\min\{n,\lfloor\log_2(1/\varepsilon)/\gamma\rfloor\}.
 \end{aligned}
\]
The constants depend only on $(a,A,c,C,\kappa)$, not on the number of reads or the interleaving. The first formula also holds if **both** queries have average excess allowance $\varepsilon$. At zero error there is an exact stage answer: after $i,j$ digits, the minimum labels per observed command are
\[
 2^{|i-j|}+2\,{\bf1}_{\min(i,j)>0}.
\]
Total nonterminal names are twice this; the terminal needs four. For arbitrary preassigned command libraries the exact per-command count, not just its sum, matters.

**Construction.** For clarity orient a cut toward the more advanced stream, say $i\ge j$; take $i,j$ clipped at $b$ when truncating. Let $A_i,B_j$ denote prefix integers. Set $p=2^{i-j}$, $k=A_i-pB_j$. The residual at that cut is encoded by
\[
 \operatorname{clip}_p(k)=\min(p,\max(-1,k)).
\]
The cases $-1$ and $p$ lock the sign. When the more advanced side gets bit $u$, replace $(p,k)$ by $(2p,2k+u)$, clipping again. When the lagging side gets bit $v$ and $p>1$, replace it by $(p/2,k-vp/2)$, clipping again. At equality, changing orientation just negates the clipped number. A digit beyond the prescribed resolution does not change the comparison state, but always updates the routing cue. This is a single legal controller with at most $2(2^{d_b}+2)$ intermediate names plus a four-name terminal library. At equality use the final $T$, with orientation restored. No digit is ever kept in a real-valued register or reacquired.

For exactness, at a cut oriented toward $X$, the pending integer gap is $k h + u-v$, where $h=2^{n-i}$, $0\le u<h$, $0\le v<ph$. Values $k<0$ or $k\ge p$ force the two signs. Every $0\le k<p$ is attainable; both outside signs occur exactly when $j>0$. All distinct clipped residuals can be separated by a common suffix: take $u=0$ and for the smaller $k\ge0$ use $v=kh,T=-1$; for $k=-1$ use $v=0,T=1$. Swap coordinates and negate the tie bit if necessary. The future cues and $D$ can all be identical on the two paths. Neither command can substitute for the other because the $V$ criterion forces the present cue. This is the prescribed-response gluing criterion specialized to an explicit arithmetic state, with matching necessity. A randomized exact policy is exact for almost every tape on the finite set of positive paths.

**Truncated errors.** A wrong answer is possible only when the first $b$ digits agree. There are $2N^2\,2^{-b}$ such atoms counting the two tie signs, and there $|z|\le2N2^{-b}$. Thus the average excess is at most $2^{\kappa+1}AC\,2^{-(\kappa+1)b}$, the pathwise at most $2^\kappa C\,2^{-\kappa b}$. At $b=n$ both are zero. There is no accumulated round-by-round distortion.

## 4. Converse at a cut, including randomization

Take a cut realizing $d_b>0$, oriented toward $X$. Put $i'=\min(i,b)>j$, $P=2^{i'-j}$, $h=N/2^{i'}$. For each fixed leading $j$-digit string $w$ and each residue $r<h$, isolate rows
\[
 X=wPh+uh+r,\qquad 0\le u<P .
\]
Only suffixes where $Y$ begins with the same $w$ are needed. The rows use the **same future** unobserved $X$ digits even when $i>b$; bits after $i'$ already seen are fixed within this group too. There are $G=2^j h=N/P$ disjoint row groups. All thresholds inside the shared $Y$ block of length $Ph$ are available as suffixes. For the opposite orientation swap the streams, negate $T$, and invert the answer. The margin bounds are unchanged.

### Average risk

Give the decoder the group, all remaining digits, the cues, $D$ and a fixed independent random tape. For any label, on internal thresholds $\ell$ use $Y=\ell,T=-1$. The prescribed positive answers for row $x$ are precisely $\ell<x$. Subtract the block origin from $x,\ell$. If an arbitrary decoder says positive at a set $S$ of thresholds, put $a_S=|S|$. At least $|x-a_S|$ errors occur on the surplus or deficit side. On one side the odd score magnitudes are distinct, beginning at one. Thus
\[
 \text{row cost in margin units}\ \ge
 F_\kappa(|x-a_S|),\qquad
 F_\kappa(d)=\sum_{k<d}(2k+1)^\kappa\ge d^{\kappa+1}/2 .
\]
This last bound counts the at least $d/2$ odd terms of size at least $d$. Equality in the first inequality holds for the threshold set $[0,a_S)$. Crucially, an arbitrary decoder cannot evade the bound by being nonmonotone.

With $m\le P/2$ available labels, at most $m$ rows are within **strict** distance $h/2$ of their respective centers, since rows are $h$ apart. At least $P/2$ others incur at least $(h/2)^{\kappa+1}/2$ each. Sum over $G$ groups, multiply by the individual atom and margin factors $ac/N^{\kappa+2}$ and finally average over independent tapes and cues. This yields
\[
 \Delta_{\rm avg}\ \ge\ \frac{ac}{2^{\kappa+3}}(h/N)^{\kappa+1}
 \ \ge\ \frac{ac}{2^{\kappa+3}}\,2^{-(\kappa+1)b}.
\]
The same conclusion with $m$ interpreted as total labels works even when routes are not forced: fix all independent replacement coins and simulate the candidate on the canonical streams. Marginally $D$ can be generated by an independent fair coin when evaluating $H$ alone. The simulation still has at most $m$ possible labels at this cut. It may use free common coins independent of the canonical stream, never a side channel transmitting the omitted prefix. Thus relaxing the $V$ constraint does not break this average lower bound.

### Pathwise risk, including randomized labels

For a deterministic controller, two merged rows differing by at least $h$ conflict at a midpoint threshold of odd score magnitude at least $h/2$ on either row. With randomization an adversary cannot pick the bad row after seeing a private coin. A separate argument avoids this quantifier error.

Condition on one group and one fixed complete sequence of cues and $D$. Under exact $V$ performance all those records have positive probability and routing is forced. Given the cut label and independent coins shared for the purpose of a **hypothetical decoder**, reconstruct the row index $u$ by balanced binary search among $P$ rows. Each internal node splits at a rank $s$ (indices $<s$ versus $\ge s$). Replay a continuation from that *same label* with $T=-1$ and
\[
 Y=wPh+(s-1)h+\lfloor(h-1)/2\rfloor .
\]
This reconstruction is a converse device, not permission for the physical agent to reread. Its ideal answer tells whether $u\ge s$. The score magnitude is at least $h|2u+1-2s|/2$. For fixed $u$, on its correct search path there are at most two splits with
$2^a\le |2u+1-2s|<2^{a+1}$:
a node of size $2^{q+1}$ gives magnitude $<2^{q+1}$, and its midpoint is divisible by $2^q$. Hence $q\ge a$ and $2s$ is a multiple of $2^{a+1}$. An open interval of radius $2^{a+1}$ about the odd integer $2u+1$ has at most two such multiples. Midpoints on the path are distinct.

If the worst posterior regret after averaging independent coins is at most $\varepsilon$, each comparison on the **fixed ideal path** fails with probability at most $\varepsilon(2N/h)^\kappa/(c|2u+1-2s|^\kappa)$. The first incorrect comparison must occur on that fixed path; no independence of the different replays is needed. Union bounding over these dyadic annuli gives reconstruction success at least
\[
 1-\frac{2^{\kappa+1}}{c(1-2^{-\kappa})}\varepsilon(N/h)^\kappa .
\]
For each fixed coin tape an $m$-label code reconstructs at most $m$ of the $P$ indices. Average *uniformly over the hypothetical row index*, then over the tape: if $m\le P/2$,
\[
 \varepsilon\ge \frac{c(1-2^{-\kappa})}{2^{\kappa+2}}(h/N)^\kappa
 \ \ge\ \frac{c(1-2^{-\kappa})}{2^{\kappa+2}}\,2^{-\kappa b}.
\]
The uniform weighting is legitimate because the input guarantee is per record, not a prior average. Finite alphabets and a finite horizon let one regard randomized behavior as a mixture of deterministic tapes with shared time-indexed randomness; internally retained randomness must fit the same labels. No coin-dependent history can be stashed in a free pointer.

**Inversion.** For either exponent $\gamma$, the upper construction at $b_\gamma+O(1)$ (capped at $n$) meets the tolerance, and at $b_\gamma-O(1)$ the lower bound forces more than $2^{d_b-1}$ names whenever $d_b>0$. If a shifted index falls below zero, the desired lower bound is constant. Since $|d_{b'}-d_b|\le|b'-b|$, this proves §3 uniformly.

## 5. Closed finite frontier for a logistic family

For $r>1$ let $s=\ln r$, with $\lambda=Ns$ in a fixed compact subinterval of $(0,\infty)$. The audit uses $r=1+1/N$. Conditional on fair $H=h\in\{-1,1\}$, digit position $j$ of $X$ independently has probability proportional to $r^{h(2b-1)2^{n-j}}$ for $b=0,1$; use the opposite exponent for $Y$. Independently $T=t$ has probability proportional to $r^{ht}$. The normalized atoms are
\[
 \Pr(H=h,X=x,Y=y,T=t)=\frac{r^{h(2(x-y)+t)}}{2Z},\quad
 Z=(r+r^{-1})\left(\frac{r^N-r^{-N}}{r-r^{-1}}\right)^2.
\]
This follows by factoring $r^N-r^{-N}$ into the dyadic product. All bit-aligned conditional probabilities are bounded away from zero and one on the compact $\lambda$ range. The margin is $\tanh(s|z|)$ and the marginal atom mass $\cosh(sz)/Z$, so §2 holds with $\kappa=1$. Correct routing yields the same entire canonical signal law up to reordering under every schedule; in particular the signed testing value for **every starting prior** is the same. In that last testing comparison, $H$ is the binary experiment index, not a mark handed to the test: take a neutral terminal mark, and discriminate from the observations alone. Incorrect routes only garble this signal. Equal unrestricted testing values do not identify an online label budget.

Suppose the order is all $X$ then all $Y$, with exact $V$ and $m$ labels per command. At the central cut, temporarily relax *all* downstream storage and compute the minimum excess. Define
\[
 g(k)=r^{2k+1}-r^{-(2k+1)},\qquad
 F(d)=\sum_{k<d}g(k)=\frac{(r^d-r^{-d})^2}{r-r^{-1}} .
\]
The last identity telescopes. Each internal boundary $\ell=0,\dots,N-2$ appears twice, as $(y,t)=(\ell,-1),(\ell+1,+1)$, with signed score $2(x-\ell)-1$. The two external boundaries have fixed correct answers. For each internal copy an error costs $g(k)/(2Z)$, with $k=x-\ell-1$ on the positive side and $k=\ell-x$ on the negative side. The arbitrary-decoder reduction of §4 applies with $g$ in place of the power function. Even allowing different decoding sets for the two copies cannot defeat either individual bound.

For any $m$ centers on the integer grid, at most $m(2k+1)$ of the $N$ rows can be within distance $k$. Sum the resulting tail counts against $g(k)$. Partitioning into contiguous cells with sizes differing by at most one and choosing an integer median in each cell attains **all** these tail bounds simultaneously: the tail in a cell of size $q$ is $(q-(2k+1))_+$, and adjacent sizes have no integer strictly between them. The two copies use the same centers. The exact relaxed average optimum for every $1\le m\le N$ is
\[
 \boxed{\Delta_m=\frac1Z\sum_{k=0}^{N-1}(N-m(2k+1))_+\,g(k).}
\]
This also holds for randomized policies and total capacity $2m$ split arbitrarily among the two commands: condition on a coin tape and cue, then apply convexity in $m$ of the positive-part sum and the fair cue law. The argument grants the decoder all cues and their tape; no extra randomness can improve the lower bound.

For deterministic pathwise regret put $q_*=\lceil N/m\rceil$, $r_*=\lfloor q_*/2\rfloor$. Some label merges a class of diameter at least $q_*-1$. A common midpoint threshold forces margin magnitude at least $(2r_*-1)_+$ in score units on the mistaken endpoint. More explicitly, for endpoints $x<x'$ use $\ell=x+\lfloor(x'-x-1)/2\rfloor$. Conversely the balanced median construction has maximum displacement $r_*$; any wrong decision then has $|z|\le 2r_*-1$. Hence
\[
 \boxed{\Delta^{\rm det,path}_m=\tanh\!\big(s(2r_*-1)_+\big).}
\]
A total of $2m$ names cannot beat this because at least one command has at most $m$ names. The formula is for deterministic policies; §4 supplies a rate, not this exact constant, under averaged randomization.

**Online attainment, not just a genie lower bound.** For $m=2^b$, $4\le m\le N$, let $q=N/m$. While reading $X$, keep its top $b$ digits, ignoring the rest for the comparison. Its center is those digits followed by the common public suffix representing $\lfloor(q-1)/2\rfloor$. While reading $Y$, lock a sign at the first differing digit, or keep just the unmatched digits. After $j\ge1$ digits of $Y$ there are at most $2^{\max(b-j,0)}+2\le m$ comparison states. Append the current cue while nonterminal. After $T,D$ form the final two answers. Thus **the same online machine attains both boxes**, with no real register and no query leakage. For general non-dyadic $m$ the boxes are relaxed cut formulae; no assertion of exact $m$-state online attainability there.

For fixed $\lambda$ and dyadic $m\ge4$, as $n\to\infty$,
\[
 \Delta_m\longrightarrow\frac{m\sinh(\lambda/m)-\lambda}{2\sinh^2\lambda},
 \qquad
 \Delta^{\rm det,path}_m\longrightarrow\tanh(\lambda/m).
\]
Indeed $F(d)=2\sinh^2(sd)/\sinh s$; substituting the balanced-cell sum gives a Riemann integral over each cell with its centered representative. The integral is evaluated in §6. Taking $m\to\infty$ *after this limit* gives leading constants $\lambda^3/(12\sinh^2\lambda)$ on $m^{-2}$ and $\lambda$ on $m^{-1}$. This is not a uniform relative estimate near $m=N$, where both errors vanish.

## 6. Continuous source interpretation

For fixed $\lambda>0$, two independent continuous readings conditional on $H=h$ with densities on $[0,1]$
\[
 f_h(x)=\lambda e^{h\lambda(2x-1)}/\sinh\lambda,
 \qquad f_{-h}(y)
\]
have **exactly** the logistic digit laws of §5 at every finite resolution when $r=e^{\lambda/N}$. Integrate over a dyadic cell to verify this. The extra noisy tie bit uses strength $\lambda/N$ and is a resolution-specific final probe; it is not hidden in the continuous source.

For comparison, take a continuous block handoff: observe $X$ as a real **once**, pass one of $m$ labels to the $Y$ read, compare, and keep the two terminal answers. The same routing cue mechanism can be used, with $L=1$ and exact $V$; a bad route replaces the second signal by independent uniform noise. This is a limit interpretation of the blocked schedule, not a finite-precision implementation of access to a real sample. For any label with measurable positive-decision set $S\subseteq[0,1]$ of length $a$, moving its decisions to $[0,a)$ reduces the row loss at every $x$: there is at least $|x-a|$ length of mistakes on one side of $x$, and the weight increases with distance, so the nearest such interval is best. More explicitly the set outside that interval has at least the length of the missing part within it, and pointwise no smaller weight. The row optimum is
\[
 \frac{\lambda^2}{\sinh^2\lambda}\int_0^{|x-a|}\sinh(2\lambda u)\,du
 =\frac{\lambda}{\sinh^2\lambda}\sinh^2(\lambda|x-a|).
\]
At most $2mu$ length is covered at distance $u$ by $m$ centers. Integrating tails against this increasing row cost, equal intervals with midpoint centers attain the minimum. Their total is
\[
 \frac{2m\lambda}{\sinh^2\lambda}\int_0^{1/(2m)}\sinh^2(\lambda u)\,du
 =\frac{m\sinh(\lambda/m)-\lambda}{2\sinh^2\lambda}.
\]
For deterministic essential worst regret the answer is $\tanh(\lambda/m)$. A cell of length at least $1/m$ has essential diameter at least $1/m$. For any smaller diameter choose positive-measure subsets near opposite ends and a positive-length interval about their midpoint. Decisions on that middle interval must misclassify a positive-measure subset of one side at essentially half the separation. Letting the separation increase to $1/m$ proves the lower bound; midpoint cells attain it. No numerical device claim is intended.

## 7. Experimental prediction and scope

At $n=8$, $r=257/256$ there are 17 strictly noisy reads and the same late questions. Hold $V$ at its reference and give eight total intermediate names, i.e. four per command. Interleaving $X_1,Y_1,\ldots,X_8,Y_8$ attains exact $H$ performance. Sending the same bits in two blocks requires **512 intermediate names** for exactness. With eight instead, even the best average excess is $0.003781985173$ (about $0.3782$ percentage points); even the best deterministic maximum conditional excess is $0.240791676243$ (about $24.08$ points). The same controller achieves both. A test that only looks at a mean can therefore pronounce the blocked implementation nearly unchanged while leaving a large class-boundary liability.

A diagnostic protocol suggested by the theorem is to **hold the signal channels and complete-history scorer fixed, vary only the point where evidence can be paired, and record conditional errors near the comparator boundary as well as overall error**. This is a prediction for the paper's controlled experiment. It is not a measurement on RF recordings or a statement that arbitrary ordering helps a deployed host. The aggregate impossibility in §1 uses *identical ordered TV lists*. The order-price example in §§3–5 uses the *same multiset of channels and full-history value*, not identical ordered channel lists. The distinction is deliberate.

This builds on the fixed-residual compiler in [finite read gluing](https://github.com/20171806011/EM-FloatFormer/tree/7a4d0c2e887582ec761d1db3f169c47ba837d19f/research/causal-finite-read-gluing). Here the order-dependent optimum under an error allowance is derived directly, rather than enumerating candidate strategies or treating a scalar perturbation bound as a memory theorem. The all-depth testing recursion is general; the two-sided resource laws concern order-preserving digit streams with a regular comparison boundary, a public clock, positive noisy channels and the stated late-query criteria. They do not solve general nonunique control, arbitrary digit permutations within a stream, all continuous sources, unequal computation budgets, general approximate common-action gluing or a universal LV5 theorem.

## 8. Prior context and verification boundary

No priority claim. Classical precedents matter:

- [Naghshvar and Javidi, *Active sequential hypothesis testing*](https://arxiv.org/abs/1203.4626) give a decision-theoretic active testing framework. The finite max/sum recursion and common-test comparison in §1 are baseline machinery, not a novelty claim.
- [Kontorovich, *On the tensorization of the variational distance*](https://arxiv.org/abs/2409.10368) treats what one can infer from a vector of one-coordinate TVs and the unavoidable worst-case gap. Our elementary full-support product example illustrates that obstruction.
- [Bryant, *Symbolic Boolean Manipulation with Ordered Binary-Decision Diagrams*](https://www.inf.ed.ac.uk/teaching/courses/propm/papers/bryant92symbolic.pdf) explains the sensitivity of ordered diagram size to variable order. The exact comparator order effect by itself is not claimed as new.
- [Misra, Goyal and Varshney, *Distributed scalar quantization for computing*](https://dspace.mit.edu/entities/publication/c461364c-b03e-4018-8d2e-7665742d340f) provide related function-sensitive quantizer context. The finite risk formula is obtained here directly by threshold tails.

**Lean scope.** §1: weighted causal-test domination and attainment for every finite depth, comparison, symmetry under normalized overlap, common-prefix envelope and fixed-reference transfer. §§3–4: clipped update identities, tag capacity, saturation, common distinguishing continuations, monotonicity and Lipschitz bound for $d_b$, arbitrary-decoder reduction, separated-grid packing, cut summation and deterministic midpoint obstruction. Under randomization: midpoint scaling, dyadic-annulus cardinality conditional on the stated divisibility property, and average decoding count. §5: logistic increment identities, arbitrary finite-grid tail lower bound for every decoder, exact balanced optimum for equal cell sizes $m\mid N$. Also the affine cue target penalty arithmetic. See the indexed [kernel log](evidence/kernel.txt) and source. **Written, not end-to-end formalized:** probability disintegration and garbling, event/replay assembly and union bounds, variable margin exponent integration and inversion, constructing the complete controller from the update laws, the full arbitrary-remainder median formula, continuous limit and asymptotic claims. The fresh Lean run does not certify those steps as entire theorems.

**Exact finite audit.** [CPU log](evidence/rational.txt) covers direct joint summation over hidden beacons, the weighted Bellman example, finite product TVs, per-layer counts from suffix truth tables independent of the clip arithmetic, exhaustive small cut partitions with unrestricted suffix optimization and explicit dyadic streaming controllers, and binary-search annulus checks. It is evidence at those finite sizes, not the unbounded proof.
