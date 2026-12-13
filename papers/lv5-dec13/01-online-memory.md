# Online Memory Beyond Predictive Rank

## Abstract

How many states does a predictor need if it must update its memory one observation at a time? We compare two binary processes for which every nontrivial past–future probability matrix has real rank two. To predict the probability of the next bit within $1/16$ on every history through time $T\ge1$, a deterministic clocked machine needs two states for the Markov process and exactly $\lfloor T/2\rfloor+2$ for a mixture of two coins. Re-encoding the full history separately at each time costs at most three messages. For the mixture, replacing the uniform guarantee by a source expectation at each time reduces the required width to three for all $T\ge3$. Requiring equal reports on equal posteriors then raises the width to $\Theta(\sqrt T)$ if imposed only at the deadline, and to $T/4+O(\sqrt T)$ if imposed throughout. We also study an irreversible memory in which every run ends with the same array. Saving one of $2k$ cells for a $k$-bit streaming address costs exactly two probes during writing and one additional probe at the query, for $k\ge3$. These results separate the cost of describing a decision at a given time from the cost of reaching a suitable memory state through legal updates.

## 1. Two ways a small description can fail

A coin is selected once, fairly, from two coins with head probabilities $1/4$ and $3/4$. After a long run of heads, there is little doubt which coin was selected. A short message can describe the next prediction to good accuracy. But if the next observations are tails, the time at which the evidence returns to balance depends on *how many* excess heads there were. A predictor that forgot this number cannot always repair its decision by waiting for new data.

There is a second obstruction even when every distinguishing bit can fit in memory. Suppose a writer receives a binary address one bit at a time and must mark a fresh cell after each bit. The set of marked cells at a later query can encode an address. Yet the first mark, made before most of the address is known, rules out some of the available sets. Counting all legal sets at the query can therefore give the wrong feasibility answer, even with unlimited opportunities to read the marks.

We give exact results for these two finite interfaces. Both admit the following simple test: whenever two prefixes have the same accessible state at the same time, supplying a common suffix produces the same future behavior. The converse requires a construction. For prediction we exhibit a statistic closed under the allowed updates. For irreversible writing we show that the available states cannot always be reached, and prove a strict lower bound on the cost of generating them.

**Relation to earlier work.** Predictive state representations use real-valued predictions to describe a dynamical system [1]. Our rank comparison concerns the number of distinct *finite* states needed by a recursive encoder, without charging for its public clock. Cover [2] and Koplowitz [3] studied time-varying finite memory for hypothesis testing. Here the target is the conditional probability itself, with a numerical loss bound from the first observation onward. In particular, we do not claim that learning a coin bias with a constant number of time-dependent states is new. Our second model uses the irreversible binary cells of write-once memory [4], but fixes one write per arriving bit and charges the writer and the reader separately for inspecting old cells.

## 2. Prediction model

For a binary string $x$ let $t=|x|$, let $K(x)$ count its ones, and write $d(x)=2K(x)-t$. At time $t$ the target is

$$
p(x)=\Pr(X_{t+1}=1\mid X_{1:t}=x).
$$

A deterministic machine with $w$ state names starts in a fixed state and uses

$$
s(xb)=U_t(s(x),b),\qquad q(x)=R_t(s(x))\in[0,1].
$$

The tables may depend on a known horizon $T$. The same tables serve every history. The time index is free, reports cannot be read back, and there is no other persistent register or randomness. Width $w$ counts names, so a fixed-length register needs $\lceil\log_2 w\rceil$ bits. Neither arithmetic precision inside a table nor program size is charged.

We impose either **uniform error**, $|q(x)-p(x)|\le\varepsilon$ for every $|x|\le T$, or **mean error at each time**,

$$
R_t^{\mathrm{av}}=\sum_{|x|=t}\mu(x)|q(x)-p(x)|\le\varepsilon
\quad(0\le t\le T),
$$

where $\mu(x)$ is the source probability of $x$. This averages over neither the report times nor the controller. The target is not the realized next bit. A **snapshot** encoder, used only for comparison, sees the entire prefix anew at the selected time; its cost is the number of messages sent to that time's reader, not the amount of persistent storage between snapshots.

For the **mixture**, write $L,H$ for the conditional laws of the low and high coins. Then

$$
L(x)=\frac{3^{t-K(x)}}{4^t},\qquad H(x)=\frac{3^{K(x)}}{4^t},
\qquad \mu(x)=\frac{L(x)+H(x)}{2}.
$$

Bayes' rule gives the high-coin posterior $\pi_d=3^d/(1+3^d)$ and the target

$$
p(x)=h(d(x)),\qquad h(d)=\frac14+\frac12\pi_d.
$$

Our **Markov control** starts with a fair bit and repeats the previous bit with probability $3/4$. Both sources give every finite word positive probability.

### Theorem 1. Rank and exact worst-history width

For either source, for all $t,n\ge1$, the conditional matrix with entries $\Pr(y\mid x)$, $|x|=t$, $|y|=n$, has real rank two. The joint matrix has the same rank. At $\varepsilon=1/16$ the Markov control needs exactly two recursive states for $T\ge1$. For the mixture the minimum number of reachable states at time $t$, with $r=T-t$, is

$$
N(t,r)=\min\{t+1,\ r+2+((t+r+1)\bmod 2)\}.
$$

One recursive machine attains these minima simultaneously. Its optimal peak width is $1$ at $T=0$ and $\lfloor T/2\rfloor+2$ for $T\ge1$. By contrast, the mixture's snapshot width is two at odd times and three at positive even times.

**Proof.** For the mixture the joint row is $(L(x)L(y)+H(x)H(y))/2$ as a function of $y$. For the Markov control the conditional row depends only on the last bit of $x$. Rank is therefore at most two; positive row scaling relates the joint and conditional matrices. In either source, summing the columns beginning with 1 gives different next-bit probabilities on the all-zero and all-one pasts. Two distinct probability rows cannot be proportional. Tracking the last bit solves the Markov problem exactly, and one state cannot cover $1/4$ and $3/4$ at time one.

For a mixture snapshot, report $5/16$, $1/2$, or $11/16$ according as $d$ is negative, zero, or positive. Since $h(-1)=3/8$ and $h(1)=5/8$, the error never exceeds $1/16$. Scores $-1,1$ force two messages at odd times; scores $-2,0,2$ have adjacent target gaps $1/5$ and force three at positive even times.

For recursive prediction define

$$
C_r(d)=\max\{-r-1,\min(r+1,d)\}.
$$

A sufficient state is $C_r(d)$. Indeed, for every suffix $z$ of length at most $r$,

$$
C_{r-|z|}\big(C_r(d)+d(z)\big)=C_{r-|z|}\big(d+d(z)\big).
$$

A score clipped at the upper endpoint cannot fall below the next upper endpoint even if every new bit is zero. The lower endpoint is symmetric. In particular, a one-bit update uses only the old state, the new bit and the clock. Read the exact target for interior values, and the two sign-based estimates above at the endpoints.

Conversely, consider two scores $a<b$ at the same time with $C_r(a)\ne C_r(b)$. Then $a\le r$, $b\ge-r$, and $b-a\ge2$ by parity. Clip $-a$ to $[-r,r]$, obtaining $s$. A common string of $|s|$ identical bits realizes this displacement. Now $a+s\le0\le b+s$. The target gap is at least $1/5$: one score is at least two from zero, or the pair is $-1,1$. This exceeds $2\varepsilon$. Equal old states would imply identical reports on this continuation, which is impossible. Hence every admissible state determines the clipped score on reachable histories.

The $t+1$ possible scores are $-t,-t+2,\ldots,t$. Clipping removes $\max(0,\lfloor(t-r-1)/2\rfloor)$ redundant names at each end. This gives $N(t,r)$. Relabel the surviving scores consecutively at each public time and apply the update just proved. For $T=2m+1$ the width curve is $\min(t+1,T-t+2)$; for $T=2m>0$ it is $\min(t+1,T-t+3)$. Each peaks at $m+2$ at $t=m+1$. $\square$

At $T=8$ the successive widths are $1,2,3,4,5,6,5,4,3$. A three-symbol description suffices at the deadline but cannot be maintained through the earlier cuts. The excess over a snapshot is linear in **states**, logarithmic in **bits**.

### Why a distributional distance can be misleading

For scores $m,m+2$ attainable at the common time $m+2$, $m\ge1$, every common test of a finite future with values in $[0,1]$ has an expectation gap at most

$$
\pi_{m+2}-\pi_m
=\frac{8\cdot 3^m}{(1+3^m)(1+9\cdot 3^m)}\le3^{-m}.
$$

This follows by subtracting the two mixtures of the same future laws. Yet after the common, positive-probability suffix of $m$ zeros the target gap is $h(2)-h(0)=1/5$. The discrepancy is precisely at the cut boundary: these histories merge at remaining horizon $m-1$ and separate at $m$. The uniform specification demands accuracy even after conditioning on such a rare event.

## 3. Mean error and the role of stopping

### Theorem 2. Exact mean width

At $\varepsilon=1/16$ the minimum recursive width for the mixture is $1$ for $T=0$, $2$ for $T=1,2$, and $3$ thereafter. One three-state machine works for every time. The Markov control still requires exactly two states at positive horizons.

**Construction.** Use names $L_0,M_0,H_0$ in increasing order, initially $M_0$. A step up or down saturates at the endpoints. The first two write columns specify the update on the bit just received; the last column gives the three reports after that update.

| Time | Bit 0 | Bit 1 | Reports in state order |
|:---:|:---|:---|:---|
| 0 | — | — | $1/2,1/2,1/2$ |
| 1 | set low | set high | $3/8,1/2,5/8$ |
| 2 | down | up | $3/10,1/2,7/10$ |
| 3 | hold | up | $15/56,3/8,5/8$ |
| 4 | down | hold | $3/10,1/2,7/10$ |
| 5 | hold | up | $1/4,1/4,3/4$ |
| $\ge6$ | hold | hold | $1/4,1/4,3/4$ |

For a word with $k$ ones, its contribution at report $q$ is

$$
\frac{\left|(3^{t-k}+3^k)q-(3^{t-k}+3^{k+1})/4\right|}{2\cdot4^t}.
$$

Summing through time five gives $0,0,0,3/128,33/1280,115/2048$. For example, at time five the numbers of words in the three states, in order of increasing $k$, are $(1,4,0,0,0,0)$, $(0,1,10,1,0,0)$ and $(0,0,0,9,5,1)$. The loss mass of a word reported as $1/4$ is exactly $H(x)/4$, and that of a word reported as $3/4$ is $L(x)/4$. Each mass is the sum of the two child masses if the endpoint is held fixed. Consequently the risk is exactly $115/2048<1/16$ forever after time five.

**Converse.** At the third cut multiply targets by 56 and word probabilities by 32. For counts $0,1,2,3$ the scaled targets are $a=15,b=21,c=35,d=41$; the *per-word* weights are $7,3,3,7$. There are three words of each middle type. We count unit-weight copies.

With only two reports, a quartet $a,b,c,d$ costs at least 12 in scaled absolute loss. A shared report across the central gap costs at least 14; otherwise each side uses one report and costs at least 6. If three copies each of $b,c$ must all share a report, these six copies together with one $a,d$ each cost at least 48. Two $b,c$ pairs pay 28. Either the outer targets share a report and pay 26 more, or one shares the middle report and can be paired with the opposite middle target for at least 20 more.

At time two two of the prefixes $00,01,11$ must coalesce. If adjacent in this list, appending a common bit forces one word of type $b$ and one of type $c$ to share a report. These have weight three each. The preceding bound and six remaining quartets give $48+6\cdot12=120$. If $00,11$ coalesce, common extensions force $a,c$ and $b,d$ to share reports in pairs, giving at least $3(20+20)=120$. Thus

$$
R_3^{\mathrm{av}}\ge\frac{120}{32\cdot56}=\frac{15}{224}>\frac1{16}.
$$

The bound is attained by storing the first bit, taking AND with the second, then OR with the third. Report pairs at times one through three are $(3/8,5/8)$, $(1/2,7/10)$ and $(15/56,5/8)$, with risks $0,1/16,15/224$. At time one a single report has mean loss at least $1/8$ in the mixture and $1/4$ in the Markov control. This proves the claimed widths. $\square$

### Proposition 3. A reader who chooses when to score

A reader observing the full prefix may choose one bounded stopping time, with no feedback to the machine. The table in Theorem 2 fails this test: stopping at time three on $111$ and otherwise at time five gives expected loss $73/1024$. Nevertheless *another* three-state machine achieves expected loss at most $123/2048$ for every such stopping time, and the bound tends to zero when scoring must start sufficiently late.

**Proof.** Keep the first five writes, but use reports $(15/56,3/8,7/10)$ at time three and $(1/4,3/5,3/4)$ at time four. At each prefix of length at most five, current loss is now bounded by the conditional expected loss at five. At time three only the high state needs checking: for counts two and three the current errors $3/40,9/280$ are bounded by $5/64,17/448$, respectively. At time four the middle state has error $1/10$ against a conditional future loss $1/8$; the endpoint reports conserve loss mass. The first two times are exact. For the original table, stopping on $111$ instead adds $(7/32)(3/28-17/448)=31/2048$ to $115/2048$.

After time five, run successive stages $m=8,9,\ldots$. Stage $m$ contains $2^m$ pairs of length-$m$ blocks. In the first block switch to high only on all ones; in the second switch to low only on all zeros. The clock supplies the block boundaries and direction. The middle state records a still-matching prefix when starting at the opposite endpoint. On a mismatch it returns to that endpoint and cannot retry until the next block. The middle state reports the old endpoint until a match completes; the middle name at time five is treated as low on entry.

For a finite stopping tree write $\ell(x)=\mu(x)|q(x)-p(x)|$. Its optimal loss mass at node $x$ with $n+1$ steps left is the maximum of $\ell(x)$ and the sum of the two optimal child masses with $n$ steps left; at depth zero use $\ell(x)$. Holding the entry endpoint conserves its mass at every internal node. A length-$m$ block can therefore add at most $4^{-m}/4$ to the stopping loss, apart from later blocks: only a full match changes the report, and the new endpoint's total loss mass on matches is at most one quarter of their probability under the opposite coin. This bounds even stops inside the block by backward induction. Stage $m$ adds at most $2^{-m-1}$, giving the global bound $115/2048+2^{-8}=123/2048$.

For convergence, put $p_m=(3/4)^m$, $q_m=4^{-m}$. Each pair corrects a wrong endpoint with probability $p_m$ in its corresponding block, while incorrect switches add at most $q_m/2$ to risk over the pair. If $A_m$ is risk upon entering stage $m$,

$$
A_{m+1}\le(1-p_m)^{2^m}A_m+2^{-m-1}
\le (2/3)^m/16+2^{-m-1}.
$$

The last step uses $(1-p)^N\le1/(Np)$ and the uniform risk bound. The remaining stopping premium is at most $2^{-m-1}$. The result holds for any finite stopping horizon, uniformly in its length. Time three is itself an allowed stop, so Theorem 2 rules out two states. $\square$

## 4. When equal posteriors must receive equal reports

The unrestricted mean predictor can give very different estimates to words with identical posteriors. For example, the table in Theorem 2 reports $3/4$ on $11010$ and $1/4$ on $11100$, although the target is $5/8$ on both. Is this avoidable at the same memory cost?

Let $B_t$ mean that at time $t$ the report depends only on $K(x)$. This is exactly equality on equal posteriors at that time. The internal state may still depend on order. Write $w_{\mathrm{end}}(T)$ and $w_{\mathrm{all}}(T)$ for minimum widths with $B_T$ alone and with all $B_t$, respectively. In both cases the mean risk constraint holds at **every** time.

### Theorem 4. Three regimes under the same mean loss

For the mixture at tolerance $1/16$, set $s_n=\lfloor\sqrt n\rfloor+1$. Then

$$
\begin{aligned}
\sqrt{T/386}&<w_{\mathrm{end}}(T)\le60s_T,\\
T/4-4s_T-1024&<w_{\mathrm{all}}(T)\le\lfloor T/4\rfloor+2s_T+37.
\end{aligned}
$$

Thus the same source and target require constant, square-root, or asymptotically linear width according to which reports must respect the posterior. The leading coefficient in the last case is $1/4$.

### 4.1. Three estimates and a collision

For a report $q$ at time $n>0$ let $\Delta_n=\mathbb E_H q-\mathbb E_L q$. Then

$$
R_n^{\mathrm{av}}\ge\frac14-\frac{\Delta_n}{2}-\frac{3}{4n}.
\qquad (1)
$$

Indeed, writing $L,H$ also for the two word masses, the identity
$L(q-1/4)+H(3/4-q)=(L-H)(q-p)+LH/(L+H)$ bounds the left side by $2\mu|q-p|+LH/(L+H)$ word by word. For $D_L=4K-n$ and $D_H=4K-3n$, completing the square yields $LD_L^2+HD_H^2\ge4n^2 LH/(L+H)$. The two centered second moments under the corresponding laws are $3n$ each. Sum the bounds and divide by two. In particular $n>36$ and $\Delta_n\le1/3$ contradict the risk cap.

Conversely, if an endpoint-valued report picks the corresponding endpoint whenever $|D_L|<A$ or $|D_H|<A$ under the respective coin, the loss-mass identity of Theorem 2 and the same moments give

$$
R_n^{\mathrm{av}}\le 6n/(4A^2).
\qquad (2)
$$

Taking $A=5s_n$ gives risk less than $3/50$.

We also need a discrete smoothing estimate. Write $P_p^n F(i)=\mathbb E_p F(i+K_n)$ for $n$ independent draws with $p\in\{1/4,3/4\}$, and $\nabla F(i)=F(i+1)-F(i)$. If $0\le F\le1$ and $0<b^2\le3(n+1)/4$, then

$$
\|b\nabla P_p^n F\|_\infty\le1,\qquad
\|b^3\nabla^3 P_p^{3n}F\|_\infty\le4.
\qquad (3)
$$

To see this, let $m=n+1$. Conditioning in turn on each bit gives

$$
\mathbb E_p[4(K_m-mp)F(i+K_m)]
=\frac{3m}{4}\nabla P_p^n F(i).
$$

Subtract $1/2$ from $F$ on the left and use Cauchy–Schwarz with variance $3m$ for $4K_m$. This proves the first estimate. Translation and averaging commute; applying the estimate three times incurs a factor two at each of the last two applications to rescale a signed function.

Finally, for a machine of width $w\le T$, take one word at each of the $w+1$ counts at time $w$. Two such words reach the same state, at counts $i$ and $i+g$ where $g\ge1$ and $i+g\le w$. At any subsequent symmetric report time $t$ the report table $V_t$ must satisfy

$$
V_t(i+u)=V_t(i+g+u),\qquad 0\le u\le t-w.
\qquad (4)
$$

This follows by appending the same suffix. The *same* collision imposes a period on every symmetric report, even when the internal state is not symmetric.

### 4.2. Symmetry at the terminal time

**Lower bound.** Suppose $T\ge386w^2$. Given two equal-length prefixes of length $\ell\le T-w$ with counts $k,k+d$, $d\ge0$, append blocks of length $w$ with counts $i+(d\bmod g)$ and $i$, respectively. These are admissible. With any further common suffix, the terminal counts are congruent and can be joined by steps of (4): the smaller starts at or above $i$ and the larger is at most $i+T-w$. Thus their reports coincide.

Let $n=T-\ell-w$ and fix either coin for the suffix. Replacing a specified block of length $w$ by a random one from that coin changes the expected report by at most $w/b$ by the first estimate in (3), since the count changes by at most $w$. Hence the two prefixes give conditional means differing by at most $2w/b$ after a random continuation of length $w+n$. No positivity estimate on the specified blocks is needed.

Split $T$ into two parts each of length at least $w+192w^2$, possible by the assumed bound. Use $b=12w$. Switch the first part from high to low draws, leaving the other high. The preceding estimate bounds the change in mean by $2w/b$. Because the terminal report depends only on the total count, we can reverse the order of the parts and make the second switch at the same cost. Thus $\Delta_T\le4w/b=1/3$, contradicting (1).

**Upper bound.** If $u=s_T<20$, count exactly. Otherwise put $h_0=\lfloor u/20\rfloor$, $r=2h_0+1$, $g=\lfloor T/r\rfloor+1$ and $A=5u$. Run the three-state machine of Theorem 2 together with a count modulo $g$. Use its usual reports before $T$. At $T$ report low if the residue occurs for some count $i$ satisfying $|4i-T|<A$, and high otherwise.

Since $(u-1)^2\le T<u^2$ and $u/20\le r\le3u/20$, we have $(A+r)r\le T$, $A+r\le g\le20u$, and $T<gr\le T+r$. If $i,j$ lie in the low and high windows respectively, then $T-A<2(j-i)<T+A$. But the consecutive even multiples $(r-1)g,(r+1)g$ bracket that open interval. Equal residues would make $2(j-i)$ an even multiple of $g$, impossible. Now (2) applies and $3g\le60s_T$ states suffice.

### 4.3. Symmetry at every time

**Upper bound.** Use $w=\lfloor T/4\rfloor+2s_T+37$ and keep $\min(K_t,w-1)$. For $t<36$ report exactly. Thereafter report low if four times the stored count is less than $t+5s_t$, high otherwise. Saturation cannot change this decision since $4(w-1)\ge t+5s_t$. The two windows in (2) are correctly separated because $5s_t\le t$ for $t\ge36$.

**A shifted comparison.** For $a\ge1024$ and any $[0,1]$-valued function on the nonnegative integers,

$$
\mathbb E_H F(K_{4a})-\mathbb E_L F(K_{4a}+2a)\le1/4.
\qquad (5)
$$

The generating polynomials for four high draws and four low draws shifted by two differ, after multiplying by 256, by

$$
(1+3z)^4-z^2(3+z)^4
=(1-z)^3(1+15z+15z^2+z^3).
$$

Switch the $a$ blocks one by one. Among the other blocks at least $2(a-1)$ bits come from a single coin. With $n=\lfloor a/2\rfloor$, use $3n\le2(a-1)$ of those bits to smooth the test; absorb all other independent shifts into its average. Interpreting $z$ as unit translation, (3) bounds each change by $32\cdot4/(256b^3)=1/(2b^3)$. Set $m=\lfloor\sqrt a\rfloor$, $b=m/2$. This choice satisfies (3) and the sum over the blocks is at most $a/(2b^3)\le8/m\le1/4$.

**Lower bound.** Suppose $T\ge4(w+D)$ with $D=4s_w+1024$. For the collision in (4) choose

$$
a=g\left\lfloor\frac{w+D}{g}\right\rfloor,\qquad t=4a.
$$

We have $w+D-g<a\le w+D$, $a\ge g$, $a\ge1024$, $12a\le D^2$, and $w\le t\le T$. For $|k-a|\le D$, one has $k\ge i$ and $k+2a\le i+g+t-w$: the first follows from $a-D>w-g\ge i$ and the second from $a>w+D-g$. Since $2a$ is a multiple of $g$, (4) implies $V_t(k)=V_t(k+2a)$. Extend $V_t$ arbitrarily into $[0,1]$ outside the reachable counts for the comparison.

Under the low coin $K_{4a}$ has mean $a$ and variance $3a/4$. The expected effect of shifting it by $2a$ on this report is at most $3a/(4D^2)\le1/16$. Combining with (5) gives $\Delta_t\le5/16<1/3$, contradicting (1). Therefore $T<4(w+4s_w+1024)$, which yields the displayed bound for $w\le T$; for $w>T$ it is immediate. $\square$

The distinction in Theorem 4 concerns what a finite machine can implement. The exact posterior remains statistically sufficient for the next-bit probability. At fixed width, two different approximations to the same posterior can be the price of keeping later updates feasible.

## 5. Irreversible writing: capacity versus reachability

We now replace the unrestricted state update with a specific physical rule. The statistical source and the error criterion of Sections 2–4 no longer apply. In this model, the prefix that changes future feasibility is a set of cells already marked, not a posterior.

### 5.1. A query before all writes are complete

A world consists of an address $x$ in a finite nonempty set $X$ and a bit $b$. Every pair must be handled with zero error. Of $H$ initially zero cells, exactly $s$ are marked before a query and the other $H-s$ after it. A mark changes a zero to a one permanently. The intermediate set is the only visible trace of write order: no record of the sequence of writes is available.

At the query the reader may probe up to $q$ individual cells nondestructively, then choose at most one environmental test. Test $j$ returns $b$ if $j=x$, and zero otherwise. The reader must immediately report $b$. A wrong or omitted test cannot distinguish the two values of $b$; thus selecting $x$ is necessary and sufficient. Having decoded $x$, the reader can reconstruct the deterministic encoder's intermediate set and mark its complement in a single finishing transaction. This assumes the plan survives *within* that transaction. Every world ends at the all-ones array.

In the **batch** model the encoder sees $x$ at once and may leave one of $M\ge1$ private labels in addition to the marks. In the **serial** model $X=\{0,1\}^k$, $s=k$, and $M=1$. Before receiving bit $i$ the writer may probe the old cells using a decision tree specified by the clock. Its leaf gives the two possible cells to mark according to the arriving bit. Exactly one fresh mark must be made. All temporary information disappears before the next tick. There is no access to old outputs, actions, or a remaining-budget counter. The total number of writer probes on any execution is bounded by $W$, separately from the reader's $q$.

### Theorem 5. Exact batch capacity

For $s\le H$ put $n=\min(q,H)$ and define

$$
V(H,s,q)=\sum_{j=\max(0,n-H+s)}^{\min(n,s)}\binom{n}{j}.
$$

Batch encoding is feasible exactly when $s\le H$ and $|X|\le M V(H,s,q)$. Adaptive probes and a fixed coordinate list give the same optimal capacity when the encoder and reader are designed together.

**Proof.** Fix the label. Remove queries of already determined cells from each path of the reader's tree; such a query cannot create a distinction. Extend each reached leaf, if necessary, to $n$ distinct probes along its path by choosing any unprobed coordinates. Every address yields a length-$n$ answer string. Equal strings use the same original path and give the same decoded address. Every string has at most $s$ ones and at most $H-s$ zeros, giving the stated upper bound. Conversely, choose $n$ fixed cells. Every counted answer string extends to an $s$-set by marking enough other cells. Inject the addresses into label–string pairs and invert after reading those $n$ cells. $\square$

This formula does not replace the reader of an arbitrary existing code by a fixed list. Its lower bound chooses the code *for* the list.

### Theorem 6. The price of saving one cell

For a serial writer with $k>0$, whenever $H<2k$ feasibility requires

$$
W\ge2k-H+1,\qquad q\ge k+1.
$$

At $H=2k-1$ feasibility is equivalent to $k\ge3$, $W\ge2$, $q\ge k+1$. Fixed probe lists at each tick and at the query suffice. For $W=0$ or $1$, the full criterion is $H\ge2k$ and $q\ge k$.

**Reader lower bound.** Every address requires a distinct handoff set. Encoding it serially cannot exceed the batch capacity. Fewer than $k$ probes have too few binary answer strings. With $q=k$, if $H<2k$ but $H\ge k$, the all-zero string cannot occur since fewer than $k$ cells are unmarked. When $H<k$ there are too few cells to write at all.

**A counting bound on the writer.** A menu is the map from the incoming bit to its two candidate marks. On a reachable prefix they must be distinct: otherwise two different prefixes would have identical boards and could be completed with the same suffix. The same argument precludes any such coalescence at a common time.

Fix some input coordinates to their values on an execution $x$, leaving the rest free. Call the resulting subcube stable through tick $i$ if all its words use the same menus through $i$, though they need not choose the same marks. In such a subcube, the sets of possible marks of different completed ticks are disjoint. Otherwise combine the input choices realizing a common mark at two different ticks. This is possible in a subcube and would mark a cell twice.

A probe of a cell on a stable prefix can be made constant by fixing at most one old input bit: if the cell can be marked, exactly one previous tick can be responsible. Follow the actual branch and continue this argument. The cost of stabilizing all menus along an execution is thus at most the number of probes on that execution. If $f\le W$ bits have been fixed, the disjoint possible-mark sets require $f+2(k-f)=2k-f$ cells. Consequently $H+W\ge2k$. If equality holds, *every* fully stable subcube obtained with at most $W$ fixed bits must fix exactly $W$, and its union of possible marks must exhaust all $H$ cells.

**Why equality fails with a writer probe.** Suppose $H+W=2k$ and let $i$ be the last tick with a nontrivial probe tree. Such a tick has a probe at its root on every input, and all subsequent menus are fixed. Choose an execution $x$ minimizing total probe cost before tick $i$. Stabilize its earlier menus by fixing coordinates $F$. Then $|F|$ plus the cost at tick $i$ on *any* execution is at most $W$, by minimality of the prefix cost.

Continue along $x$ through the probes of tick $i$ to a fully stable subcube with fixed coordinates $G\supseteq F$. Equality forces $|G|=W>|F|$. Choose $j\in G\setminus F$; it precedes $i$ since the probes occur before the new bit. Flip only bit $j$ of $x$ to obtain $y$. Before tick $i$ the boards differ exactly by swapping an old mark $A$ on $x$ for $B$ on $y$.

The subcube pinned by $G$ must use $B$ somewhere in its union of possible marks. It cannot use $B$ at $j$, which is fixed, or at any other earlier tick, by disjointness in the larger subcube pinned by $F$. Nor can a later tick offer $B$, since its menu is fixed and would permit a duplicate on a continuation of $y$. Thus the tick-$i$ menu on $x$ offers $B$.

Now stabilize the branch through $y$ starting with the same $F$. Its fully stable subcube must pin $j$: otherwise it contains $x$, and the common menu at $i$ would permit rewriting $B$ on $y$. Interchanging the two branches shows that the menu on $y$ offers $A$. Choose the respective incoming bits at $i$ that add the opposite marks. The two boards now coincide despite different prefixes, an impossibility. This proves strictness. If no writer tree probes, the empty fixed set already forces $H\ge2k$.

**Constructions.** With $H\ge2k$ assign a disjoint pair to each bit, mark one cell according to that bit, and read one cell per pair. To save a cell, first encode three bits in five cells numbered $0$ to $4$. The first bit chooses $0$ or $1$; the second chooses $2$ or $3$. Before the third bit, probe $1$ and $3$. For a zero mark $4$; for a one use the second column below. The handoff sets are written as strings of cell indices.

| First two bits | Extra mark on 1 | Set on 0 | Set on 1 |
|:---:|:---:|:---:|:---:|
| 00 | 1 | 024 | 012 |
| 01 | 2 | 034 | 023 |
| 10 | 3 | 124 | 123 |
| 11 | 0 | 134 | 013 |

The restrictions of the eight sets to cells $0,1,2,3$ are distinct. Append one pair for each of the remaining $k-3$ bits. This uses $2k-1$ cells, two writer probes and $k+1$ reader probes. For $k=1,2$ the layer of $k$-sets on $2k-1$ cells has fewer than $2^k$ members. The lower bounds and constructions give all the stated equivalences. $\square$

### A failure that no number of probes can repair

On the first tick only two possible marks can be chosen, no matter how many times the empty array is inspected. Every handoff set must contain one of them. Hence for $H\ge2$,

$$
2^k\le \binom Hk-\binom{H-2}k.
$$

For $H=18,k=13$ the full layer has $8,568$ sets for $8,192$ addresses, sufficient in batch with full reading. The serial writer loses at least $560$ sets and has at most $8,008$. Even unrestricted readback cannot supply the future input that was unavailable at the first commitment.

## 6. Interpretation and scope

The prediction and writing examples obstruct two different shortcuts. In the prediction problem, a small family of current reports need not be closed under future observations. The clipped score supplies exactly the distinctions that future histories can still expose. In the writing problem, a large enough family of distinguishable handoff sets need not be reachable by a legal sequence of choices. In both cases a construction has to specify what the writer can see at each step.

The numerical results are specific to their interfaces. The predictor is deterministic, its clock is public, and the mean criterion uses the true source weights. The symmetric reporting conditions are additional constraints, not assumptions on all estimators. The board model charges only cell probes and marks, assumes zero error, and permits temporary computation within a transaction. It gives no general optimal region for $H<2k-1$, no conversion from probe counts to joules, and no universal resource law for arbitrary partially observed systems.

### 6.1. What changes if time or randomness is part of the interface?

We quote three comparisons from companion studies. Their proofs use different models and are not consequences of Theorem 1. In the first experiment [7,8], a scalar starts at $x=1$. The writer sees only the successive input letters, which act by

$$
A_a(x)=x(1+a x^p)^{-1/p},\quad a\in\{1,1+\eta\};
\qquad B_i(x)=(x^p/2+(1+i)/4)^{1/p},\quad i=0,1.
$$

Here $p\ge2$ is an integer, $0\le\eta\le1$, and $0<\delta<1$. After any finite word the agent chooses a unit direction $u$, observes one sign $Z$, retains one of two names and then learns which of two independent fair signs $Y=(Y_1,Y_2)$ to estimate. The query is independent and uniform. For $v=(3/5,4/5)$ and $V(x)=(4-x^2,4x)/(4+x^2)$, the observation law is

$$
\Pr(Z=z\mid x,Y,u)=\tfrac12\left(1+\tfrac{z}{4}\langle u,V(x)\rangle\langle v,Y\rangle\right).
$$

The allowed conditional mean squared loss is $31/32+\delta^2/32$, where $31/32$ is the optimum with the full word but the same sensor. One-time compression costs order $\delta^{-1}$ names. A deterministic writer observing time modulo $P\ge1$ instead needs

$$
M_P=\Theta_p\left(\delta^{-1}+\eta^{p-1}\delta^{-p}+\delta^{-p}/P\right)
$$

pre-read names. Only the final term is due to clock wraparound. Indeed, each $A_a$ increments $x^{-p}$ by $a$: a clock supplies elapsed steps, but not which increments were larger. The finite bounds underlying this formula are kernel-checked in [8].

For $\eta=0$ without a clock, fixed stochastic write matrices with fresh private randomness require $\Theta_p(\delta^{-2p/(p+2)})$ names when risk averages over writes at each fixed word [9]. Requiring a positive probability that a single random tape succeeds at every stopping word instead costs $\Theta_p(\delta^{-p})$. An intermediate requirement [10] fixes an input of length at most $H\ge\delta^{-1}$ in advance, then bounds the probability of *any* violating prefix on its realized write path by $\alpha\in(0,1/2]$, uniformly over inputs. With $S=\delta^{-2p/(p+2)}$ the resulting order is

$$
\Theta_p\left(\min\left\{H,\ \delta^{-p},\
S\left[\ln\frac{2+H/S}{\alpha}\right]^{p/(p+2)}\right\}\right).
$$

The scale inequalities in [10] have formal proofs; their asymptotic inversion is written. None of these averages is the source average used in Theorem 2.

A different fixed-length binary task [11] draws a fresh whole transition table independently at each tick and shares that table across all counterfactual inputs. For each integer $k\ge0$ there exists a task and width $W$ achieving simultaneous success above $99\%$, whereas every exact autonomous deterministic machine needs at least $W+k+1$ states. The construction itself admits a deterministic solution with fewer than $2W$ states. Thus its unbounded additive separation concerns *names*, not bits. Fixing a successful sequence of tables gives a clocked program, not necessarily one autonomous table.

## 7. Verification and reproducibility

The archived formal developments [5,6] contain the following checks. Module and declaration counts include auxiliary lemmas and aggregate statements. This manuscript restates the mathematics; the prose, the external references and the correspondence between the English text and the formal statements are not themselves kernel-checked.

| Claim | Formal evidence in the pinned packages |
|:---|:---|
| Rank, cuts, peak, snapshot and mean widths | [5] `blind_result` in `CoinAll`; `CoinFinite`, `CoinSchedule` and `CoinThird` |
| Stopping and learning | [5] `CoinStart`, `CoinLearn`, `CoinExcursion` |
| Posterior symmetry | [5] `CoinTerminal` and `CoinAlong` give finite inequalities; asymptotic notation follows on paper |
| Capacity and serial probes | [6] `Packing`, `Strict`, `OneSaved` and `Shadow` |

The prediction archive records 51 Lean modules and 311 named statements, plus independent exact-arithmetic checks including all 1,024 three-step two-state write tables. The writing archive records 17 Lean modules and 105 named statements. Its CPU audit includes 329,200 adaptive-reader subproblems and 9,217 fixed probe lists. These finite checks supplement the proofs; they are not extrapolations to arbitrary horizons.

Both archives use Lean 4.36.0 and prebuilt mathlib at `fc4f59e`, with trust level zero, warnings treated as errors, kernel replay and axiom reports. Each archive has its own manifest and must be obtained at its own commit. From the respective source directories, with `M2_TOOLS` set to the toolchain root:

~~~bash
# Prediction: CPU-only check, then full verification
bash verify.sh --cpu
bash verify.sh

# Write order: CPU-only check, then full verification
python3 -B checks.py
bash replay.sh
~~~

Only the verification records in the archived packages are reported here. The scripts and the Markdown explanations are not certified by the Lean proofs.

## References

1. M. L. Littman, R. S. Sutton and S. Singh. [Predictive Representations of State](https://papers.neurips.cc/paper_files/paper/2001/file/1e4d36177d71bbb3558e43af9577d70e-Paper.pdf). *Advances in Neural Information Processing Systems* 14, 2001.
2. T. M. Cover. [Hypothesis Testing with Finite Statistics](https://isl.stanford.edu/~cover/papers/paper014.pdf). *Annals of Mathematical Statistics* 40(3), 828–835, 1969.
3. J. Koplowitz. [Necessary and Sufficient Memory Size for m-Hypothesis Testing](https://doi.org/10.1109/TIT.1975.1055332). *IEEE Transactions on Information Theory* 21(1), 44–46, 1975.
4. R. L. Rivest and A. Shamir. [How to Reuse a “Write-Once” Memory](https://people.csail.mit.edu/rivest/pubs/RS82c.pdf). *Information and Control* 55, 1–19, 1982.
5. EM-FloatFormer. [Hidden-coin prediction: models, proofs and replay](https://github.com/20171806011/EM-FloatFormer/tree/ea2aa3537e4581c8106fed858df63c593bce93ff/research/causal-coin-blind), commit `ea2aa353`. [Coverage](https://github.com/20171806011/EM-FloatFormer/blob/ea2aa3537e4581c8106fed858df63c593bce93ff/research/causal-coin-blind/LIMITS.md) and [verification records](https://github.com/20171806011/EM-FloatFormer/blob/ea2aa3537e4581c8106fed858df63c593bce93ff/research/causal-coin-blind/CHECKS.md).
6. EM-FloatFormer. [Write order as address memory](https://github.com/20171806011/EM-FloatFormer/tree/aa6b2eefa77ddbeef46957d425786f3696019e0e/research/causal-write-order), commit `aa6b2eef`. [Proof and audit notes](https://github.com/20171806011/EM-FloatFormer/blob/aa6b2eefa77ddbeef46957d425786f3696019e0e/research/causal-write-order/AUDIT.md).
7. EM-FloatFormer. [Marginal analytic memory](https://github.com/20171806011/EM-FloatFormer/blob/2c85e822d3a56c36265c9af18972fe38d59b597d/research/causal-marginal-memory/README.md), commit `2c85e822`.
8. EM-FloatFormer. [Cyclic clocks and one noisy read](https://github.com/20171806011/EM-FloatFormer/blob/2d33f285c9cb381783b36f4a3e80346ea1d7d511/research/causal-cyclic-clock-memory/README.md), commit `2d33f285`.
9. EM-FloatFormer. [Private random writes](https://github.com/20171806011/EM-FloatFormer/blob/69cfe568c12b8a07a64a4dfca526207d8a9cb24a/research/causal-private-write-memory/README.md), commit `69cfe568`.
10. EM-FloatFormer. [Finite-horizon uniform conditional risk](https://github.com/20171806011/EM-FloatFormer/blob/cd25047569356f589c3396b8eb2c7f2e9d9ff612/research/causal-finite-horizon-memory/README.md), commit `cd250475`.
11. EM-FloatFormer. [Simultaneous success with fresh transition tables](https://github.com/20171806011/EM-FloatFormer/blob/cc6c85d05fd7905dd53c1e04f9c40a6a4e92e5c5/research/causal-global-tape-amplification/README.md), commit `cc6c85d0`.

