## Theorem I-B. A Bellman potential with a price for change of law

A reader selects a **tree** using observed data only. A reference-law comparison assigns a **price to changing the experiment**; it does not give the reader the hidden state. Keeping these two optimizations separate will also tell us when missing joint information makes a stopping decision impossible.

Throughout BK1–BK6, $T$ has prior $p$ on a finite support of size $m$, and $Y=(Y_1,\ldots,Y_n)$ has a finite joint law with $T$. The reader may stop, or read an unused column $i$ for cost $c_i\ge0$, to depth at most $k\le n$. A history $h$ lists addresses and outcomes; $U$ denotes its unread set. Independent reader coins may be fixed first and averaged last. All posteriors and expectations in a real experiment use its **true joint law**. Logs are natural. A cost in a mixed objective is in the units of that objective.

### BK1. Exact potential, including stopping

In BK1 take the supremum over deterministic trees. An independent reader tape is fixed before the tilt and averaged afterwards, not distorted for free. All state-indexed log ratios, tilts and maxima in BK1–BK6 are formed only on the **starting node's posterior support**, and summands of zero actual mass are omitted before using any log ratio. A discarded state need not have a row dominated by the current output marginal.

Let $Q_t$ be any reference law of $Y$ given $T=t$, $q$ the starting posterior, and $\pi$ a finite-depth tree including its terminal reports. Let $F_\pi(t,Y)$ be the sum of finite edge rewards $f_i(t,h,z)$, including negative costs, and a finite terminal reward $g(t,h,d)$ for report $d$. The family of reports need not be finite if rewards are uniformly bounded above and each fixed tree has finite rewards. For example take
$$
 g(t,h,d)=u\log(d_t^{\rm prob}/q_t)
  +v[\ell(t,a_0)-\ell(t,d^{\rm act})],\qquad u,v\ge0 ,
$$
where $a_0$ is a starting Bayes action, $\ell$ a bounded table, and probability reports are strictly positive on the starting support. The denominator $q_t$ stays frozen along the path. At a leaf with posterior $x$, the supremum of the expected log term is $uD(x\Vert q)$: the shortfall is $uD(x\Vert d^{\rm prob})$, and zero entries can be approximated by positive reports. Thus expected terminal utility is precisely a weighted sum of information and Bayes-risk reduction after optimizing reports. Refusal, when available, is just another action.

For every $\lambda>0$ define
$$
\begin{aligned}
 \mathfrak B_\lambda(Q,q)
 &=\sup_{\pi,L}\sum_t q_t
     [E_{L_t}F_\pi(t,Y)-\lambda D(L_t\Vert Q_t)]\\
 &=\sup_\pi\sum_t q_t\,\lambda\log E_{Q_t}\exp(F_\pi(t,Y)/\lambda).
\end{aligned}
\tag{BK1}
$$
Here $L_t\ll Q_t$ ranges over full word laws. The second line is exact: at fixed $\pi$, for each $t$ the difference from its first-line objective is $\lambda D(L_t\Vert Q_t^*)$, where $Q_t^*\propto Q_t e^{F_\pi/\lambda}$. KL is nonnegative by $-\log x\ge1-x$; factoring a density ratio into marginal and conditional ratios proves its chain rule. Hence forgetting variables cannot increase KL. In particular only the transcript law need be tilted: keep the conditional reference law on the unseen coordinates.

The same potential has a recursion. Write $x$ for the running posterior, $Q_{i,h}^t$ for a reference conditional row, $r$ for the remaining reads, and $V^t$ for a candidate row dominated by it. Write $s_z=\sum_t x_tV^t(z)$ and $x_t^z=x_tV^t(z)/s_z$ when $s_z>0$. The stop value is $G(h,x)=\sup_d\sum_t x_tg(t,h,d)$. Take the maximum of this and, for every $i\in U$, the quantity
$$
 \sup_V\left\{
 \sum_{t,z}x_tV^t(z) f_i(t,h,z)
 -\lambda\sum_t x_t D(V^t\Vert Q_{i,h}^t)
 +\sum_{z:s_z>0}s_z\,\mathfrak B_{\lambda,r-1}(h+i=z,x^z)
 \right\}.
$$
At $r=0$ or $U=\varnothing$ only the stop is allowed. To prove the recursion, split transcript KL at the first read and optimize each descendant on its own cylinder. Conversely prescribed kernels on disjoint cylinders give a path law, extendible to full words by reference conditionals. Rows on null states are immaterial. The address is chosen once for the history, **not** once for each $t$. This proves both directions also for history-dependent reference conditionals of a consistent full law (or an extension on the fixed tree).

Suppressing changes of law ($V^t=Q_{i,h}^t$), with $Q$ now the true experiment, gives the ordinary paid Bellman equation. In the log-only case let $\Delta_i(h)=I(T;Y_i\mid h)$ and $N_r$ denote optimal net value relative to stopping immediately. Then
$$
 N_0=0,\qquad
 N_r(h)=\max\{0,\max_{i\in U}[\Delta_i(h)-c_i+E(N_{r-1}(h+i)\mid h)]\}.
 \tag{BK1a}
$$
Indeed $E D(x^z\Vert q)=D(x\Vert q)+I(T;Y_i\mid h)$, by inserting $x_t$ in the ratio. For a decision table substitute its one-step conditional Bayes-risk drop; these drops telescope too. In the other direction, **any** actual tree reward above a reference value forces expenditure:
$$
 \sum_t q_t D(P_t\Vert Q_t)\ \ge\
 \sup_{\lambda>0}\frac{E_P F_\pi-\mathfrak B_\lambda(Q,q)}{\lambda}.
 \tag{BK1b}
$$
Here $P$ uses the same starting posterior. BK4 and BK7 below give different, compatible evaluations of this same cut.

### BK2. Sharp ambiguity bounds with all single-column tables fixed

Fix the prior $p$ and single-column rows $W_i^t=P(Y_i\in\cdot\mid t)$, and now use $Q_t=\prod_iW_i^t$. Put
$$
 K(L)=\sum_t p_tD(L_t\Vert Q_t),\qquad
 z_{tiz}(L)=p_t\{L_t(Y_i=z)-W_i^t(z)\}.
$$
For $\delta\ge0$ the ambiguity class $\mathcal A=\{L\ll Q:z(L)=0,\ K(L)\le\delta\}$ is nonempty, compact and convex. Indeed it contains $Q$; on the reference support $x\log x$ is continuous at zero and convex. For $z(L)=0$ the cost $K(L)$ is the **conditional total correlation**, the sum of the conditional column entropies minus the conditional full entropy, by expanding the logs.

For any fixed real payoff $F(t,Y)$ the following is an exact finite-dimensional formula:
$$
\begin{aligned}
 \mathcal D(F)&:=\max_{L\in\mathcal A}E_L F\\
 &=\inf_{\lambda>0,\ \nu}\left\{
 \lambda\delta+\sum_t p_t\left[
  \lambda\log E_{Q_t}\exp\!\left(\frac{F(t,Y)+\sum_i\nu_{tiY_i}}{\lambda}\right)
  -\sum_{i,z}W_i^t(z)\nu_{tiz}\right]\right\}.
\end{aligned}
\tag{BK2}
$$
The multipliers $\nu$ are arbitrary real arrays. The formula is BK1 for a fixed payoff with extra marginal prices; unseen rows in this expression can be integrated after the stop, with **no** additional physical reads.

**Proof.** Weak duality follows by adding $\nu\cdot z(L)$ and $\lambda(\delta-K(L))$ to a feasible payoff, then using BK1. For the reverse, the set of triples
$$
 (z(L),s,w),\quad s\ge K(L),\quad w\le E_L F
$$
over the unrestricted reference-support simplices is convex and closed by compactness of the simplices. For $b>\mathcal D(F)$, the point $(0,\delta,b)$ lies outside. The vector from its nearest set point to it strictly separates it from the set: a nearest point exists by restricting to a large closed ball, and differentiating squared distance along each segment proves the separating inequality. The coefficient of $s$ is nonpositive and that of $w$ nonnegative by unboundedness in those directions; the latter is strictly positive since $(0,\delta,E_QF)$ is in the set. Normalize the coefficients to $(\nu,-\lambda,1)$. Then $b$ exceeds the supremum of $E_L F+\nu\cdot z(L)+\lambda(\delta-K(L))$. If $\lambda=0$, arbitrarily small positive prices give the same limit since $K$ is bounded here. Use BK1 and let $b$ decrease to $\mathcal D(F)$. This covers $\delta=0$ without any strict-interior assumption. $\square$

Here is a two-sided version for **strict continuation**. Suppose at least one first read is allowed. Use trees $\pi$ forced to read at least once, with subsequent stopping allowed, and payoffs relative to stopping at the root. Write $V(L)=\sup_\pi E_LF_\pi$. Then
$$
 \sup_{L\in\mathcal A}V(L)=\sup_\pi\mathcal D(F_\pi),\qquad
 \min_{L\in\mathcal A}V(L)=
 \sup_\mu[-\mathcal D(-\textstyle\sum_\pi\mu_\pi F_\pi)] ,
 \tag{BK2a}
$$
where $\mu$ ranges over finite mixtures of forced trees. In the second formula **average the payoffs before exponentiating**; the experiment cannot change with the private tree draw. The first equality interchanges two suprema, not a supremum and an infimum. For the second, $V$ is lower semicontinuous as a supremum of continuous functions, so has a minimum. For $b$ below that minimum, the open sets $\{L:E_LF_\pi>b\}$ have a finite subcover. Their finite payoff vector has a compact convex image disjoint from the orthant with all coordinates at most $b$. The nearest-pair argument just used separates the two sets strictly, with nonnegative normal toward the image (the orthant extends to $-\infty$). Normalize that normal to sum to one. This yields a mixture guaranteeing more than $b$ for every $L$. The opposite inequality is immediate.

Consequently stopping is optimal in every compatible world exactly when the first quantity is nonpositive; continuation is strictly profitable in every world exactly when the second is positive. Between these tests there is a real distinction between a tie and a strict reversal. This is an exact ambiguity theorem, not an assertion that the optimizations are cheap. It applies directly to decision rewards as well as to nats.

### BK3. Remaining entropy budget, including rare histories

Return to a fixed true law $P\in\mathcal A$. At a positive history $h$ write $q=P(T\mid h)$, $U_i^t=P(Y_i\mid t,h)$ for an unread row, and
$$
\begin{aligned}
 R(h)&=\sum_t q_tD(P_{Y_U\mid t,h}\Vert\textstyle\prod_{i\in U}W_i^t),\\
 a_i(h)&=\sum_tq_tD(U_i^t\Vert W_i^t),\qquad
 C(h)=\sum_tq_tD(P_{Y_U\mid t,h}\Vert\textstyle\prod_{i\in U}U_i^t).
\end{aligned}
$$
All sums omit null states. Inserting the current product rows and then expanding at any next column gives
$$
 R=C+\sum_{i\in U}a_i,\qquad
 R(h)=a_i(h)+E[R(h+i)\mid h].
 \tag{BK3}
$$
In particular, at any bounded interruption $\sigma$, $E R(H_\sigma)$ plus the expected sum of the $a_i$ already charged equals $R(\varnothing)\le\delta$. This follows by summing the recursion on nodes reached before stopping. It is an average, not a bound of $\delta$ on every reached node.

In fact put $v=P(h)$, $u=Q(h)$, $q^0=Q(T\mid h)$ with $Q=p\prod_i W_i^T$; use the cylinder with the reader coins fixed. Since reads never repeat, under $Q$ the unobserved rows still have their original laws conditional on $T,h$. Splitting KL at the event and then at $T$ gives, with $d$ binary KL,
$$
 \delta\ge d(v\Vert u)+v[D(q\Vert q^0)+R(h)].
$$
The infimum of $d(v\Vert u)+vx$ over $v$ is $-\log(1-u+ue^{-x})$ by the two-point tilt. Hence, without $v$, when $u>1-e^{-\delta}$,
$$
 R(h)\le-\log\!\left(1-\frac{1-e^{-\delta}}{u}\right)-D(q\Vert q^0).
 \tag{BK3a}
$$
The posterior term may be dropped. For smaller $u$ this inversion gives no finite bound. No product posterior may replace the true one just because $\delta$ is small.

### BK4. One price for information and a path observable

Fix $h$, put $r_i=\sum_tq_t W_i^t$, and **freeze** these reference output laws until the end of the continuation. For each unread column let $f_{it}(z)$ be a bounded score. For an arbitrary depth-$r$ continuation, $J$ is its information about $T$ given $h$, $M$ its expected sum of scores, $C_\pi$ its expected cost, and $H'$ its terminal history. For $u\ge0$, $s\in\mathbb R$, $\lambda>u$ define
$$
 b_{it}(u,s,\lambda)
 =(\lambda-u)\log E_{W_i^t}\exp
  \left(\frac{u\log(W_i^t/r_i)+s f_{it}}{\lambda-u}\right).
$$
The ratios in this expectation are evaluated only on positive row entries. Let $S_j$ sum the $j$ largest positive entries of a list, padding by zeros. Then
$$
 uJ+sM-C_\pi+\lambda E[R(H')\mid h]
 \ \le\ \lambda R(h)+\sum_tq_t S_r\big((b_{it}-c_i)_{i\in U}\big).
 \tag{BK4}
$$

**Proof.** At a later node let $x$ be the posterior and $V^t$ the actual next row. The one-step information is at most $\sum_tx_tD(V^t\Vert r_i)$, with gap $D(\sum_tx_t V^t\Vert r_i)$. For each state,
$$
 uD(V^t\Vert r_i)+sE_{V^t}f_{it}-\lambda D(V^t\Vert W_i^t)
 \le b_{it},
$$
by splitting the log ratio at $W_i^t$ and applying BK1 with price $\lambda-u$. Charge the KL terms by BK3. Conditional on $T=t$ the remaining row scores minus costs along any path are at most the sum of the $r$ largest positive ones, since each address is used at most once. Averaging gives the result. The proof works for any true continuation law relative to the frozen product. In particular it is a Bellman upper bound for the distorted-kernel game, not an independence assumption about the physical reader. $\square$

Both signs of $s$ are allowed. To use the result as a converse, retain the terminal residual or drop it, subtract the row sum, and divide by $\lambda$ to lower-bound the necessary initial KL. Charging separate full budgets for $J$ and $M$ is unnecessary.

### BK5. Recovery of the affine comparison with an adaptive optimum

Use zero costs in this paragraph. Let $V_r(h)$ maximize the continuation information, $m_h$ the support size of $q$, and $B$ a finite two-sided log-likelihood diameter of the **original** rows:
$$
 W_i^t(z)\le e^B W_i^{t'}(z)\qquad\text{for all }i,z,t,t'.
$$
Ignore common zero entries. For every $0<\eta<1$ put
$$
 C_\eta=\frac{1+\eta}{1-\eta}e^{2\eta B},
 \qquad b_\eta=1+\frac{1+C_\eta}{\eta}.
$$
Then, writing $\Delta=(\Delta_i(h))_{i\in U}$,
$$
 V_r(h)\le\min\left\{
 H(q),\ \sum_{i\in U}\Delta_i+C(h),\
 C_\eta S_{r m_h}(\Delta)+b_\eta R(h)\right\}.
 \tag{BK5}
$$
The first two bounds require no likelihood assumption. The first is immediate from nonnegativity of conditional entropy. For the second, the full vector determines the transcript; its information equals $\sum_i\Delta_i+C(h)$ minus the total correlation of $Y_U$ given $h$ without conditioning on $T$, by expanding all entropies.

**Proof of the third bound.** In BK4 set $u=1,s=0,\lambda=1+1/\eta$, so the score is
$$
 d^+_{it}=\eta^{-1}\log E_{W_i^t}(W_i^t/r_i)^\eta .
$$
Write $d^-_{it}=-\eta^{-1}\log E_{W_i^t}(W_i^t/r_i)^{-\eta}$. For $e_{it}=D(U_i^t\Vert W_i^t)$ and $g_{it}=D(U_i^t\Vert r_i)$ one has
$$
 d^+_{it}\le C_\eta d^-_{it}
 \le C_\eta[g_{it}+(1/\eta-1)e_{it}].
$$
For the last inequality compare $U_i^t$ to the normalized row $(W_i^t)^{1-\eta}r_i^\eta$ by KL. For the first, put $x=W_i^t/r_i$ and
$f_\alpha(x)=(x^\alpha-1-\alpha(x-1))/(\alpha-1)$.
Both $f_\alpha$ and its derivative vanish at one, and $f_\alpha''(x)=\alpha x^{\alpha-2}$. Since $x\le e^B$, integrating the second-derivative inequality on the segment from one gives $f_{1+\eta}\le C_\eta f_{1-\eta}$. Take expectation under $r_i$ and use $\log z\le z-1$ with the two denominator signs:
$d^+_{it}\le E_{r_i}f_{1+\eta}\le C_\eta E_{r_i}f_{1-\eta}\le C_\eta d^-_{it}$.

For each $t$ take the $r$ highest positive scores $d^+_{it}$ and union their index sets to obtain $A$ with $|A|\le r m_h$. The scores are nonnegative by convexity of $x^{1+\eta}$. Since
$$
 \sum_t q_tg_{it}=\Delta_i+D(\textstyle\sum_tq_t U_i^t\Vert r_i)
 \le\Delta_i+a_i
$$
by forgetting $T$, the row sum is at most $C_\eta[\sum_{i\in A}\Delta_i+\sum_i a_i/\eta]$. Now apply BK3 and BK4. When $R(h)=0$ all remaining rows are independent given $T,h$ and equal the original rows. One can use $D(W_i^t\Vert r_i)$ directly in the path argument, without a likelihood bound, giving $S_{r m_h}(\Delta)$. $\square$

Let $G_j$ be information collected by online greedy through exactly $j$ reads, maximizing the true one-step gain at each history, even if zero. Let $O_k$ be optimal adaptive information to depth $k$, $1\le k\le n$. Write $\rho_k(x)=1-(1-1/x)^k$ for $x\ge1$. If each column has at most $d$ outcomes, let $N_k=\min(n,\sum_{j=0}^{k-1}d^j)$. Then
$$
 G_k\ge\max\big\{\rho_k(N_k)(O_k-\delta),\
 \rho_k(C_\eta m k)(O_k-b_\eta\delta)\big\}.
 \tag{BK5a}
$$
The first bound always applies. At $\delta=0$, even with zeros, one has $G_k\ge\rho_k(\min(N_k,mk))O_k$. For $k=1$ or $k=n$ greedy is optimal, since it either maximizes the only step or sees everything.

To prove this, append a simulation of an optimal depth-$k$ tree after a length-$j<k$ greedy prefix on the **same word**, reusing known columns and feeding the simulated tree only its own transcript. The combined record contains the optimal record, so $O_k-G_j\le E V_k(H_j)$. Any depth-$k$ tree uses at most $N_k$ distinct columns over all its nodes at a fixed start. Restrict the second BK5 bound to their union; conditional total correlation on a subset is at most $C(h)$ by forgetting variables. This gives a bound $X\max_i\Delta_i+Y R(h)$ with $(X,Y)=(N_k,1)$. The third bound gives $(C_\eta m k,b_\eta)$ instead. Taking expectations and using BK3,
$$
 O_k-G_j\le X(G_{j+1}-G_j)+Y\delta.
$$
Iterate from $G_0=0$. Only the proof appends a tree, and the same penalty enters the affine target $O_k-Y\delta$ rather than being added once per greedy read.

#### BK5b. Dropping likelihood bounds: an unavoidable logarithm

Allow arbitrary rows, including different supports. For $0<\theta,\eta<1$ put
$$
 L=m\theta(1+\ln(1/\theta)),\quad
 C=\frac{1+\eta}{1-\eta}\theta^{-2\eta},\quad b=1+(1+C)/\eta.
$$
Then
$$
 V_r(h)\le L+C S_{r|K|}(\Delta)+bR(h),\qquad
 G_k\ge\rho_k(Cmk)(O_k-b\delta-L),\qquad K=\{t:q_t\ge\theta\}.
 \tag{BK5b}
$$
In particular for $0<\delta<m$, taking $\theta=\delta/m$ and $\eta=1/(2+\ln(m/\delta))$ gives $C\le3e^2$ and an $O(\delta(1+\ln(m/\delta)))$ penalty, without any dependence on alphabet sizes of the columns, number of ports, depth or minimum state mass. For any fixed $\epsilon>0$ the same order holds with $C\le 1+\epsilon$ and a constant depending on $\epsilon$: take $\eta=\min(1/4,\ln(1+\epsilon)/4)/(2+\ln(m/\delta))$ and use $\ln((1+\eta)/(1-\eta))\le3\eta$.

**Proof.** Mark each state outside $K$ individually and use a common mark inside. The mark entropy is at most $L$, because $-q(K)\ln q(K)\le1-q(K)$ and $u(1+\ln(1/u))$ increases up to one. For the transcript $Z$, the information left after this mark, weighted by $q(K)$, is at most
$$
 \sum_{t\in K}q_t D(P_{Z|t,h}\Vert P_Z^{\rm ref}),
$$
by subtracting the output divergence. The reference uses the same tree under independent frozen mixtures $r_i=\sum_t q_t W_i^t$ from **all** states at $h$. Empty $K$ just gives the mark bound. For kept states $W_i^t/r_i\le1/q_t\le1/\theta$, and $f_{1\pm\eta}$ in BK5 extend continuously to zero. Thus the $d^+,d^-$ argument applies with $C$ in place of $C_\eta$, evaluating negative powers only on positive row entries (equivalently sum $(W_i^t)^{1-\eta}r_i^\eta$). Apply the path inequality of BK4 to these divergences, keeping just the KL charges on $K$, which are at most $R(h)$. The union of selected addresses now has size at most $r|K|$. After the score comparison extend the nonnegative $g,e$ sums to all states. BK5's mixture identity gives $C[S_{r|K|}(\Delta)+\sum_i a_i/\eta]$ for the row sum, proving the first inequality. The same prefix recurrence as BK5a gives the second with additive $L$ in the target, not $kL$. $\square$

**BK5c (sharp order).** For any fixed $c>0$ independent of the number and alphabet sizes of the columns, a universal inequality $G_2\ge cO_2-E(\delta)$ on binary targets requires $E(\delta)=\Omega_c(\delta\ln(1/\delta))$ as $\delta\downarrow0$. This concerns a nonvanishing comparison factor, not the alphabet-dependent first term of BK5a.

Take $T\sim\mathrm{Ber}(p)$, an independent uniform $J$ on $d\ge3$ indices, and observe ports $Y_0=J$ and $Y_i=1_{\{T=1,J=i\}}$ for $1\le i\le d$. Given the target the joint entropy equals $\ln d$, while the extra marginal entropies sum to $\delta=p\,d h(1/d)$. The optimal policy reads the selector and then its designated indicator, obtaining $O_2=h(p)$. Greedy takes an indicator first as its gain is positive and the selector's zero. A hit identifies $T$. After a miss the target mass is $q=p(d-1)/(d-p)$. The selector gain is at most $q\ln(d/(d-1))$ by comparison with the uniform output, since its rare-state row is uniform on the other $d-1$ sites. Each unused indicator gives
$h(q/(d-1))-q h(1/(d-1))$, larger for all sufficiently small $p$ at fixed $d$. Thus greedy learns whether there was a hit among two indices; the location of any hit cannot further inform the known target. It gets $G_2=h(2p/d)-p h(2/d)$, with $G_2/O_2\to 2/d$ by $h(u)=u\ln(1/u)+O(u)$. Take $d>2/c$. Every small $\delta$ is realized by the linear formula for $p$, so
$$
 \liminf_{\delta\downarrow0}\frac{E(\delta)}{\delta\ln(1/\delta)}
 \ \ge\ \frac{c-2/d}{d h(1/d)}>0 .
$$
This also explains why the finite-diameter regime and the unrestricted one have different uniform error guarantees.


#### BK5d. Sharp joint dependence on diameter, prior floor and conditional correlation

Fix two target states, horizon two, arbitrary finite alphabets and arbitrarily many finite ports. Let $0<\pi\le1/2$ be a lower bound on both prior probabilities, $0<d_0\le1/2$ a cap on conditional total correlation, and $0\le B\le\infty$ a cap on the one-column log-likelihood diameter, allowing holes at $B=\infty$. Write
$$
E_c(d_0,\pi,B)=\sup [cO_2-G_2]_+
$$
over these experiments and all maximizing greedy tie choices, with zero costs. For every fixed $0<c<7/16$,
$$
\boxed{\quad E_c(d_0,\pi,B)=
\Theta_c\!\left(d_0\left[1+\min\{B,\ln(1/\pi),\ln(1/d_0)\}\right]\right).\quad} \tag{BK5d}
$$
The constants are uniform in the three displayed budgets. This is a sharp order statement, not an exact finite minimax constant. The elementary argument here does not optimize the cutoff $7/16$. [GR1–GR4](#gr1) reach the sharp cutoff $3/4$, including equality, by a separate exchange argument. The lower construction at growing minimum works for every fixed $c>0$, depending on $c$ through the finite alphabet size.

**Proof of the upper bound.**

The diameter and budget cuts follow from BK5a and BK5b, respectively. For the first choose $\eta=a/(2+B)$ if $B$ is finite; for the second choose $\theta=d_0/2$ and $\eta=a/(2+\ln(1/\theta))$. By taking $a>0$ sufficiently small, the factor in either row estimate is at most $1+\epsilon$ for any fixed $\epsilon>0$, with $b=O_\epsilon(1+B)$ or $O_\epsilon(1+\ln(1/d_0))$. In the second case the mark bound has order $d_0(1+\ln(1/d_0))$. Here $\rho_2(4)=7/16$. Take $\epsilon$ small enough that $\rho=\rho_2(4(1+\epsilon))>c$.

For the prior cutoff let $p$ denote the prior vector. In the proof of BK5b keep the actual mark entropy $H(M_h)$ at a prefix with posterior $q$. Choose $\theta=t\pi^2$ with $0<t<1/4$. At every marked rare coordinate $q_i<\theta$,
$$
q_i\ln(q_i/p_i)+p_i-q_i
=p_i[1-v(1+\ln(1/v))]\ \ge\ \pi/4,
\qquad v=q_i/p_i\le1/4 .
$$
Use the limit at zero and $1-(1+\ln4)/4>1/4$. Every other contribution in this representation of KL is nonnegative. The mark entropy is at most the number of rare states times $\theta(1+\ln(1/\theta))$. Consequently
$$
H(M_h)\le\frac{4\theta(1+\ln(1/\theta))}{\pi}D(q\Vert p)
\le\kappa D(q\Vert p),\qquad \kappa=4t(3+\ln(1/t)).
$$
The last bound uses $\pi\le1$ and $\pi\ln(1/\pi)\le1$. The prefix expectation of this KL is $G_j$. With $\eta=a/(2+\ln(1/\theta))$, the retained-state cut has row constant at most $1+\epsilon$ and $b=O_{\epsilon,t}(1+\ln(1/\pi))$. Repeating the appended-tree comparison gives
$$
O_2-G_j\le 4(1+\epsilon)(G_{j+1}-G_j)+b d_0+\kappa G_j,\qquad j=0,1.
$$
Use $G_j\le G_2$ in the last term and iterate. This yields
$$
G_2\ge\frac{\rho}{1+\rho\kappa}(O_2-bd_0).
$$
Choose $t$ small enough to keep the prefactor at least $c$. Taking the least of the three valid penalties proves the upper bound. This proof would fail if the posterior floor at every reached node were silently replaced by the initial prior floor.

**Matching lower bound.**

Put $L=\min\{B,\ln(1/\pi),\ln(1/d_0)\}$. For bounded $L$ use two fair independent bits with target their parity through independent binary noise chosen to give information $d_0$, and an independent decoy. This is possible since $d_0\le1/2<\ln2$. All columns have diameter zero, conditional total correlation is exactly $d_0$, the two useful reads give $O_2=d_0$, and a greedy tie beginning with the decoy gives $G_2=0$. This explains the explicit tie quantifier.

For large $L$ fix an integer $d>\max(3,4/c)$ and set
$$
p=\max(\pi,d_0),\qquad s=d_0/(4dp),\qquad e=s/[d(\exp B-1)]
$$
with $e=0$ for $B=\infty$. Take $T\sim{\rm Ber}(p)$ and an independent uniform selector $J$ on $d$ sites. Readable columns are $J$ and $d$ indicators $Y_i$, conditionally independent given $(T,J)$ with
$$
P(Y_i=1\mid T,J)=e+s\mathbf1_{\{T=1,J=i\}}.
$$
Here $0<s\le1/(4d)$ and $0\le e\le s$ for large $L$. For finite $B$ the likelihood ratio on a one is $(e+s/d)/e=\exp B$, and the reverse ratio on a zero is at most two. Thus the actual diameter satisfies the requested cap, with strictly positive rows for finite $B$.

Let $r=s/(1-e)\le2s$. These observations can be generated by an independent Bernoulli-$r$ activation of the unique true indicator followed by independent false positives of probability $e$ on zeros. The exact conditional total correlation $\delta$ is
$$
\delta=p\,d I(J;Y_i\mid T=1)
=p[d h(e+s/d)-h(e+s)-(d-1)h(e)] .
$$
To see the first equality, the panel is independent given $(T,J)$ and the selector itself is observed as a column. Revealing the independent activation upper-bounds the one-indicator information by $r h(1/d)$. Hence $\delta\le p d r h(1/d)\le d_0$. Reading the selector and then its designated indicator gives
$$
O_2\ge h(e+ps)-h(e)-p[h(e+s)-h(e)]\ge ps(L-\ln4-1).
$$
Indeed $e/s\le \exp(-B)$ for large finite $B$, $p\le\exp(-L)$, and $1-e-ps\ge1/2$. Integrate the decreasing derivative of $h$ up to $e+ps$ to obtain at least $ps\ln(\exp(L)/(4s))$ in the first difference; the other entropy increment is at most $h(s)\le s(1+\ln(1/s))$.

Greedy must start with an indicator $Y_i$, since that gain is strictly positive and the selector's is zero. At each child every other indicator has the same conditional gain. For a fixed $j\ne i$, upper-bound the maximum at that child by the sum of the other-indicator and selector gains. Since $T,J$ are independent,
$$
G_2\le I(T;Y_i,Y_j)+I(T;J\mid Y_i)
\le I(T;Y_i,Y_j)+\delta/d .
$$
The last inequality follows by expanding $I(J;T,Y_i)$ in both orders. Before false positives the pair conveys just whether a hit occurred; the index of a hit does not further inform $T$. Data processing therefore gives
$$
I(T;Y_i,Y_j)\le h(2pr/d)-p h(2r/d)
\le (4ps/d)(\ln(1/p)+1).
$$
Alternatively, for finite $B$, compare to the pair law at $T=0$ and use convexity over selector values. Only two of the $d$ possible addresses change one marginal, so
$$
I(T;Y_i,Y_j)\le(2p/d)D({\rm Ber}(e+s)\Vert{\rm Ber}(e))
\le(4ps/d)(B+\ln d).
$$
The second term of the binary KL is nonpositive, $e+s\le2s$, and $1+s/e\le d\exp B$. Taking the smaller bound gives
$$
cO_2-G_2\ \ge\
ps\left[(c-4/d)L-c(\ln4+1)-(4/d)\ln d-2h(1/d)\right].
$$
Since $ps=d_0/(4d)$ this is at least a positive constant times $d_0 L$ once $L$ exceeds a constant depending only on $c$. Use the decoy construction for all smaller $L$. This completes both sides with no assertion that a fixed alphabet of two or a prescribed prior achieves the same unrestricted lower construction. $\square$

### BK6. Local paid stopping certificates

Suppose $r\ge1$ and $U\ne\varnothing$. Let $A_r$ be any upper bound on $V_r(h)$, for example BK5, using BK3a if needed. Choose any $\eta>0$ for the row bound below (the comparison in BK5 uses $0<\eta<1$). Use the same $d^+_{jt}$ as above. Then
$$
\begin{aligned}
 K_i&=\Delta_i-c_i+(1+1/\eta)(R-a_i)
     +\sum_t q_t S_{r-1}((d^+_{jt}-c_j)_{j\in U\setminus\{i\}}),\\
 \max\{0,\max_i(\Delta_i-c_i),L_{\rm known}\}
 &\le N_r(h)
 \le\min\{(A_r-\min_i c_i)_+,\,(\max_i K_i)_+\}.
\end{aligned}
\tag{BK6}
$$
Here $L_{\rm known}$ is any verified net value lower bound from a feasible policy. For one read the exact answer is $\max_i(\Delta_i-c_i)_+$. For no available reads it is zero.

Indeed any nonempty deterministic policy pays at least once. For its first choice $i$ use the true gain exactly. On all later reads the BK4 proof still works with the original $r_j$ frozen **before** the first choice. Average the remaining distortion cost by BK3 to get $R-a_i$, and for each $t$ take at most $r-1$ positive row surpluses. This gives $K_i$. If necessary replace $R-a_i$ by an upper bound on $R$. At $R=0$ use ordinary KL scores instead, with zero penalty. For finite $B$ one may replace each $d^+_{jt}$ by $B$ while also replacing $1+1/\eta$ by $1$: directly $D(V\Vert r_j)\le D(V\Vert W_j^t)+B$. These coarse cuts do not require the true posterior, but the $\Delta_i$ must still be true gains or correctly bounded in the required direction.

Evaluate BK1a on child intervals to obtain a new interval and intersect with the previous one. This is sound since maximization and expectation are monotone. With one-read base cases, $r-1$ additional expansions suffice for exactness. An upper bound of zero certifies stopping (possibly a tie); a positive lower bound certifies strict continuation. Otherwise the certificate is inconclusive. This recovers the information rule in nats. In `node_certificate` terminology, set `net_lower` and `net_upper` to valid endpoints for the optional net value. The triggers are `net_upper <= 0` for STOP and `net_lower > 0` for strict CONTINUE, not a sign test on the information alone. A risk certificate requires the corresponding reward or a transfer proved by DR4. The partial interval test characterizes a node, not the safety of executing the information-maximizing plan.

### BK7. Archive specialization: the adaptive first-visit and replay cuts

The other specialization takes $u=0$, so only an observable of the read process remains. Condition on arbitrary finite background $B_0$ and a possibly word-dependent side record $A$. The reference for a word $X=(X_e)_{e=1}^n$ is $Q=\prod_e Q_e$ conditional on $B_0$, not on $A$. Write
$$
 D_0'=E D(P_{X\mid A,B_0}\Vert Q).
$$
Assume this is finite. Given $A,B_0$, run any adaptive programs, allowing overlap and reuse. On the first visit to $e$ add a score $f_e(X_e)$ of absolute value at most $L$, chosen from the preceding transcript and background, with $E_{Q_e}f_e=0$. Let $Z$ be the sum and $\nu$ the expected number of distinct visits under the true law. Then
$$
 |E Z|\le L\sqrt{2\nu D_0'} .
 \tag{BK7}
$$
In particular if $\nu>0$, a measured drift $|EZ|$ forces a KL expenditure, or for a given expenditure forces a minimum number of fresh reads.

**Proof.** Reuse requires no extra edge. Conditional on the preceding reference transcript a fresh coordinate still has law $Q_e$. Its log moment $\log E_{Q_e}e^{s f_e}$ has value and derivative zero at $s=0$ and second derivative equal to a tilted variance at most $L^2$. Hence with edge reward $s f_e-s^2L^2/2$ and price one, each reference Bellman step has exponential moment at most one, even for predictable scores. Iterating from a zero terminal payoff gives $\mathfrak B_1\le0$ conditional on $A,B_0$. BK1b implies $sEZ\le D_0'+s^2 L^2\nu/2$ for both signs of $s$. Optimize, taking limits in zero cases. This use of compensated edges charges the **actual expected** fresh count rather than a worst-case union size. $\square$

Here is the replay form needed when the selection of whole programs depends on the data. Given $B_0$, fix depth-$k$ programs with visited sets $T_i(X)$, scores $h_i(X)\in[0,1]$, and nonnegative finite prices $\theta_i$ known from $B_0$. Use fixed centered coordinate functions $f_e$ (depending on $B_0$). Define
$$
 w_e=\exp\left(-\sum_{i:e\in T_i(X)}\theta_i h_i(X)\right),\quad
 K=E D(P_{X\mid B_0}\Vert Q),\quad
 \Theta=E\sum_i\theta_i,\quad H_\theta=E\sum_i\theta_i h_i(X).
$$
With $\nu=E\sum_e(1-w_e)$ one has
$$
 \left|E\sum_e(1-w_e) f_e(X_e)\right|^2
 \le 2L^2\nu(K+\Theta-H_\theta),
 \qquad \nu\le\min(n,kH_\theta).
 \tag{BK7a}
$$
To prove it, draw conditionally independent replay flags $A_i$ with probabilities $1-e^{-\theta_i h_i(X)}$. Under the comparison law draw them independently of $X$ with probabilities $1-e^{-\theta_i}$. At $\theta_i>0$, writing $p_i$ and $q_i$ for these two probabilities, convexity gives
$d(p_i\Vert q_i)\le(1-p_i/q_i)\theta_i\le(1-h_i)\theta_i$
because $1-e^{-\theta_i h}$ is concave in $h$. Zero prices give zero cost. Expanding joint KL first at $X$ and then alternatively at $A$ shows $D_0'\le K+\Theta-H_\theta$. Replay only flagged programs in fixed order, retaining actual histories and counting each address once. Given the word, the inclusion probability of $e$ is exactly $1-w_e$. The expected count is at most $k\sum_i E p_i\le kH_\theta$. Apply BK7. No bound on visitors per column or independence of the flags from the **true** word was assumed.

#### The two-bank budget and the drift term

Replay uses a finite list of programs with finite prices. In the sampled-list application assume $0<\rho<\infty$, $0\le\mu<\infty$; the estimate is at a single time, not an evolution equation.

Take two independent uniform $n$-bit words and a joint label of at most $2^n$ values per fixed independent tape. Give the tape and label as $W$. XOR each word with its zero-read coordinate modes to form residuals $U,V$. Let $D_0,D_n$ be the average modal errors for a uniform coordinate and direction without, respectively with, the other word. Use $0<b<a<1/2$ with $h_{\rm bin}(a)+h_{\rm bin}(b)=\ln2$, where $h_{\rm bin}(x)=-x\ln x-(1-x)\ln(1-x)$. Set $A_*=h_{\rm bin}'(a)$, $B_*=h_{\rm bin}'(b)$, $\Lambda=A_*+B_*$. Compare each residual marginal given $W$ with independent bias-$a$ bits, and each conditional word given $W$ and the other word with independent bias-$b$ flips around its full-read coordinate modes. The sum of the four average KLs is
$$
 2n[A_*(D_0-a)+B_*(D_n-b)]-2[H(U,V\mid W)-n\ln2].
 \tag{BK7b}
$$
Indeed a cross entropy at empirical average error $x$ against flip rate $y$ is $h_{\rm bin}(y)+h'_{\rm bin}(y)(x-y)$ per bit. Two applications of the entropy chain rule subtract twice the joint entropy. The latter is at least $n\ln2$ since the label removes at most $n\ln2$ nats and conditional XOR is invertible. In particular all four costs together are at most $2n\Lambda\varepsilon$ if $\max(D_0-a,D_n-b)\le\varepsilon$. This $\varepsilon$ is an **endpoint error** slack, not extra index bits.

For example let $B_0=(W,U)$ and replay on $V$, then reverse directions. For each direction use its conditional product reference and bounded centered scores, and call the left-hand expectation inside the absolute value of BK7a $M_j$, $j=1,2$. Let $\Theta,H_\theta$ now total the two directions. Summing BK7a by Cauchy–Schwarz gives the finite cut
$$
 (|M_1|+|M_2|)^2
 \le 2L^2\min(2n,kH_\theta)
       [2n\Lambda\varepsilon+\Theta-H_\theta].
 \tag{BK7c}
$$
For the dynamic drift comparison choose a current conditional product $Q^t$, a fixed reset law $\pi_e$, and $f_e(x)=\pi_e(x)/Q_e^t(x)-1$ with uniformly positive reference atoms. These scores are centered. If a preliminary sampled list of mean size $n\rho$ is in the background and costs $\theta_i=\mu/\rho$ on this list, then $\Theta=n\mu$ and BK7a gives precisely
$$
 \left|E\sum_e(w_e-1)(\pi_e(X_e)/Q_e^t(X_e)-1)\right|
 \le L\sqrt{2n(K(t)+n\mu)},
$$
where $K(t)$ is the actual conditional KL given the list and background at that time. One must **not** replace it by the initial cost without a dynamical argument. This is the overlapping-tree drift estimate of the archive lower-bound method. It is not by itself the logarithmic read law; the remaining calibration and achievability arguments belong to the archive theorem.

### BK8. Sharp joint frontier when every shorter observation is blind

In BK8 a log-net value is mutual information minus expected price. For a fixed tree it is the **supremum** over strictly positive probability reports. An attaining tree does not imply an attaining strictly positive report at a leaf with posterior zeros. Regrets below use these optimized values unless a common report is explicitly required.

Fix integers $m\ge2$, $2\le k\le n$, a uniform target on $\mathbb Z/m\mathbb Z$, costs $0\le c_1\le\cdots\le c_n$, $C_k=\sum_{i=1}^k c_i$, and $\delta\ge0$. Optimize over **all finite column alphabets and joint laws** satisfying conditional total correlation at most $\delta$ and
$$
 T\ \text{independent of }Y_S\quad\text{for every }S\subseteq\{1,\ldots,n\},\quad |S|<k .
 \tag{BK8}
$$
The horizon is $k$, not $n$. In particular the single-column diameter is $B=0$. The reader's private or public randomization is independent of the experiment; it does not reveal latent variables. The argument also applies conditionally on any fixed independent public tape on which the hypotheses hold with these same parameters.

For any **finite list** of bounded decision tables whose Bayes envelopes $R_j$ are invariant under cyclic shifts of the target probabilities, put
$$
 \mathcal V=\left\{\left(D(x\Vert p),\ (R_j(p)-R_j(x))_j\right):x\in\Delta_m\right\},
 \qquad p=(1/m,\ldots,1/m).
$$
For trees forced to continue initially, let $a$ be the probability of reaching $k$ reads, $J$ the information, and $G_j$ the gross Bayes gains, reporting separately for each table. Then
$$
 0\le a\le1,\qquad (J,(G_j)_j)\in a\,\operatorname{conv}\mathcal V,
 \qquad J\le\delta,\qquad E\,\mathrm{cost}\ge c_1+(C_k-c_1)a .
 \tag{BK8a}
$$
**Every tuple** on the right with these conditions on $a,J,G_j$ is achieved at the stated minimum cost, with actual total correlation $J$. The statement concerns the lower cost surface, not the possibility of arbitrary waste. Optional stopping at the root adds the zero choice, with independent mixing allowed.

**Converse.** After fixing the coins, a transcript of length below $k$ is a cylinder on fewer than $k$ entries, so its posterior is uniform. At depth $k$ take the actual posterior as $x$ and average. There are only finitely many histories, even if the addresses are randomized: conditional on a compatible coin value the posterior on a cylinder does not depend on that coin. This proves the convex-hull assertion. By BK5's full-vector bound all singleton gains vanish and $J\le\delta$. Every forced path pays at least $c_1$ and every full path pays at least $C_k$.

**Construction.** Write the chosen normalized tuple for $a>0$ as a finite mixture of elements indexed by posteriors $x^j$ with weights $\omega_j$. Draw an independent branch $D$ with probabilities $a\omega_j$ on the active branches and $1-a$ on a silent branch. The first column contains **both** $D$ and a symbol $B_1$; $D$ is not known until that column is read. Columns $2,\ldots,n$ contain the symbols $B_2,\ldots,B_n$. Equivalently generate the experiment by first drawing all the $B_i$ independently uniform, independent of $D$. On an active branch $j$ put
$$
 T=B_1+\cdots+B_k+N_j\pmod m,\qquad N_j\sim x^j
$$
with independent noise, and on the silent branch draw $T$ independently uniform. This specifies a channel given $T$ by ordinary conditioning. For $a=0$ use only the silent branch.

Missing any of the first $k$ symbols leaves an independent uniform summand even if $D$ is given; this proves (BK8). The full posterior on an active branch is a shift of $x^j$. The columns are unconditionally independent, each also independent of $T$. Thus their conditional total correlation is exactly the full-vector information, which is $J$; the branch is included in that accounting. Read column one and stop on silence; otherwise read $2,\ldots,k$. The posterior, gains and cost are as claimed. No other tree can improve on this cost **for that tuple and $a$**. $\square$

#### Closed paid values

Use the same hypotheses, write $d_0=\min(\delta,\ln m)$ and $w=C_k-c_1$. The largest optional log-net value is
$$
 \boxed{\ \big[d_0-c_1-wd_0/\ln m\big]_+\ } .
 \tag{BK8b}
$$
Indeed $0\le J\le d_0$ and $a\ge J/\ln m$, and a point posterior on the active branch attains the lower cost at each $J$. If $w\ge\ln m$ no positive value is possible. Otherwise use $J=d_0$ or stop.

For unit error and refusal price $0\le\kappa\le1-1/m$, use $t_0=1-\kappa$. The endpoint $\kappa=1-1/m$ gives ordinary zero-one Bayes risk. With costs now in risk units, the largest optional risk-net value is
$$
 \boxed{\
 \max_{\substack{0\le b\le1,\ t_0\le x\le1\\ b\,d(x\Vert1/m)\le\delta}}
 [\,b(x-t_0)-c_1-wb\,]_+ \ } .
 \tag{BK8c}
$$
Here $b$ denotes the probability of a **strict** terminal improvement, not an archive crossover rate. The leaf gain is $(\max_t P(t\mid H')-t_0)_+$. On the event of improvement let $x$ be the conditional mean of that maximum. Project the posterior to its maximizing symbol versus the rest; KL can only decrease, and $d(\cdot\Vert1/m)$ is convex by its nonnegative second derivative. Hence $J\ge b\,d(x\Vert1/m)$, and $a\ge b$. For $b=0$ there is no gain. Conversely use active probability $b$ and posterior $(x,(1-x)/(m-1),\ldots,(1-x)/(m-1))$ to attain any positive candidate. Equality at the refusal threshold gives zero gross gain under either tie convention. This proves the formula.

For an interior contact take $m=3$, $k=2$, $\kappa=3/5$, $c_1=1/40$, $c_2=1/10$, $\delta=\ln2/6$. The tangent at $x=2/3$ is $d(x\Vert1/3)\ge(\ln4)(x-1/2)$. Thus net value is at most $\delta/\ln4-1/40=7/120$, attained at $b=1/2,x=2/3$.

#### Indistinguishability and the exact price of a first-step mistake

If $n\ge k+1$, in the construction replace the active sum by $B_1+\cdots+B_{k+1}$. This second world has the **same** exact total correlation, prior, full unconditional observation law, and all joint tables $(T,Y_S)$ with $|S|\le k-1$. Even every depth-$k$ transcript now has uniform posterior. Thus its best forced value is $-c_1$. Whenever (BK8b) or (BK8c) is positive, choose the maximizing construction for that objective in the first world and denote its value by $V$. Then even a rule given all the preceding short tables and the exact root total correlation cannot certify a common strict first decision if $c_1>0$. The first world attains the largest possible loss from early stopping under the stated class. A rule allowed to abstain may correctly return “undetermined.”

More quantitatively, if the rule initiates a read with probability $x$, the regrets are at least $(1-x)V$ and $xc_1$. The best worst-case regret **for this pair with an oracle after the first read** is exactly $Vc_1/(V+c_1)$: randomize with $x=V/(V+c_1)$, read column one if continuing, then let the oracle use the optimal remainder in the actual world. Without that oracle this is still a lower bound. If $c_1=0$, the second world may tie, so no strictly harmful first read follows from this argument. The indistinguishability is a statement about depth of available true tables, not about an algorithm already given the entire joint law. In particular, inspecting one-step gains at histories of length $k-1$ would access depth $k$ and lies outside the negative result.

#### BK8d. Removing the continuation oracle

For the single-active-branch pair attaining a positive BK8c value write $a=b>0$, $C=c_1+a(C_k-c_1)$, $V=a(x-t_0)-C>0$ and $D'=C+a(t_0-1/m)$. Use the same nondecreasing costs in both worlds. A rule not told the world sees the same unconditional column law in both. Denote by regret the world optimum minus the rule's value in that world. Allow independent randomization.

* With one common read/stop policy but terminal reports optimized separately by world, the minimum worst regret is $VC/(V+C)$. Let $q$ be the probability of obtaining all $k$ designated symbols conditional on activation. The probability of starting is at least $q$: before the first read the choice is independent of activation. The cost is at least $qC$ because each start costs at least $c_1$ and on a completed active path the total is at least $C_k$. Before completion the posterior is uniform, and in the second world stays uniform throughout the budget. The two regrets are therefore at least $(1-q)V,qC$. Mixing root stop and the positive-world tree attains both bounds; equalize them.
* With common reports as well, the minimum worst regret is $VD'/(V+D')$. Now use $q$ for completion **and answering**, conditional on activation. Each such answer gains at most $x-t_0$ in the positive world and loses $t_0-1/m$ in the hidden world. Elsewhere an answer cannot beat refusal. The lower pair becomes $(1-q)V,qD'$, attained by mixing root stop and the positive-world plan with MAP answers on completed active paths and refusal elsewhere. In the ternary contact with $n=3,c_3=c_2$, the three regrets (oracle, common tree, common reports) are $7/400,21/640,91/2400$.

For a cost-free binary example take $k=2,n=3$ and always-active parity of the first two symbols versus parity of all three. With common probability reports the minimax log regret is $\ln(5/4)$ rather than zero. Weight the worlds $3/5,2/5$. Their observation laws coincide. Under this mixture, after the first pair the indicated parity has probability $4/5$, while any other pair or single leaves the prior unchanged (also for adaptive choices, by their cylinders). The largest mixture gain is $d(4/5\Vert1/2)$, giving the lower bound $(3/5)\ln2-d(4/5\Vert1/2)=\ln(5/4)$. Reading that pair and reporting $(4/5,1/5)$ oriented by parity equalizes the two regrets at the bound.

**BK8e (common log reports with prices).** More generally take one active branch of mass $a>0$, posterior a cyclic shift of $x\ne p$ with $p$ uniform, and the $k+1$-symbol hidden twin. For $C=c_1+a(C_k-c_1)$ let
$$
 f(z)=aD((1-z)p+zx\Vert p),\qquad V=f(1)-C>0 .
$$
For one common policy and common positive probability reports the exact minimax regret against the two Bayes optima is
$$
 \boxed{\ \max_{0\le z\le1}\{zV-[f(z)-C]_+\}\ } . \tag{BK8e}
$$
Indeed the mixture weighting the visible world by $z$ has the same unconditional column law and posterior the corresponding mixture. Only completed active paths inform. If their conditional probability given activation is $q$, information is $q f(z)$ and cost at least $qC$ by BK8d. Taking the full plan or stopping gives mixture optimal gain $[f(z)-C]_+$, interpreted as a supremum at reports with zero entries. This proves the lower bound on maximum regret by averaging the two regrets.

Now $f$ is strictly convex, $f(0)=f'(0)=0$, $f'(1-)>V$. Let $z_0$ solve $f(z_0)=C$, $z_1$ solve $f'(z_1)=V$. The maximum occurs at $z_*=\max(z_0,z_1)\in(0,1)$. Run the visible plan with probability $q=V/f'(z_*)\le1$ and otherwise stop. Report the shifted $(1-z_*)p+z_*x$ on active completions and $p$ elsewhere. This is optimal at the indicated mixture: if $q<1$ then $z_*=z_0$ and the plan ties with stop. The difference of its gains between the two worlds is
$q a\sum_i (x_i-p_i)\ln(((1-z_*)p_i+z_*x_i)/p_i)=q f'(z_*)=V$,
so both regrets equal their mixture bound. All proposed reports are positive. For $a=1/2$, $m=k=2,n=3$, point $x$, equal costs $c_i=f(3/5)/(1+a)$, the mixture weight is $3/5$, $q=h(1/5)/\ln2<1$ and the value is $3h(1/5)/10$. This exhibits strict randomization even with fully specified costs. $\square$


### BK9. A finite, nonsymmetric B73 witness with exact margins

Here is a separate recovery in which the columns have nonzero individual information. Under the fixed label $w$, take prior $(15,2,3)/20$ and binary columns $A,B,C,D$ with probabilities of one given the three target states:
$$
 W_A=(11,10,9)/20,\quad W_B=(10,9,11)/20,\quad
 W_C=(10,14,6)/20,\quad W_D=(1,10,2)/200.
$$
In world I the columns are conditionally independent. In world H, draw a fair independent sign and add it times $(8,9,8)/20$ to row vector $W_A$ and the **same** sign times $(9,-8,-8)/20$ to $W_B$, drawing all columns independently given sign and target. These are valid probabilities, and marginalizing the sign leaves each original table intact. With depth three, let each read cost any amount in $[7/200,1/20]$ nats.

In I every forced tree has net value **strictly below** $-163/40000$. Indeed, for $y=(x-1)/(x+1)$ and $x>0$,
$$
 \log x\le 2y+\frac{2(y_+)^3}{3(1-y^2)}.
$$
This follows by integrating the geometric series for $2/(1-y^2)$; the tail after the linear term is nonpositive for $y\le0$. For each column with probabilities $b_t$ and $\bar b=\sum_t p_tb_t$, substitute this upper bound $U$ in
$$
 \sum_t p_t[b_t U(b_t/\bar b)+(1-b_t)U((1-b_t)/(1-\bar b))].
$$
The four rational sums are respectively strictly below $(2735,1251,21173,5766)/10^6$ (entrywise). By BK5 the total upper bound is $30925/10^6$ before the mandatory first cost; subtract $7/200$.

In H, just reading $A,B$ has net value at least $666979/8000000$. Conditional equality probabilities for $A=B$ are
$e=(43/50,7/50,7/40)$, by averaging the products for both equal outcomes over the sign. With $\bar e=\sum p_te_t$, binary KL satisfies $d(x\Vert y)\ge2(x-y)^2$ by the second derivative $1/[x(1-x)]\ge4$ and tangency at $y$. Thus the information of the pair is at least
$$
 2\sum_t p_t(e_t-\bar e)^2=1466979/8000000 .
$$
Subtract at most $2/20$. This proves opposite strict decisions throughout the interval without any numerical optimization. It says nothing by itself about the direction of the change in answered error.

#### Additional finite diagnostics and their scope

For reproducibility the additional labels $u,v$ use priors $(14,4,2)/20,(4,8,8)/20$; label masses for $u,v,w$ are $(33,6,1)/40$. World I is independent on all labels, H uses the shared sign on all labels, R only on $w$. With a common cost $c$ there are $3(1+8+24)=99$ nonterminal cylinders per world after merging orders. Define a myopic mistake by $\max_i\Delta_i\le c$ but positive optimal net. The following finite results concern these tables only. Paired counts are for the two cost endpoints in increasing order.

| World | Positive optimal net | Myopic mistakes | Probability of a mistake on an actual myopic run, both endpoints |
|---|---:|---:|---:|
| I | 24 / 15 | 0 / 0 | 0 |
| H | 82 / 76 | 11 / 12 | 1 |
| R | 46 / 41 | 4 / 5 | $1/40$ |

The certificate constructs each joint atom from the displayed probabilities. At each cylinder it conditions by exact division, evaluates BK1a, and independently bounds the forced sign by one child expansion of the single-read lower and full-vector upper cuts. It compares the strictly separated signs, not rounded midpoints. For the last column only reached histories are weighted; the myopic reader takes a largest-gain read if strictly profitable, else stops. For a further check, each nonempty tree has slope at most $-1$ in its cost variable, so endpoint signs bracket all switches. In the 20 endpoint-switching cylinders there are at most two remaining reads. At price $M=\max_i\Delta_i$, one read attains zero; for each first action the certificate checks either that no child gain exceeds $M$ or that the entire continuation is strictly negative at that price. Thus their common rule is to continue strictly below the local $M$ and tie there. The history counts are not path probabilities and the diagnostic is not a general lookahead guarantee.

For all interval logs in this chapter's replay, scale by an exact power of two to $x\in[1,2]$ and set $y=(x-1)/(x+1)$. Then $0\le y\le1/3$, and after $N$ terms the omitted series is at most $2y^{2N+1}/((2N+1)(1-y^2))$. Take $N=42$, floor each retained term in units of $10^{-35}$ and add one unit per term plus a rounded-up tail to the upper endpoint. The same method bounds $\ln2$. Square roots use integer square-root floors with the next grid point as upper endpoint. Overlapping enclosures test consistency of independently derived identities; the identities themselves follow from the proofs, not from enclosure overlap.
