# Strictly positive sharp family

Fix $N=n+1$, $1\le r<n$, $m\ge1$, $s\ge2$, all integers. We attain the full bound $L=\binom N2-\binom{r+1}2$ of [the conditional certificate](CERTIFICATE.md) at a single memory cut. The number of possible future tags is $L+1$. This is not a fixed-alphabet sharpness claim.

## 1. Hidden state and target rank

Let $e_0,\ldots,e_n$ be point masses. Use $A=n^{-1}\sum_{i=0}^{n-1} e_i$, $B=(A+e_n)/2$ and $b_i=e_i-A$ for $i=1,\ldots,n$. State $n$ is called special. For any column $z$ use moments

$$
x_0=\sum_h z_h,\qquad x_n=z_n-x_0/2,\qquad
x_i=z_i-z_0\quad(1\le i<n).
$$

Denote this linear map by $C_*$. It sends $B$ to the **unit vector at index 0** and each $b_i$ to the unit at $i$. Thus these coordinates are invertible. Each moment lies in $[-1,1]$ for probability columns. A late query $j=1,\ldots,r$ scores a Bernoulli bit drawn with mean

$$
f_j(h)=\tfrac12+\tfrac14 (C_* e_h)_j\in[1/4,3/4].
$$

The constant function and these $r$ traits have rank $r+1$. Their conditional forecasts on a normalized belief are $\tfrac12+x_j/4$. The optional formal index $j=0$ is the constant $3/4$, never a discriminator. Question 1 is among the genuinely available questions.

## 2. A stale and a live reading with the same static calibration

A visible context $c=0,\ldots,m-1$ has any full-support distribution. Put

$$
u_c=(s+1)^c,\qquad
\pi(u)=\frac{A+u e_n}{1+u}=B+t(u)b_n,\qquad
t(u)=\frac u{1+u}-\frac12 .
$$

Two independent draws conditional on $c$ give an old physical state $H_-$ and the reset state $H_0$, both with distribution $\pi(u_c)$. This reset is the specified preparation, not a requirement that the subsequent homogeneous transition mix in one step. The context is not an extra evolving hidden coordinate. After preparation, transitions depend only on the current state. Each draw, measurement error and subsequent edge draw uses an independent innovation source.

An old measurement on $H_-$ is saved and delivered at the cut as the delayed packet $D$. A single optional live read on $H_0$ yields $Y$, using the **same** instrument:

$$
\lambda_y=\frac{2(y+1)}{s+1},\qquad
\Pr(y\mid h)=\begin{cases}\lambda_y/s&h=n,\\1/s&h<n,\end{cases}
\qquad y=0,\ldots,s-1 .
$$

Since $\sum_y\lambda_y=s$, every channel row is positive and normalized. The act of reading does not alter the state or its subsequent transition. Given $c$, the outputs $D,Y$ are independent with the same law

$$
\mu_c(y)=\frac{1+u_c\lambda_y}{s(1+u_c)}.
$$

Bayes' rule gives $H_0\mid c,d\sim\pi(u_c)$, whereas $H_0\mid c,d,y\sim\pi(u_c\lambda_y)$. Every $c,d,y$ has positive probability. Because only the last moment changes at preparation, all queried traits have conditional mean $1/2$ with either packet. For every *single* external query $j$ the joint laws $(c,D,\mathrm{bit}_{j,0})$ and $(c,Y,\mathrm{bit}_{j,0})$ coincide. This does not identify the coupling to $H_0$ or later tags.

All $ms$ live posterior parameters are distinct. Indeed $t$ is strictly increasing for positive arguments and $u_c\lambda_y$ is proportional to $(s+1)^c(y+1)$, with disjoint ranges across $c$. The $m$ passive parameters are also distinct. A passive and a live parameter need not differ for **every** $y$: for odd $s$ the middle sensor output has $\lambda_y=1$. Strict improvement requires variation across receipts, not a change on every draw.

## 3. One common, time-homogeneous tagged kernel

List all $L$ pairs $(i_k,j_k)$ with $n\ge i_k>r$ and $0\le j_k<i_k$ by **decreasing** first index and **increasing** second index within a row. The list begins at $(n,0)$. Append a terminal pair $(i_L,j_L)=(1,0)$. Let $\delta=1/8$ and define physical lines

$$
P_k(t)=B+t b_{i_k}+\mathbf1_{j_k>0}\delta b_{j_k},
$$

where the last term is omitted for $j_k=0$. For $0\le t\le\delta$ these are strictly positive probability columns: the coefficient left on $A$ is at least $1/4$, while $e_n$ retains at least $1/2$. The initial line $P_0(t)$ additionally allows the whole interval $-1/2<t<1/2$ by direct inspection. In moment coordinates the only nonconstant entry on line $k$ is $i_k$ with value $t$; a nonzero anchor $j_k$ has fixed value $\delta$.

For each tag $k\in\{0,\ldots,L-1\}$ and moment column $x=C_* z$ define

$$
(g_k,h_k)=
\begin{cases}
(x_0,\ x_0+x_{i_k}/4),&j_k=0,\\
(x_0+x_{i_k}/4,\ x_0+x_{i_k}/4+x_{j_k}/4),&j_k>0.
\end{cases}
$$

The joint next-state mass associated to this tag, and that for a separate reset tag $*$, are

$$
K_k z=\frac{g_k P_{k+1}(0)+h_k P_{k+1}(\delta)}{4L},\qquad
K_*z=\left(x_0-\sum_{k=0}^{L-1}\frac{g_k+h_k}{4L}\right)B.
$$

These formulas are **linear in the current distribution**, so evaluating them on each point mass gives fixed edge probabilities, not an instrument told the agent's belief or the current line number. For every probability column, both weights are positive and $g_k+h_k\le3$, so reset probability is at least $1/4$. All entries of all $K_o$ are strictly positive; their total mass on each point mass is one. Sample the tag and successor jointly from that fixed row using a new independent draw each step. This yields a finite hidden Markov chain with visible edge tags, not necessarily a conditionally independent emission from the successor alone.

By normalizing the joint column, tag $k$ moves the posterior to

$$
P_{k+1}\left(\delta\frac{h_k}{g_k+h_k}\right),
$$

and reset gives $B$. The same kernel applies after every word, at every date, to all contexts and receipts.

## 4. Why no word distinguishes early

Follow two full-support initial beliefs on $P_0$. After any word of length $\ell$ they either coincide or lie on a common line $P_a$ with $a\le\ell$. For induction, equal beliefs stay equal and reset makes them equal. Given an incoming line $a$, a tag $k\le a$ sends both to line $k+1\le a+1$. A tag $k>a$ makes them equal:

- If $i_k<i_a$, both tested coordinates are below the varying coordinate $i_a$; the weights agree across the two beliefs.
- Otherwise $i_k=i_a$ and $j_k>j_a$. Here $j_k$ is nonzero and absent from the incoming line, hence $g_k=h_k$. The normalized parameter is $\delta/2$ independently of the incoming parameter, **even if the tag probability differs**.

For $\ell<L$ every line that can still differ has varying coordinate above $r$. Each queried answer therefore agrees. This is an all-word argument, not a check along one chosen trajectory.

For the chronological word $w_*=(0,1,\ldots,L-1)$ each tag matches the incoming line. On line $k$ its two weights are $(1,1+t/4)$ when $j_k=0$, and $(1+t/4,1+t/4+1/32)$ otherwise. In either case $h_k/(g_k+h_k)$ is injective in $t$ by cross-multiplication. Consequently distinct initial parameters reach distinct terminal parameters. On line $L$ the varying coordinate is 1, so query 1 separates them. Strict positivity ensures the word occurs with positive probability under every initial history. No uniform probability or risk margin follows.

The likelihood distinction is immediate: on $P_0(t)$ the probability of the first tag being 0 is $(2+t/4)/(4L)$, injective in $t$. A short-horizon report merger here would already be wrong for forecasting that tag.

## 5. Memory and access

After $c,D$ and, when purchased, $Y$, a **single** name crosses the cut. No context, receipt, earlier answer or action log is later free. The future tag word and external query are supplied. The live benchmark knows all three cut fields; the passive benchmark knows $c,D$. The access cost distinguishes no read from at most one live read; there is no later opportunity.

For $h<L$ any fixed reference initial parameter suffices for every history and both benchmarks. For $h\ge L$:

- To match the live benchmark, writing $(c,Y)$ attains $ms$ names. Fixing any delayed value $d$, the common word $w_*$ and query 1 distinguish all $ms$ such pairs. They cannot share names, even if $D$ also influences the write.
- Without a live read, a write depending only on $c,d$ necessarily merges distinct live parameters for that same $c,d$; any width fails to match the full benchmark. In particular a rule deciding whether to read from $c,d$ cannot skip at even one supported pair and still attain exactness.
- For the old-only benchmark, $c$ alone suffices and, fixing $d$, the $m$ different contexts must remain distinct. If $c$ were instead given free at decoding, the late live and passive widths would be $s$ and 1 by the same per-context argument.

These widths apply to the unbounded horizon as well: the sufficient names reconstruct the initial belief for every word. Bits for a fixed-length register are ceilings of base-two logarithms of widths. The separating target is a conditional probability under strictly proper loss, not necessarily a different hard classification.

For clarity, with $p_{c,y}$ the route's live answers on query 1, $p_c$ the passive answer and $q_{c,y}$ the route probability from the live belief, the conditional improvement over passive Brier risk on that route is

$$
\frac{\sum_y \mu_c(y) q_{c,y}(p_{c,y}-p_c)^2}
{\sum_y \mu_c(y) q_{c,y}}>0 .
$$

It is independent of $d$. The denominator is the passive word probability and every weight is positive. The square can be extremely small: the exact oracle deliberately records this rather than asserting operational detectability.
