# Immutable masks and the price of renewing a live decoder

**Scope.** A read-once probabilistic decision problem. The memory being optimized is *decoder state*, not old storage, computation, model precision, physical RAM or energy. The argument derives an achievable rate and a matching converse over all state-bounded online machines, without fixing a decoder policy. The continuous limits below are written mathematics. The finite formalization boundary is in [README.md](README.md).

## 1. Experiment, clock, and objective

Fix integers $n\ge w\ge1$, $0\le a<w$, $b=w-a$. All coordinates are numbered from zero.

* The old summary is a fixed immutable array of $n$ bits $X_i$, i.i.d. Bernoulli with parameter $r\in(0,1)$. Its contents cannot be rearranged by an encoder.
* Independently, $Z_0,\ldots,Z_{n-1}, Z_*$ are fair independent bits. Late observations $Y_i=Z_i\oplus E_i$ and $Y_*=Z_*\oplus E_*$ use independent errors, independent also of the old and latent bits. Flip rates are $d$ and $d_*$ respectively, both strictly between 0 and $1/2$.
* Read $X_0,\ldots,X_{w-1}$. For $j=0,\ldots,n-1$ read $Y_{(a+j)\bmod n}$, then, if $j<n-w$, read $X_{w+j}$. Read $Y_*$, then receive $q\in\{0,1\}$ and answer once. The target is
$$
T_q=Z_*\oplus\bigoplus_{i<n} X_i(Z_i\oplus q).
$$
The two answers differ on every odd-weight old array. Take the maximum of the two *prior-average* errors for fixed $q$, not an adversary selecting $q$ from the realized trajectory. The same results hold under a fair independent query. Each converse except exact recovery even allows $q$ in advance.
* A width-$M$ machine has one of $M$ possible labels between ticks, including across the anchor/query boundary. Each tick uses only this label, its new bit and the public input-independent clock. No rereads, hidden data-dependent pointers, partial outputs, or uncharged carried state. We charge $\lceil\log_2 M\rceil$ bits and **not** transition-table size, within-tick combinational cost or the public clock. Randomized machines may sample an independent table of transitions in advance. Conditioning on it reduces to the deterministic case for per-query linear bounds. Fresh independent coins can be represented this way; any carried information that is not exogenous must be in the label.

The old order, stream lengths, tick kinds, field counts, channel laws and queries are identical for all offsets. Only the order of new receipts differs. In particular the fresh observations are not chosen by the decoder.

Let $\widehat T_q$ denote the same formula using $Y$ instead of $Z$. Since $(Z,E)\mapsto(Y,E)$ is invertible and $Z$ is uniform, $Y$ is uniform independent of $E$. For any output $A$, the conditional signed agreement is
$$
\mathbb E[(-1)^{A\oplus T_q}\mid X,Y,Y_*,q,A]
=(1-2d_*)(1-2d)^{|X|}(-1)^{A\oplus\widehat T_q}.
$$
Here $Y$ in the conditioning denotes the ordinary receipts. Thus the full-record Bayes answer is unique and is $\widehat T_q$. Define
$$
\zeta=1-2rd,\qquad p=\frac{r(1-2d)}{\zeta},\qquad \rho=(1-2d_*)\zeta^n.
$$
Write $\Pr_p$ for the tilted law in which only the old-bit parameter changes, from $r$ to $p$. Multiplying each old-word probability by $(1-2d)^{|X|}$ gives exactly $\zeta^n$ times its tilted probability. Consequently
$$
G_q=\mathbb E_p[(-1)^{A\oplus\widehat T_q}],\qquad
\Pr[A\ne T_q]=(1-\rho G_q)/2.
$$
The oracle error is $(1-\rho)/2$. For $0<\eta<1$, let $B_\eta$ be the minimum number of bits retaining $G_q\ge\eta$ for both queries with **one** controller. Thus $\eta$ measures retained advantage over random guessing. We use fixed $0<p<1/2$ in the rate theorems. Unsubscripted $G$ in converses denotes any one $G_q$.

**Nonvanishing example.** With $r=(n+2)/(16n+2)$, $d=1/(n+2)$ we get $p=1/16$ and $\zeta=8n/(8n+1)$. Bernoulli's inequality gives $\zeta^n\ge 1-n/(8n+1)>7/8$. Choose $d_*=(1-(4/5)\zeta^{-n})/2\in(0,1/2)$. This gives $\rho=4/5$ at every length. Ordinary noise per bit shrinks; the mean number of ordinary flips tends to one. With fixed positive $r,d$, $\rho$ instead decays exponentially; a fixed retained fraction would then **not** be a fixed absolute error gap.

## 2. Identical static information, including at every cut

At each ordinary tick the fresh bit closes an already-read old coordinate. At peak $j$, after the initial $w$ old reads and $j$ release/refill pairs, the live indices are
$$
[0,a)\ \cup\ [a+j,w+j),\qquad 0\le j\le n-w.
$$
Thus $a$ old bits are pinned, $b$ are a moving queue. After the last refill we drain the queue, then the pins. The number of closed pairs, live old bits and untouched pairs at every cut is independent of $a$.

At any **single** cut, match closed coordinates to closed coordinates, live to live, untouched to untouched, and retain the anchor and query. Within each such class use any bijection, moving both endpoints of a pair together. This is a bijection of prefix words and separately of suffix words preserving probabilities and the joint law of the targets. In particular all one-message risks, with arbitrary past encoding and an unrestricted suffix decoder, agree at every label budget. This applies under the raw noisy law, not just under the tilt. It does *not* preserve the suffix tick order as a filtration. The bijections at distinct cuts need not be compatible.

For **exact Bayes decisions** the closed pairs have response signature
$$
D=\bigoplus_{\rm closed} X_iY_i,\qquad P=\bigoplus_{\rm closed} X_i.
$$
Together with the live mask these suffice. They do not necessarily suffice for posterior *confidence*: that can also depend on the closed weight. Distinct signatures differ on some suffix: at $q=0$, the live mask is the index of a signed Walsh character and $D$ its sign, and $q=1$ then identifies $P$. For zero, one or at least two closed pairs the number of possible $(D,P)$ is respectively 1, 3 or 4. The two closed pairs $(1,D),(1-P,0)$ realize any signature, and unneeded closed pairs can be zero. All live words can occur. Strict positivity and uniqueness of the Bayes decision force agreement on every observed word, also almost surely over exogenous randomness. Hence
$$
\boxed{B_1=w+2\quad(n\ge w+2).}
$$
Indeed the peak with two closed pairs forces $4\cdot2^w$ labels. Storing the live bits and these two parities, then folding $Y_*$ into $D$, attains it. Padding unused slots with zeros and tracking their positions by the fixed clock does not require a pointer.

## 3. Constructions

Let $F_m(J)$ be the sum of the $J$ largest tilted word masses in dimension $m$, clipped to 1 for $J\ge2^m$, with $F_m(0)=0$. Ties are fixed deterministically. Write $V_m(t)=\sum_{i=0}^t\binom mi$ for $0\le t\le m$.

**Separate codebooks.** Choose the top $K_A$ pinned and $K_B$ moving words, both counts positive. Keep the two indexes and $(D,P)$, or one absorbing failure label. Until a word has filled, index any admissible word extending the current prefix; the clock supplies its length. When none exists fail permanently. When a moving receipt arrives use its oldest bit to update $D,P$, then keep the remaining suffix. The suffixes of admissible words number at most $K_B$; they too can be indexed by a representative. At the next old tick append the new bit and check admissibility anew. During final draining use shorter suffix representatives as needed. Pinned receipts use the saved pinned index. Return $D\oplus Y_*\oplus qP$ on success, zero otherwise. This one machine works for both queries. Failure depends only on $X$, hence contributes exactly zero signed gain by the independent fair anchor. With $N=n-w+1$ peaks,
$$
M\le4K_AK_B+1,\qquad
G_q\ge F_a(K_A)\,[1-N(1-F_b(K_B))]_+ . \tag{1}
$$
More precisely, the gain is the pinned mass times the probability that **all** $N$ overlapping moving windows lie in the codebook. The union bound in (1) is optional. For $b=1,K_B=2$ it is exact.

**Joint codebook.** At each peak require the *combined* live weight to be at most $t$. Keep the live word in chronological old-bit order, padding it to $w$ on the right with zeros. The clock specifies exactly which coordinate to erase, how many zeros are padding and where to append. No intermediate step has higher live weight than both its adjacent peaks. Define $S(t)$ to be the probability under $\Pr_p$ that every peak has weight at most $t$. The same parity and failure convention gives
$$
M\le4V_w(t)+1,\qquad G_q=S(t). \tag{2}
$$
Both constructions are state counts, not fast-transition claims.

## 4. A stopping converse

Condition on coins and fix $q$. Stop at the **first** peak whose live word has more than $t$ ones, $0\le t<w$. Its occurrence at a given tick and label depends only on the prefix. Given the prefix, the unseen live receipts are fair and future untouched pairs are independent. For a fixed peak $j$ and state $s$, average the continuation's signed output times all future-only oracle signs over the untouched pairs and anchor. This gives a single $f_{js}(y)\in[-1,1]$ on the live fresh bits, independent of which prefix led to $s$. Thus the prefix's conditional gain is, up to a sign, the coefficient
$$
c_{js}(x)=2^{-w}\sum_y(-1)^{x\cdot y} f_{js}(y).
$$
The phase and closed parity can be absorbed into the sign or the coefficient. Orthogonality gives $\sum_x c_{js}(x)^2\le1$. Let $r_{jsx}$ be the mass of first crossings at this peak, state and live word. Each such cell has mass at most
$$
\mu=p^{t+1}(1-p)^{w-t-1},
$$
since the unconditional live law at each peak is product Bernoulli. The cells are disjoint and their total mass is $1-S(t)$. Cauchy–Schwarz gives
$$
G\le S(t)+\sum_{j,s,x} r_{jsx}|c_{js}(x)|
\le S(t)+\sqrt{N M\mu}. \tag{3}
$$
To use the formal signed-cell bound, make **one list entry per pair** $(j,s)$, with its internal label type of size one. Its phase is an arbitrary function of $x$, so choose it to make that row's coefficient nonnegative. The list has length $NM$, the product charge is unchanged and the sum now bounds the signed contributions from *all* prefixes, even if their closed signs disagree. These phases are proof devices, never decoder side information.

The important choice is *first*, not last or heaviest. Conditioning on the future in the event could change the fresh law needed by the transform.

## 5. A converse that does not lose a factor of the horizon

The factor $N$ in (3) can be exponentially costly. This section gives a different obstruction. Write $m=n-a$ and
$$
L=\left\lceil \frac{\lfloor m/b\rfloor}{2}\right\rceil,\qquad
k=\lceil L/2\rceil.
$$
Split the moving bits into consecutive, disjoint blocks of $b$. Keep full blocks numbered $0,2,\ldots,2L-2$. Condition on the other moving bits and their receipts, the anchor receipt, query and coins, but **not** the old pins or their terminal receipts. The selected pairs remain independent under the tilted law. In moving coordinates assign virtual ticks $2i$ to old bit $i$ and $2(i+b)-1$ to its receipt, ignoring blank ticks. For each selected block all its old reads precede all its receipts; these spans are disjoint. Intervening fixed inputs only specialize transition maps. Incomplete end blocks and other fixed suffix symbols are absorbed into those maps or the terminal function.

Give free computation and even arbitrary state between spans, but only $M$ labels at each selected midpoint. Write $U$ for the pinned mask, $z$ for its terminal receipts, and $(x_j,y_j)$ for selected blocks. The initial state is a function of $U$. At each span write
$$
t=e_j(s,x_j)\in[M],\qquad s'=d_j(t,y_j).
$$
Permitting arbitrary such maps only helps the decoder. In particular $s$ need not be reconstructed at $s'$; carrying it alongside $t$ would be an illicit bypass. Remaining output and fixed oracle signs form a terminal function $v(s,z)\in[-1,1]$. Write $\chi_x(y)=(-1)^{x\cdot y+q|x|}$; signs for the pin use the same convention. The gain is the expected terminal value multiplied by the pinned character and all selected characters.

### Scalar contraction

If we additionally fix the pins and their receipts, a continuation bounded in magnitude by $C$ can correlate by **more than** $C/2$ with at most one character per label, for a given sign. Indeed two different characters agree half the time, and the sum of their two signed correlations is at most $C$. Apply the same argument after negation. Averaging the old word at a span thus contracts the bound to $C(1+F_b(M))/2$. Backward iteration yields
$$
|G|\le [(1+F_b(M))/2]^L . \tag{4}
$$
The product is a continuation bound, not an assumption of independent block errors.

### Joint support budget

Leave the pins random. Let $V_{L+1}(s,z)=v(s,z)$, and let $V_j$ be the continuation, averaged over selected blocks from $j$ onward with their signed characters included, *without* the pinned character. Thus $|V_j|\le1$. Put
$$
H_j(u,s)=\mathbb E_z\chi_u(z)V_j(s,z),\qquad
c_{jt}(u,x)=\mathbb E_{y,z}\chi_x(y)\chi_u(z)V_{j+1}(d_j(t,y),z).
$$
For every incoming state,
$$
H_j(u,s)=\sum_x\Pr_p(x)c_{j,e_j(s,x)}(u,x).
$$
The crucial point is that for fixed $j,t$ there is **one** bounded continuation function of $(y,z)$, not a new one for each pin. Parseval on the product cube gives $\sum_{u,x}c_{jt}(u,x)^2\le1$.

Fix $0<\kappa\le1$. Mark $(u,x)$ at span $j$ if some label has $|c_{jt}(u,x)|>\kappa$. Let $J_j(u)$ count the marked $x$ and $A_j(u)$ be their tilted mass. Then
$$
\kappa^2\sum_u J_j(u)\le M,\qquad
\sup_s |H_j(u,s)|\le\kappa+(1-\kappa)\prod_{i=j}^L A_i(u). \tag{5}
$$
The first inequality sums the energy over labels. For the second, use induction: unmarked coefficients are at most $\kappa$ in magnitude **for every state**; each marked coefficient is bounded by $\sup_{s'}|H_{j+1}(u,s')|$ by averaging over $y$. The terminal bound is 1. This proof allows different codebooks at every step and addresses the same controller across the record.

Take integers $J,K\ge0$ with $2M\le\kappa^2 K(J+1)$. At most $K$ pinned masks can have $J_j(u)>J$ on more than half the spans, by summing the first part of (5) over spans. All other masks pay at least $k$ factors no greater than $F_b(J)$. With $u_0=F_b(J)$ and $t_0=F_a(K)$ we obtain
$$
\boxed{G\le\kappa+(1-\kappa)
       [u_0^k+(1-u_0^k)t_0].} \tag{6}
$$
The lists of marked words may depend on the conditioned outside symbols and coins. The right-hand side does not. Averaging therefore preserves the conclusion. Merely taking the larger of two separate storage bounds for pins and moving bits would lose the additive rate below.

At the first peak, conditioning instead on future-only old coordinates and averaging the fresh continuation, Parseval on the whole $w$-bit live word gives a simpler bound:
$$
M\le\kappa^2 K\quad\Longrightarrow\quad G\le\kappa+(1-\kappa)F_w(K). \tag{7}
$$
This follows by counting live masks whose assigned label has absolute correlation above $\kappa$.

## 6. A finite separation at nonzero noise

Take $n=65\,536$, $w=64$, the rates of §1, and $\eta=9/10$. The Bayes floor is 10%; the requested error is at most 14%.

* **Pinned, $a=63$.** Keep at most six ones in the first 63 bits and both values of the single moving bit. $K_A=75\,611\,761$ and $8K_A+1=604\,894\,089<2^{30}$. The exact gain is $F_{63}(K_A)>0.90251$ and the actual error is between 0.13899493 and 0.13899494.
* **FIFO, $a=0$.** Let $M=2^{40}$. For any subset of at most $M$ masks, its mass is at most
$$
\frac{M15^{52}+\sum_{i=0}^{64}\binom{64}i(15^{64-i}-15^{52})_+}{16^{64}}
\le\frac{1999}{2000}.
$$
Indeed each selected weight contributes at most its excess above threshold plus that threshold. The threshold cuts the weight-12 shell; the program also checks equality to $F_{64}(M)$. There are 512 selected spans. By (4), $G\le(3999/4000)^{512}\le1/(1+512/4000)\le8/9$. Error is therefore at least $13/90>7/50$. A width with 40 bits or less is impossible. Formula (1) with moving radius 15 gives a 50-bit upper certificate.

Consequently the approximate online minima differ by **at least 11 bits**. Neither minimum at 14% is asserted exact. Both exact Bayes minima are 66 bits. Even *every* isolated cut has a 30-bit solution: at most 64 bits are live, and one can use at most 63 for the radius-six part and one uncoded, plus two parities and the failure state. At cuts after the anchor only the completed parities are needed. Alternatively pull the pinned machine across each separate cut isomorphism. A list of all the static optima, even supplemented by the exact widths, cannot predict the approximate online cost.

As a side-channel check in a separate block example, $a=5,b=1,L=4,p=1/3$, two midpoint labels, $\kappa=1/2,K=8,J=1$ give $G\le3799/4374$. A fake implementation carrying the five pins and a parity *beside* those labels gets 1. Its true product alphabet has 128 labels. This is an intentionally invalid implementation of the claimed two-label budget, not a violation.

## 7. Written rate theorems

All limits use fixed tilted $0<p<1/2$, fixed $0<\eta<1$, and $w\to\infty$. Put
$$
h(x)=-x\log_2x-(1-x)\log_2(1-x),\quad
v=p(1-p)\big[\log_2((1-p)/p)\big]^2.
$$
Write $D(x\|p)$ for Bernoulli relative entropy in **nats**, $D_2=D/\ln2$ in bits; $\Phi$ is the standard normal cdf. Constant-factor changes in label count and bit rounding are $O(1)$.

### Tools for counting words

For $t\le m/2$,
$$
\log_2 V_m(t)=m h(t/m)+O(\log(m+1)).
$$
Indeed the largest shell is the last, and its cardinality is between $2^{m h(t/m)}/(m+1)$ and $2^{m h(t/m)}$ by evaluating the modal probability in a binomial with parameter $t/m$. Let $Q_m(s)$ be the least number of words giving mass at least $s$, for fixed $0<s<1$. The binomial central limit theorem puts the first reaching shell at $mp+\sqrt{mp(1-p)}\Phi^{-1}(s)+o(\sqrt m)$. The preceding and reaching balls bracket $Q_m(s)$, giving
$$
\log_2 Q_m(s)=m h(p)+\sqrt{m v}\,\Phi^{-1}(s)+o(\sqrt m). \tag{8}
$$
For bounded $m$ simply use $O(1)$. We use the usual independent-sum CLT and its functional version below; no assumption of independence of overlapping windows is made.

### Theorem A: bounded relative horizon

Suppose $(n-w)/w\to\ell<\infty$ and $b/w\to\beta\in[0,1]$. For a standard normal $Z$ independent of a standard Brownian motion $W$, let $z_\eta$ be the $\eta$-quantile of
$$
\sqrt{1-\beta}\,Z+\sup_{0\le t\le\ell}[W(t+\beta)-W(t)] .
$$
Then
$$
\boxed{B_\eta=w h(p)+\sqrt{w v}\ z_\eta+o(\sqrt w).} \tag{9}
$$

**Proof.** Center each live weight by $wp$ and divide by $\sqrt{wp(1-p)}$. The maximum is the sum of the centered pinned term and the maximum of increments of length $b/w$ of the moving partial-sum process, on the $1/w$ grid. The pinned term converges by the CLT (or variance tending to zero). By the functional CLT for i.i.d. bounded centered summands, the linearly interpolated moving process converges to Brownian motion on a fixed compact interval containing all needed arguments, extending the i.i.d. sequence if necessary. The two parts are independent. Continuity of the limit paths, density of the grid and convergence of the endpoints give precisely the displayed maximum law. Its cdf is continuous and strictly increasing: for $\beta=0$ it is normal, and otherwise decompose $W$ on $[0,T]$, $T=\ell+\beta$, into its bridge and the independent linear part $tW(T)/T$. Every increment has the same additive independent normal term of variance $\beta^2/T$.

For any fixed $\epsilon>0$ take integer thresholds $t_\pm$ within one of $wp+\sqrt{wp(1-p)}(z_\eta\pm\epsilon)$. Eventually $S(t_+)>\eta$ and $\eta-S(t_-)$ stays positive and bounded away from zero. Apply (2) and the volume estimate at $t_+$ for the upper bound. By (3),
$$
\log_2 M \ge -\log_2 \mu-\log_2 N+2\log_2(\eta-S(t_-)).
$$
Here $-\log_2\mu=w h(p)+(t_-+1-wp)h'(p)$ and $\log_2N=O(\log w)$. Let $\epsilon\downarrow0$. This proves (9), without allowing the machine to inspect the future maximum.

### Theorem B: diverging renewals

Suppose $L\to\infty$ with no required limit for $a/w$. Define $r_L\in[p,1/2]$ uniquely by
$$
bD(r_L\|p)=\min\{\ln L,\ bD(1/2\|p)\}.
$$
Then
$$
\boxed{B_\eta=a h(p)+ b h(r_L)+\sqrt{a v}\,\Phi^{-1}(\eta)+o(\sqrt w).} \tag{10}
$$
In particular the renewal maximum sets the moving term, while at this precision the requested retained fraction enters only through the pinned component.

**Proof, scan upper.** First suppose $b\to\infty$ and put $\lambda=\ln L$. Fix $\epsilon>0$. A moving codebook of log size at most
$$
b h(r_L)+O_p(\epsilon\sqrt b+\log(b+1)+1)
$$
can cover all moving windows with probability tending to one. Here $O_p$ means a deterministic constant depending on $p$, not stochastic order. Use the whole cube if $r_L+\epsilon/\sqrt b\ge1/2$, where the volume cost follows by bounded derivative on $[p,1/2]$. Otherwise take the ball up to $\lfloor b r_L+\epsilon\sqrt b\rfloor$. There are $N\le (2L+1)b$ windows, but a naive union bound over all of them can be too expensive.

Use a grid of starting positions at stride $d_g=\max(1,\lfloor b/H\rfloor)$, where $H=\lceil 24\lambda/\epsilon^2\rceil$. The grid has $O(LH)$ points including the last partial interval. At each grid point the binomial exponential-moment bound gives
$$
\Pr\left\{\text{weight}\ge b r_L+\epsilon\sqrt b/2\right\}
\le \exp\{-\lambda-c_p\epsilon\sqrt\lambda\}
$$
for some $c_p>0$. Indeed the bound at fraction $s>p$ is $\exp[-bD(s\|p)]$ by optimizing $(1-p+p e^t)^b e^{-tbs}$ over $t>0$. On $[p,1/2]$, $D''(s\|p)=1/[s(1-s)]$ is bounded above and below by positive constants, so $D'(r_L\|p)\ge c'_p\sqrt{\lambda/b}$ in this unsaturated case. A union bound over the grid tends to zero.

If the stride is one, this suffices. Otherwise changes within any interval of length at most $d_g\le b$ are partial sums of independent mean-zero differences $X_{i+b+j}-X_{i+j}$ of distinct moving bits, in $[-1,1]$. They need **not** be independent of the first window, and we do not condition on its value. For sums $S_i$ of such differences, $\mathbb E e^{tS_j}\le e^{jt^2/2}$ by convexity and $\cosh t\le e^{t^2/2}$. On the first crossing of $u>0$, the expected exponential of the remaining increments is at least one. Summing over possible first crossings therefore gives $\Pr(\max_{i\le j}S_i\ge u)\le e^{-u^2/(2j)}$ by choosing $t=u/j$. With $u=\epsilon\sqrt b/2$, this is at most $e^{-\epsilon^2 H/8}\le L^{-3}$. A second union bound over the intervals proves the scan claim.

Use (1) with its exact success interpretation and $Q_a(\eta+\delta)$ pinned words, $0<\delta<1-\eta$. The joint success eventually exceeds $\eta$. Formula (8), followed by $\epsilon,\delta\downarrow0$, gives the upper bound; take subsequences with $a$ bounded or diverging as necessary.

**Proof, moving converse.** Set $t=\lfloor b r_L-\epsilon\sqrt b\rfloor$, $J=V_b(t)$. Eventually $t/b>p$ because $\sqrt b(r_L-p)\to\infty$. We claim
$$
L(1-F_b(J))\to\infty . \tag{11}
$$
Tilt the binomial to parameter $s=r_L-\epsilon/(2\sqrt b)$. With probability bounded below by a positive constant depending on $\epsilon,p$ the count lies within $\epsilon\sqrt b/4$ of $bs$. This follows from the CLT along each convergent parameter subsequence in the compact interior of $(0,1)$; equivalently use the triangular-array CLT for bounded Bernoulli differences with total variance growing linearly. The count there is above $t$. At count $b x$ in this interval, the log likelihood ratio of the tilted law to the $p$ law is
$$
b[D(x\|p)-D(x\|s)]\le bD(r_L-\epsilon/(4\sqrt b)\|p).
$$
The right side is below $\ln L$ by a quantity tending to infinity, also at saturation, since $D'$ on the intervening interval is bounded below by a positive multiple of $r_L-p$. This proves (11) without a prefactor that would incorrectly require $\ln L\gg\ln b$. Thus $F_b(J)^k\to0$, and
$$
\log_2 J\ge b h(r_L)-O_p(\epsilon\sqrt b+\log(b+1)+1).
$$

**Proof, joint converse.** For $a\to\infty$ choose $0<\delta<\eta$ and $K=Q_a(\eta-\delta)-1$. Then $F_a(K)<\eta-\delta$ and $K$ has the same logarithmic expansion as $Q_a(\eta-\delta)$. Choose fixed $\kappa>0$ so small that $\kappa+(1-\kappa)(\eta-\delta)<\eta$. By (6), for all sufficiently large lengths an admissible machine must have
$$
M>\kappa^2 K(J+1)/2.
$$
Take logs, apply (8), and send $\epsilon,\delta$ to zero. If $a$ is bounded, (4) and (11) alone imply $M>J$ eventually. If instead $b$ is bounded, storing its entire word costs $O(1)$, and (7) with $K=Q_w(\eta-\delta)-1$ gives the matching lower bound with $w=a+O(1)$. These subsequences cover every possible scaling, proving (10).

### Corollaries

If $b/w\to\beta$ and $\log_2(n/w)/w\to\tau\in[0,\infty]$, define
$$
H_p(s)=\max\{h(x):0\le x\le1,\ D_2(x\|p)\le s\}.
$$
Then
$$
\boxed{\lim B_\eta/w=(1-\beta)h(p)+\beta H_p(\tau/\beta),}
$$
with the second term taken as zero for $\beta=0$. For bounded $n/w$ use (9); for divergent $n/w$ use (10), as $\log_2 L$ differs from $\log_2(n/w)$ by $O(1)$ when $\beta>0$ and $n/w$ diverges. Extract subsequences if the ratio oscillates. At $\beta=0$ the moving term is always $o(w)$.

When $b/w$ stays bounded away from zero, $R=n/w\to\infty$, and $\ln R=o(w)$, expanding $D$ and $h$ in (10) gives the more transparent leading surcharge
$$
B_\eta=w h(p)+h'(p)\sqrt{2 b p(1-p)\ln R}
       +o(\sqrt{b\ln R}).
$$
For exponential $R$ and a positive fraction of moving positions the surcharge can instead be linear in $w$. The exact Bayes case $\eta=1$ is governed by §2 and cannot be inferred by substituting the endpoint into these formulas.

