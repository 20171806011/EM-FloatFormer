# Uniform-grid converse from simultaneous action crowding and curvature

Set $L=\log 2$, $F(s)=s+e^s$, and $\sigma=\sqrt r$, where the target mean squared error is $r^2=\varepsilon$. The source has support in $[0,L]^2\times[0,1]$ and a density bounded above by $\rho_{\max}$ with respect to three-dimensional Lebesgue measure. Thus the converse applies both to the product prior in the question and to the logarithmic coordinates of the pinned draft. The encoder sees $(s,v,z)$ and sends one of at most $N=2^b$ messages. For a query $t$ the only observation is $v-a(m,t)s+\sigma Z$, with $a(m,t)\in[0,1]$ and independent standard Gaussian $Z$. The target is $T_t=z-tF(s)$.

**Theorem.** There are constants $r_0>0$ and $c>0$ such that for $0<r<r_0$, every integer $P\ge256$ satisfying $\sigma P\le2$ and every protocol attaining squared risk at most $r^2$ on $Q=\{j/P:0\le j\le P\}$ satisfy
$$
N\ge c\,r^{-2}\sqrt{\sigma P}.
$$
Here $c$ may depend on $\rho_{\max}$ and the fixed source box. Neither constant depends on $P$, $r$, the messages, the actions nor the readout functions. In particular, for fixed $0<\kappa\le1/4$ and $P=\lceil\varepsilon^{-\kappa}\rceil$,
$$
b\ge (7/8+\kappa/2)\log_2(1/\varepsilon)-C
$$
for all sufficiently small $\varepsilon$. The additive constant is uniform. The condition $P\ge256$ only changes the point at which the bound takes effect for each fixed $\kappa$.

## 1. A common query with a message-dependent partner

Use only the $P$ queries $t_j=j/P$ for $0\le j<P$. Clip every reconstruction to $[-3,1]$, which contains all target values. Freeze all independent random seeds, other than the new measurement noise, so that risk averaged over these $P$ queries and over the source is at most $r^2$. This follows by integrating over the seeds. Equivalently any independent randomness remaining in the estimate after the action and the observation can be integrated out by conditional expectation. Define $R_t(x)$ to be the resulting squared risk at source point $x$, averaged over the new Gaussian. The joint law in this section is the source law times the uniform law on the $P$ queries. The event $R_t(x)>256r^2$, called bad, has probability at most $1/256$.

For each message $m$, sort queries by $a(m,t)$, breaking ties by query index. Pair the first two, the next two, and so on. An odd last query stays unmatched. The sum of the absolute action differences over these disjoint neighboring pairs is at most one. Discard unmatched queries and both queries from every pair with difference greater than $16/P$. Their fraction per message is at most $1/P+1/8$. From the remaining pairs discard an index if itself or its partner is bad at $x$. Conditional on $x$ the partner map within matched pairs is a permutation, so the latter deletion costs at most twice the fraction of bad queries at $x$. Averaging costs at most $2/256$.

Write $\mu_m$ for the pushforward of uniform query mass by $a(m,\cdot)$. Partition the action interval into its dyadic bins through depth $\lceil\log_2(4P)\rceil$ with right endpoints excluded except at 1. For a candidate query $t_0$ discard $(x,t_0)$ if any ancestor $I$ of $a(m,t_0)$ satisfies either

1. $\mu_m(I)<|I|/8$, or
2. more than $\mu_m(I)/4$ of the uniform query mass belongs to queries bad at $x$ whose actions are in $I$.

Maximal violating bins for the first test are disjoint and have total $\mu_m$-mass at most $1/8$. Those for the second test have total mass at most four times the fraction of bad queries at $x$. Their joint deletion costs at most $4/256$. The remaining joint mass exceeds $1/2$. Fix a single $t_0$ at which the retained source set $G$ has mass greater than $1/2$.

Every message contributing to $G$ has a fixed partner $t_1=t_1(m)$. Write $a_i=a(m,t_i)$, $d=a_1-a_0$, and $D=t_1-t_0$. Then
$$
|d|\le16/P,\qquad |D|\ge1/P.
$$
At every $x\in G$ in this message both queries are good. Every retained ancestor has $\mu_m(I)\ge |I|/8$ and at least three quarters of its query mass is good at $x$.

## 2. Mass per sheared rectangle

For each message use coordinates $(s,w,z)$, with $w=v-a_0s$. The absolute Jacobian is one. Tile the entire $(s,w)$ plane by half-open rectangles of width $H=\sigma P/256$ and height $\sigma$ with corners on $H\mathbb Z\times\sigma\mathbb Z$. A rectangle is occupied if some point of $G$ carrying the message has $(s,w)$ in it. All area counts below use entire rectangles, including at the boundary of the support.

Consider two retained states of the same message in one rectangle. Set $u=|s-s'|$. If $u>0$, let $h$ be the largest dyadic width at most $\min(1,\sigma/u)$, and let $I$ be the ancestor of $a_0$ of that width. Then
$$
\tfrac12\min(1,\sigma/u)<h\le\min(1,\sigma/u),\qquad Ph\ge128.
$$
Indeed $u\le H$ and $P\ge256$, giving $\min(1,\sigma/u)\ge256/P$. The chosen width occurs within the retained tree. At least $\mu_m(I)/2\ge h/16$ of uniform query mass in $I$ is good at both states. The number $n$ of such indices is at least $Ph/16\ge8$, and two of them are separated by at least $(n-1)/P\ge h/32$ in query. At all these queries the two sensor means differ by at most $|w-w'|+hu\le2\sigma$.

For clarity, if $p,q$ are normal densities with common variance $\sigma^2$ and means separated by at most $2\sigma$, then
$$
\int\frac{pq}{p+q}\ge\tfrac12\int\min(p,q)\ge\Phi(-1)>0.
$$
For any estimate function and two scalar targets $A,B$, the sum of the two squared risks is at least $(A-B)^2\int pq/(p+q)$ by pointwise minimization. Thus at any common good query whose means differ by at most $2\sigma$ the two targets differ by at most $C_1r$ with $C_1=\sqrt{512/\Phi(-1)}$. Subtracting the target differences at the two queries found above cancels $z-z'$. Since $F'\ge2$,
$$
(h/32)\,2u\le 2C_1r,\qquad \min(u,\sigma)\le64C_1r.
$$
Choose $r_0$ so that $\sqrt r>64C_1r$ whenever $r<r_0$. Then $u\le64C_1r$, also valid for $u=0$. At $t_0$ the means differ by at most $\sigma$ and both points are good. Since $F'\le3$, this implies $|z-z'|\le C_1r+3u$. Hence within an occupied rectangle the $s$ and $z$ diameters are each $O(r)$ and the $w$ diameter is at most $\sigma$. Its retained mass for this message is at most $C\rho_{\max}\sigma r^2$.

## 3. Extend from a retained point to its full rectangle

Fix a message and its two queries. Let $g_i(y)$ be the expectation of the clipped readout for $t_i$ when the sensor input is drawn from $N(y,\sigma^2)$. These bounded measurable functions are defined on all of $\mathbb R$. For any retained point $x$ in the message let $y_i=v-a_i s$. Under a Gaussian shift the squared likelihood ratio integrates to $\exp((y'-y_i)^2/\sigma^2)$. Applying Cauchy–Schwarz to the readout error at $x$ gives
$$
|g_i(y')-T_{t_i}(x)|\le 16r\exp((y'-y_i)^2/(2\sigma^2)).
$$
Fix one such point per occupied rectangle. For any $(s',w')$ in its entire rectangle, the displacement from its two sensor means to $w'$ and $w'-d s'$ is bounded respectively by $\sigma$ and $\sigma+|d|H\le 2\sigma$. Also $T_{t_0}(x)-T_{t_1}(x)=D F(s)$. Thus
$$
\left|F(s)-\frac{g_0(w')-g_1(w'-d s')}{D}\right|\le C P r .
$$
Extend $F(s)=s+e^s$ to $J=[-1,L+1]$. Since $H\le2/256$, this contains all occupied horizontal intervals. The derivative is bounded there, so replacing $s$ by $s'$ adds at most $C H$. Moreover $Pr/H=256r/\sigma=256\sqrt r$ is bounded. It follows that every point of every occupied rectangle lies in the same sublevel set for this message,
$$
|F(s')-g_0(w')/D+g_1(w'-d s')/D|\le C_2 H.
$$
All occupied rectangles and their shifted arguments fit in fixed bounded intervals $w'\in K=[-3,3]$, $w'-ds'\in K'=[-6,6]$ for $r<r_0$. These ranges follow from $0\le s,v\le L$, $0\le a_0\le1$, $|d|\le1$, and the full rectangles' widths.

## 4. A uniform curvature sublevel estimate

For any real measurable $f,g$ on $K,K'$, any $d\in[-1,1]$ and any $0<\eta\le1$,
$$
|\{(s,w)\in J\times K\colon w-ds\in K',\ |F(s)-f(w)+g(w-ds)|\le\eta\}|
 \le C\sqrt\eta .
$$
Only $J,K,K'$ and $F$ determine $C$. For the Fourier convention $\widehat u(\xi)=\int u(w)e^{-i\xi w}\,dw$, take $u_\lambda(w)=1_K(w)e^{-i\lambda f(w)}$, $v_\lambda(w)=1_{K'}(w)e^{i\lambda g(w)}$, with value zero outside the respective intervals. The Fourier transform of the correlation $C_\lambda(x)=\int u_\lambda(w)v_\lambda(w-x)\,dw$ is $\widehat u_\lambda(\xi)\widehat v_\lambda(-\xi)$. By Plancherel this product has $L^1$ norm at most $2\pi\sqrt{|K|\,|K'|}$. The correlation is continuous (translation is continuous in $L^2$), so the inversion formula is valid also when $d=0$. After substituting $x=ds$ one may integrate over $s$ by Fubini.

Uniformly in the real number $\xi d$,
$$
\left|\int_J e^{i(\lambda F(s)+\xi ds)}\,ds\right|
 \le C\min(1,|\lambda|^{-1/2}).
$$
Use the trivial length bound for $|\lambda|\le1$. Otherwise the phase derivative is monotone with derivative of absolute value at least $|\lambda|e^{-1}$, so the interval where the first derivative has magnitude at most $\sqrt{|\lambda|}$ has length at most $2e/\sqrt{|\lambda|}$. On each of the at most two remaining intervals integrate by parts once. Both boundary terms and the total variation of the reciprocal phase derivative are $O(|\lambda|^{-1/2})$.

The indicator of $|x|\le\eta$ is bounded by $e^{1/2}e^{-x^2/(2\eta^2)}$. The latter has inverse Fourier spectral weight $C\eta e^{-\eta^2\lambda^2/2}$. Applying the preceding correlation and oscillation estimates yields the area bound
$$
C\eta\int_\mathbb R e^{-\eta^2\lambda^2/2}\min(1,|\lambda|^{-1/2})\,d\lambda
 \le C'\sqrt\eta .
$$
All exchanges are absolutely integrable by the Gaussian weight and the uniform $L^1$ bound on the Fourier product.

Apply the estimate with $f=g_0/D$, $g=g_1/D$, and $\eta=C_2H$. If $C_2H\ge1$, the area is bounded by $|J|\,|K|\le |J|\,|K|\sqrt{C_2H}$. In both cases the union of full disjoint occupied rectangles has area at most $C\sqrt H$. Since each has exact area $H\sigma$, there are at most $C/(\sigma\sqrt H)$ per message. By Section 2, each message consequently has retained mass at most $C r^2/\sqrt H$. The retained mass across messages exceeds $1/2$, giving $N\ge c\sqrt H/r^2=c'\sqrt{\sigma P}/r^2$. Finally $r=\sqrt\varepsilon$, $\sigma=\varepsilon^{1/4}$ and $P\ge\varepsilon^{-\kappa}$ give the claimed bit bound.

## Provenance

The dyadic ancestor argument extends the action-crowding proof of M2.1. The curvature estimate uses the second-derivative mechanism of M2.2. Pairing nearby actions and embedding their entire sheared rectangles permits the two estimates to be applied at the same scale. The analytical estimates in this document are written proofs. Formal verification coverage is recorded separately in the accompanying report.

[Pinned model, M2.1–M2.3 and M3.1–M3.2](https://github.com/20171806011/EM-FloatFormer/blob/e2a7a4227a2ec264142f2d0765bf44b5362e6f91/research/stage8_math_optimal/theory/M1_M2_M3_M4_FRONTIER.md) · [Pinned open questions](https://github.com/20171806011/EM-FloatFormer/blob/7c3cf9f47e5aba3cfc2d1ca979077a278547e663/docs/OPEN_QUESTIONS.md)
