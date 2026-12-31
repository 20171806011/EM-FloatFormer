### W9. A dimension-sensitive reverse smoothing bound and a sharp packet law

For streaming archives it is natural that a contiguous or otherwise designated packet of side samples is the unit of local computation. Here we can match W8 also in the logarithm. The proof needs a stronger estimate than applying a one-dimensional bound separately in every coordinate.

**Packet experiment.** Use analog one-chip W. Consider ordinary local trees of depth at most $k$ for which all the output coordinates admit the following *additional description*. Given $W$, visit disjoint nonempty packets of at most $k$ fresh rows until every row has been visited. Choose the next packet from the history **before** its fresh values arrive. The outputs at its rows must be determined by then or upon reading that packet, with no future data. Past values may be used in this description, for free; this is a relaxation for the lower bound, not an extra way of answering the original local questions. A fixed partition with arbitrary adaptive computation inside each packet suffices. So do some cross-packet dependencies, including heavily reused earlier rows. General per-question trees with cyclic dependencies need not admit this description. Let $K_{\mathrm{pkt}}$ impose both the usual hard local cap and the packet description.

**Packet law.** Under the W6 restrictions there is a constant $C$ such that for small $\varepsilon$,
$$
\eta\le C\varepsilon\big(L_\eta+\sqrt{K_{\mathrm{pkt}} L_\eta}\big).
\tag{12s}
$$
In particular for $\eta\ge C_1\varepsilon L_\eta$ with a sufficiently large fixed $C_1$,
$$
K_{\mathrm{pkt}}\asymp \eta^2/(\varepsilon^2 L_\eta).
$$
For $\eta\le c_1\varepsilon L_\eta$ with sufficiently small fixed $c_1$ a single read suffices. Equivalently the best improvement at packet size $k$ is of order
$\varepsilon[\log(e/\varepsilon)+\sqrt{k\log(e/(\varepsilon\sqrt k))}]$
when $k\ge1$ and $\varepsilon\sqrt{k}$ is sufficiently small. No assertion of the optimal constants at the crossover is needed. W7 and W8 use fixed packets, including when the refinement index is global. We first give the analytic estimate for the converse.

#### A reverse estimate at positive Gaussian smoothing time

Write $\gamma$ for standard real Gaussian measure on $\mathbb R^d$, $d\ge1$, and set
$$
Y_t=\rho X+\beta Z,\quad \rho=e^{-t},\quad \beta=\sqrt{1-\rho^2},\quad Z\sim\gamma
$$
with $Z$ independent of **any** finite-second-moment input $X$. At fixed $t_0>0$ put $r=dP_{Y_{t_0}}/d\gamma$, $D=\int r\log r\,d\gamma$, $J=\int |\nabla\log r|^2r\,d\gamma$. For every $L\ge1$, with a constant depending only on $t_0$,
$$
J\le C\left[(\sqrt{dL}+L)D+d e^{-L}\right].
\tag{12t}
$$
In particular the dimension factor for a fixed non-negligible **per-coordinate** improvement is of order $\sqrt d$, not $d$. The error $d e^{-L}$ is part of the estimate. We prove (12t) without a log-concavity or bounded-likelihood hypothesis on the input.

**Removing large inputs.** Let $N=d+L$, and use $Y=Y_{t_0}$ here. For a sufficiently large constant $K$,
$$
E[|Y|^2 1_{\{|Y|^2>KN\}}]\le C D+C e^{-6N}.
$$
Indeed for a real function $f$ one has $E f(Y)\le D+\log\int e^f d\gamma$ by comparing to the probability proportional to $e^f d\gamma$. Use $f=|y|^2 1_{\{|y|^2>KN\}}/8$; the excess of the exponential integral over one is at most $e^{-KN/8}\int e^{|y|^2/4}d\gamma=e^{-KN/8}2^{d/2}$. All integrals are legitimate by the second moment and Gaussian smoothing (the density is bounded, and bounded below by a Gaussian envelope using positive input mass in a fixed ball).

Take $B=\{|X|^2>K'N\}$ with $K'$ sufficiently large depending on $t_0,K$. Given $X$ in $B$, with probability at least $1/2$ one has $|\beta Z|\le\rho |X|/2$ by Markov on $|Z|^2$, giving $|Y|\ge\rho|X|/2>\sqrt{KN}$. Thus with $p=P(B)$,
$$
E[|X|^2 1_B]+Np\le C D+C e^{-6N}.
$$
For any input distribution the score relative to $\gamma$ is the conditional expectation of $Y-Z/\beta$ given $Y$, by differentiating the Gaussian convolution. Relative Fisher information $J$ is convex in mixtures: apply conditional Jensen after including the mixture label. Hence the bad part contributes at most $C E[|X|^2 1_B]+Cdp$ to the upper bound. If $p<1$, the remaining part has divergence $D_g$ with
$(1-p)D_g\le D+H_{\mathrm{bin}}(p)$
by the KL chain rule for the mixture. The binary entropy is at most $6Np+e^{-6N}$ by comparison to a Bernoulli law with odds $e^{-6N}$. We may therefore prove (12t) for laws supported on $|X|^2\le K'N$, with the same $d,L$, and average back: the extra terms $(\sqrt{dL}+L)e^{-6N}$ are absorbed in $C d e^{-L}$. The case $p=1$ needs only the bad part.

**Two derivative controls.** For the remaining proof let $r=r_t$ vary on $t_0/2\le t\le t_0$, $\mathcal L=\nabla^2-y\cdot\nabla$ where $\nabla^2$ denotes the Laplacian. Define $V=\mathcal L r/r$ and $Q=\nabla\log r$. Differentiating the conditional Gaussian density divided by the standard one gives
$$
\begin{split}
\partial_t r&=\mathcal L r,\\
V(Y_t)&=E\left[\frac{\rho^2}{\beta^2}(|Z|^2-d)-\frac{\rho}{\beta}X\cdot Z\ \middle|\ Y_t\right],\\
Q(Y_t)&=E[Y_t-Z/\beta\mid Y_t].
\end{split}\tag{12u}
$$
Indeed the mean has derivative $-\rho X$ and variance derivative $2\rho^2$; taking the spatial derivatives of the kernel gives the same generator. All following integrations by parts use
$\int a\mathcal L b\,d\gamma=-\int\nabla a\cdot\nabla b\,d\gamma$
by differentiating the Gaussian density. Bounded input support and $\rho,\beta$ bounded away from zero ensure Gaussian tails (times polynomials) for the likelihood ratio and its required derivatives at infinity for each fixed $d,L$, uniformly on the time interval: its quadratic coefficient in the exponent is $-\rho^2/(2\beta^2)$ and the linear coefficient is bounded. Thus differentiation and the boundary terms below are justified. Bounded piecewise smooth Lipschitz truncations in this identity can be replaced by smooth approximations, or integrated along each coordinate: the derivative of a smooth scalar function vanishes almost everywhere on a level set, since a nonzero partial derivative makes that level isolated on the corresponding line.

Write $P_t=r_t\gamma$. Uniformly in this interval, for $u\ge1$ and a sufficiently large constant $C_0$,
$$
P_t\{|V|>C_0(\sqrt{Nu}+u)\}+P_t\{|Q|^2>C_0(N+u)\}\le 4e^{-u}.
\tag{12v}
$$
For $V$ use conditional Jensen on exponentials, then Cauchy–Schwarz on the two terms in (12u). The centered square norm has log moment generating function $-dz-\tfrac d2\log(1-2z)\le C d z^2$ for small real $|z|$. The linear term conditional on $X$ is centered Gaussian with variance at most $C N$. Thus $\log E_{P_t} e^{zV}\le C N z^2$ for small $|z|$. Apply exponential Markov to both signs with $|z|$ a sufficiently small multiple of $\min(1,\sqrt{u/N})$. For $Q$ use conditional Jensen on $e^{c|\cdot|^2}$ and the bound $|Y_t-Z/\beta|^2\le C(N+|Z|^2)$, yielding (12v) for small $c>0$. Integration of (12v) gives
$$
\|V\|_{L^4(P_t)}\le C\sqrt N,\qquad
\||Q|^2\|_{L^4(P_t)}\le C N .
$$
For example partition the tails into integer levels $u=j$ and sum the fourth powers of the next thresholds times $4e^{-j}$.

**The part away from ratio one.** Work at $t=t_0$, set $A=C_2(\sqrt{dL}+L)$ with a large constant, and put $\Phi(r)=r\log r-r+1$. Then
$$
\int_{\{r<1/2\ {\mathrm{or}}\ r>2\}} |Q|^2\,dP_t
\le C A D+C d e^{-L}. \tag{12w}
$$
To prove it, take $\psi(r)$ equal to $\log(2r)$ below $1/2$, zero on $[1/2,2]$ and $\log(r/2)$ above 2, clipped to $[-A,A]$. Then $r|\psi(r)|\le C\Phi(r)$, by the limits at zero and infinity and continuity elsewhere off the zero interval. On the two unclipped open pieces $\psi'=1/r$, so the Fisher integral there is
$$
-\int \psi(r)\mathcal L r\,d\gamma=-E_{P_t}\psi(r)V
\le C A D + A E_{P_t}[|V|1_{\{|V|>A\}}].
$$
Use (12v) at $u=16L$ and Cauchy–Schwarz. With large enough $C_2$, the last term is at most $C A\sqrt N e^{-8L}\le C d e^{-L}$, since $N\le d(1+L)$.

On the low clipped set $P_t(r\le e^{-A}/2)\le e^{-A}/2$; on the high one $P_t(r\ge2e^A)\le C D/A$ since $\Phi(r)\ge c A r$ there. Use $|Q|^2\le C N$ except on a set with integral of $|Q|^2$ at most $C N e^{-8L}$, by the same tail argument. Since $N\le C A^2$, the total clipped contribution also satisfies (12w).

**The central part: a truncated energy with a backward growth test.** A direct bound on $\int|V|$ loses the small factor $D$. Instead take a smooth convex $f$ equal to $(r-1)^2$ on $[0,2]$ and affine above 3, with $f''$ decreasing from 2 to 0 on $[2,3]$ and bounded $f'''$. Such a taper is obtained by integrating a nonnegative smooth bump of total mass two and then integrating twice with the prescribed value and first derivative at 2. We have $0\le f\le C\Phi$, $f\le C(1+r)$ and $f\ge c r$ on $r>2$, by the Taylor expansion at one and the linear growth at infinity. Put
$$
\begin{split}
M&=L+\log d,\quad a=C_3(\sqrt{dM}+M),\quad \delta=e^{-2M},\\
H(t)&=\delta+\int f(r_t)d\gamma,\qquad
B(t)=\delta+\int_{r_t>2} f(r_t)d\gamma .
\end{split}
$$
Here $\delta\le B\le H\le C$ uniformly since $\int r_t d\gamma=1$. We show
$$
-H'(t_0)\le C a H(t_0). \tag{12x}
$$
The extra $\log d$ is harmless on the central part only, as checked below.

Differentiation, (12u) and two integrations by parts give
$$
\begin{split}
H'&=\int f'(r)\mathcal Lr\,d\gamma=-\int f''(r)|\nabla r|^2d\gamma,\\
H''&=2\int f''(r)(\mathcal L r)^2 d\gamma+
 \int f'''(r)|\nabla r|^2\mathcal Lr\,d\gamma .
\end{split}
$$
For the second equality for $H''$, move $\mathcal L$ in $\int f'(r)\mathcal L^2 r$ to $f'$ and use $\mathcal L f'(r)= f''(r)\mathcal Lr+ f'''(r)|\nabla r|^2$.

By (12v) with $u=32M$, taking $C_3$ large enough, the probability of $|V|>a$ under $P_t$ is at most $4e^{-32M}$. Hence
$$
E_{P_t}|V|1_{\{r>2\}}\le C a B,\qquad
E_{P_t}|Q|^2|V|1_{\{|V|>a\}}\le C a^2 B .
$$
For the first use $P_t(r>2)\le C B$, and Cauchy–Schwarz on the tail, costing $C\sqrt N e^{-16M}$. For the second use Hölder with exponents $4,4,2$, costing $C N^{3/2} e^{-16M}$. Both remainders are absorbed using $N=d+L\le 2e^M$ and $B\ge e^{-2M}$. Thus the $r>2$ contribution to $H'$ has magnitude at most $C a B$ by bounded $f'$. Moreover,
$$
\int_{2<r<3}|\nabla r|^2d\gamma=-\int \min(1,(r-2)_+)\,\mathcal Lr\,d\gamma\le C a B .
$$
On this strip $|\mathcal L r|=r|V|\le3a$ unless $|V|>a$, where the second tail estimate bounds the integrated remainder, since $|\nabla r|=r|Q|$. This shows that the entire $f'''$ term has magnitude at most $C a^2 B$.

Let $U=2\int_{r\le2}(r-1)\mathcal Lr\,d\gamma$ and $W_2=4\int_{r\le2}(\mathcal Lr)^2d\gamma$. It follows that
$$
|H'-U|\le C a B,\qquad
U^2\le (H-B) W_2,\qquad H''\ge W_2-C a^2 B .
$$
The middle inequality is Cauchy–Schwarz. Put $E=-H'/H\ge0$. Whenever $E>C_4 a$ for a sufficiently large constant $C_4$, we have $H>B$ and $|U|\ge E H-C a B\ge E(H-B/4)$. Consequently
$$
H''\ge E^2(H-B/4)^2/(H-B)-C a^2 B\ge E^2 H
$$
because $(H-B/4)^2\ge(H-B)(H+B/2)$ and $C_4$ can be enlarged. Thus $E'=E^2-H''/H\le0$ throughout the open set $E>C_4 a$. If $E(t_0)>C_4 a$, it was at least as large on the whole interval back to $t_0/2$ by continuity (its component cannot have a left endpoint with value $C_4a$). Hence
$$
(t_0/2)E(t_0)\le\log H(t_0/2)-\log H(t_0)\le C+2M\le C'a .
$$
The other case needs no integration. This proves (12x).

On $1/2\le r\le2$, $|\nabla r|^2/r\le 2|\nabla r|^2$, so (12x) bounds this remaining Fisher integral by $Ca[\delta+\min(1,D)]$. The $\delta$ term is at most $C d e^{-L}$. If $\log d\le4L$ then $a\le C A$. Otherwise $a\le C d^{3/4}\le C d e^{-L}$ by $\log d\le C\sqrt d$ and $d>e^{4L}$. This is why the uniform ceiling on the **central** energy mattered. Combining with (12w) and restoring the truncated inputs completes the proof of (12t). $\square$

#### Application under adaptive packet ordering

Use real coordinates $\sqrt2(\operatorname{Re}X_i,\operatorname{Im}X_i)$ and correspondingly scale $Y_i$ by $\sqrt{2/(1+s)}$. Thus the unconditioned real measurements are standard Gaussian, and (12u) applies at $\rho=1/\sqrt{1+s}$. Condition on $W$ and the revealed history immediately before the next packet. Its index set is now fixed; its hidden inputs need not have a Gaussian conditional law. Its **fresh noise** is independent standard after normalization, because none of those indices has been visited and the decision rules use no future observations. Equivalently the history likelihood conditional on the source uses only the already read noises. The single-packet conditional improvement summed over its complex coordinates, compared to $Y_i/(1+s)$, is at most
$$
\frac{\beta^4}{2\rho^2}\,J .
$$
Indeed (12u) gives $Q(y)=(\rho/\beta^2)(E[X_{\mathrm{real}}|y,\mathrm{history}]-\rho y)$ in the packet law. Projection onto that conditional mean improves on the usual estimate by the squared difference, with the factor $1/2$ for returning to complex units. This argument compares **actual risks averaged over histories**; it does not assume a constant conditional risk of the baseline inside every packet.

The conditional divergences in (12t), summed over packets in expectation, equal $I(W;Y^n)$ exactly. Compare the joint law to its product of the $W$ marginal and the independent Gaussian word. The adaptive transcript of the entire visit is invertible given $W$, since it visits every row exactly once. Under the product law each packet given the past has the fresh standard Gaussian law. The log likelihood splits into the sum of packet log likelihoods (pad by empty terminal steps through $n$). Thus $d\le 2k$, $\sum d=2n$, and W1 gives for every $L\ge1$
$$
\eta\le C[(\sqrt{kL}+L)\varepsilon+ e^{-L}]
$$
after the length limit. Take $L=\log(C'/\eta)$ with a sufficiently large fixed $C'$ and absorb the final term into $\eta/2$. This proves (12s) and hence the depth comparison by W8. One read at small improvement follows from W7 as in the last step of W8; zero reads are excluded by W1.

For the improvement formulation let $x=\varepsilon\sqrt k$, $J_x=\log(e/x)$, $J_\varepsilon=\log(e/\varepsilon)$. In the last upper estimate take $L=J_x$ to get $C(\varepsilon J_\varepsilon+x\sqrt{J_x})$. It holds also for the optimal improvement (the analytic estimate itself did not require an improvement cap). W7 supplies the first term in order. For large enough $k$ take $\eta=c x\sqrt{J_x}$ with $c$ small. Then $L_\eta\ge J_x/2$ for small $x$ and W8 gives a depth at most $C(1+2c^2 k)\le k$ after choosing $c$ and the lower cutoff on $k$. For bounded $k$ the first term already suffices. The larger of the two gains is at least half their sum. This proves the claimed equivalence. $\square$

**Sharp dimension factor.** For example fix a positive local improvement strictly below $v-b$. In W4 take $k$-row blocks with $k$ of order $\varepsilon^{-2}$; every packet for the local rule is one such block. With $d=2k$, the packet proof gives, averaging over all packet histories and a uniform block, $E J\ge c d$ and $E D\le C d\varepsilon$ for sufficiently long multiples. Thus some conditional law has $J-c' D/\varepsilon\ge c d/2$ for a sufficiently small fixed $c'>0$. Its $D$ cannot be zero by equality of the smooth densities at zero divergence. This witnesses $J/D\gtrsim\sqrt d$ with $J/d$ bounded below, even among the conditional packet experiments. The dimension dependence in (12t) cannot generally be replaced by a fixed constant at a fixed large $L$.

This argument uses a chain rule for **disjoint fresh** visits, not for a collection of overlapping per-question transcripts. Summing the entropies of such transcripts without an overlap argument would double-count the same evidence. The general adaptive result of W6 therefore remains separate.
