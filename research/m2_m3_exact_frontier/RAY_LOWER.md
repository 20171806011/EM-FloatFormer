# M2 single-read converse on a constant-noise ray

Let $F(s)=s+\delta e^s$ for $\delta\in[0,1]$ and let $D_\delta^2=\mathbb E[F'(S)^2]$. The prior on $S$ may have any bounded positive density on $[0,\ln 2]$. The proof works both for the uniform $V$ in the question and for the independent $V$ of density $e^v$ in the pinned manuscript. $Z_{\rm src}$ is independent uniform on $[0,1]$. A single sensor returns $v-a s+\sigma G$ with $G$ independent standard Gaussian, $0\le a\le1$, and the target is $z-tF(s)$. The encoder may use any measurable partition; independent random seeds are permitted. We assume the risk bound $\sup_{t\in[0,1]}\mathbb E[(\hat T_t-T_t)^2]\le r^2=\varepsilon$.

For $d\ge0$ define, with $\phi$ the standard normal density,
$$
 H(d)=\int_\mathbb R\frac{\phi(y-d/2)\phi(y+d/2)}
 {\phi(y-d/2)+\phi(y+d/2)}\,dy
 =\tfrac12 e^{-d^2/8}\mathbb E[\operatorname{sech}(dG/2)],\quad
 C_2=\inf_{d>0}\frac{\sqrt{24}}{d\sqrt{H(d)}}.
$$

**Theorem.** If $\sigma=\kappa r$ with fixed $\kappa D_\delta>C_2$, then the optimal bit count is $2\log_2(1/r)+O_\kappa(1)$. Thus both normalized slopes equal 1. In particular $\kappa D_\delta\ge5.01$ suffices. For $\delta=0$ one has $D_0=1$. For $\delta=1$ under the pinned density $e^s$, $e^S$ is uniform on $[1,2]$, giving $D_1^2=19/3$ and a sufficient cutoff $5.01/\sqrt{19/3}\approx1.99077213$. The constant $C_2$ bounds the threshold from above; equality with the true phase boundary remains open.

## Localization and simultaneous query culling

Choose $d>0$ with $\kappa D_\delta d\sqrt{H(d)}>\sqrt{24}$. Partition the $s$-axis into finitely many intervals of positive masses $p_i$. Set $m_i=\inf_i F'$, $D_N^2=\sum_i p_i m_i^2$. Uniform continuity allows a partition fine enough that the strict inequality still holds with $D_N$. Use the finite query grid $t_j=j/P$, $0\le j<P=\lceil r^{-2}\rceil$. There is some slab $i$ and some value of all independent protocol seeds for which the grid- and slab-averaged conditional risk is at most $\tau^2=r^2m_i^2/D_N^2$. Indeed the average of the risks over slabs and seeds is at most $r^2=\sum_i p_i r^2 m_i^2/D_N^2$. The chosen slab and seed may depend on $r$. All the slabs in this fixed partition have mass at least $\min_i p_i>0$.

For a message $m$, push the uniform query measure forward by $j\mapsto a(m,t_j)$ to obtain a measure $\mu_m$ on action atoms. For a state $x$ with message $m$, use the same pushforward with weights $R_{t_j}(x)/(P\tau^2)$ to obtain $\nu_x$, where $R_t(x)$ denotes conditional squared risk over the sensor noise. The conditional source expectation of $\nu_x(\mathbb R)$ on the chosen slab is at most 1.

Choose $A<1$ close to 1 and $\eta>0$ small, as specified below. Choose $\ell,\lambda>0$ sufficiently small to give
$$
 A^{2/3}(1+\ell)^{2/3}+\lambda(1+\ell)<1.
$$
Call an action atom $\alpha$ acceptable for $x$ if every interval $I=[\alpha,\alpha+h]$ with $0<h\le\ell$ satisfies
$$
 p^3\ge A^2h^2\nu_x(I),\qquad p\ge\lambda h,\qquad p=\mu_m(I).
$$
Intervals may extend beyond 1, where the measures vanish. For each first-test failure, there exists a witness interval. Sweep the finitely many failing atoms from left to right: choose any witness for the leftmost remaining atom, skip those it covers, and repeat. The witness intervals are pairwise disjoint, cover all failing atoms, and have total length at most $1+\ell$. Hölder bounds the mass of their union by
$$
 A^{2/3}(\sum |I|)^{2/3}(\sum \nu_x(I))^{1/3}
 \le A^{2/3}(1+\ell)^{2/3}\nu_x(\mathbb R)^{1/3}.
$$
A separate sweep bounds the mass of second-test failures by $\lambda(1+\ell)$. The failure event is measurable: as the right endpoint moves through the finite action atoms, each possible prefix has fixed mass, and its strict tests can be decided with rational lengths, together with the finitely many endpoint lengths and $\ell$. Averaging over slab states and using Jensen yields a positive lower bound for the joint mass of pairs $(x,t_j)$ with acceptable action. Thus a fixed $t_0$ retains a positive fraction of slab states, uniformly in $r$.

## Collision of two retained states

Bin the retained states by message and the primary noiseless sensor mean $v-a(m,t_0)s$, at width $\eta\sigma$. Take two states in one bin, with $u=|s-s'|$. Suppose $u\ge d\sigma/\ell$. At the common primary action choose the acceptable interval $I$ of length $h=d\sigma/u$. For every query whose action belongs to $I$, the two sensor means differ by at most $\eta\sigma+hu=(\eta+d)\sigma$. For two unit-variance Gaussian experiments with densities $p_0,p_1$ and targets $T,T'$, minimizing the two weighted squared errors pointwise gives
$$
 R+R'\ge (T-T')^2\int \frac{p_0p_1}{p_0+p_1}.
$$
The displayed formula for $H$ shows it is positive, continuous and decreasing in normalized mean distance. In particular $R_t(x)+R_t(x')\ge H(d+\eta)(\Delta z-t\Delta F)^2$ for these queries.

Write $p=\mu_m(I)$. The $k=Pp$ grid points with actions in $I$ have variance at least $(k^2-1)/(12P^2)$. Indeed, the pairwise squared-distance expression for the variance is termwise at least that of $k$ consecutive grid points after sorting. Uniformly averaging over these $k$ queries gives
$$
 H(d+\eta)m_i^2 u^2(p^2-P^{-2})/12
 \ \le\ \mathbb E_I[R_t(x)+R_t(x')]
 \ \le\ 2\tau^2 p^2/(A^2h^2).
$$
Here we used $|\Delta F|\ge m_i u$ and that the mean square of an affine function of $t$ dominates its variance. For the upper bound, each local average is $\tau^2\nu_x(I)/p$. The second acceptability condition gives $p\ge\lambda h\ge\lambda d\sigma/\ln2$; consequently $(Pp)^{-2}=o(1)$ uniformly. Substituting $u h=d\kappa r$ and $\tau^2=r^2m_i^2/D_N^2$ yields
$$
 H(d+\eta)A^2(d\kappa D_N)^2(1-o(1))\le 24 .
$$
The choice of $d$ and partition allows $A$ sufficiently close to 1 and $\eta$ sufficiently small to contradict this for all sufficiently small $r$. Thus every such pair has $u<d\sigma/\ell=O_\kappa(r)$.

Use the same acceptable interval now at length $\ell$. The read means once more differ by at most $(d+\eta)\sigma$. Its preimage has positive mass, and the preceding upper risk bound with $p\le1$ gives $\mathbb E_I[(\Delta z-t\Delta F)^2]=O_\kappa(r^2)$. At least one query therefore satisfies $|\Delta z-t\Delta F|=O_\kappa(r)$. Since $\sup F'\le3$ and $u=O_\kappa(r)$, we have $|\Delta z|=O_\kappa(r)$. The primary-bin condition implies $|\Delta v|\le\eta\sigma+u=O_\kappa(\sigma)$.

Consequently the retained set in a single message and primary bin fits in a box of volume $O_\kappa(r^2\sigma)$. The bounded source density converts volume to probability. The primary mean lies in a fixed bounded interval, so only $O_\kappa(1/\sigma)$ bins are possible per message. A positive source mass is retained, giving $2^b\ge c_\kappa/r^2$. Direct quantization of $z,F(s)$ to step $r/2$ gives the reverse bound.

## Reproducible Gaussian constant

At $d=5/2$, $H(d)$ is $e^{-25/32}/\sqrt{2\pi}$ times the integral on $[0,\infty)$ of $2e^{-x^2/2-5x/4}/(1+e^{-5x/2})$. This equals $e^{-x^2/2}\operatorname{sech}(5x/4)$, a decreasing nonnegative function. The accompanying script sums right endpoints on $[0,8]$ at spacing $1/2048$; dropping the positive tail preserves a lower bound. Every exponential is enclosed using $1-y\le e^{-y}\le1/(1+y)$ at an argument divided by $2^{24}$, followed by 24 squarings rounded outward at integer scale $10^{24}$. The prefactor uses the upper bound $\sqrt{2\pi}<627/250$.

Run from the repository root:

~~~text
python research/m2_m3_exact_frontier/ray_overlap_certificate.py
~~~

The resulting certified rational bound is
$$
 H(5/2)\ge 153233981095523642979291/10^{24},\qquad
 (5/2)^2(501/100)^2H(5/2)>24.
$$
Thus $C_2<5.01$. Separate floating-point quadrature suggests $C_2\approx5.002523$ at $d\approx2.45628$; only the rational upper bound enters the explicit theorem. The source-measure argument above is a written proof. The companion finite Lean and numerical work has separate scope.
