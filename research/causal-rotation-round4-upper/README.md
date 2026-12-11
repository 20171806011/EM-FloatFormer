# B · How much of a rotating clock can one actually drop?

**本线结论。** 对[同一冻结模型](https://github.com/20171806011/EM-FloatFormer/blob/54e2b53b37527dc525ca8c99aa3e7f2dfc479555/research/causal-rotation-round4/MODEL.md)，给出两台真正的自主机器。改良的无读六角格上界是 $(2\sqrt3/\pi^3+o(1))T^5$，只是降低原有构造的常数，不是降低幂次。若缓存中存在按日期加上输入增量的交换幺半群统计量，且末读与回答只用这个统计量，那么任何两个中段日期都不能复用同一物理标签，故这一族的并集宽度为 $\Theta(T^5)$。不要求相位标签显式可见，更不要求可消去。另有相位多重集压缩的精确误差公式和最少改动位置证书。**不能由这里的受限族下界推出任意自主机的下界**；通用下界用另外的多日期论证。

## 1. Two stationary controllers and their actual charges

The stream, clock, adversarial noise, terminal read after the question and free writes are exactly those in the frozen model. Use the Euclidean norm unless marked otherwise. ROM and transient arithmetic do not persist. All states below include the initial state; writes occur only on actual inputs.

### 1.1 Charged phase, late direct reading

Take $a_t=R^{T-t}e_1$, $h=2\varepsilon/T$, $P=\lfloor2(\sigma+\varepsilon)/h\rfloor+1$. A fixed map on the initial label $(0,0,0)$ is

~~~
write((phase,x,y),u):
    b = floor(a[phase+1] * u / (T*h) + 1/2)     # componentwise
    return ((phase+1) mod T, (x+b[1]) mod P, (y+b[2]) mod P)
stop((phase,x,y),j):
    read r on axis j;  z = (x,y)[j]
    return h * (z + P * floor((r-h*z)/(h*P)+1/2))
~~~

Round negative ties towards positive infinity. The unwrapped sum has coordinate error at most $Th/2=\varepsilon$. Hence its distance from the direct receipt is at most $\sigma+\varepsilon<hP/2$. Strictness gives the unique correct lift at both closed endpoints. The charged union is at most $TP^2=T(T^2+T+1)^2$ on the main path. Initial phase zero is also terminal phase zero; the stop flag only triggers a read. Joint rank encoding uses $b=\lceil\log_2(TP^2)\rceil$ bits and at most $b$ toggles per update. By coding the initial and the after-first-zero labels as complements the worst single update uses exactly $b$. No lower bound on optimal bit flips is asserted. A public schedule omits the phase field. This adapts the closest-representative principle in [Mayekar, Suresh and Tyagi](https://proceedings.mlr.press/v130/mayekar21a.html) to an online increment stream, not a distributed stochastic estimator.

### 1.2 A centered physical register, using no receipt

This new construction gives a smaller leading upper constant. For any rotation whose angle divided by $\pi$ is irrational it works along **all** large horizons with $\varepsilon=T^{-3/2}$, regardless of the receipt noise. Write $H$ for the circumradius-one Voronoi hexagon of a triangular lattice with one nearest neighbour in direction $(2,-1)$. Let $h_H(w)=\max_{x\in H}w^\top x$ and set

$$
 C_T=\max_{\|w\|=1}\frac1{2T}\sum_{k=0}^{T-1}|w^\top R^ke_1|,\qquad
 D_T=\max_{\|w\|=1}\frac1T\sum_{k=0}^{T-1}h_H(R^{-k}w).
$$

These are finite ROM design constants, not online state. They can also be computed by taking the largest norm of the finite list of sums of rotated extreme vertices of the segments or hexagons with the indicated normalizations. In particular $D_T\in[\sqrt3/2,1]$. Let $h=\varepsilon/(TD_T)$, $a=h\sqrt{3/5}$, and use the lattice $\Lambda$ spanned by $v=(2a,-a)$ and its $60^\circ$ rotation. Its neighbor distance is $\sqrt3 h$, covering radius $h$ and cell area $3\sqrt3 h^2/2$. These follow by bisecting the six nearest-neighbour vectors; further vectors have length at least $3h$.

~~~
initial: y = (0,0)
write(y,u): return nearest point of Λ to R*y + e1*(u-1/2)/T
stop(y,j): skip the probe; return y[j] + (sum of R^k e1, k=0,...,T-1)[j]/(2T)
~~~

Break ties by lexicographic lattice indices. If implementing on the finite disk of labels below, send any transition outside the disk to zero; it is unreachable during legal loading. The only state is the lattice point. The omitted offset of the centered process is needed only at the known stop and is a ROM constant.

**Uniform prefix certificate.** The ideal centered prefix has norm at most $C_T$ because, in age rather than arrival order, every prefix uses a subset of the same $T$ segments. Its rounding error belongs to $\sum_{k=0}^{t-1} hR^k H$ by induction. Each directional support is nonnegative, hence enlarging the age set to $T$ gives norm at most $hTD_T=\varepsilon$ for every prefix, not just at decoding. Thus the union is contained in $\Lambda\cap\overline B(0,C_T+\varepsilon)$. Counting entire Voronoi cells in the larger disk gives
$$
 W \le \frac{\pi(C_T+\varepsilon+h)^2}{(3\sqrt3/2)h^2}
   = \left(\frac{2\sqrt3}{\pi^3}+o(1)\right)T^5 .
$$
Indeed, irrational rotation averages of continuous periodic functions converge to their circle averages, uniformly in the initial phase: for a nonconstant Fourier character use the bounded geometric sum divided by $T$, then approximate uniformly by trigonometric polynomials. This is the rotation case of [Weyl's equidistribution principle](https://doi.org/10.1007/BF01475864). Here $C_T\to1/\pi$ by integrating $|\cos|/2$, and $D_T\to3/\pi$ by integrating $\cos$ over six sectors $[-\pi/6,\pi/6]$. The fixed angle is irrational modulo $\pi$ since $\operatorname{Im}(3+4i)^d\equiv4\bmod5$ for every $d\ge1$. The coefficient is an achievable cap, **not** an optimal constant or proof that the probe has zero finite value.

**Real writes.** Let $b$ be the ceiling binary logarithm of the number of lattice points in the disk. For the fixed $R$, code $0$ and $v$ by complementary words. At $u_\pm=1/2\pm2Ta$ the writes $0\overset{u_+}\to v\overset{u_-}\to0$ are exact: $Rv=(2a,a)$ and each intended successor is at distance $a<\sqrt5a/2$ from the pre-rounded point, strictly inside its inball. Both inputs are legal for all sufficiently large $T$ since $4Ta\le4\varepsilon\sqrt{3/5}/(\sqrt3/2)$. Hence worst single and total toggles for this explicit encoding are $b$ and $Tb$. This is not an energy claim.

## 2. Exact obstruction for repeated phases, not just a drift estimate

A **date partition** $\mathcal P$ assigns input positions to classes. Suppose the terminal information used for the probe and answer is invariant under permutations of inputs inside each class. The increments may be nonlinear. Define for coordinate $j$
$$
 \Gamma_j=\frac1T\sum_{C\in\mathcal P}\sum_{t\in C}
 |a_{tj}-\operatorname{med}_{i\in C}a_{ij}|,\qquad
 \Gamma=\max(\Gamma_1,\Gamma_2).
$$

**Proposition.** With an ideal exact record of the within-class multisets the optimal support error equals $\min(\sigma,\Gamma/2)$. Every invariant controller has at least this error. For $\varepsilon<\sigma$ and $\Gamma<2\varepsilon$ a **finite autonomous** invariant controller exists. Thus these formulas decide strict feasibility, without claiming an optimal width from the ideal record.

**Proof.** Inside a class subtract a median from every coefficient: the two words have the same sum there and individual input differences lie in $[-1,1]$. Thus their coordinate gap is at most the displayed sum. Equality is attained by swapping zeros and ones between the bottom and top halves in the ordering of that coordinate; leave the middle position fixed for odd size. Choose a maximizing coordinate, and multiply both words by $\min(1,2\sigma/\Gamma)$ if $\Gamma>0$. Every possible probe now admits its midpoint receipt and the requested gap is $\min(\Gamma,2\sigma)$. Skipping cannot help. Conversely use the direct reading or the estimator
$$
 \widehat Z_j=\frac1T\sum_t\left[b_{tj}u_t+\frac{a_{tj}-b_{tj}}2\right],
 \qquad b_{tj}=\operatorname{med}_{i\in C(t)} a_{ij}.
$$
The absolute residual is at most $\Gamma_j/2$. The intercept is fixed ROM. If $e=\varepsilon-\Gamma/2>0$, implement §1.1 with the median coefficients, mesh $2e/T$, and period in value units strictly greater than $2(\sigma+\varepsilon)$; add the intercept when decoding and subtract it from the reference before lifting. Charge the date modulo $T$, or just the phase modulo $p$ if classes are residues modulo $p$. The actual terminal statistic is invariant since all quantized increments in a class use the same coefficient. No last-minute flush.

On the main path equality $\Gamma=2\varepsilon$ cannot arise. $T\Gamma$ is a sum of differences of ordered coefficients and is an **even numerator over an odd denominator**: the real numerators of $(3+4i)^k$ are odd, imaginary numerators even, with powers of five underneath. But $2/\sqrt T$ is irrational unless $T$ is a square; if the even $T$ is a square, $2/\sqrt T=1/r$ for an integer $r$. Neither equals such a rational.

**Minimum support.** For each coordinate form the list of gaps within classes between largest and smallest, second largest and second smallest, and so on. Sort the pooled list in decreasing order. The largest unnormalized gap with at most $2k$ changed positions is exactly the sum of its first $k$ entries (zero pad). For a bound of $2k+1$ the same holds. Indeed, on the changed positions in each class the differences sum to zero, so the median argument applies to that subset, and its extremes cannot beat the corresponding extremes in the entire class. Taking the top gaps respects each class order, breaking ties in favor of earlier pairs. Swapping those endpoints attains the bound. The first $k$ beating $2T\varepsilon$ on either axis gives minimum Hamming support $2k$, since the words can be scaled to meet both probe thresholds as above. This minimizes the changed positions of a witness **for this symmetry**, not the number of steps in a different plant.

### On the fixed record sequence

For all $1\le d<q$, $\|R^d-I\|_2\ge|\sin(d\theta)|>1/q=2/T$. To recall the proof, nearest integers $p_d,p_q$ to $d\theta/\pi,q\theta/\pi$ satisfy $qp_d-dp_q\ne0$ by strict record minimality. Its absolute value is less than $2q\|d\theta/\pi\|_{\mathbb R/\mathbb Z}$; use $\sin(\pi x)\ge2x$ on $[0,1/2]$. Thus the [earlier sufficient condition](https://github.com/20171806011/EM-FloatFormer/blob/cff4c0583fac74c269394577f7cfbc94df961a36/research/causal-rotation-round3-update/README.md) $\lfloor(T-1)/p\rfloor\|R^p-I\|_2\le\varepsilon/2$ fails for **every** $p<q$; $p\ge q$ buys no asymptotic phase reduction. Failure of a sufficient condition by itself would not refute the algorithm.

The stronger obstruction: if $k$ disjoint pairs within classes have lags in $[1,q)$, orient the swaps for a common coordinate. Summing absolute gaps across both axes dominates the sum of the $k$ Euclidean lengths. Hence one axis has unnormalized gap $>k/T$. Necessarily $k<2\sqrt T$ for a feasible invariant scheme. In **each** interval of $q$ dates at least $q-4\sqrt T$ distinct classes are therefore needed: pair positions arbitrarily in each repeated class. For a period $p<q$, matching alternate edges in the disjoint paths $t\mapsto t+p$ gives at least $(T-p)/2>T/4$ such pairs, a contradiction for $T>64$. This rules out *any* within-residue permutation-invariant statistic even with an optimal decoder and arbitrary postselection. It does not rule out an arbitrary controller equipped with a counter of period $p$ and further noncommutative memory.

**Minimal replay.** At the first record horizon $T\ge64$, $T=88$, run a period-one repeated-increment loader from zero on 86 zeros followed by $(1,0)$ versus $(0,1)$. Just before the last two symbols the physical label is common; at stop the labels coincide by commutativity. The targets are $(3,4)/440$ and $(5,0)/440$. Common legal receipts are $4/440$ and $2/440$ on the respective axes, but the second gap $4/440>2/88^{3/2}$. This is both a shortest contiguous change and minimum Hamming support. At $T=122,p=61$ the old **different** tolerance $1/30$ passes the sufficient test. At $\varepsilon=122^{-3/2}$ the shortest obstruction requires **24** changed positions, not a single swap. See [EXACT.json](EXACT.json) for two words and common receipts. No assertion about all periods $p\ge q$ is inferred from the finite samples.

## 3. A physical state need not reveal the phase for an additive obstruction

Let $f$ be any stationary transition, $z(m)$ a statistic in any commutative monoid, and suppose that at every reachable pre-load row $m$ on date $t$ (just before input $t+1$)
$$
 z(f(m,u))=z(m)+g_t(u).
$$
Both sensor and answer at stop must factor through this statistic, the question and the allowed receipt. $g_t$ may be arbitrary and date dependent. Only $f$ and the physical state are available online. There is no requirement that the state equal the statistic, that the phase be explicit, or that the monoid be cancellative. Multiple modulo registers are included. A phase field required by a decoder may be added to $z$ if it too has such increments, for example phase modulo $T$.

**Theorem.** In this family on every sufficiently large record horizon the optimal stationary union width is $\Theta(T^5)$. In fact no two dates $0\le i<j\le3T/8$ can reach the same physical label.

Suppose a label were shared. Put $d=j-i$. Feed any continuation from that label, completing the earlier prefix to $T$. At each offset $\ell$ with $j+\ell<T$ the current physical state is reachable at both dates $i+\ell,j+\ell$, since the very same word of length $\ell$ can follow either prefix. Thus, in the expression for the earlier run's statistic one may replace $g_{i+\ell}(u)$ by $g_{j+\ell}(u)$ at any selected such step. The identity used is the actual one **after addition to the current statistic**. It need not hold in isolation.

Match alternate edges of the paths on positions $i+1,\ldots,T$ with lag $d$. At least $(T-j)/2\ge5T/16$ pairs are disjoint. Use the replacement at each earlier endpoint only; then each matched pair uses the same date function at both ends. Under a swap within these pairs the two continuation increment lists are permutations, giving identical terminal statistics. The two words are compared from the **same earlier prefix** and each has its own shared-date reachability induction. No two stops of distinct lengths are compared. The record inequality and scaled midpoint obstruction in §2 give a contradiction.

The [many broad cuts lemma](https://github.com/20171806011/EM-FloatFormer/blob/cff4c0583fac74c269394577f7cfbc94df961a36/research/causal-rotation-round3-update/README.md#3-a-continuous-separation-reusing-a-label-can-force-two-simultaneous-frames) gives at least $T/40$ even dates in $[T/4,3T/8]$ each with at least $\sigma^2(T/(32768\varepsilon))^2$ physical labels. They are now disjoint. This proves the lower bound; §1.1 realizes the upper. Noncommutative updates such as §1.2 are not covered by this proof.

## 4. Verification scope

From a clean copy of this directory with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and dependencies on the absolute LEAN_PATH, run **bash replay.sh**. Python 3.12 standard library only.

- [Phase.lean](Phase.lean): actual stationary common-row substitution, composition and permutation invisibility for arbitrary commutative monoids, scalar residual/strict period, swap estimates, receipt conflict, centering, two-cycle algebra and limiting coefficient arithmetic. All printed declarations are checked and rechecked. The abstract marked lists carry proof annotations, not controller input fields; the run ignores them.
- [check.py](check.py) and [EXACT.json](EXACT.json): exact integer record comparisons and all $1\le p\le T$ at $T=88,122,332,786$; 54,921 binary orbit pairs compared to the support formula at smaller horizons; 60 actual endpoint answers and 1,344 centered hexagonal updates over $\mathbb Q(\sqrt3)$. For the hexagon test the explicitly stated conservative $h\le\varepsilon/T$ simplifies the replay; the sharper mean-support cap is analytic. These samples do not establish asymptotic rates.
- Written, not fully formalized: the geometry of the plane, support and area averages, nearest-cell dynamics and label counting, median optimization, threshold parity, path matching and marks-to-positions assignment, record arithmetic and broad-cut assembly. No claim of an end-to-end formal controller theorem, exact optimal constant, priority or physical energy saving.
