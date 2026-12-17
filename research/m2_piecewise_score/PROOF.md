# Piecewise affine converse: relative action dispersion and a critical risk floor

## 1. A slope test that does not change the marginal query law

Use a uniform reference query $t$ independently of the state and seeds. For each fixed message and frozen seed, let the partner query $u$ exchange the two halves of the segment containing $t$ by translations of half its length (endpoint conventions are irrelevant). This measurable involution preserves Lebesgue measure on each interval and hence on the disjoint full partition. In particular $u$ is uniform **conditional on the full original state and seeds**, even though the choice of pairing depends on its message. The original per-query bound therefore gives average conditional squared risk at most $r^2$ for each of $t,u$. Independent fresh noises may be drawn for the proof; the decoder does not receive a second read.

Fix thresholds $w,\delta>0$. Call a segment low if $|k|<w$ there. The total time in low segments of length less than $2\delta$ is at most $2J_r\delta$, for every message. On the other low segments, $b:=|u-t|\ge\delta$ and $|a_M(u)-a_M(t)|\le w b$. For $A\ge1$, remove the states-seeds-query pairs at which one of the two conditional squared risks (over the fresh reading noise) exceeds $A^2r^2$. The two unchanged marginals imply a contribution at most $2/A^2$.

For each fixed message, frozen seed and pair of times meeting the two separation conditions, tile the plane in sheared coordinates $(s,x=v-a_M(t)s)$ by rectangles of widths $H\times\sigma$, where $H=\min(1,\sigma/(wb))$. This choice guarantees sensor-mean differences at most $\sigma,2\sigma$ between any two points in a rectangle at the two respective queries. Use [the pinned Gaussian mean-shift bound](https://github.com/20171806011/EM-FloatFormer/blob/17b1c3ae7463493b89ad7b158db8e18ab64d3c4f/research/m2_curved_score/GEOMETRY.md) for the two retained risk constraints. A witness in a given rectangle forces both targets of every retained state in that same rectangle to lie within $CAr$ of the corresponding witness target. At fixed $x$ this constrains the $(s,z)$ area by $C (Ar)^2/b$, **not** the coarser $b^{-2}$: $(s,z)\mapsto(z-tF(s),z-uF(s))$ is injective with absolute Jacobian $bF'(s)\ge2b$ on the physical source. The bounded prior density and unit-Jacobian sensor shear give retained mass at most $C\sigma (Ar)^2/b$ per rectangle.

The witness inequalities also embed the *entire* rectangle into a curvature sublevel set. Divide the error on the difference of the smoothed readouts by $b$, then replace $F(s)$ at the witness by $F$ on the whole horizontal interval, at error $O(H)$. The [pinned uniform sublevel bound](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md#4-a-uniform-curvature-sublevel-estimate) makes its total area at most $C\sqrt{Ar/b+H}$. Here constants are independent of $b$: the divided smoothed readouts are arbitrary measurable functions in the sublevel bound, and $F$ itself is unchanged. Rectangles have exact area $H\sigma$, compactly bounded union, disjoint interiors. Thus the retained mass for this message and pair is at most
$$ C\frac{A^2 r^2}{b\sqrt H}\sqrt{1+\frac{Ar}{bH}}. $$
Indeed the earlier compact box can be enlarged by a fixed amount since $H\le1$; if the sublevel threshold is above one, the box's finite area suffices. For $b\ge\delta$, $1/(b\sqrt H)\le \delta^{-1}+C\sqrt{w/(r\delta)}$ and $Ar/(bH)\le C(Ar/\delta+Aw)$ since $\sigma=r/D$. Integrate the bound for each fixed message against its own coupling of queries; these are probability measures and the bound is uniform in each pair. Sum and average frozen seeds. With $p=\Pr(|k_M(t)|<w)$,
$$ p\le 2J_r\delta+2/A^2+C N A^2 r^2
  \left[\delta^{-1}+\sqrt{w/(r\delta)}\right]\sqrt{1+Ar/\delta+Aw}. \tag{G}$$
Using a separate adverse query chosen after learning the true state would not justify this estimate.

## 2. Variation preserves the critical floor after filtering

Partition $s$ into equally spaced (up to the last interval) strips of width at most $h$ and let $d_i$ be $d$ at the left anchor. Write $\mathcal H=\{|k_M(t)|\ge w\}$ and $g=\mathbf1_{\mathcal H}d_i/k_M(t)$, with zero on its complement. This signed gain may use auxiliary source-bin information in the analysis only. For $k>0$,
$$ k^{-2}-(3-2k)=\frac{(k-1)^2(2k+1)}{k^2}\ge0. $$
Conditional on the source and the frozen seeds, $d_i$ and $M$ are constant while integrating the uniform query. The bound yields
$$ \mathbb E_t[g^2]\ge d_i^2\left(3-3\Pr_t(\mathcal H^c)-2V_M\right). $$
The sign of the parenthesis is immaterial. After averaging original states/seeds, use $d_i\le d(S)\le3$, $\mathbb E d_i^2\ge D^2-Ch$, $V_M\ge0$, and weighted (H); hence $\mathbb E g^2\ge D^2-C(h+p)$. This does not require $|k_j|\le1$. In fact if the weighted variation budget exceeds $D^2$ by $\nu>0$, the last lower bound worsens by at most $2\nu$; in the ensuing result even $\nu=O(r^{22/4096})$ is harmless.

Define $e=f(Y)-T_t-g\sigma G$ using the original clipped readout $f$ (clipping to the bounded target interval can only decrease its error). Put $P=(\mathbb E e^2+\lambda^2)^{1/2}/r$ for an auxiliary noise scale $\lambda>0$. With $X=V-a_M(t)S$ form the **proof-only** side observation $Q=T_t-gX+\lambda E$ on $\mathcal H$, for independent standard Gaussian $E$. Then $f(Y)-gY-Q=e-\lambda E$. Let $L=\mathbb E[G\mid M,i,t,Q,Y,\text{seeds}]$ on the high event and put $S_*=\|\mathbf1_{\mathcal H}L\|_2$. The original risk identity and the projected coefficient yield
$$\begin{aligned}
\mathbb E(f-T_t)^2&=\sigma^2\mathbb E g^2+\mathbb E e^2+2\sigma\mathbb E[gGe], \\
\big|\mathbb E[gGe]\big|&=\big|\mathbb E[\mathbf1_{\mathcal H}gL(f-gY-Q)]\big|\le (3/w)S_* rP, \\
\mathbb E e^2/r^2&\le C(h+p+P S_*/w). \tag{R}
\end{aligned}$$
The middle equality follows by orthogonality of the extra noise and measurability in the enlarged conditioning coordinates. $g,G$ are independent and so are $gG,E$. Risk for the fictional enhanced protocol is never equated with risk of the real decoder or used as the allowed budget; (R) uses only the real decoder's original risk and $\sigma^2D^2=r^2$.

## 3. Nonstationary and curved Fourier estimates, segment by segment

For each frozen seed, cache label, source anchor and high segment, apply [the previous Fourier bound](https://github.com/20171806011/EM-FloatFormer/blob/17b1c3ae7463493b89ad7b158db8e18ab64d3c4f/research/m2_curved_score/FOURIER.md#curved-projection-bound-for-the-noisy-proof-oracle) to the unnormalized joint density $w_{mij}(q,y;t)$ of $(Q,Y)$ on that segment. The same frequency shears use its own signed slope $k_j$ and intercept, with support $t\in I_j$. The nonstationary estimate uses all real $t$ for a positive square-integral bound; the stationary estimate uses the Schur bound on an interval contained in $[0,1]$. Neither step divides by segment length. Bounds (for each cell/segment before integrating partial Fourier transforms) are $C[(|k_j|\sigma)^{-1}+|k_j|^{-2}h^2\lambda^{-3/2}]$ times the squared source-cell density norm. Therefore
$$ \sum_{m,i,j}\|\partial_y w_{mij}\|_2^2
\le C J_r [(w r)^{-1}+w^{-2}h^2\lambda^{-3/2}], \tag{F}$$
since cells $(m,i)$ partition the source for each seed and each is replicated at most $J_r$ times. No uniform upper bound on the slope magnitude $|k_j|$ was used, nor a cap on the number of decoder pieces.

Assume $h^2\lambda^{-3/2}\le w/r$. The tube centered at $f(Y)-gY$ has radius $A_1 rP$, with failure on high segments at most $A_1^{-2}$ because its unnormalized squared error is at most $r^2P^2$. Intersect with $|Y|\le3$; the excluded tail is exponentially small uniformly in every legal action. For each $(m,i)$ the total length of its intervals in $t$ is at most one, so this tube has volume at most $C(N/h)A_1 rP$ (no second $J_r$ factor). Since $L w_{mij}=-\sigma\partial_yw_{mij}$, Cauchy–Schwarz gives $\mathbb E[|L|;\mathcal H,\mathrm{tube},|Y|\le3]\le C\sqrt{A_1 X_0}$ with
$$ X_0= N J_r r^2 P/(wh). $$
Here $J_r$ can also be replaced by any deliberate upper bound on the number of intervals. Conditional Jensen of $e^{L^2/4}$ bounds the score tail by the standard Gaussian's. For $X_0\le1$, put $A_1=X_0^{-1/5}$ and truncate $|L|$ at $C\sqrt{1+\log(1/r)}$ on tube and complement. Then
$$ S_*\le C\sqrt{1+\log(1/r)} \,X_0^{1/5}. \tag{S}$$
This absorbs the Gaussian score tails since $X_0$ has a power lower bound in the application. This step is also detailed in the pinned proof. The anchor count and piece count enter at different places and are not interchangeable.

## 4. Explicit choice of exponents and closing the contradiction

Use $x=r^{1/16384}$, and suppose $N\le x^{-24640}=r^{-3/2-1/256}$. Take $J_r\le C_0x^{-4}$, $w=x^{576}$, $\delta=x^{92}$, $A=x^{-44}$, $h=x^{4417}$, and $\lambda=x^{16428}$. Then $Ar/\delta=x^{16248}$ and $Aw=x^{532}$. The four terms from (G) are bounded respectively by constants times $x^{88},x^{88},x^{7948},x^{90}$, so $p\le C x^{88}$. Here $h^2\lambda^{-3/2}=x^{-15808}=w/r$. Using $C_0x^{-4}$ for the piece count in the definition of $X_0$, one obtains $X_0\le C x^{3131}P$. Always $P\ge\lambda/r=x^{44}$; also $P\le C/w$ by the risk and $|g|\le3/w$. Thus $X_0$ has a power lower bound and tends to zero. Equation (S) yields $S_*/w\le C\sqrt{1+\log(1/r)} x^{251/5} P^{1/5}$.

By (R), taking $h$ and $\lambda^2/r^2=x^{88}$ into account,
$$ P^2\le C\left(x^{88}+\sqrt{1+\log(1/r)} x^{251/5}P^{6/5}\right). $$
If the first term is at least half the upper bound needed, $P\le C'x^{44}$. Otherwise divide by $P^{6/5}$ and take the $5/4$ power to give $P\le C'(1+\log(1/r))^{5/8}x^{251/4}$, also $O(x^{44})$ since $251/4>44$. The averaged squared smoothed bias $B$ of the **original decoder** is at most $\mathbb E e^2\le r^2P^2\le C x^{32856}$ by conditional Jensen and centered $G$. Uniform curvature still supplies $B\ge c N^{-4/3}$: select a deterministic query from each outer quarter with averaged bias at most $5B$, then apply the two-query curvature sublevel estimate as [before](https://github.com/20171806011/EM-FloatFormer/blob/17b1c3ae7463493b89ad7b158db8e18ab64d3c4f/research/m2_curved_score/RISK.md). There is no extra action-schedule assumption in that bias lower bound. Under the hypothetical cache cap it gives $B\ge c x^{98560/3}$. The exponent gap is $32856-98560/3=8/3>0$, a contradiction for sufficiently small $r$. Since $r=\sqrt\varepsilon$, the coefficient of $\log_2(1/\varepsilon)$ is $(3/2+1/256)/2=385/512$.

### Quantitative variation alternative

For the same hypothesized cache cap and number of pieces, do not impose the second condition in (H). Include $\nu=(\mathbb E[d(S)^2 V_M]-D^2)_+$ in (R). Nothing changes in the geometry, density, score or initial upper bound on $P$. The bootstrap then gives $P^2\le C(\nu+x^{88})$: either $P^2$ is at most twice the modified first term, or the same bound $P=O(x^{44})$ applies. Since $B\ge c r^2x^{256/3}$ by the curvature lower bound, necessarily $\nu\ge c' x^{256/3}=c' r^{1/192}$ for sufficiently small $r$. This excludes merely infinitesimal variation excess of order $o(r^{1/192})$ under the assumed cache cap; it does not prove that allowing this much excess suffices to reach the cap.
