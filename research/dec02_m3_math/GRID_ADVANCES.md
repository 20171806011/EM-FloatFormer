# A matching of nearby actions on the uniform grid

Let $n=P+1$, $t_j=j/P$, $r=\sqrt\varepsilon$ and $\sigma=\sqrt r$. Use the bounded-density M3 source, its one-read protocol and its per-query MSE budget $r^2$. All probabilities include the independent protocol seeds. Write $N$ for the alphabet size.

## A dispersion bound for message-dependent pair distributions

Let $E$ be an event determined by the seed and the complete message, of probability $\rho>0$. On each schedule in $E$ suppose a probability distribution $\pi$ on unordered pairs of distinct queries satisfies

$$
 |a_j-a_k|\le A,\qquad |t_j-t_k|\ge d>0,\qquad
 \max_j\sum_{e\ni j}\pi(e)\le\Lambda/n.
$$

Take $0\le A\le1$. The first two conditions apply to the support of $\pi$. Measurable choices suffice. For a matching of size at least $k$, uniform sampling gives $\Lambda=n/k$. Even one pair is allowed by taking $\Lambda=n$.

There exist constants $Q_0,c>0$, depending only on the fixed source box and density bound, such that if

$$
 Q=\frac{d\sqrt\rho}{\sigma\sqrt\Lambda}\ge Q_0,\qquad
 W=\frac{\sigma}{4}\sqrt{\log Q},\qquad H=\min(1,W/A),
$$

then

$$
                  N r^2 \ \ge\ c\rho^2\sqrt H. \tag{1}
$$

Use $H=1$ when $A=0$, and assume $0<\sigma\le1$. For $H=1$ only the row-volume argument below is needed.

**Retained mass.** Given a seed and its message in $E$, independently draw a pair from $\pi$. Let $R_j$ be the conditional risk of the clipped reader at the state and seeds, averaging over fresh noise. The unnormalized expectation on $E$ of the sum of the two sampled risks is at most

$$
 \mathbb E\!\left[1_E\sum_j R_j\sum_{e\ni j}\pi(e)\right]
 \le(\Lambda/n)\sum_j\mathbb E R_j\le\Lambda r^2.
$$

The two physical endpoint risks sum to at most $2r^2$ in expectation. Intersect $E$ with the tests that the sampled sum is at most $8\Lambda r^2/\rho$ and the endpoint sum at most $16r^2/\rho$. Markov's inequality leaves at least $3\rho/4$ of joint state, seed and sampled-pair mass. [Finite incidence calculation](lean/GridDispersion.lean)

**One occupied rectangle.** Fix a seed, message and sampled pair, ordered as $t_0<t_1$, with actions $a_0,a_1$. Tile in coordinates $(s,w=v-a_0s)$ by rectangles of width $H$ and height $\sigma$. For two retained states in one rectangle the sensor means at either sampled query differ by at most $\sigma+AH\le2W$ (take $Q_0\ge e^{16}$). The Gaussian midpoint comparison for conditional RMS at most $R$ and mean separation at most $2W$ bounds the target difference by $2R\exp(W^2/(2\sigma^2))$. Subtract the two target differences and use $F'\ge2$. This gives

$$
 |s-s'|\le C\,\frac{r\sqrt{\Lambda/\rho}}d\,Q^{1/32}
            =C\sigma Q^{-31/32}\le\sigma ,
$$

enlarging $Q_0$ once. At both physical endpoints, the sensor means now differ by at most $2\sigma$, irrespective of the endpoint actions. Their sharper RMS tests bound the differences in $z$ and $z-F(s)$ by $Cr/\sqrt\rho$. Both $s$ and $z$ have span at most $Cr/\sqrt\rho$. The rectangle therefore carries at most $C\sigma r^2/\rho$ retained mass by the unit Jacobian and density bound.

**Count of rectangles.** Write $D=t_1-t_0$ and $b=a_1-a_0$. Let $g_i$ be the expected clipped readout at a sensor mean for query $t_i$. Extend from one retained witness in each occupied rectangle to any $(s',w')$ in the full rectangle. The shifts from the two witness means to $w'$ and $w'-bs'$ have magnitude at most $2W$. Gaussian change of measure and Cauchy–Schwarz bound each readout error relative to its witness target by $C r\sqrt{\Lambda/\rho}\exp(2W^2/\sigma^2)$. After division by $D$, the summed error is at most $C\sigma Q^{-7/8}\le CH$, since $A\le1$, $\sigma\le W$ and $\sigma\le1$. Replacing the witness argument of $F$ by $s'$ also costs $CH$ since $F'$ is bounded on the support enlarged by one. Every occupied rectangle lies in the same sublevel set

$$
 \left|F(s')-g_0(w')/D+g_1(w'-bs')/D\right|\le CH
$$

on a fixed bounded box. The inherited two-ridge curvature estimate bounds its area by $C\sqrt H$, uniformly in both functions and $b$, including $b=0$. For $CH\ge1$ use the box area. Each disjoint rectangle has area $H\sigma$, so there are at most $C/(\sigma\sqrt H)$. For $H=1$ simple box tiling gives $C/\sigma$ directly. [Two-ridge lemma and Gaussian comparison](https://github.com/20171806011/EM-FloatFormer/blob/cf5cc23829f279710d94004e9ec3676197f4dc7b/research/m2_m3_exact_frontier/NO_LOG_PROOF.md)

Multiply the count by the retained mass of a rectangle. At a fixed seed and message the bound $Cr^2/(\rho\sqrt H)$ holds separately for every selected pair. Taking its $\pi$-weighted average costs no factor for the number of pairs. Sum over messages and integrate seeds, then compare with $3\rho/4$ to obtain (1).

## Consequences for completely separated schedules

Fix $0<\kappa<1/4$, $P=\lceil\varepsilon^{-\kappa}\rceil$ and $W_r=\sigma\sqrt{\log(1/r)}$. At threshold $A$ let $\nu_A$ be the maximum number of disjoint index pairs having action distance at most $A$. Lexicographic tie-breaking makes a maximum matching measurable. For fixed $\rho_0,\beta>0$, if $\Pr(\nu_A\ge\beta n)\ge\rho_0$, (1) gives

$$
       N\ge c_{\kappa,\beta,\rho_0}\,r^{-2}
                   \sqrt{\min(1,W_r/A)}. \tag{2}
$$

Indeed $d=1/P$, $\Lambda=1/\beta$ and $\log Q=(1/2-2\kappa)\log(1/r)+O_{\rho_0,\beta}(1)$. At $A=O(W_r)$, (2) gives the sharp count $\Theta(r^{-2})$. Direct quantization of $z,F(s)$ permits any prescribed action schedule. If $Nr^2\to0$, then for each fixed $C>0$, $\nu_{CW_r}/n\to0$ in probability. The endpoints of a maximum matching meet every edge. Removing at most $2\nu_{CW_r}=o_{\Pr}(n)$ queries leaves actions at pairwise distance greater than $CW_r$.

For a concrete separation from the single-pair result, take even $n=2k$. Place $k$ action pairs at equally spaced centers from $W_r/2$ to $1-W_r/2$, with each pair's actions at offsets $\pm W_r/2$. Assign the actions to the grid indices in any order. Since $PW_r\to0$, the minimum action distance is exactly $W_r$ for small $r$, the action diameter is one, and $\nu_{W_r}=n/2$. For odd $n$, use $\lfloor n/2\rfloor$ pairs and place the remaining action midway between two consecutive centers. Every fixed $K\sigma$-collision test misses these schedules eventually, yet (2) forces full direct-cache order throughout $0<\kappa<1/4$.

At intermediate action scales suppose $A=\varepsilon^\alpha$ with $\kappa<\alpha<1/4$ and a positive-fraction matching occurs with probability bounded away from zero. The normalized lower exponent is at least $7/8+\alpha/2$, strictly above the unrestricted baseline $7/8+\kappa/2$. The paired-center example with spacing $A$ has full action diameter and minimum action distance $A\gg W_r$. These bounds are conditional on the action distribution. Sorting all actions and pairing consecutive indices always supplies a positive-fraction matching at $A=O(1/P)$, which recovers the inherited unrestricted polynomial lower exponent. The schedule $a_j=j/P$ has $\nu_A=0$ for $A<1/P$, so (2) supplies no polynomial improvement for that schedule.
