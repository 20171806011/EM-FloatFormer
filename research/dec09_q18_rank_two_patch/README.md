# Q18: identical rank-one and rank-three safety budgets can hide an arbitrarily costly rank-two patch

For four modes, the minimum old-task allowances for one rank-one update and for one rank-three update can both be identical in two receivers, yet rank two costs $1/2$ in one and an unbounded amount in the other. The difference survives strictly positive tolerances on every old task. The exact intermediate boundary here is a **mutual inverse requirement**, not a second application of a rank-one cycle or a single null-vector test.

## Contract and the known uniform benchmark

Use the [previous Q18 linear modal block](https://github.com/20171806011/EM-FloatFormer/commit/e65472469cd42745fc551aaec2a3441e95bc1746): a patch subtracts $u^\top P v$ from a signed scalar error. Each held mode uses $u=v=e_i$ and common verified baseline error 1. Each old mode pair $i\leftarrow j$ ($i\ne j$) uses the corresponding pair of basis vectors, with zero baseline error independently established. Require held squared-loss gain at least $G\in(0,1]$ in **all four** held tasks:
$$
2P_{ii}-P_{ii}^2\ge G,\qquad P_{ij}^2\le\lambda m^2 c_{ij}^2\quad(i\ne j),\qquad
m=1-\sqrt{1-G}.
$$
Here each old leakage cap $c_{ij}\ge0$ is fixed before the one patch, and $\lambda$ is a common *squared-loss* multiplier. No average/sum loss or per-task adaptive rewrite. Positive $m$ implies $P_{ii}\ge m$. Lower-bound proofs divide each row by its own $P_{ii}$ (preserving rank, tightening old bounds). Conversely a normalized matrix $W$ with unit diagonal and $|W_{ij}|\le t c_{ij}$, $t=\sqrt\lambda$, gives $P=mW$, attaining exactly $G$. Thus one may fix normalized held diagonals, not optimize away useful held improvement. For the separate symmetric comparison use the diagonal **congruence** $P\mapsto S P S$, $S_{ii}=P_{ii}^{-1/2}$, which also preserves rank, symmetry and normalized caps.

All rank statements before the symmetric comparison allow arbitrary real factors $UV^\top$ of the indicated rank with no fixed elementwise or norm bound on $U,V$. Rank here is not a resource count in bytes or joules. In particular, for $c_{ij}=1$ on every off-diagonal, $\lambda_2=1/2$ is **known**: [Bhattacharjee, Theorem 5](https://arxiv.org/abs/1907.05589) proves real nonsymmetric off-diagonal minimax amplitude $\cos(\pi/4)$, even though the four unit line directions in the plane provide a symmetric Gram construction. This uses the uniform relaxation studied by [Bukh and Cox](https://arxiv.org/abs/1803.02949); general perturbed-identity rank lower bounds also go back to [Alon](https://doi.org/10.1017/S0963548307008917). A theorem about coherence of tied, unit-normalized factors would not suffice for the general real patch here. The contribution below is the explicit **directed uneven** frontier and an endpoint-interpolation obstruction, not a new uniform bound.

## 1. Exact rank-two feasibility with two independently guarded mode pairs

Partition the four modes into two groups of two. All four old directed tests *within* those groups have zero allowed degradation, so a normalized patch has form
$$W=\begin{pmatrix}I_2&A\\B&I_2\end{pmatrix}.$$
Let $a_{ij},b_{ij}>0$ be the eight actual cross-group amplitude caps after any common scaling ($|A_{ij}|\le a_{ij},\,|B_{ij}|\le b_{ij}$). For $s>0$ set
$$
F(s)=\min(a_{11},s b_{22})\min(a_{22},s b_{11})
+\min(a_{12},s b_{12})\min(a_{21},s b_{21}).
$$
Rank at most two is feasible exactly when $\max_{s>0}F(s)/s\ge1$, and it suffices to evaluate the four positive breakpoints
$$a_{11}/b_{22},\quad a_{22}/b_{11},\quad a_{12}/b_{12},\quad a_{21}/b_{21}.$$
With fixed relative cross-group caps $C,D$ and common amplitude multiplier $t$, use $F_0$ evaluated on the unscaled caps. The minimum common **squared** multiplier is $\lambda_2=1/\max_s F_0(s)/s$; multiplying all eight caps by $t$ multiplies $F$ by $t^2$ without moving the breakpoints.

**Proof and actual write.** Subtract $B$ times the upper block row from the lower block row. Rank is $2+\operatorname{rank}(I_2-BA)$, so rank two requires $A$ invertible and $B=A^{-1}$. For $s=|\det A|$, the adjugate formula and separate old bounds give exactly the four $\min$ caps on the corresponding entries of $A$. (The adjugate swaps the diagonals and negates, not exchanges, the two off-diagonals.) The determinant's largest attainable magnitude is their diagonal-product plus off-diagonal-product, $F(s)$, by choosing both diagonals and the upper-right entry positive and the lower-left negative. If $F(s)\ge s$, take these signed maxima and scale all four entries by $\sqrt{s/F(s)}$; then $\det A=s$, every bound holds, and the resulting inverse respects $B$'s caps. Conversely the triangle inequality on the determinant makes $F(s)\ge s$ necessary. Between breakpoints, $F(s)/s=\alpha s+\beta+\gamma/s$ with nonnegative coefficients, hence convex, so it cannot exceed both interval endpoints. The limits at 0 and infinity are both zero. This supplies a usable finite feasibility check and a rank-two matrix, not just a test that some null vector is achievable.

## 2. Matched endpoint checks cannot recover the missing rank

In block order use the caps
$$
C=\begin{pmatrix}a&b\\ b&a\end{pmatrix},\qquad
D=\begin{pmatrix}b&a\\ a&b\end{pmatrix},\qquad a+b=2,\quad a\ge b>0.
$$
The cross-group caps for $A,B$ are $tC,tD$. At $a=b=1$ call it the balanced comparison. Every total cross-group row sum is 2 for both arms. Exactly locking within-group old loss to zero gives
$$
\lambda_2^0(a,b)=\frac{a}{b(a^2+b^2)},\qquad
\lambda_3^0=\frac14.
$$
Here $F_0(s)=\min(a,sb)^2+\min(b,sa)^2$, whose two breakpoint values divided by $s$ are both $(b/a)(a^2+b^2)$. An explicit rank-two write at the threshold is $A=t\left(\begin{smallmatrix}a&b\\-b&a\end{smallmatrix}\right)$ and $B=A^{-1}$; $\det A=a/b$, and each inverse diagonal exactly saturates its normalized $tb$ cap. The off-diagonal inverse magnitudes respect $ta$ since $b\le a$. If the patch must be **symmetric**, $B=A^\top=A^{-1}$, so $A$ is orthogonal and every entry has absolute cap $tb$. The row norm requires $t^2\ge 1/(2b^2)$ and a $45^\circ$ real rotation attains it. This is a comparison with tied *patch symmetry* here, not a general statement about every factor-norm restriction. In particular $a=19/10,b=1/10$ gives real rank two $950/181$ and symmetric rank two $50$; no additional feedback or better signed labels fix this capacity cost.

### Strictly positive old allowances: the two endpoint costs are exactly identical

Now allow both directed off-diagonals in each diagonal $2\times2$ block amplitude cap $t\epsilon$, with $0<\epsilon\le b$. In both the balanced and directed arms:
- The exact rank-one minimum is $\lambda_1=1/\epsilon^2$: the product of opposite within-group entries of any rank-one normalized patch is 1, so $t\epsilon\ge1$. The all-ones update attains this, since all cross-group caps are at least $t\epsilon$.
- The exact rank-three minimum is $\lambda_3=1/(2+\epsilon)^2$: if $t(2+\epsilon)<1$, a row at a maximum absolute kernel coordinate contradicts the strict bound on its off-diagonal row sum. At equality $W=I-tK$ has null vector $\mathbf{1}$, with $K$ the full nonnegative cap matrix (zero diagonal, within-group off-diagonals $\epsilon$, cross-group blocks $C,D$). Thus the Perron threshold for getting **one** null vector is met, even if another is expensive. At $\epsilon=0$ the same row argument gives the displayed $\lambda_3^0$, while rank one is infeasible.

The balanced arm still has $\lambda_2=1/2$: the known uniform lower bound applies since no cap exceeds 1, and the zero-within-group construction remains legal. The directed arm need not come close. Write general unit-diagonal $W=\left(\begin{smallmatrix}X&A\\B&Y\end{smallmatrix}\right)$. If $\delta=t\epsilon<1$, $X,Y$ are invertible. Eliminating $X$ now gives the exact condition $B X^{-1}A=Y$. In its $(1,1)$ component put $X=\left(\begin{smallmatrix}1&x\\y&1\end{smallmatrix}\right)$, multiply by $1-xy$, then use the four cross and two within-group bounds. The two direct terms have magnitude at most $t^2 ab$ each; the mixed terms have magnitudes at most $t^3\epsilon a^2$ and $t^3\epsilon b^2$. Since $Y_{11}=1$, a necessary condition is
$$
1-t^2\epsilon^2\ \le\ 2t^2 ab+t^3\epsilon(a^2+b^2).
\tag{1}
$$
At $(a,b,\epsilon)=(19/10,1/10,1/100)$, even at $\lambda=1$ this would require $9999/10000\le2081/5000$, false. By nesting caps, it fails also for all smaller $\lambda$. Both arms have $\lambda_1=10000,\ \lambda_3=10000/40401$, yet $\lambda_2=1/2$ versus $\lambda_2>1$. The claim is not an exact finite-$\epsilon$ optimum in the directed arm.

In fact the rank-two gap is **unbounded** with strictly positive allowances: choose $\epsilon=b^2$, $a=2-b$, $b\downarrow0$. One can say more than just failure at every fixed $t$. Let $\lambda_0=\lambda_2^0(a,b)$ and $\lambda_\epsilon$ be the true directed optimum. The exact-zero write gives $\lambda_\epsilon\le\lambda_0$. At a minimizing $t=\sqrt{\lambda_\epsilon}$ (attained by closedness of bounded-entry rank-at-most-two matrices), $\delta=t\epsilon\to0$. If $\delta\le1/2$, then $A^{-1}=Y^{-1}B X^{-1}$, and the induced maximum-row-sum norm bounds
$$
\|A^{-1}-B\|_\infty
\le 2t\left(\frac{\delta}{(1-\delta)^2}+\frac{\delta}{1-\delta}\right)
\le 16t\delta.
$$
Indeed $\|B\|_\infty\le 2t$, $\|X^{-1}\|_\infty\le(1-\delta)^{-1}$, and each inverse's difference from $I$ is bounded by $\delta/(1-\delta)$. Each inverse entry therefore meets its original cross-group bound if the common $t$ is enlarged by a factor $1+16\delta/b$ (the smallest relative cap is $b$). Putting $A,A^{-1}$ into the exact-zero block proves
$$
\frac{\lambda_0}{(1+16\sqrt{\lambda_0}\epsilon/b)^2}\ \le\ \lambda_\epsilon\ \le\ \lambda_0
$$
when $\sqrt{\lambda_0}\epsilon\le1/2$. For $\epsilon=b^2$, the multiplier correction tends to 1, hence $\lambda_\epsilon\sim\lambda_0\sim1/(2b)$. No assume-exact-zero limit at a fixed nonzero tolerance is needed. All budgets stay finite and positive in each compared instance; the equal endpoint budgets are between the two arms **at the same $b,\epsilon$**, not fixed along the whole limiting sequence.

## Operational and proof scope

Keep the eight directed cross-group tests and the four within-group guards separately rather than infer the effect of a rank-two update from simultaneous response of a single averaged probe or from two endpoint rank tests. The independently guarded mode groups and their directed leakage tolerances must actually be justified in the calibrated interface (e.g. fixed polarization/coding modes and declared readout gates). The bounds compare one exact linear write on the held/old family even with all signs known; they do not measure the rank or truth of a trained nonlinear receiver, establish these modal gates in an archive, predict energy, or assert that rank-two intermediate frontiers are solved outside this geometry. This line stops with this falsifier; Section 1's inverse identity ceases to reduce to four one-dimensional breakpoints when both diagonal blocks are free.

Run `python3 -B verify.py | cmp - exact-check.txt` and `lean --trust=0 -DwarningAsError=true RankTwoPatch.lean | cmp - lean-axioms.txt` with pipefail, then `sha256sum -c SHA256SUMS`. Exact Python replay enumerates all 6,561 eight-cap profiles over the three declared fractions, checks 1,024 rational profiles against independently enumerated active piecewise polynomials, verifies inverse witnesses in normalized square-root units without floating arithmetic, and checks 512 exact family instances and the positive-budget finite exclusion. Lean 4.19.0 checks 13 integer/scaled statements: adjugate, the product-to-inverse coordinate identities, signed determinant upper/attained algebra, Schur coordinate expansion, the middle-band product bound and numerical breakpoint/finite separation/control witnesses. The real rank reduction, scalar convexity over a continuum, symmetric norm constraint, induced-norm asymptotic extension, and physical model qualification are proofs in this file, not fully formalized. No sorryAx, RF data, host run, hardware actuation, or measured energy.
