# Pass 6 · Fixed heterogeneous site laws and the locked-response rank bound

**Disposition: accept LH1–LH5 within the SL3 model.** No blocking error found. The projection lower price is not the operational answer for every set of frozen laws below the unit cap. The worst rank-one multiplicative loss is exact; the bound for arbitrary rank establishes a uniform order, not the best constant. I checked both positive and zero price normals, the real-linear rather than complex-linear restriction, and the transition where a small set of light sites needs to use some already assigned heavy directions. There is no appeal to larger upstream projects or to the legality of random site relabeling.

| Reviewed input | SHA-256 at inspection |
|---|---|
| [SL assumptions](M3h_linear.md) | `9B5FB8825A4505152181E5EAAFE8B5DBF4AFEC29DDE2AF21593754DABBB84653` |
| [Heterogeneous chapter](RESEARCH_heterogeneous.md) | `9C797B0F362639FE8AE731176D9896EF005ACF5989BAFD44A88F96571B7A5EEA` |
| [Author verifier](../repro/check_heterogeneous.py) | `A669CBD88684D0135C6F2B670FB6A7DAA0B194FDFF922C4D53B48636F03A8AA0` |
| [Independent verifier](../repro/check_referee_heterogeneous.py) | `27A83974C0664C7A81727421305CF858DB8C600DE165D0069B48FD052BC7C55E` |

## 1. LH1: the support function is attained before the outer minimization

All conditions below are at **fixed** site laws and real positive updates $p_i$ in a unit ball. “Positive” refers to target polarity, not elementwise signs. The controller never supplies a record-dependent update. Using its negative for a negative request exactly reflects the intended response and preserves every squared off-site norm. Projecting row $j$ onto the real line spanned by $m_j$ preserves $\operatorname{Re}(\overline m_j F_j h)$ for every update simultaneously. At $X_j=0$ take $f_j(0)=0$ in the reduced model, as permitted in the chapter; otherwise writing the raw squares as $(p_i^\top f_j)^2$ without a factor of $|e_j|^2$ at zero might look ambiguous. The restriction costs nothing even with price zero. Averaging conditional on $X_j$ preserves all linear terms. Jensen is in the right direction for *every* loss and leakage term, not just a scalarized objective. Reinstating the direction $e_j$ after this averaging is admissible on the actual record. If symmetry is imposed, the magnitudes are invariant, and this construction inherits covariance from SL1's posterior version. It does not require randomizing the law of any site.

The reduced objective vectors with downward slack form a convex closed set in $2n$ dimensions. Independently checking closedness: a converging sequence of feasible lower bounds makes each relaxed problem at the proposed limit nonempty. Midpoint comparison of two approximate minimum-norm arrays with relaxation $1/k$ and $1/l$ gives, for $l\ge k$, squared distance at most $2(a_l-a_k)+2/k+2/l$. The array space is a finite direct sum of one-space $L^2$ norms, with no common site probability space required. A sum of expected absolute differences finite at each site implies almost sure convergence of the selected subsequence there. Limits can be defined on the Borel convergence set and set to zero elsewhere. The uniform cap permits bounded convergence. Thus lower bounds are attained, even at an exposed boundary where no strictly feasible point exists.

A strict separator from a downward closed nonempty set has nonnegative components, which can be normalized to sum one; an unrestricted negative leakage price or the constraint that its sum equal one alone would not be justified. At row $j$, its weighted criterion after removing constants is
$$
 2\lambda_j x p_j^\top f -\lambda_j (p_j^\top f)^2-
 \sum_{i\ne j}\omega_i(p_i^\top f)^2.
$$
If $\lambda_j=0$ or $xp_j=0$, $f=0$ is optimal regardless of the null directions of $A_j$. Otherwise $\lambda_j>0$ forces the range property. With $(A_j+tI)f=z_j$, $t\ge0$, $t(\|f\|^2-b^2)=0$, the optimum minus the value at any competing row $g$ equals
$$
 (g-f)^\top(A_j+tI)(g-f)+t(b^2-\|g\|^2)\ \ge0.
$$
This also covers all-zero matrices. Minimal-norm pseudoinversion at $t=0$ and the monotone norm equation at $t>0$ are measurable for fixed weights, so one really can integrate the maximizing value. The argument for continuous dependence of the support uses bounded variation of the quadratic expression at a **common** candidate $f$. It does not need continuity of the pseudoinverse at changes of rank. Compactness of the updates and price simplex then gives the claimed min–max test. No reversal of these extrema has been used. In the absence of computable laws this is a variational characterization, not a universal numerical decision algorithm.

## 2. LH2: exact trace equality, including a nonscalar check

For $D<n$ every $w_i>0$ because the common gain is positive. The trace equation decreases continuously from $n$ to zero. At its unique solution $L_0>0$, each term in SL3 satisfies
$$
 \Pi_{ii}\ \ge\
 \frac{\gamma_i^2}{\|C_{\cdot i}\|^2}\ \ge\
 \frac{\gamma_i^2}{\gamma_i^2+L_0}\ \ge\
 \frac{w_i}{w_i+L_0}.
$$
If the sum of the last terms is $D$, all inequalities must be equalities. Strict increase of the last fraction in squared amplitude gives $\gamma_i^2=w_i$. Strict convexity identifies the diagonal functions with the minimum-energy predictors almost surely. The omitted components in the off-site real $L^2$ projections have squared norms adding to zero, so the off-diagonal responses are indeed **real multiples** of these functions, not arbitrary complex rotations. Equality in the first projection step gives $C=\Pi\,\mathrm{diag}(d_i/\alpha_i)$. It has rank $D$, so the $D$-row matrix of updates has exactly the row space of $C$. The stated factorization and $\rho F_j=(g_j/\sqrt{a_j})v_j^\top A^{-1}$ follow by testing each spanning column. The inverse ellipsoid constraint uses essential suprema even if no atom has the limiting amplitude. Clipping at the essential supremum for all records deals with the null-set norm bound. For a unit cap, $\kappa_i^2\le w_i/u$ and $w_i\le u$ give LH2a, with no common-law hypothesis.

I tested whether the scalar condition LH2a could accidentally be necessary. The following non-axis-aligned example instead supports the full criterion. Use $n=3,D=2$, $b=1/2$, $u=9/128$, $L=1/64$ and
$$
 w=(3/128,3/128,1/16),\quad
 \kappa=(1/2,1/4,1/4),\quad
 \alpha=(3/5,3/5,4/5).
$$
Set $a_i=w_i+L$, $c_i=(u+w_i)/(2w_i)$. Activate with probability $w_i/\kappa_i^2$, observing a binary symmetric sign of correlation $c_i\kappa_i$, otherwise erase. The intended predictor has magnitude $\kappa_i$ on activation and zero otherwise; it is the minimum-energy scalar multiple $1/c_i$ of the posterior. The first site invalidates LH2a. Nevertheless for $r=(0,-1/2,1)$,
$$
 v_i=\frac{(1,\sqrt5\,r_i)}{\sqrt{1+5r_i^2}},\qquad B=\mathrm{diag}(128/5,256/25)
$$
satisfy LH2, and the constructed leakage equals $1/64$ in each column. This example also tests LH1's support at the proposed updates: take prices proportional to $\omega_i=w_i/a_i^2$, $\lambda_i=L/(a_i^2(c_i-1))$. Inserting $\sum_i\omega_i p_i p_i^\top=AA^\top$ into the stationarity equation on site $j$ gives $1/a_j+\lambda_j-\omega_j=c_j\lambda_j$. These rows attain the support and the scalarized constraint is tight. The verifier checks these identities after removing radicals from the inner products.

If all minimum-energy predictors are saturated, Cauchy–Schwarz forces $B v_i=v_i/a_i$ at equality. Each distinct-energy group is therefore orthogonal to all others, and its projection mass is its integer dimension. The projection construction by fusing two fractional entries and rotating back works also for a pair summing to one. I found no need to assume this integer condition when only *some* sites are saturated.

## 3. LH3: a second strict-gap proof

The activations used in the manuscript are valid conditional laws. They are chosen independently of the fair target, and on every active record the optimal permitted score is the cap times the sign. Any failure to attain the unique optimal score with positive probability would violate the requested gain. Equality in the real row norm bound then forces unit update length and the stated row direction. This eliminates the possibility that a fixed row uses a hidden perpendicular component to reduce cross leakage. On erased records zeroing the row cannot hurt.

The smallest eigenvalue $t$ of the square heavy Gram matrix satisfies $0\le t\le1$. Its remaining eigenvalue deviations from one have sum $1-t$ and squared sum at least $(1-t)^2/(D-1)$. This gives the displayed first-$D$ average lower bound. It is decreasing up to $1/D$; the last site's leakage is at least $t$. The proposed square root has Gram off-diagonal $(t-1)/(D-1)$ and every squared last inner product $t/D$, so it attains the crossing value. As an independent algebraic check, eliminate $q$ from the equation for $t=t_D(q)$ and the projection test polynomial. For $D\ge2$ the exact identity is
$$
 (D-1)t\,[Dt^2+q(D-1)t-q] =D(1-Dt)^2 .
$$
Since $0<t<1/D$, the polynomial is strictly positive there. It is increasing on the nonnegative axis and its unique positive root is $L_0/W$. This proves strictness without applying the equality classification. For $D=1$ the gap is immediate from $1>\sqrt q$.

## 4. LH4: one-dimensional updates, including partial clipping

For $D=1$, positive and negative signs can be absorbed into the corresponding rows and reflected updates. Given squared scales $t_i$, the minimum-energy output at site $i$ simultaneously weakly improves the leakage tested at **every other** site because that response is a scalar multiple of the intended output. Compactness of the multiplier interval and uniqueness of the energy prove continuity of $e_i(t_i)$, even where the multiplier itself could be nonunique. For $S>0$ the map $t\mapsto St-e_i(t)$ is strictly increasing. Hence increasing to the largest feasible $t$ at that $S$ cannot increase the sum needed on the right of LH4. It is harmless if the resulting $S$ is strictly smaller: each leakage expression decreases. This argument would not follow by rotating updates in higher dimensions.

A separate exact test with partial clipping uses two sites, $b=2/5$, $u=b^2$. The second has constant posterior magnitude $b$, forcing $t_2=1$ and energy $u$. The first has posterior magnitudes $(2/5,57/70)$ with probabilities $(20/27,7/27)$. At $t_1=4/9$ its scores $(2/15,4/15)$ come from multiplying by $1/3$ and clipping the second only. The gain is exactly $u$ and the energy $u(4/9)^2$. The two leakages are therefore both $16/225$. Reducing $t_1$ strictly increases $e_1(t_1)/t_1$ and increasing it strictly increases $u t_1$, proving optimality. At the original unscaled cap the first site's energy can be strictly reduced: with $e=u(4/9)^2$ and $V=E X_1^2$, one has $4eV>(u+e)^2$ and $e(\max X_1)^2<b^2 V$. So the projection price is strictly too small. This checks a different branch from LH3's fully saturated responses.

For LH4a, the sum test in the difficult branch follows since $S_*<W+l$ implies
$$
 \frac1{\min(S_*,B+W_i)}\le
       \frac{W+l}{S_*(W_i+l)} .
$$
The minimizing $k$ cannot maximize $W_i$ there since $r_i\le1$, $B\ge l$. Removing $k$ from the trace sum leaves $l/(W_k+l)$; the pair with maximal $W$ implies $W W_k\le l^2$. Thus the remainder is at most $B/(B+W_k)$, as required. In the other branches the projection rule or the unmodified sum suffices. At $x=b$, $u=b^2$ in the two-site LH3 family one indeed has $L_*/L_0=\sqrt{(2-b)/b}$.

## 5. LH5: integer ranks and the last shared direction

I recomputed all dimension allocations. In the single-group rule, rounding the trace sum up to an integer can always be done by increasing its fractions without passing one. The group load follows by multiplying $W_j/(t_j\alpha_j')\le A+l'$ by the off-diagonal projection mass $1-\alpha_i'$ and by $t_i$. This also covers an integral total and rows with final weight one. When $U\ge1$ in LH5, $2h\le U$ gives $\lceil h\rceil\le U$ for $h\ge1$; for $0<h<1$ one needs the separate condition $U\ge1$. The heavy dimension is positive since $U<m$. The remaining group needs $D-m+\lceil h\rceil$ directions, exactly those available.

For $U<1$ one gets $ml<R/2$ and $h<2/5$. If shrinking light trace fractions cannot save a full dimension, then the sum of the reductions is below $h$. Comparing them separately on the two sides of $p_i=2/3$ puts $D-m-|G|$ in $(-2h,h)$, forcing zero. In the final shared-direction branch, $S<6hl$ and $g\le l/(Rh)$ imply $Sg/(4Rl)<3l/(2R^2)<1$. Thus the prescribed squared scale is permitted. The heavy request receives at most $Sg/t$, a shared-direction request at most $S+tq$. If $t>S$, then using $h\ge ml/(R^2+l)$ gives $tq\le (3l/2)(1+l/R^2)<51l/32<8l/5$. If $t\le S$, use $tq\le6ml^2<3Rl$. Both costs lie within $4Rl$; no extra parameter for the light group is needed.

The independent verifier constructs **actual squared Gram entries**. For a prescribed diagonal, merge two fractional coordinates into one fractional and one integral coordinate, recursively form a projection, and rotate back. The integral row has zero off-diagonal entries, so each new squared cross term is the old squared term times a squared rotation coefficient. With integer row value $e$ and fused value $p_i+p_j-e$, the squared cosine is $(p_i-e)/(p_i+p_j-2e)$. These calculations stay rational. The script computes every leakage column, not merely the proxy inequalities. Each abstract normalized weight list is also given an individually feasible sign experiment: on activation use magnitude $\min(1,b(1+R^2/W_i)/2)$ and intended score $\min(b,2W_i/(R^2+W_i))$. Choose a common gain no larger than the least active gain and adjust each activation probability. If $W_i\le1$ the score is an unclipped multiplier of a perfect active observation; otherwise the active optimum saturates. Both yield normalized energy $W_i$. This tests all construction branches without treating arbitrary real weights as observed data.

## 6. Replay and scope

I ran the author verifier and the new independent checker in isolated, assertion-enabled CPython, and the independent checker also under normal site initialization. Both files use standard-library rational and integer arithmetic. The new script imports no author code. Static AST counts were 66 and 46 assertions respectively, with no floating-point or complex literals.

```powershell
python -B -s -S -X utf8 repro/check_heterogeneous.py
python -B -s -S -X utf8 repro/check_referee_heterogeneous.py
python -B -X utf8 repro/check_referee_heterogeneous.py
```

Independent result: **PASS**, 1,188 support inequalities, a nonscalar saddle, 1,681 clipping comparisons, 310 exact star gaps, 131 squared-Gram profiles spanning seven construction cases. During preparation an initial star test selected a parameter outside the permitted positive-$q$ interval at $D=2$; its domain assertion rejected that choice. The final range retains all positive-$q$ and strict-gap assertions. None of these finite checks proves the general strong-duality or asymptotic claims. Those rely on the inequality and compactness arguments above and in the chapter.

