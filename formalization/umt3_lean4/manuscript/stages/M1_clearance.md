### Q4. A uniform read law inside the ADC boundary layer

The first-order expansion (9) does not resolve what happens when the tolerances nearly coincide with the quantization loss. Here the exact finite-alphabet optimization (12) gives the right centering even for a clearance much smaller than **any** power of the mesh. We prove both bounds. In particular, the noncommuting limits are not an artifact of assigning infinite risk to an infeasible constraint.

Use **W in the chart**, with $P$ fixed, the same known unit $u$ in every row, independent noises, and both raw ADCs as in Q1. No calibration uncertainty is included. Write $D_\Delta(r)=\mathcal D_\Delta(r)$ in (12), $D_0(r)=v e^{-r}$ here (not the zero-read risk), and
$$
d_\Delta^*=D_\Delta(R)-b.
$$
Use $a_0,c_0>0$ for the full and local **excesses over $D_\Delta(R)$**, respectively, and $h=\min(a_0,c_0)$. Denote the corresponding minimal depth by $K^{\mathrm{cen}}_\Delta(a_0,c_0)$. As always the length limit is first.

**Theorem Q4.** For $R,s>0,\ 0<c_0\le\tau_0<v-b$, there exist $\Delta_0,h_0,c,C>0$ depending only on the fixed experiment and $\tau_0$ such that for $0\le\Delta\le\Delta_0$ and $0<h\le h_0$,
$$
c\,h^{-2}\log(e/c_0)
\ \le\ K^{\mathrm{cen}}_\Delta(a_0,c_0)
\le C P\, h^{-2}\log(e/c_0). \tag{12b}
$$
The constants are uniform in the relative sizes of $h$ and $\Delta$; **not** in the number of chips. In particular substitute
$$
a_0=\varepsilon-d_\Delta^*,\qquad c_0=\tau-d_\Delta^*
$$
for the original analog target. A negative clearance is infeasible even at full read. At zero minimum clearance, for any fixed positive gap between the local target and the higher side-only limit and all sufficiently fine meshes depending on that gap, no finite depth suffices: otherwise enlarge zero clearances by arbitrarily small positive amounts in (12b). This is a statement of order, not of a sharp multiplicative constant. A numerical approximation to $d_\Delta^*$ without a controlled error smaller than the clearance does not in general suffice to decide the regime.

In the proof let $A=Q_\Delta X$, $B=Q_\Delta C$ denote **labels** and $Y=C$ the full vector of analog chips. The symbols in this chapter supersede W4's centroid notation. Write $p$ for the single-row law, $\pi_b=P(B=b)$, with $b$ also used locally as a cell index. We prove the $\Delta>0$ assertion; W handles zero.

#### Q4a. Rate stability and conditional dependence

For $r\in[R/2,R]$, the convex nonincreasing function $D_\Delta(r)$ has supporting slopes $-\lambda$ with uniform bounds
$$
0<\lambda_-\le\lambda\le\lambda_+<\infty,\qquad
D_\Delta(t)\ge D_\Delta(r)-\lambda(t-r)\quad(t\ge0). \tag{12c}
$$
Indeed time sharing with the choice included in the auxiliary proves convexity. Left and right secant slopes are ordered by the convex combination inequality, giving a supporting slope between their one-sided limits. For $R/2\le r\le R$ compare to rate zero for the upper bound $2/R$ on $\lambda$ since risks lie in $[0,1]$. Compare to $R+1$ for a positive lower bound using $D_\Delta(r)\ge b$ and $D_\Delta(R+1)\to b/e$ by Q1. Shrink $\Delta_0$ as needed. In particular at these rates every optimizing kernel in (12) spends all its rate, by the strict supporting inequality to its left.

For an arbitrary code put $\ell=I(W;B^n)/n$ and define the conditional total correlation
$$
\Gamma=\sum_i H(A_i|W,B^n)-H(A^n|W,B^n)\ge0 .
$$
The index and tape obey the Markov property in W. With $T_i=(W,B_{-i})$ the chain rule gives
$$
nR+o(n)\ge I(W;A^n)
=n\ell+\Gamma+\sum_i I(A_i;T_i|B_i). \tag{12d}
$$
The last sum divided by $n$ is an admissible rate for the random-coordinate auxiliary in (12), so the full conditional mean risk is at least $D_\Delta(R)+\lambda(\ell+\Gamma/n)-o(1)$ by (12c). If both targets hold the full observer can also simulate the local observer. Consequently
$$
\ell+\Gamma/n\le C h+o(1). \tag{12e}
$$
All small length remainders are taken at fixed mesh and tolerances. The constants in front of $h$ do not depend on the mesh.

#### Q4b. Uniform achievability by exponential clocks

Two issues with direct type bounds are the growing cardinalities in (12) and the possibility of large logarithms in rare cells. We first bound the **relevant** information density without a bound on the number of cells.

Fix an optimizer $q(t|a)$ at $r\in[R/2,R]$, discarding unused $t$. Set $p_t=P(T=t)$, $M_t(b)=P(B=b|T=t)/\pi_b$, $m(t,b)=E[X|T=t,B=b]$. For every label $a$, $P(B=b|A=a)>0$ for every $b$ because the receiver noise is nonsingular. With the decoder $m$ frozen, this kernel minimizes expected distortion plus $\lambda I(A;T|B)$ by (12c): changing the kernel and reoptimizing the decoder could only improve the new cost. Every $q(t|a)>0$. Otherwise shift a small mass at that $a$ to the zero entry from a positive one. In the rate
$$
\sum_{a,t}p(a)q(t|a)\log q(t|a)-\sum_{b,t}\pi_b p(t|b)\log p(t|b)
$$
the new zero-to-positive term has derivative $-\infty$, the other affected terms have finite derivatives since all $p(t|b)>0$, and the distortion is affine in this variation. This contradicts minimality since $\lambda>0$. Equating directional derivatives within each row now gives
$$
L(a,t)+\lambda\left(\log\frac{q(t|a)}{p_t}
  -E[\log M_t(B)|A=a]\right)=c_a,\qquad
L(a,t)=E[|X-m(t,B)|^2|A=a]. \tag{12f}
$$
The expectation in this display uses the physical conditional law at $a$, independent of which $t$ is being tried.

Let $z_b$ be the point of the closed cell nearest the origin, and $H_b=\sup_x P(B=b|X=x)$. For some fixed $K$,
$$
1\ge P(B=b|X=x)/H_b\ge e^{-K(1+|x|^2+\|z_b\|^2)} .
$$
For the upper bound on $H_b$, integrate each finite real interval using the maximum density times $\Delta$, and each overflow coordinate using one. For the lower bound integrate each finite interval and a unit segment from the inner end of each overflow interval. All those points have norm at most $\|z_b\|+\sqrt{2P}$, and the Gaussian mean has norm $|x|$. Constants in what follows may change, but not with $\Delta,r$. Put $U_a=E[|X|^2|A=a]$, $V_t=E[|X|^2|T=t]$ and $Z_t=\log E[e^{|X|^2/2}|T=t]$. By Jensen and the preceding bound,
$$
-K(1+V_t+\|z_b\|^2)\le \log M_t(b)\le K(2+\|z_b\|^2).
$$
Moreover
$$
|m(t,b)|^2\le 2\log E[e^{|X|^2/2}|t,b]\le
2Z_t+2K(1+V_t+\|z_b\|^2)
$$
by bounding the likelihood in the numerator by $H_b$ and the denominator from below. Under $p_t$, $E V_t=1$ and $E Z_t\le\log 2$; $E[\|z_B\|^2|a]\le U_a+Ps$. Average (12f) with weights $p_t$; the average of $\log(q(t|a)/p_t)$ is nonpositive. The other estimates yield $c_a\le K'(1+U_a)$. Returning to (12f), discarding $L\ge0$, gives
$$
\log(q(t|a)/p_t)\le K''(1+U_a).
$$
Thus under the optimal joint law the conditional information density
$$
I_*=\log\frac{q(T|A)}{p(T|B)}
=\log\frac{q(T|A)}{p_T}-\log M_T(B)
$$
has $E e^{\kappa |I_*|}\le C$ for fixed $\kappa>0$. For the positive part use the upper bounds, $\|z_B\|\le\|Y\|$, Jensen for the conditional second moments, Gaussian exponential moments and Hölder. For the negative part $E e^{-I_*}=1$ by summing out $t$. Its mean is $r$. The scalar argument of W4 step 1 gives
$P(\sum_{j=1}^m I_{*j}>m(r+y))\le C e^{-c m y^2}$ for iid rows and $0<y<y_0$. For larger $y$ a fixed positive tilt gives $C e^{-c' m y}$, by choosing the tilt small enough that the centered log moment generating function is below half the tilt times $y_0$.

**Exact selection at any block length.** For each possible auxiliary word $t^m$ generate one independent, public mean-one exponential $E_t$ (subscripts now index words). Choose the minimum of $E_t/q^m(t|A^m)$. Conditional on the source and side words, the winning label has law $q^m(\cdot|A^m)$ and its minimum $V$ is an independent mean-one exponential. Indeed the joint density of winner $t$ and minimum $v$ is $q^m(t|A^m)e^{-v}$ by multiplying the winner density and other survival probabilities. The other clocks, conditional on these results, equal $v q^m(j|A^m)$ plus independent mean-one exponentials, by the exponential survival ratio. In particular **the selected word has exactly the desired iid joint law** with the physical variables, averaged over the clocks (not conditional on a realized tape). Use fresh independent tables across blocks. There is no typical-type approximation.

Rank by increasing $E_j/p^m(j|B^m)$ at the decoder. Conditional on the data, winner and minimum, the expected number beating the winner is at most
$$
V\frac{q^m(t|A^m)}{p^m(t|B^m)}\sum_{j\ne t} p^m(j|B^m)
\le V\exp\!\left(\sum I_{*j}\right)
$$
because the probability that a residual exponential is below $x\ge0$ is at most $x$. In the sum in the exponent the index denotes coordinates of the winning word. Average $V$ out. For its rank $D$, conditional Markov on the event $\sum I_{*j}\le m(r+y/2)$ gives
$$
P(\log D>m(r+y))\le C\exp[-c m\min(y^2,y)]\quad(y>0).
$$
Indeed the additional term is bounded by $(1+e^{m(r+y/2)})e^{-m(r+y)}$. Integration yields $E(\log D-mr)_+\le C\sqrt m$ independently of alphabet size.

Use the independent bin labels and tuple repair of W4, with $Q=\lceil e^{m(r+z)}\rceil$. The same within-label rank bound and inverse-square tuple count give total rate $\le r+z+C/\sqrt m+o(1)$ and local wrong-word probability $\le C e^{-c m z^2}$ for small $z>0$. For the tuple concentration each fixed mesh and block length has *finite* rank support; the outer length may depend on them. The full reader's recovery error vanishes at fixed mesh and $m$, so its risk approaches $D_\Delta(r)$: the decision table is finite there, and $X$ has finite fourth moment. A wrong locally selected word need not have bounded moments uniformly over meshes. Project all **local** outputs onto a disk of radius $L=\sqrt{C_1\log(e/c_0)}$. The correct selected predictions have $E\exp(|m(T,B)|^2/2)\le2$ by Jensen, so their root-mean-square clipping error is $\le C e^{-L^2/8}$ (bound $x^2 1_{x>L}$ by $C e^{x^2/2-L^2/4}$). A wrong selection adds at most $2L\sqrt{C e^{-c m z^2}}$ in root mean square. Choose $C_1$ large and then $m$ large enough that these errors together are $\le c_0/10$, so the MSE increase is $<c_0/2$ since the ideal risk is at most one and $c_0<1$.

Take $z$ a sufficiently small fixed multiple of $h$, $r=R-2z$ and $m=\lceil C_2 h^{-2}\log(e/c_0)\rceil$. By (12c) the ideal risk increase is at most $2\lambda_+ z<h/4$. Enlarging $C_2$ meets both the local requirement and the rate cap. Read the $P$ chips of each of the $m$ rows. This proves the upper bound with one common archive and no $\log(1/\Delta)$ overhead. $\square$

#### Q4c. A small, localized degradation of a finite ADC

For the converse it is essential that a per-read change of law be cheap **even conditionally on very large source values selected adaptively**. A fixed probability of redrawing from the entire label alphabet need not have this property. We use a local reversible channel instead.

Take $d=2P$ real dimensions and a fixed cube $[-H,H]^d$, enlarged by a margin of three for the calculations. Take the mesh small enough that this enlarged cube lies inside the ordinary cells. In this section $b$ indexes cells, $y_b$ their centers when ordinary, $p_x(b)=P(B=b|X=x)$. Choose $w(y)=\min(1,(H+2-\|y\|_\infty)_+)$, where $\|\cdot\|_\infty$ is maximum coordinate magnitude. Between nearest ordinary neighbors $b,b'$ define the off-diagonal entries of a kernel $K_t$ by
$$
\pi_b K_t(b,b')=t\Delta^{d-2} w((y_b+y_{b'})/2).
$$
There are no other off-diagonal entries. Set the diagonal to complete the rows. For $0<t\le c_H\Delta^2$ the diagonal is at least $1/2$ since $\pi_b\ge c\Delta^d$ at all affected cells by the positive Gaussian density. The kernel is reversible with stationary law $\pi$; so is $L_t=(I+K_t)/2$. Constants with subscript $H$ can also depend on the fixed channel. We need two properties.

**First: a uniform quadratic cost.** For the full label vector of a row,
$$
\sup_{x\in\mathbb C}{\mathrm{KL}}(p_x K_t\|p_x)\le C_H t^2 . \tag{12g}
$$
Write $\phi_x(y)$ for the Gaussian density of $Y$ given $x$, $\phi$ for its marginal. On the enlarged cube $\phi_x/\phi$ and all its derivatives through order two are at most
$$
C_H E_x,\qquad E_x=(1+|x|^2)\exp(-|x|^2/s+C_H|x|)
$$
in magnitude by differentiating the Gaussian, using $\|u x\|=|x|$. The cell ratio $r_x(b)=p_x(b)/\pi_b$ is the $\phi$-weighted average of $\phi_x/\phi$. It equals its value at the center up to $O_H(\Delta^2 E_x)$: the constant-density first moment on a centered cell vanishes, and the marginal density is bounded below and Lipschitz here. Thus an adjacent difference is the signed first derivative times $\Delta$ up to $O_H(\Delta^2 E_x)$. The two opposite directions cancel to first order in their **weighted** sum because $w$ is Lipschitz. At every affected cell,
$$
|(p_x K_t-p_x)_b|=
t\Delta^{d-2}\left|\sum_{b'\sim b} w((y_b+y_{b'})/2)\big(r_x(b')-r_x(b)\big)\right|
\le C_H t\Delta^d E_x .
$$
Meanwhile $p_x(b)\ge c_H'\Delta^d\exp(-|x|^2/s-C_H|x|)$. Sum squared differences divided by these probabilities over $O_H(\Delta^{-d})$ cells. The remaining polynomial times $\exp(-|x|^2/s+C_H'|x|)$ is bounded uniformly. Since $\log z\le z-1$ bounds KL above by this sum, (12g) follows.

**Second: destroying predictive information at controlled scale.** Generate $B'_i$ independently given the original labels by $L_t$. Put $U_i=(W,B'_{-i})$, and let $U=(J,U_J)$. These variables are for the proof. The conditional density ratio $r_U(y)=p(Y_J=y|U)/\phi(y)$, understood as the ratio of densities, is a mixture of $\phi_x/\phi$ because target receiver noise is independent of $U$ given $X_J$. Its first two derivatives and value are bounded uniformly on the enlarged cube by the preceding bound. Denote its cell averages by $r_U(b)$. Then
$$
E\int_{[-H,H]^d}\phi(y)\|\nabla r_U(y)\|^2\,dy
\le C_H\left(\ell/t+\Delta^2\right). \tag{12h}
$$

To prove this, telescope $I(W;B^n)-I(W;{B'}^n)$ by degrading one row at a time. Each loss is $I(W,\text{other current labels}; B_i|B'_i)$ because the other labels are unconditionally independent of the pair $(B_i,B'_i)$. Degrading all other labels to their final versions can only lower this conditional information (split the chain rule after adjoining the independent channels). Thus
$$
n\ell\ \ge\ \sum_i I(U_i;B_i|B'_i)=\sum_i [ I(U_i;B_i)-I(U_i;B'_i)] .
$$
By reversibility, the new predictive ratio at $b$ is $\sum_{b'} L_t(b,b')r_{U_i}(b')$. With $F(z)=z\log z$, the loss on the right per coordinate is therefore the expected sum with weights $\pi_b$ of the Jensen gaps for $F$ in these averages. All inputs to nontrivial averages are bounded by $M_H<\infty$; the gap is at least the variance divided by $2M_H$, since $F(z)-z^2/(2M_H)$ is convex there, including at zero by continuity. The variance is half the mean squared difference of two independent draws. Keep terms with one endpoint $b$ using $L_t(b,b)\ge1/2$. On all cells touching the original cube and their immediate forward neighbors the weight $w$ for those edges is one at sufficiently small $\Delta$. We obtain
$$
\ell\ge c_H' t\, E\sum_{b\ {\mathrm{touching}}}\Delta^d
\sum_{j=1}^d
\left|\frac{r_U(b+e_j)-r_U(b)}{\Delta}\right|^2,
$$
where $b+e_j$ denotes the next cell in direction $j$. Every displayed difference quotient differs from $\partial_j r_U(y)$ anywhere in $b$ by $O_H(\Delta)$, by the same centered-cell estimate and bounded second derivatives. Squaring, summing and using the marginal density upper bound proves (12h).

The consequence for estimation is as follows. For every fixed $\zeta>0$, by taking $H$ large, $\Delta$ small and $\ell/t$ sufficiently small (in this order up to choices of fixed constants),
$$
\inf_{f} E|X_J-f(U,B_J)|^2\ge v-\zeta . \tag{12i}
$$
Indeed give the reader the stronger analog $Y_J$. Differentiation of the mixture gives the real score difference
$$
\nabla\log r_U(y)=\frac{2}{s}\,u\left(E[X_J|U,Y_J=y]-E[X_J|Y_J=y]\right),
$$
where the vector on the right is identified with its real and imaginary parts. The identity follows by differentiating the Gaussian kernel; its derivatives on compacts are uniformly bounded in the mixing variable. The difference of the two risks is the mean squared mean difference by orthogonality. Where $y$ is in the cube and $r_U(y)\ge\rho>0$, this is bounded in integral by $s^2/(4\rho)$ times the left side of (12h), because the actual density weight is $\phi r_U$. Elsewhere the probability is at most $P(Y\notin[-H,H]^d)+\rho$ by integration. Both conditional means have fourth moments bounded by $E|X|^4$ under the actual joint law, so this contribution is at most a constant times the square root of that probability. First choose $H$ and small $\rho$, then apply (12h). This proves (12i).

#### Q4d. An enhanced common observation and the adaptive converse

Take $g_0=v-b-\tau_0>0$ and $\zeta=g_0/8$. Choose constants as in (12i), and $t=C_3 h$ with $C_3$ sufficiently large for (12e) to imply (12i) at large lengths. This choice is legal for $h\le c_H\Delta^2/C_3$. In the complementary regime $h>c_H\Delta^2/C_3$, (9) gives $d_\Delta^*\le C h$. The analog W lower bound by simulation already gives (12b): the smaller absolute excess is $h+d_\Delta^*\le(1+C)h$, the local one $c_0+d_\Delta^*\le(1+C)c_0$ and is bounded away from $v-b$ for small meshes. The logarithms are comparable for small $c_0$, and bounded above and below by positive constants otherwise. Thus it remains to work in the legal regime of (12g).

For a single question $J$, independently mark each **other** row with probability $1/2$, writing $\Lambda$ for this set. Give a proof-only observer
$$
\mathcal V=(J,W,\Lambda,A_\Lambda,B_{\Lambda^c}),
\qquad G=E[X_J|\mathcal V].
$$
In particular $B_J$ is included. Compare two experiments with the same background $(X^n,W,J,\Lambda,B_{\Lambda^c})$. In the first, complete the marked rows with independent labels of laws $p_{X_i}$; in the second use $p_{X_i} K_t$. The actual tree sees neither the marks nor the extra variables. Its available data in the second experiment have just the law of $(U,B_J)$ in (12i), by averaging the independent marks. Expose a whole marked row in the KL calculation on its **first** visit only, even if the algorithm requests only one chip. At most $k$ such rows are visited. By the same conditional path factorization as W2 and (12g), the KL from the second transcript to the first, including the common background and hence $G$, is at most
$$
C_H k t^2 . \tag{12j}
$$
This is a per-question comparison. The new experiment need not be a single degraded word shared by all questions.

At base, $G$ is also the conditional mean given $\mathcal V$ and the remaining labels: marked-row receiver labels are conditionally independent of the target once their source labels and the unmarked observations are given. To see this directly, first condition on $A^n$; the tape and message use no within-cell values, and the within-cell sources and their receiver channels are independent across rows. The laws of the marked labels then depend only on $A_\Lambda$, so integration over the unknown unmarked source labels gives the assertion. Thus $E|X_J-G|^2\le D_\Delta(R)+h+o(1)$ under both laws by equality of the background.

We claim that at base $G$ is close to $m_J=E[X_J|J,W,B^n]$. The chain rule in a uniformly random ordering of source labels gives
$$
\Gamma/n=\int_0^1 E_{J,S_p}\, I(A_J;A_{S_p}|W,B^n)\,dp,
$$
where for fixed $J$ each other coordinate belongs to $S_p$ independently with probability $p$. Indeed assign iid uniform priorities; conditional on the priority of $J$ being $p$, exactly these are its predecessors. Each integrand is nondecreasing by nested coupling and the chain rule. The value at $p=1/2$ is at most $2\Gamma/n$. Also $I(X_J;A_{S_p}|W,B^n)=I(A_J;A_{S_p}|W,B^n)$ for a fixed question and subset since $A_J$ is a function of $X_J$ and the remaining within-cell law uses only its own two labels. Consequently, conditioning also on the independent $J,\Lambda$, the expected conditional KL between the enhanced and ordinary target posteriors is at most $2\Gamma/n$.

For any two target laws $P,Q$ with finite second moments,
$$
|E_P X-E_Q X|^2\le 2\,{\mathrm{TV}}(P,Q)\left(E_P|X|^2+E_Q|X|^2\right)
$$
by Cauchy–Schwarz against the absolute difference measure. Use W3's binary KL bound, Cauchy–Schwarz in the backgrounds and the unconditional fourth moment to conclude
$$
E_{\mathrm{base}}|G-m_J|^2\le C\sqrt{\Gamma/n}.
$$
For a local rule $f$ attaining the cap, $E_{\mathrm{base}}|m_J-f|^2\le c_0+o(1)$ by (12c)–(12d) and projection. Hence $E_{\mathrm{base}}|G-f|^2\le C\sqrt{c_0}+o(1)$ by (12e). This argument avoids a pointwise bound on the magnitude of a rare quantized label.

Finish as follows. Shrink $\Delta_0$ so $d_\Delta^*< g_0/8$. For $c_0$ bounded below, clip the decision and truncate the loss as in W3, losing less than $g_0/4$ in the comparison. A base risk $\le b+d_\Delta^*+c_0+o(1)$ and second risk at least $v-\zeta$ force a fixed total variation gap and hence $k t^2\ge c>0$. For small $c_0$, the event $|G-f|>a$ at fixed $a>0$ has base probability $\le C\sqrt{c_0}/a^2+o(1)$. Under the second law its probability $p$ is bounded below: for the decision clipped to radius $L$,
$$
\sqrt{v-\zeta}
\le \sqrt{D_\Delta(R)+h+o(1)}
+\|(|X_J|-L)_+\|_2+a+2L\sqrt p .
$$
Compare the clipped decision to the clipped $G$ just as in W3. Choose $L$ large and $a$ small by the fixed gap, then take $h$ small. Thus binary KL in (12j) is at least $c\log(1/c_0)-O(1)$ after taking the length limit. Combining the two ranges proves the lower bound in (12b). $\square$

#### Q4e. All six limits when feasibility is restored

Let $F^{\mathrm{cen}}_{k,\Delta}(a_0)=F_{k,\Delta}(a_0+d_\Delta^*)$; measured risk itself is **not** shifted. With operations performed left to right, the three orders with $k\uparrow\infty$ before $a_0\downarrow0$ all give $b$; the three with $a_0\downarrow0$ before $k\uparrow\infty$ all give $v$. There is no infinite entry. Thus the relative order of mesh refinement alone does not create the genuine locality gap in this experiment.

**Proof.** At fixed $a_0>0$, fixed $k$, mesh refinement gives the analog $F_{k,0}(a_0)$. The upper bound is Q2. For the lower bound use simulation with slack $a_0+d_\Delta^*$ and right continuity of the analog value at positive slack: mix in a fraction tending to zero of a code with full excess below $a_0/2$ and the same local depth, using a zero local decision on its questions if needed. This absorbs the vanishing extra slack at vanishing local cost. At fixed small mesh and positive slack the infinite-depth limit is $D_\Delta(R)$ by repetition in Q2. This settles all orders except those starting with $a_0\downarrow0$. That first limit exists by monotonicity and feasibility, and at $k\ge P$ is at most $E|X-E[X|B]|^2\to v$ by ignoring the index, using the centroid approximation to $Y$. For any fixed $\eta\in(0,v-b)$, apply (12b) with $\tau_0=v-b-\eta$. At every sufficiently small mesh **each finite $k$**, after $a_0\downarrow0$, has limiting risk at least $D_\Delta(R)+v-b-\eta\ge v-\eta$. The allowed mesh threshold does not depend on $k$. This lower bound therefore survives either order of the last two operations (the depth limit exists by monotonicity). Send $\eta\downarrow0$. $\square$
