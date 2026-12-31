### S9. Bit-specified IQ-to-state computation, including carrier and coefficient evaluation

S4 gave perturbation budgets and a long synthetic replay. Here we remove the ideal-coefficient and unbounded-work assumptions for **one** implementation. It is an integer reference algorithm, not an instruction-throughput claim. Dynamic state can consist of BF16 words alone for the rows; the additional carrier clock and scratch are integers. We also give a lower example for an uncompensated single-word store.

#### Contract and result

Use eight layers of S1, zero initial state, positive clock step and time scales, any angular carrier, and positive input reference. All scalar parameters and IQ components supplied to this algorithm are finite binary64 numbers interpreted as exact dyadics, including subnormals. The comparison is to (15) at **those same** values in real arithmetic. Use $q=(3,4i)^\top/5$, $\lambda=1/8$ and weights $3/4$ at scale $j$, $1/4$ at the next cyclic scale (add if coincident). The same input normalization is used in every branch, sample times are $nh$ starting at $n=1$, and $N\le10^7$. The scope includes arbitrary gain, clock and carrier parameters within this representation; it does not presume a bound on $\omega h$ or on $T/h$ beyond that.

**Theorem S9.** With the algorithm below the maximum complex row error over ticks, layers and branches, after remodulation, is less than

* **0.00509** using one BF16 and one signed 32-bit residual per real component;
* **0.00527** using four BF16 words per real component, the last three for a residual.

These bounds include clipping, interlayer arithmetic, trigonometric and exponential approximation, row rounding and residual transport. They are worst-case bounds, not simulated maxima. They do **not** describe an all-BF16 arithmetic pipeline. The integer products and divisions use more work precision than BF16. For fixed bank sizes and the stated format limits the cost is $O(N)$ and the dynamic memory per layer is $O(1)$ in duration, with emitted outputs excluded. One may add the appropriate error once per run to any S2–S3 comparison with the corresponding initial conditions.

#### Tighter reference bounds

In fact $R_*=5/13$ is an invariant radius from zero, sharp for the unbounded-duration ideal family. In the rotating frame, at radius $R_*$ the derivative of the squared norm times $T/2$ is at most
$$
-R_*^2+\eta(y-y^2)\le -R_*^2+(5/8)(R_*-R_*^2)=0,
\qquad y=|Sk|\le R_*<1/2 .
$$
For a row outside the ball, compare it with its radial projection using the same drive. The outward radial derivative is no greater than at the projection minus the distance to the ball divided by $T$, since $M\succeq I$. Integrating the positive part of the distance proves invariance and the bound $R_*+a(\|S\|-R_*)_+$ for the next ideal step. Alternatively the latter bound follows from (16) applied to the projection. A constant unit input in the rotating frame in layer zero approaches $(5/13) v k^*$, so the ideal radius is sharp in the infinite-time limit, not necessarily attained in the finite test horizon. The derivation of (16) against such a reference now works with
$$
L_*=19/16+(7/8)R_*=317/208,\qquad \chi_*=L_*/8 .
\tag{21g}
$$

#### Numerical primitives with integer specifications

Use grid denominators $C=2^{64}$ for coefficient and input components, $H=2^{96}$ for scalar recurrences and $D=2^{39}$ for pre-cast row components. Here $H$ is an integer, not the drive of (14). Intermediate rational operations are exact unless a rounding site is specified. Truncation toward zero of a real or complex scalar on a grid is componentwise.

1. **Radial clipping.** To evaluate $\Pi((a+ib)/r)$ take common integer units for the real components and reference. For each numerator $u=a,b$ return the sign times
$$
C^{-1}\left\lfloor \sqrt{\left\lfloor C^2 u^2/\max(r^2,a^2+b^2)\right\rfloor}\right\rfloor .
$$
This is exact truncation towards zero, since an integer square compares identically with a real number or its floor. The result is in the unit disk with error $<2/C$. Setting the reference to zero in this formula for a nonzero pair gives unit-vector normalization with the same error.
2. **Carrier clock.** Accumulate the exact integer step $2^{2304}\omega h$ modulo S4's integer turn. Center the residue and divide by $2^{2304}$. At tick $n$ its angle differs modulo true turns from $n\omega h$ by less than $2^{-216}$: fewer than $2^{2073}$ turns suffice over the whole horizon, using S4's error below $2^{-2289}$ per turn. Truncate the centered angle on the $H$ grid. Evaluate the degree-60 Taylor polynomial for the complex exponential at this imaginary argument by descending Horner steps $u\gets1+i\theta u/j$ from $u=1$, $j=60,\dots,1$. Round each step by componentwise floor on the $H$ grid, then floor on the $C$ grid. The angle magnitude is below four. The Taylor remainder is at most $4^{61}/61!<1/H$ by integrating the unit-modulus derivative along the imaginary segment. Rounding errors accumulate to at most $(2/H)\sum_{j\ge0}4^j/j!<162/H$, since $e<3$ by its series. Thus the complex output $p_n$ approximates $e^{in\omega h}$ within $8/C$, including angle truncation and final rounding.
3. **Real decay.** For $x\ge64$ return zero ($e^{-x}<1/C$). Otherwise put $y=\lfloor Hx/64\rfloor/H$. From $u=1$ use $u\gets1-yu/j$ for $j=32,\ldots,1$, rounding the product divided by $j$ **down** on the $H$ grid before subtraction. Every iterate is in $[0,1]$. The error against $e^{-x/64}$ is at most $34/H$ by $1/33!<1/H$, argument truncation, and at most $32/H$ from rounding since the multipliers have magnitude at most one. Square six times, flooring each result on that grid. On $[0,1]$ a square has Lipschitz constant two, so the error grows to at most $(64\cdot34+63)/H$. Final flooring on the $C$ grid gives total error below $2/C$. Both real decay values stay in $[0,1]$.

The trigonometric and real decay estimates use only the specified integer operations, not accuracy claims for a library implementation. The elementary factorial comparisons above also follow by integer multiplication.

#### Row algorithm and proof

Work independently at each carrier in the frame demodulated by $e^{-in\omega h}$. In this frame the ideal update (15) uses $Z=1$, as all gates depend only on magnitude. Form $z$ by primitive 1, multiply by $\bar p_n$, then use primitive 1 with reference one again. The result $u$ has norm at most one and differs from the ideal demodulated normalized input by at most $12/C$: compare the product using $|z|\le1$ and project by nonexpansion. Produce $\hat v$ in each layer using this $u$ and the **leading stored** lower-layer BF16 rows, truncating the complete weighted sum toward zero on the $C$ grid. Use $u$ itself at layer zero. The lower-layer row norms will be below one so their projections are inactive. Thus $|\hat v|\le1$, and for maximal leading-row error $E_{\ell-1}$ in the demodulated frame,
$$
|\hat v-v|\le 14/C+\lambda E_{\ell-1}.
\tag{21h}
$$

At this $\hat v$, evaluate the magnitude square, $\eta$ and the decay arguments exactly. Use primitive 3 for $\hat a,\hat b$ and primitive 1 for $\hat k$ applied to $(1,|\hat v|^2/4)$ with zero reference. Set $\hat d=\eta(1-\hat b)/(1+\eta)$ exactly. The operator error at fixed drive is at most $6/C$: combining the two decays on the exact orthogonal projectors costs at most $2/C$, and replacing $kk^*$ by $\hat k\hat k^*$ costs at most $4/C$ by $\|\hat k\|\le1$. The write error of $\hat d\hat v\hat k^*$ is at most $4/C$ by the same bounds.

Let $S$ be the leading row, $R$ the retained residual, both initially zero. Form the row
$$
Y^+=\operatorname{round}_D
\big(S^-[\hat a I+(\hat b-\hat a)\hat k\hat k^*]
       +\hat d\,\hat v\,\hat k^*+R^-\big)
\tag{21i}
$$
using nearest, ties even per component after the whole expression. Set $S^+=Q(Y^+)$ by nearest/even BF16. The first format saves $R^+=Y^+-S^+$ exactly in units of $1/D$. The second saves three more BF16 words per component by successively rounding the residual and subtracting the rounded word exactly, using their sum as $R^+$. Discard the final remainder. There is no other persistent copy of $Y$.

Here is the range and error proof, with $B=2/5$, $u_B=2^{-8}$, $\delta=u_B B=1/640$. Assume up to the preceding step that $\|Y\|\le B$. Nonzero components of this row or of each successive remainder on the $D$ grid have magnitude at least $1/D$ and are far above BF16 subnormal values. Rounding to BF16 preserves the grid: where its spacing is finer a grid value is exact, and where coarser the spacing is an integer multiple. Thus each rounding reduces residual norm by a factor at most $u_B$. Leading row norm is at most $B+\delta<1$. The first residual has scaled magnitude at most $D\delta<2^{31}$ per component, and the last lost row has norm bounded by $l=0$ or $l=2^{-36}$, respectively. For the second claim, a component of magnitude strictly below $2^{-j}$ on this grid has BF16 rounding error at most $2^{-j-9}$ by the half-spacing below that power of two. At equality the power itself is represented. Starting below $1/2$, the successive component remainders are therefore at most $2^{-10},2^{-19},2^{-28},2^{-37}$. A row has four real components, giving the claimed lost-row norm. The total work perturbation when comparing (21i) to a transported **exact** residual from the preceding step, at fixed $\hat v$, is at most
$$
\xi=10/C+1/D+l .
$$
Indeed the operator and write have the two bounds above, row-grid rounding contributes $\sqrt4/(2D)$, and replacing the exact residual by the retained one costs at most $l$.

As in S4, replacing the previous leading state by the pre-cast row in the ideal linear term therefore costs at most
$(13/8)\delta(1-a)+\xi$
including all these errors. The exact radius estimate gives inductively
$$
\|Y_n\|\le R_*+(13/8)\delta+n\xi <0.389<B .
$$
This closes the induction in tick and layer order, including the claimed inactivation of lower projections. For the discrepancy, apply (16) with $L_*$ to $Y^-$ and the ideal history, use (21h), sum the geometric terms, and add the final leading cast. Thus
$$
E_\ell\le \chi_* E_{\ell-1}
         +(21/8)\delta+N\xi+14L_*/C .
$$
Output the leading stored row multiplied by $p_n$ as an exact pair of dyadic components. Iterating with $E_{-1}=0$ gives the stated bounds by substitution in
$$
\left((21/8)\delta+N\xi+14L_*/C\right)
 \frac{1-\chi_*^8}{1-\chi_*}+8/C .
\tag{21j}
$$
The last term pays for the computed rotation of a leading row of norm below one. Hermitian and Vernier readouts can use the demodulated factors directly, e.g. $\bar u S^-q$ for the delayed readout and $\overline{S_jq}\,S_kq$ for a scale pair. With exact rational evaluation, their errors are bounded by $12/C+E_\ell$ and $2E_\ell$, respectively, by expanding differences with both factors of norm at most one. Additional conversion of outputs is separate.

All input dyadics have bounded numerator and denominator bits; even a product reduced modulo the integer turn is computed on bounded-length integers. The recurrences have fixed iteration counts. The denominator of every exact work expression is bounded in terms of the fixed grids, the input formats and the fixed rational couplings: each data-dependent quantity is re-rounded before use in the next cell or tick. Integer square roots can use bisection between zero and the next power of two beyond the operand. Thus the integer operation widths and temporary storage are bounded independently of duration; no unbounded past product is retained. This proves the complexity statement. $\square$

#### A single-word rounding floor, not just an upper estimate

In layer zero take the constant input $x_n=r=1$, hence $v=+1$, zero carrier and $h/T=1/8192$. Even with exact coefficients and all work exact before each nearest/even BF16 store, the naive row from zero stays real in $[0,1/32]\times[0,1/128]$. Indeed $k=(4,1)^\top/\sqrt{17}$ and the raw update is $a S+(d-(a-b)Sk)k^*$. The coefficient in parentheses is nonnegative: $d=(5/13)(1-b)$, $a-b\le1-b$ and $Sk\le\sqrt{17}/128<5/13$. Also $d\le 5/(8\cdot8192)$, so the maximal additions to the coordinates are strictly below $1/8192$ and $1/32768$, respectively. These are the upward half-spacings at the two BF16 endpoints. Rounding therefore stays in the same rectangle by induction. Unit-ball projection before storage makes no difference.

At tick $8192$ the ideal norm is $(5/13)(1-e^{-13/8})>4/13$, since summing the first seven Taylor terms of $e^{13/8}$ gives more than five. Thus the error is at least $4/13-\sqrt{17}/128>0.275$ there and at every later tick. This rules out small drift for **this rounding scheme**, not all methods with a particular word budget.
