### I6e. A rational positive certificate for recorded inputs

Floating evaluation of a valid error formula need not itself be an upper bound. For example, a product difference below unit roundoff can be lost and still matter after division by a small singular value. Here is a finite **verification** method for (36)–(37), used after a floating proposal. It works on small to moderate graphs. It is not part of the near-linear work count.

**Inputs and claim.** Regard every real and imaginary part of each **recorded** $\widehat L$ and of a proposed $\widehat P$ as an exact finite binary64 number. Take an exact nonnegative binary64 budget $\delta$, chosen so that the stacked distance to the true compatible population list is at most $\delta$. This includes input conversion, moment estimation, model and centering error; the verifier cannot check that premise. The method can verify the strict singular thresholds and sufficient connectivity in I6 exactly. When it returns error bars, they bound the errors of the recorded candidates as matrices in exact arithmetic, up to one global exchange. The budget and suggested threshold interfaces reject complex and non-scalar inputs, rationals outside the scalar contract and integers not exactly representable, rather than silently rounding a budget down. A converted candidate is assessed as its materialized complex128 matrix. No claim about rounding of a later FFT or matrix-vector product is included.

**Counting small singular values without a rounded SVD.** Use the integer real basis
$$
E_{11}-E_{22},\quad E_{12},\quad E_{21}
$$
and their multiples by $\mathrm{i}$ at each vertex. Its coordinate metric is the diagonal $J$ repeating $(2,1,1,2,1,1)$. Multiply all measured blocks by a common power of two $D$ clearing every denominator. Build the integer real matrix $B$ of (35) on those blocks in this input basis, splitting output entries into real and imaginary parts. Equivalently sum the integer outer products of its rows to obtain $A=B^\top B$. For any rational $t\ge0$, the count of measured singular values at most $t$ equals the number of nonpositive squares in a real diagonalization by congruence of
$$
A-D^2 t^2 J . \tag{37a}
$$
Indeed scale coordinates by $J^{-1/2}$ on both sides of this form. The transformed matrix is the Gram matrix of the orthonormal-coordinate operator times $D^2$, minus $D^2t^2 I$. In its singular basis the diagonal entries are $D^2(\hat\sigma_j^2-t^2)$. The number of positive squares is unchanged by invertible congruence: it is the maximum dimension of a subspace on which the form is positive definite, since any larger subspace intersects the nonpositive coordinate subspace. The same reasoning applies to negative squares; the remaining count is the nullity. This proves (37a), including exact ties.

Clear the denominator in (37a) by positive scaling. If a diagonal pivot $a\ne0$ is available, reorder, record its sign, and replace the remaining block $C$ by
$$
{\mathrm{sign}}(a)(aC-vv^\top)
$$
for the incident column $v$. Completing the square $a x^2+2x v^\top y+y^\top C y=a(x+v^\top y/a)^2+y^\top(C-vv^\top/a)y$ proves this step: the replacement is the Schur complement times $|a|$. A common positive integer divisor can be canceled. If all diagonals vanish but entry $ij$ is nonzero, replace basis vector $i$ by the sum of basis vectors $i$ and $j$, making its diagonal twice that entry. An all-zero remainder supplies only zeros. Each pivot reduces the order; these operations are integer exact and require no choice of a numerical rank tolerance.

Compare block **squared** norms exactly to $\delta^2$ and test the spanning tree. Determine bipartiteness of the entire permitted pattern separately. At $t=2\delta$ require the count in (37a) to be at most two and at least one (at least two for a bipartite list). Rejecting a list by this check is not in general a negative identifiability result. As in I6, count one permits $d=1$, count two with a bipartite list permits $d=2$; otherwise this error-bar method abstains even though the identification gate can pass. For a bound, verify a proposed binary64 $\gamma>2\delta$ by requiring the count at $\gamma$ to be at most $d$. This proves $\hat\sigma_{d+1}>\gamma$. A floating SVD is useful only to **propose** $\gamma$ or to decline an ill-resolved case. A wrong proposal cannot pass the exact inequality.

**Error arithmetic.** Form $R_f,m_f$ of I6 exactly. If $r$ is the integer vector of the coefficients of $R$ with common denominator $E$, then
$$
\|\mathcal A_{\widehat L}(R)\|^2=\frac{r^\top A r}{D^2 E^2},
\qquad \|R\|^2=\frac{r^\top J r}{E^2}.
$$
Use the smaller denominator $\gamma-2\delta$ in $q$. For a single traceless $R_f$ put $a_f=\operatorname{tr}(R_f^2)/2$ and $s_f=\|R_f\|_F^2$. Then $R_f^2=a_f I$, $\det R_f=-a_f$ by direct multiplication, and
$$
\|R_f\|_2^2=(s_f+\sqrt{s_f^2-4|a_f|^2})/2
$$
by the quadratic for the two singular squares. All radicands before the first square roots are rational. For $v=p/q\ge0$, compute
$u=\lfloor\sqrt{\lfloor 2^{2k}p/q\rfloor}\rfloor$ by integer square root. The endpoints $u2^{-k},(u+1)2^{-k}$ enclose $\sqrt v$ by squaring, with coincident endpoints allowed for an exact root. Increasing $k$ makes the relative width arbitrarily small for positive $v$. Propagate upper endpoints in the nonnegative sums and products defining $q,e$, using the **minimum** of the upper bounds for the root charges. When that upper $e<1$, use the lower endpoint of $\sqrt{1-e}$ in the denominator, requiring positivity. These choices enlarge (37) and its nonideal extension by monotonicity. Convert each final nonnegative rational upper bound to binary64, increasing to the next representable number if needed and verifying the inequality by exact comparison after conversion. Reject overflow or an inconclusive comparison. This proves the claimed one-sided certificate. $\square$

**Stress case.** Set $x=2^{-24}$, $h=2^{-33}$, $y=1-x^2$, $G=\operatorname{diag}(1,y)$ and $J_0=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. Use $C_{00}=C_{11}=G,\ C_{01}=G/2+hJ_0$. After whitening, the cross matrix is $I/2+hJ_0/\sqrt y$, with distinct eigenvalues of modulus below one, so this is realizable by two independent Gaussian source pairs. The true first projector is $(I+G^{1/2}J_0 G^{-1/2})/2$. At both vertices propose $(I+R)/2$ for
$R=\left(\begin{smallmatrix}x&1\\y&-x\end{smallmatrix}\right)$.
Then $R^2=I$, but the two nonzero entries of the cross residual have magnitudes $2xh$. Direct floating products can erase both, producing a zero bar despite about $2.98\cdot10^{-8}$ projector error. The postcheck retains this residual. The tests also cover subnormal outward conversion, equality at the threshold, an exactly ambiguous list, a budget-sized bridge, and an ill-conditioned proposed threshold. The method uses unbounded integer arithmetic, not a blanket statement that IEEE arithmetic is interval safe.
