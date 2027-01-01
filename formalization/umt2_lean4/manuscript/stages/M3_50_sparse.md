## 12. Why even a cyclic metric with two actions can be hard

This chapter is an independent derivation of the sparse **gap** results of E, not a new proof of exact contact in that restricted class. It also explains why replacing “all prices equal” by “the two prices of **each question** equal” changes the answer. The letter $D$ is reserved for the normalized budget; several other parameters below are local to this chapter.

**Theorem E′ (audited sparse boundary).** Use the cyclic group of order $2^t$, $t$ a positive integer, as alphabet. For each unordered pair have just one question, its two actions charging only their respective endpoints, at the **same** rational translation-invariant distance. An optional dominated refusal changes nothing. Require a metric with every off-diagonal distance in $(1/2-\eta(t),1/2+\eta(t))$, where $\eta(t)$ is a specified total computable rational function, $0<\eta(t)\le1/8$. At $D=1/4$:

1. Some fixed finite absolute error is uniformly achievable if and only if $\sup_t t\eta(t)<\infty$.
2. If this product is unbounded, no prescribed constant error is uniformly achievable and the strict cut at **any** fixed positive rational is c.e.-complete on this decidably presented class. The reduction can additionally promise the output rate lies in any prescribed positive neighborhood of that rational. Both sides have strict slack, which may shrink with the instance. This is a promise on the reduction, not a claim of c.e. membership for an intersection with a lower open cut.
3. The symmetry used is invariance of the posterior function, or equivariance with a choice of column permutation **per question**. The claimed price restriction is not a single finite list of allowed prices for all instances.

In the bounded case, send exactly a fraction $2\eta/(1+2\eta)$ of the positions (round up) and mix fairly on the rest. This bounds $R_J$ between zero and $2t\eta/(1+2\eta)$, whose midpoint suffices. We prove the negative side in full below.

### 12.1 A single signed score

For a symmetric rational zero-diagonal function $W$ on letters define
\[
 \Psi(F)=\max_{u,v\in F}\sum_i W(u_i,v_i),\quad
 P_W=\sup_{n,\varnothing\ne F\subseteq X^n}(\log|F|-\Psi(F))/n,\quad
 A_W=\sup_{n,F:\Psi(F)=0}(\log|F|)/n.
\]
Only nonempty families are used. Pairs may coincide, so $\Psi\ge0$ and $0\le A_W\le P_W\le\log|X|$. We will construct from a Boolean permutation test a score with
\[
 3M+A v\ \le A_W\ \le P_W\ \le 3M+A v+A e_A,\quad
 A=2^a,\quad M=A^8,\qquad e_A\longrightarrow0\ \text{effectively}. \tag{12.1}
\]
Letters $A,M$ here are parameters, not the action set and normalization of §1.

Keep the formal names, relations, datum $(c_w,b_w)_w$ and $I_w$ of §3. Add an unused generator and ignored word if necessary so there is at least one output and at least one test word. A letter contains three $M$-bit strings per name, the datum $J$ among $q=9^{|\mathcal W|}$ possibilities, and exactly $A P((I_w)_w)$ unconstrained bits, with $P$ the Boolean acceptance predicate. In $n$ positions these give columns $F_{u,r}$ of length $N=Mn$; the three identity columns are raw and the other $s$ columns are outputs, indexed by $\nu=(u,r)$. Repeat each datum on its group of $M$ bits. For two records use the XOR differences $f_{u,r}$, $x_r=f_{1,r}$ and the within-group fractions $t_{u,r,i}$ of ones. All inner products on columns are divided by $N$.

Use distinct powers $a_\nu=1,2,4,\ldots$ on output columns, $C=\sum a_\nu$. Put
\[
 D_*(t)=t-20(t-9/10)_+,\qquad
 U=\sum_\nu a_\nu\, n^{-1}\sum_i[D_*(t_{u,r,i})-D_*(t_{1,r,i})].
\]
$D_*$ is 20-Lipschitz, $D_*(1)=-1$, $D_*(t)+1\ge1-t$ and $0\le t-D_*(t)\le2[t>9/10]$. Define $V$ by summing with **new** distinct powers of two, of total weight $B$:

* $\langle f_{u,1}, f_{v,2}\rangle-\langle f_{w,1},x_2\rangle$ for $u=vw$, and $\langle f_{u,1},f_{u,3}\rangle-\langle x_1,x_3\rangle$ for every $u$;
* for each tested $w$ and each color $j$,
$\langle[b_w=j] f_{w,1},f_{w,2}-f_{w,3}\rangle-\langle[c_w=j] x_1,x_2-x_3\rangle$.

Let $Z=\sum_w\langle I_w,f_{w,1}\oplus x_1\rangle$. At sites with unequal data set the color and $Z$ terms to zero. With $G=\prod_\nu(1+a_\nu)$, $K_0=200000G$, $\xi=1/(48K_0B)$, $\tau=M^{-2}$, define the average score
\[
 \Omega=(3C+2)d(J,J')/\tau+U+Z+\xi V
\]
using normalized Hamming distance. Multiply the one-site summand by an integer clearing denominators and large enough that the multiplier times $\tau$ is at least the log letter count, giving a symmetric integer $W$ of zero diagonal. Everything is fixed before choosing $n$.

Any finite model gives a family: raw columns free, each output a permutation of **whole groups** by the corresponding name, data as in §3.5, unconstrained bits arbitrary. The terms all vanish on any pair, including $U$ because complete groups move. This proves the lower half of (12.1). For the upper half only consider $\log|F|\ge3N$ and $\Psi(F)\le n\log|\text{alphabet}|$. All record pairs then have $\Omega\le\tau$. As $U\ge-2C$ and $|V|\le2B$, the datum words have diameter at most $n\tau$. A radius-$nt$ ball on $m$ symbols has size at most $2^{n f_m(t)}$ for $0\le t\le1/2$ with $f_m(t)=h_2(t)+t\log(m-1)$: change each center symbol independently with probability $t$, uniformly among alternatives, and each word in the ball gets at least the reciprocal probability. Take $a$ with $f_q(\tau)\le1$. Fix a most common datum at cost at most $n$ log units. For uniform records on this subfamily, with raw columns $R$, output columns $Y$ and indicated acceptance $r_0$,
\[
 \log|F|\le n+H(R)+H(Y\mid R)+nA r_0 . \tag{12.2}
\]

### 12.2 Conditioning twice, for two different purposes

In a conditional cell write an output group as a vector $Y$ of signs divided by $\sqrt M$, with mean $m$ and covariance $\Sigma$. Define $\rho=\mathrm{Tr}(\Sigma^2)$; let $p$ be the chance that independent copies have mismatch fraction $t>9/10$. The squared norm of the conditional mean can be increased **in expectation** by at least $\rho$ by recording one bit: reveal a sign, bound the resulting variance of each predicted sign below by squared covariance by Cauchy–Schwarz, then average over the revealed coordinate. A one-bit increase of at least $p/48$ is also possible. Expand $Y^\top Y'$ into $\|m\|^2$, the centered product and the two centered products with $m$. If it is below $-4/5$, one of the last three is below $-1/4$. The centered product has second moment $\rho$; if $v_0=\Pr((Y-m)^\top m<-1/4)$, this gives $p\le16\rho+2v_0$. Revealing the indicated event increases squared mean by at least $v_0/16$. Choose the better option. Simultaneous revelations for all groups cannot reduce the expected increases, by conditional Jensen. The choice can depend on already known data.

**First conditioning.** Start with $R$, reveal the $p/48$ bits for all groups each round. For conditional independent draws let $T_j,Q_j$ be the expected mismatch and probability of $t>9/10$, averaged over positions and summed over outputs with weights $a_\nu$ after round $j$. Raw differences are zero, so $EU\ge T_j-2Q_j$, and $E|V|\le12B T_j$ by charging a nonzero product to an output bit difference. Thus $T_j/2\le\tau+2Q_j$. Since conditional mean squared norm is one minus twice expected mismatch,
\[
 T_{j+1}\le T_j-Q_j/96\le(1-1/384)T_j+\tau/192.
\]
After $k=384\lceil\log(C/\tau)\rceil$ rounds $T_k\le3\tau$. Each output column has average conditional modal error at most $3\tau$ (two-draw mismatch bounds modal error). By binary entropy concavity,
\[
 H(Y\mid R)\le nL_0,\quad L_0=sk+sM h_2(3\tau),\qquad
 H(R)\ge 3N-n(A+1+L_0).
\]

**Second conditioning.** Restart from the fixed-datum law, **not** from $R$ or the revealed bits. Reveal the $\rho$ bits for $K=A^4$ rounds. Hereafter averages use weights $a_\nu/(nC)$ over groups, and expectation over conditions. The squared means are bounded by one. At some pre-round condition variable $D'$ the average $\rho$ is at most $1/K$ and
\[
 H(R\mid D')\ge3N-N\delta,\quad \delta=(A+1+L_0+sK)/M.
\]
The $sK$ is **not** part of $L_0$. Conditional on each $D'$ couple three independent uniform binary columns $X$ to the true $R$, continuing to a full record. The sum of expected normalized raw edit distances, averaged over $D'$, is at most $e=\sqrt{3\delta/2}$ by sequential maximal couplings and §4.1. Fix these kernels. For any coupling of two uniform inputs conditional on the same $D'$, use independent kernel randomness on the two sides. The records always satisfy the score inequality, including for directions chosen after examining the kernels.

### 12.3 Rigidity despite the negative near-complement price

First take complementary uniform inputs. Let $S$ be the weighted expected **equal** fraction of output bits (weights sum to $C$). The $D_*$ bounds give $EU\ge S-40Ce$. With all differences one the cross terms vanish, so by at most six occurrences per summand $E|V|\le12B(S+2e)$. It follows that $S\le h_0=2(\tau+(40C+1)e)$. Two signs of the same law agree with probability at least the absolute mean, hence at least its square. The average squared mean $w_0$ is at most $h_0/C$. Now use **independent** uniform inputs. For the inner product $\Lambda$ of two group vectors the conditional second moment is $\mathrm{Tr}((\Sigma+mm^\top)^2)\le\rho+2\sqrt\rho+\|m\|^2$. Thus the average second moment is at most $q_0=1/K+2/\sqrt K+h_0/C$.

Next couple the uniform inputs with independent pairs across coordinates, each pair having sign correlation $1/3$. For $[0,1]$-valued functions $f,g$ on a fair cube,
$E f(X)g(X')\le(E f)^{3/4}(E g)^{3/4}$.
Here is the needed proof. Expand in the orthonormal products $\chi_S$ of signs. The inequality $\|f\|_4^2\le\sum_S 3^{|S|}\widehat f(S)^2$ follows by induction: write $f=u+xv$ in the last sign, average $u^4+6u^2v^2+v^4$ and use Cauchy–Schwarz for a bound $(\|u\|_4^2+3\|v\|_4^2)^2$. The self-adjoint multiplier $3^{-|S|/2}$ thus contracts $2$ to $4$, and by moving it to the test function in the inner product, $4/3$ to $2$. Apply it on both sides to obtain exactly the correlation $1/3$ bilinear form. Use Cauchy–Schwarz and $f^{4/3}\le f$.

Sample $j=a$ indices in each group with replacement, using the same indices on both sides. Given indices and condition, let $p_\alpha$ be the one-side sign pattern law. Under independent inputs the averaged collision probability is the average of $((1+\Lambda)/2)^j$, at most $2^{-j}+(j/2)\sqrt{q_0}$ by the derivative bound. Under correlated inputs the probability of opposite patterns is at most $\sum_\alpha(p_\alpha p_{-\alpha})^{3/4}\le\sum_\alpha p_\alpha^{3/2}\le(\sum_\alpha p_\alpha^2)^{1/2}$ by the cube estimate applied to conditional pattern probabilities. If the group mismatch is above $9/10$, the sampling success is at least $(9/10)^j$. By averaging and Jensen, the average probability of that exception is at most
\[
 b=(10/9)^a\sqrt{2^{-a}+(a/2)\sqrt{q_0}} .
\]

For each condition take the **best** system of signed coordinate permutations, one per output on its designated column, raw identities, minimizing the maximum expected bit error among individual columns, including the three raw identity columns; let $\beta$ be this minimum averaged over the conditions. This is a well-defined unknown, not yet assumed small. Replacing differences by these permuted input differences changes $EV$ by at most $12B\beta$ for any coupling, since signs cancel. On the last correlated coupling the resulting $EV$ is zero: factors come from different columns with independent differences of common mean. The weighted output mismatch is then at most $C/3+\theta$, since the raw $D_*$ costs at most the ordinary distance with edits, and the output nonlinear correction is at most $2Cb$. We allow slack:
\[
 \theta_0=h_0+\tau+2Ce+2Cb+4Cq_0,\qquad \theta=\theta_0+12\xi B\beta.
\]
For the conditional means of the output signs as functions on the fair cube let $w_1$ be the averaged degree-one energy. Because the two kernels are independently sampled and the remaining eigenvalues are at most $1/9$,
\[
 1/3-2\theta/C\le w_0+w_1/3+(1-w_0-w_1)/9,\qquad
 1-w_1\le13\theta/C .
\]

For one actual sign $f$ with linear projection $Z_1=\sum a_i X_i$, write $A_1=\sum a_i^2$, $e_1=1-A_1$ and $Q=Z_1^2-1$. The actual sign may use a seed. Since $f^2=1$ and the degree-two and degree-one fourth norms have the bounds just proved,
\[
 \|Q\|_2^2=E[(Z_1-f)(Z_1+f)Q]
 \le\sqrt{e_1}(\sqrt3+1)\,3\|Q\|_2 .
\]
Also $E Q^2=e_1^2+2(A_1^2-\sum a_i^4)$. As $\sum a_i^4\le\max_i a_i^2$, the best signed coordinate errs with probability $(1-\max|a_i|)/2\le22e_1$. This **linear**, not square-root, estimate gives weighted sum of column errors $\alpha\le308\theta$ for choices still allowed to repeat and cross columns.

Write $L_i$ for total weight reading bit $i$ and $T_i$ for total weight designated to its column. For each condition flip a chosen subset of one column independently with probability $1/2$. In one output group let $p_i$ be the proportion of reading rows selecting input bit $i$. Under independent uniform inputs, squared inner product after selection has expectation $\sum p_i^2$. Each changed output bit alters the squared product by at most $4/M$, so the average $\sum p_i^2$ is at most $q_0+8\alpha/C$. Under the flips the selected mismatch fraction has mean at most $1/2$ and variance at most $\sum p_i^2/4$. The chance of exceeding $9/10$ is at most $2\sum p_i^2$. Replacing the output scores by the selections costs at most $40\alpha$, then linearizing them costs at most $4Cq_0+32\alpha$. Raw terms cost at most $2Ce$ extra; estimate the cross terms using the **best permutations** instead, for which the one-column flips give zero there. Therefore every such subset $J$ satisfies
\[
 E\sum_{i\in J}(L_i-T_i)/(2N)\le\theta+72\alpha\le22177\theta.
\]
Choose the positive excess in each of three columns; their total is at most $140000N\theta$ in expectation. The descending-weight repair of §5.2 (here $N$ rows per column) moves at most the original excess times $G$ in **each** layer. Thus $\beta\le e+308\theta+140000G\theta\le K_0\theta$. Since $12\xi B K_0=1/4$, we get $\beta\le\beta_0=2K_0\theta_0$. No fixed error proportional to the small coefficient survives division by it.

### 12.4 Restoring all test directions

The recovered permutations need not preserve the $M$-bit groups. For arbitrary three masks $z_r$ of length $N$ depending on the condition, retain their ones independently with probability $1/2$ to give $y_r$, and use $X'=X\oplus y$. After replacement by the best permutations, each output group has independent mismatch bits of mean at most $1/2$ and its mismatch fraction has variance at most $1/(4M)$. The exception probability is at most $2/M$. Global **linear** distance cancels; nonlinear loss and true-record edits give $EU\ge-4C/M-80C\beta$. In the replaced cross products the two columns are thinned independently. If $V_*(z)$ denotes the value on the permuted masks,
\[
 EZ+(\xi/4)E V_*(z)\le\omega=\tau+4C/M+(80C+12\xi B)\beta_0 .
\]
Choose the maximizing masks per condition, $\kappa_*=\max_z V_*(z)\ge0$, obtaining $E\kappa_*\le\kappa=4\omega/\xi$. Separately take only the first mask all ones, obtaining $EZ\le\omega$.

With column three zero, or column two zero, the cross products give the two integer matrices of §5.4, divided by $N$. Complementing **both** columns two and three reverses the summed cross terms (composition terms use column sums and permutation invariance, color terms use differences). Thus even a one-sided bound gives the two-sided one. The row-indicator and binary-weight argument of §5.4 shows at most $4N\kappa_*$ nonzero rows in each matrix; use the weaker $8N\kappa_*$ for comparison with E. Outside these rows **all** summands vanish entrywise. Consequently each composition relation on column one misses on at most $16\kappa_*$ in fraction, and a true word evaluation differs from its named permutation on at most $32|w|\kappa_*$. A fixed point missed by $I_w$ violates a color row sum, hence contributes at most $8\kappa_*$ in fraction. In the separate first-column test a false positive is detected with probability $1/2$; replacing its two difference columns changes the corresponding expected $Z$ summand by at most $4\beta$. Its average false-positive fraction is thus at most $2(\omega+4\beta)\le4\kappa$. Each condition generates a genuine action on $[N]$. The repeated data have the same acceptance rate as before repetition. Taking the union over tested words gives
\[
 r_0\le v+D_1\kappa,\qquad D_1=\sum_{w\in\mathcal W}(12+32|w|).
\]
This proves (12.1) with $e_A=(1+L_0)/A+D_1\kappa$. For fixed test $k,L_0=O(a)$, $\delta=O(2^{-4a})$, $e,h_0,q_0=O(2^{-2a})$, $b=O(\sqrt a(10/(9\sqrt2))^a)$. Hence $e_A\to0$; dyadic upper bounds on square roots, $h_2(x)\le x(\log(1/x)+2)$ for small $x$, and strict stopping tests suffice. All coefficients and group sizes are fixed prior to the coding problem. This is a finite effective transfer, not a feasible enumeration claim.

### 12.5 Cyclic realization; constant absolute error

For any symmetric score on $m_0\ge2$ letters of absolute bound $B_0\ge1$, place its letters at $8^i$, $0\le i<m_0$, in $\mathbb Z/(8^{m_0})$. Write $2^h=m=8^{m_0}$. Set $W'$ on nonzero differences of these powers to the old value, elsewhere off-diagonal to a large positive integer $D_0\ge B_0$, and keep diagonal zero. Triple sums with repetitions are unique up to order by base eight without wrap-around. Thus each nonzero good difference has a unique ordered representation and any set without bad pairs sits in a translate of the powers or their reflection: translate one point to zero, write the others as ordered differences $(i,j)$, and compare two whose difference is good. Triple-sum uniqueness forces common first or common last index. Two sharing a first but having different last indices force every other pair to share that first, and conversely. The reflected copy has the same score by symmetry.

Consequently $A_{W'}\ge A_W$ and we can ensure $P_{W'}\le P_W+1$. Indeed in a family with $\Psi'\le n\log m$, independent uniform draws give bad-pair probabilities of average at most $(\log m+B_0)/D_0$. At site $i$ the letters of mass greater than the square root of this site's probability have no bad pair. Pick one copy per site containing them. Average omitted mass is at most $u=m\sqrt{(\log m+B_0)/D_0}$. At least half the words have at most $2nu$ omissions. Project to the old alphabet, filling omissions arbitrarily. Every fiber has size at most $2^{n f_m(2u)}$ by the ball bound and scores increase by at most $8n B_0u$ (each pair has at most $4nu$ affected sites). Choose $2u<1/2$ and $f_m(2u)+8B_0u<1$. The loss for discarding half disappears by repeating the original family independently before this argument: the log count and maximum score both multiply. This proves the claimed pressure control.

Reset $W$ to the cyclic score, absolute bound $B\ge1$. Introduce $2^J$ free tags. Between distinct extended letters charge both endpoints the price $2(J+W(x,x'))$ in raw units with $J\ge5B$ an integer; divide by $4J$ with raw budget $J$. The ratio of largest to smallest positive price is less than two, so this is a metric. Writing $x$ in the low $h$ bits and the tag in the high $J$ makes distance translation invariant on the cyclic group of order $2^{h+J}$, including all carries.

For any zero-score family append all tags. Given **any** posterior, at a site independently draw two base letters $X,X'$. For a queried pair let $t$ be the smaller extended mass. The two endpoint portions of mass $t$ each give $EW\ge2t^2 W(x,x')-(1-4t^2)B$ by separating the other events. Therefore $J+2EW-2t(J+W(x,x'))\ge(1-2t)(J-5B)\ge0$. The last term subtracted is that question's Bayes cost. Sum using independent draws of **complete words**; the score sum is nonpositive. Equation (1.2) and transitive covering give $R_J\le h-A_W$.

Conversely in any feasible family let the fiber above $u$ have tag deficit $d_u=nJ-\log|F_u|$. Uniform independent draws from two fibers, possibly the same, give by the pair constraint
\[
 \sum_i W(u_i,v_i)\le (d_u+d_v)/2+n .
\]
Indeed a coincident extended letter waives $J$, and its probability is at most the average of the two largest tag atoms. The sum of these maxima for one fiber is at most $(d_u+n)/J$ by $H(p)\le1+(1-\max p)J$ and entropy subadditivity. In the bucket $k=\lceil d_u/n\rceil$, the number of base words is at most $2^{n(P_W+k+1)}$, each carrying at most $2^{n(J-k+1)}$ tags. The $J+1$ buckets cost no rate. Thus $R_J\ge h-P_W-2$. This deduction uses a necessary pair test, not its false converse for arbitrary families.

Combining with (12.1) and the cyclic step, with $H=h-3M$,
\[
 H-Av-A e_A-3\le R_J\le H-Av . \tag{12.3}
\]
Given a fixed error $e_0$ choose $a$ so $e_A+(e_0+3)/A<\lambda/2$ using S. The threshold $H-A+A\lambda/2$ separates both outputs by more than $e_0$. If $t\eta(t)$ is unbounded, search for $t$ with $J=t-h\ge5B$ and $2J\eta(t)>B$ after everything else. Such a $t$ exists and all positive normalized prices obey the prescribed interval. This proves the first assertion, including the unbounded direction.

### 12.6 Fixed thresholds: a proportionate loss bound

Fixed threshold requires controlling a **relative** error when only a small proportion of sites is constrained. Keep the cyclic $W,h,B$ above, enlarging $B$ to an integer. Choose
\[
 D_0=1024(B+1)^2,\quad L\ge2^{16}(h+2)(D_0+h+1),\quad
 \delta=(h+2)/L,
\]
with $16\mid L$. For rational $L^{-2}\le p\le1$, integer $J\ge5D_0$ and $U\ge4(J+1)L^4$, use the cyclic group of order $2^t$, $t=L+h+U$. Write its digits as $(z,x,y)$ of bit lengths $L,h,U$ from low to high. On distinct letters set $S=W(x,x')$ if $z=z'$ and $S=D_0$ otherwise. Both endpoints cost $2(J+S)$, divided by $4(J+(1-p)D_0)$, raw budget $J+(1-p)D_0$. Translation preserves equality of the low digits and when equal produces the same carry into $x$. This is a metric by the previous ratio bound; deviations from $1/2$ are at most $D_0/J$. We claim
\[
 p(L+h-P_W-4)\le R_J\le p(L+h-A_W). \tag{12.4}
\]
For the upper bound use a proportion $p$ of coordinates with fixed $z$, a zero-score base family and all $y$ free; repeat to clear the denominator. They cost at most $J$ on average by §12.5. On the rest all inputs are free with cost at most $J+D_0$. Apply (1.2) and translations.

For the converse first note a sharp entropy bound for a law $P$ on $2^L$ symbols. Write $q=\sum P_i^2$, $m=\max P_i$, $s=[m>3/4]$, $\theta=2^{-L/8}$. When $s=1$ let $b=1-m$, otherwise let $b$ be mass in atoms above $\theta$. Then
\[
 L-H(P)\ge Lq+(L/16)b-L^{-4},\quad
 |s-q|\le2b+\theta,\quad P\cdot P'\le s+b+\theta \tag{12.5}
\]
for every other law $P'$. In the first case $q\le(1-b)^2+b^2$ and $H\le h_2(b)+Lb$, giving $L-H-Lq\ge Lb/2-h_2(b)$. In the second, $q\le3b/4+\theta$ and $H\le h_2(b)+L(1-7b/8)$ by the number of heavy atoms. Use $h_2(b)-(L/16)b\le\log(1+2^{-L/16})\le2\cdot2^{-L/16}$ by Gibbs, and $(L+2)2^{-L/16}\le L^{-4}$ at 2048 and thereafter by steps of 16. The two additional bounds follow by separating the largest atom or the heavy set.

Take any feasible family, even any family satisfying just its equal-pair tests. Over each base word $u$ use its $(z,y)$ fiber with deficit $d_u=L+U-\log|F_u|/n$. Fibers of deficit above $p(L+h)$ together cost at most $2^{n(t-p(L+h))}$ words. On remaining large fibers apply (12.5) to each low-digit marginal $P_i^u$ of the uniform law. Write bars and $\ell^1$ norms for averages over the $n$ coordinates. Put $c_i^{uv}=P_i^u\cdot P_i^v$, $w_i=W(u_i,v_i)$. Then
\[
 \bar q^u+\bar b^u/16\le(d_u+L^{-4})/L\le p(1+\delta),\qquad
 \overline{(D_0-w)c^{uv}}\ge pD_0-p/L . \tag{12.6}
\]
The first follows by entropy subadditivity. For the second, draw independently from the two fibers. Unless the entire letters coincide, half the raw distance is $J+D_0-(D_0-w_i)[z_i=z'_i]$. The omitted $J$ on coincident letters costs on average at most $J(1+d_u)/U\le p/L$ by the high-digit atom bound and $d_u\le2L$. This also works with $u=v$.

In that diagonal case $w=0$, so $\bar q^u\ge p(1-1/(D_0 L))$. Hence $\bar b^u\le32p\delta$, $d_u\ge p(L-2)$. For two arbitrary large fibers,
\[
 p(1-B/D_0-\delta)\le\bar c^{uv}\le p(1+\delta)
\]
by (12.6) and $2c^{uv}\le q^u+q^v$. Using $\theta\le p\delta$ gives $\|s^u-q^u\|_1\le65p\delta$ and $|\bar s^u-p|\le66p\delta$. Moreover
\[
 \|s^u-c^{uv}\|_1\le\bar s^u-\bar c^{uv}+2(\bar b^u+\theta)
       \le p(B/D_0+133\delta).
\]
Choose a **single** large fiber $o$ (if absent there is nothing to prove). For every $u,v$ insert $c^{ou},s^u$ to obtain $\|s^o-c^{uv}\|_1\le3p(B/D_0+133\delta)$. Thus on the same subset $S=\{i:s_i^o=1\}$ for every pair,
\[
 n^{-1}\sum_{i\in S} w_i
 \le p(D_0\delta+1/L+3B^2/D_0+399B\delta)\le p .
\]
Here (12.6) bounds $\overline{wc^{uv}}$ and the last inequality is immediate from $L,D_0$. The projected base family has at most $2^{|S|P_W+np}$ words. Outside $S$ use the full base alphabet. Using the fiber deficit bound, large fibers together have log count divided by $n$ at most
\[
 t-p(L-2)-(|S|/n)(h-P_W)+p
 \le t-p(L+h-P_W-4)
\]
since $0\le P_W\le h$ and $66h\delta\le1$. Adding the small fibers costs at most a factor two, disappearing in the limit. This proves (12.4).

Given the fixed threshold $r>0$, choose $A$ with $e_A+7/A<\lambda/4$. After cyclic embedding,
$3M+Av\le A_W\le P_W\le3M+Av+Ae_A+1$. Set
\[
 F=L+h-3M-A+A\lambda/2,\qquad p=r/F.
\]
Increasing $L$ gives $F>0$, $L^{-2}\le p\le1$ and $p(2A+Ae_A+6)$ as small as prescribed. Search for $t$ with $J=\lfloor(t-h-L)/(8L^4)\rfloor-1\ge5D_0$ and $J\eta(t)>D_0$, setting $U=t-h-L$. Unboundedness guarantees termination. Now (12.4) places the halting output at most $r-pA\lambda/2$, and the nonhalting output above $r+pA\lambda/4$; both are in the prescribed neighborhood. The c.e. upper bound was §7. This proves Theorem E′. $\square$

This also rules out every prescribed **computably vanishing** absolute tolerance as a function of the size exponent $t$ on that restricted neighborhood: impose additionally that the tolerance at the final $t$ be below $pA\lambda/8$. It does not give a uniform constant margin around every fixed $r$.
