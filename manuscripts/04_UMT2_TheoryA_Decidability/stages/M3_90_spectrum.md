## 16. Simultaneous extraction and the degree spectrum

We complete Theorem V. The main danger is a loss of order $\sqrt s$ from small biases of the raw marginals, or an additive constant from occasional mask switches. We charge switches against **defects**, not against the entire word length.

### 16.1 Bookkeeping for the read slots

Apply Lemma D to every center row $(\ell,i)$ and put $E_*=\sum_{\ell i}u_{\ell i}$. Assign that row to its chosen read slot with its chosen symbol permutation. Let $P=\sum(L_{ri}-T_r)_+$ be the load excess of §5.2, using the unscaled weights $w_\ell$ and three raw columns. Repair as there, moving at most $lG P$ rows, and retain the symbol permutations. This gives positional permutations for every base and marker. Write $P_{u,r}$ for the base permutations, with the raw identity as in §5.4. Use the repaired maps in the flag analysis only.

The main sum on the left in (14.6) before the term with coefficient $\eta$ is at least
\[
 \begin{cases}
 c E_*-2\tau P &\text{on the all-Latin request},\\
 \sum_{ri}(T_r-L_{ri})z_{ri}-2\tau P-q S_a E_* &\text{on any request}.
 \end{cases} \tag{16.1}
\]
Indeed subtract the complement of the **read** bit in each row and apply Lemma D. What remains sums exactly to the load discrepancy applied to $\tilde z$; the $\ell^1$ norm of the load discrepancy is $2P$. This uses the original loads. The **unweighted** expected number of positions where a repaired reading may not describe the actual center lists by the intended symbol permutations, or uses exceptional slots, or which were discarded, is at most
\[
 U_*=q E_*+lG P+W_* .
\]
This follows by part 2 of Lemma D, counting every changed row as a possible failure, and counting discarded positions for the raw bases themselves. At other positions the observed signal lists have at most one error each. Thus all observed fields are near prototypes and their flags are the actual effective bits at the repaired reading slots, also for markers.

Call a position **defective** if at least one marker and its base do not read the same raw slot, or if, on matching slots, the resulting symbol permutations do not have one common datum fitting every pair on at least $q-2$ of the $q$ symbols (separate intercepts). Write $m_*$ for their count. For the others fix that datum $j_i$, unique by §3.1; on defective positions put any datum. Define
\[
 D_*=\sum_{i\ {\rm not\ defective}}\sum_b E|\theta_{ib}(X)-P_b(I(j_i))|.
\]
In particular $D_*$ is not conditioned on any chosen masks. Define $C(z)$ to be the **sum** of weighted cross terms of §5.4 with the repaired bases and these data. Put $F(z_1)$ equal to the sum of the fixed-point squares on nondefective positions only. Let $Z_*$ be the sum of the numbers of nonzero rows of the two integer matrices $H_2,H_3$ with $C(z)=z_1^\top H_2 z_2+z_1^\top H_3 z_3$. On each row of each matrix the sum of absolute entries is at most $2K$ (each summand has at most two unit contributions before applying its coefficient). Thus
\[
 |E C(\tilde z)-C(z)|\le 4K\tau Z_*.
 \tag{16.2}
\]
Here the probability that either endpoint of a given product switches is at most $2\tau$. There is **no** such estimate of order $\tau Z_*$ if one first bounds each uncombined term separately by its absolute value.

### 16.2 What the marker probes can and cannot hide

Put $J=9^{|\mathcal W|}$ as before and $a=2(l+3)$, an upper bound on the number of relevant field readings at a position, including markers and raw bases. Write $S=E\sum_i\psi_i$ for the probe contribution. We justify the following three inequalities:
\[
\begin{array}{ll}
 S\ \ge\ C(z)+E F(\tilde z_1)-4K\tau Z_*-4K(U_*+m_*) &\text{always},\\[2pt]
 S\ \ge\ -4K\tau Z_*-4K(U_*+a\tau m_*) &\text{one requested column},\\[2pt]
 S\ \ge\ (m_*+D_*)/2-4K\tau Z_*
                -8K(U_*+a\tau m_*+a W_*) &\text{all Latin}.
\end{array}
 \tag{16.3}
\]
“One requested column” means all other columns are pure, with arbitrary bits in that one.

At a nondefective position outside the failures counted by $U_*$, a base with flag one has all symbols at its center before a possible one-role error. Its paired marker has at most one error too. Thus a true fitting map agrees on at least $q-4$ observed roles. Any map passing the $q-2$ check must have the same slope, since $q-6>q/2+1$. The price therefore either uses that datum or gives $K$, which is no smaller than its polynomial. If all bases are pure then cross terms and squares are zero; the score penalty may go undetected there. This proves domination of the cross terms and squares, plus the mismatch penalty whenever any base has flag one. Failures counted by $U_*$ can cost at most $2K$ each in comparing the actual price with these bounded terms. On defective positions we may always lose at most $2K$ relative to the cross terms. This proves the first inequality using (16.2).

If just one column is requested, the cross terms vanish pointwise on the request by the designations, and on the effective mask except where relevant slots switch. At a defective but otherwise correctly read site, with no relevant switch, even a **different** datum therefore gives nonnegative price. This costs at most $2Ka\tau m_*$ in expectation compared with the effective cross terms. The second inequality follows.

On all-Latin requests the cross terms again vanish pointwise on the request. The same nonnegativity holds irrespective of datum when all relevant slots stay Latin. On nondefective sites we can count at least $(1-2\tau)D_*$ for the mismatches, up to the failures in $U_*$: it suffices that even the first raw slot stays Latin, and the probability of its switch **given an entire role** is at most $2\tau$. This applies to each summand of the role average even though the bit $\theta_{ib}$ can depend on that role's whole main word.

We still need a **positive charge** for defective sites in the all-Latin test. Use the fresh independent primary Latin lists of §14.4. If all slots match pairwise but no datum fits simultaneously, these lists without noise force charge $K$. If some pair reads distinct slots, the relative symbol permutation on their two independent lists is uniform even after the fixed output symbol permutations. The chance it is within two disagreements of some permitted affine map is at most
\[
       Jq(1+q(q-1)/2)/q! <1/8 .
\]
This counts the identity adjustment or one transposition per affine map, and uses $J\le q/2$, $q\ge32$. Thus in either case charge $K$ is forced on a set of probability at least $7/8$ before accounting for departures from the primary experiment. Do **not** condition the primary lists on later successes. Subtract the failures counted by $U_*$, exceptions at relevant slots (at most $a W_*$ in expected total by the repaired positional permutations), residual draws (at most $a\tau$ per site), and any ordinary signal error (at most $l q\omega$ per site). The remaining lower bound for the positive part is at least $K(m_*/2-U_*-a W_*)$ since $a\tau+lq\omega<1/4$. On the rest the adverse comparison with the actual cross terms is still bounded as for the one-column case: if all relevant flags are one there is no negative price, otherwise count switches or failures. These estimates and (16.2) imply the third bound of (16.3). This step is why a single marker, isolated from all the other bases, would be inadequate for this proof.

### 16.3 The simultaneous inequalities

Combine (14.6), (16.1) and (16.3). For clarity we give the bounds with room in $M$:
\[
\begin{split}
 c E_*+\eta(m_*+D_*)/2
  &\le M[W_*+\tau P+\eta(E_*+P+\tau (Z_*+m_*))],\\
 P&\le M[W_*+E_*+\tau P+\eta(E_*+P+\tau(Z_*+m_*))],\\
 \eta Z_*&\le M[W_*+E_*+P+\eta m_*+\eta\tau Z_*] .
\end{split} \tag{16.4}
\]
The first uses all Latin. For the second sum three one-column tests activating just the positive deficits of the respective columns. For the third use an arbitrary mask and the first bound of (16.3), with the read-load contribution bounded below by $-P-2\tau P-q S_a E_*$. Thus in particular
\[
 \eta(C(z)+E F(\tilde z_1))\le
 (M/8)[W_*+E_*+P+\eta m_*+\eta\tau Z_*] .
 \tag{16.5}
\]
Complementing both other columns reverses $C$ as in §5.4. $F$ is always nonnegative. Hence (16.5) with $F$ omitted bounds $\eta |C(z)|$. The positive/negative row tests of §5.4, applied with the unused column zero, bound the total number of nonzero rows by **eight times** this uniform cross bound divided by $\eta$. This proves the third line. To check the coarse constants directly, before any row-count factor each one-mask right-hand coefficient is bounded by
$M^{1/2}+4+qS_a+20K(1+q+lG+a)$,
which is below $M/8$ by §14.1; that also leaves room for the three-column sum.

Write $A_*=E_*+\eta(m_*+D_*)$, $H_*=A_*+P+\eta Z_*$. Since $\tau=\eta$ and $c<1/2$, the first line gives $A_*\le(M/c)(W_*+3\eta H_*)$, the next $P\le M(W_*+3\eta H_*+A_*)$, and the last $\eta Z_*\le M(W_*+3\eta H_*+A_*+P)$. Substitution gives
\[
 H_*\le (10 M^3/c)(W_*+3\eta H_*),\qquad
 H_*\le (20 M^3/c) W_* .
\]
In particular the choice of $\eta$ was made before seeing the word length. There is no additive term proportional to $\tau n$.

Put $Y_*=M(W_*+H_*)/\eta$. Each of $m_*,D_*,Z_*$ is at most $Y_*$. From (16.5) and its complement the expected fixed-point squares are bounded by $Y_*$ for each request. With independent fair requests in the first column, a false positive $I_w=1$ at a nonfixed position of $\pi_{w,1}$ in a nondefective site contributes with probability at least $1/2-2\tau\ge1/3$; only two raw bits can switch in this check. Thus there are at most $3Y_*$ such errors in total. False negatives for word $w$ occur on at most $3Z_*$ fixed points by the three individual color row sums of §5.4. Recall why this step uses integer weights: a zero row of the combined matrix is a zero row of every distinct-power summand, because each unweighted entry is $0,\pm1$. The composition matrices then give at most $Z_*$ disagreements per relation with its middle permutation in column two. The relation $u=u\,1$ identifies columns one and two up to $Z_*$ disagreements. Thus each product relation has at most $2Z_*$ errors in column one; inversion and successive literal prefixes give at most $4|w| Z_*$ differences from the word of the recovered generator action on the **same $n$ points** (including zero for the empty word).

Outside these errors and the defective sites, the recovered score equals $d^{-1}\sum_b P_b(I(j_i))$. Its total difference from the conditional mode count divided by $d$ is bounded there by $D_*$. In particular
\[
 n(\bar p-v_n)\le (10+4L)Y_*\le C_V n s .
 \tag{16.6}
\]
This proves the promised linear estimate for every law in (14.2). By $s\ge0$ and $\alpha C_V=1/2$ we obtain for every core upper vector
\[
 n\log m-H(X,Y)+E l'\ \ge\ n(P_0-\alpha v_n).
\]
Taking the law proportional to $2^{-l'}$ gives the finite moment inequality
\[
 E_{\rm unif}2^{-l'}\le 2^{-n(P_0-\alpha v_n)} . \tag{16.7}
\]

### 16.4 Exact attainment in the information problem

Choose a test action on exactly $n$ points with score $v_n$. Use the true fixed point data from cycle coloring in §3.5. Give each base center the corresponding positional permutation of its raw column. Give each marker center the prescribed affine image of its base with intercept zero. Use $\theta_{ib}=P_b(I(j_i))$. For every input word specify the total core bound
\[
 l_0=nB+\sum_{\ell i}a_\ell[A_{\ell i}\ne C_{\ell i}(R)]
               +\text{sum of the buffer prices at these modes and fixed guesses}.
\]
For every posterior the upper certificate in §14.1 applies with these modes and guesses. The $V$ differences telescope in column sums; marker permutations preserve the same sums as their bases. The cross terms cancel, fixed squares vanish and the mismatch penalties vanish, as in §3.5. Thus (1.3) gives an implementing strategy. The vector itself need not be clipped to the polytope box; one can always use the actual strategy vector of no greater losses for that purpose.

Take the input word law $\mu_0$ with uniform independent raw symbols and tags, independent signal noises $N_\ell$ at these centers given the raw data, independent active and tuning buffers tilted by $2^{-\text{price}}$, and uniform passive buffers. Write $d_0=E_{\mu_0}l_0/n$. This is rational and $0\le d_0\le J_0$ (the signal prices sum to at most $S_a<B$ per site). Gibbs equality gives
\[
 \log m-H(\mu_0)/n+d_0=P_0-\alpha v_n .
 \tag{16.8}
\]
Indeed the normalized contributions at slope one are $B$, $lk-\log Z_s$, $H+\log Z_s$ for tuning, $H$ per active buffer and $H-\alpha/d$ per passive buffer.

For **any** source distribution on the core words we can implement this entropy deficit as an information upper bound at mean cost $\le nd_0$. Use the regular additive group on the letters, taking translations also on the tags. Given word $x$, draw $U$ independently from $\mu_0$, output the shift $x-U$, and use the correspondingly translated strategy for $l_0$. Transitivity here is by actual additive translations, so the loss is bounded by $l_0(U)$. The information is at most $n\log m-H(\mu_0)$. Replacing the output by a vertex drawn from a decomposition of its clipped strategy vector preserves the expected upper loss bound and cannot increase information. This is an information channel in (8.1), not an assumption of randomized operational encoding.

Finally choose an integer $h$ so large that
\[
 h\ge2J_0+1,\qquad D(J_0+h+1)\le h.
\]
Take the independent additive sum with one question on $N'=2^{h+1}-1$ symbols, with guesses costing $h+1$ if wrong and zero otherwise, and a constant action of price $h$. The uniform exponential average at slope one is $2^{-h}$ for **every** action, since $(1+(N'-1)2^{-h-1})/N'=2^{-h}$. The final raw budget is $h$, the normalizing divisor $h/D$. Every entry is allowed; the row minima are zero.

For a joint strategy, maximize its projected core cost by a question string depending on the core word alone as in §10.3. Jensen and the uniform exponential average for the new coordinate give a factor at most $2^{-nh}$ in (16.7). Formula (8.1) at raw slope one gives $R_n/n\ge P_0-\alpha v_n$. In the other direction, the extra component has a uniform-translation channel with tilted error law as in (16.8), cost $d_1=(h+1)(N'-1)/(2N')\le(h+1)/2$ and information at most $h-d_1$ per symbol. At the constant action the information is zero. Mix the two by an input-independent coin disclosed at the output to obtain cost $h-d_0\in[d_1,h]$ and information at most $d_0$. Combine channels independently given their respective inputs. Even for correlated inputs their information is at most the sum, by subadditivity of output entropy and conditional independence. Vertex decomposition on the combined strategy can only help. Equation (16.8) supplies the matching upper bound in (14.1). Taking the infimum in (8.2) proves Theorem V. $\square$

**Strict finite operational overhead.** More generally $R_n<\log K_n$ whenever $D>0$ and $K_n>1$. If $R_n=0$ this is immediate. Otherwise use a finite maximizing slope in (8.1) and a minimizing prior in its exponential game. If a feasible family has prior mass $p$, the implementing strategy's moment is at least $p\,2^{-snD}$ and at most $2^{-R_n-snD}$ in normalized units. Thus $p\le2^{-R_n}<1$. The positive summands on the complement make the first inequality strict. Summing over the covering labels proves the assertion. In V the condition $K_n>1$ follows from (14.1).

### 16.5 A sharp single-number classification

**Corollary (degree spectrum).** At each fixed interior rational budget the Turing degrees of individual rates of finite rational tables are **exactly the c.e. degrees**, already among transitive tables. At either endpoint only the computable degree occurs.

Indeed every rate has a c.e. strict upper cut by §7.1. That cut computes estimates by bisection. For an irrational rate, estimates compute its cut by refining until the queried rational is separated; rational rates themselves are computable. This is a pointwise degree assertion, not a uniform test for rationality. Conversely Theorem W and the nonzero rational affine map (14.1) realize the degree of each c.e. set. The endpoints were handled in §8.

In particular, one fixed choice of all the alphabets, one fixed table of rationals and one fixed rational $D$ can have a numerically noncomputable $R_J$. No computable choice, as a function of precision alone, of even a first sufficiently good block for that table can exist for either sequence in (8.2), since each candidate number can be estimated by finite computation. Its $R_J$ is strictly below every $R_b/b$ and every $(\log K_b)/b$, because those numbers are computable. Thus no general precision algorithm follows merely from bounding alphabet sizes by some finite constants. This does **not** turn one fixed comparison of two fixed numbers into an undecidable language. Nor does it locate the least alphabet sizes at which this happens. It is a different conclusion from the uniform fixed-error and fixed-cut conclusions of §7.

The finite-block identity also identifies where the strict advantage in these examples comes from: $R_C-R_J=\alpha(v-v_1)$ exactly. Non-additivity can equally occur with computable rates, as in §11. Noncomputability requires more than a single improvement.

### 16.6 One table on a prescribed closed budget interval

In fact for any rational endpoints $0<D_-\le D_+<1$ one and the same completion of the core satisfies, for every rational $D$ in that interval,
\[
 R_n(D)/n=P_0-\alpha v_n+h-hD/D_+,\qquad
 R_J(D)=P_0-\alpha v+h-hD/D_+.
\]
The interval is prescribed before the table. In particular the gap to causal decoding and the c.e. degree can remain unchanged throughout it.

To see this let $\lambda=(1/D_+-1)/2>0$, choose an integer $h$ divisible by its denominator and put $b=(1+\lambda)h$. Take $h$ large enough that $J_0+b\le h/D_+$ and $J_0+b2^{-\lambda h}<hD_-/D_+$. Instead of the last Hamming component of §16.4 use a single question with the constant action $h$ and cyclic guessing of positive price $b$ and zero fraction $f=(2^{-h}-2^{-b})/(1-2^{-b})$, on a cyclic alphabet of size the denominator of $f$. Every action has exponential average $2^{-h}$; the tilted guess cost $e=b(1-f)2^{h-b}$ is at most $b2^{-\lambda h}$. Divide the full table by the single divisor $h/D_+$. At raw budget $d'=hD/D_+$ the range $0\le d_0\le J_0$ implies $e\le d'-d_0\le h$. Use tilted weight $(h-d'+d_0)/(h-e)$ in the auxiliary channel and the constant action otherwise. This costs $d'-d_0$ at information per symbol at most $h-d'+d_0$. Equation (16.8) gives the upper bound. The projected-core moment argument of §16.4 gives equality at slope one. This does not extend to either closed endpoint 0 or 1 of the full budget axis.
