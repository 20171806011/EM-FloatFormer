# M4 specialist report: interior budgets and cyclic two-endpoint gaps

**Disposition.** I found no counterexample or unresolved proof gap in §7.5 or §12 under the stated model and imported source interface. Their scopes differ. §7.5 preserves exact contact for the unrestricted family via the passive action and an adjustable exponential tilt. §12 proves **gaps**, with fixed budget $1/4$ and two ordinary actions, not the full exact-contact classification for that smaller family. None of the finite programs below verifies the universal reductions by exhaustion.

I audited the stage texts, not a PDF rendering. Snapshot identifiers (first 16 hex characters of SHA-256): M2_60_classification.md 0c8b3d4973eab733, M3_50_sparse.md e9dd8d29dac61b85, umt2_core.py 55723f82247d6749, EMFA_E.typ d6dba9970d9073d4. Line references are to these snapshots. I also read the operational definitions in §1 and the relevant arguments of §§3–6 and 10. I take the effective finite-test gap S from §2 as an input; the exact hierarchy consequences use the separate source theorem H as well. This is not an independent audit of the external theorem or of every step in the source-machine conversion.

## 1. The budget change, §7.5, lines 79–97

**Normalization.** I used $r=r_0>0$, $s=s_0$, $H=h+s$ here and rational $0<D<1$. The required $h$ is at most affine in $s$ for fixed data, so the search ends. The important inequality is $2H<2^s$, not merely $H>h$. Indeed
\[
 2^{-H}<2^{-h}< Z_b<2^{1-h}<1,\quad
 0<p_0<Z_b,\quad
 d_b < H 2^{-s}<1/2 .
\]
The signal facts $1<Z_s<2$ and $d_s<1$ used here follow by bounding the geometric tails from $64q$ in §3.3. Consequently $h-1<C_b<h$, $C_s=lk-\log Z_s$, and the transcendental logarithms cancel in $P_0=B+C_s+C_b=B+lk+h-1$. In particular $r_f=lk+h-1-d_s-d_b>r$. No irrational time-sharing fraction has been smuggled in.

The active worst price is at most $2qB+H$ and the passive price is $P_0$. Direct subtraction gives
\[
 P_0-D(2qB+H)
 =(1-D)h-D(2qB+s)+B+lk-1
 \ge r+5+(1-D)(2qB+s)+B+lk-1.
\]
Also $(1-D)P_0\ge(1-D)h\ge r+5$. Thus both prices fit the new scale $(P_0-r_t)/D$ for every $r_t\in[r/2,r]$. The row minimum remains zero: choose a different supported main index to charge and a zero-price guess for the actual buffer letter. For the extension of §10 take $r=1$; even adding four to either raw upper bound still fits $(P_0+1)/D$. The drop on a posterior from the active discount is bounded using **Bayes** cost $2B+H\le4h$, not the possibly much larger individual prices. The $1-\sigma$ discount therefore loses at most $\zeta$ with the original $\sigma=\zeta/(4h)$. The slope argument and the added six-letter mean use raw units throughout.

**Buffer normalizer.** Put $Z_{\rm num}=2^{S_a} Z_s=\prod_\ell(2^{a_\ell}+q-1)$. Then
\[
  N=Z_{\rm num}(2^H-1),\quad Np_0=2^{1+S_a+s}-Z_{\rm num},
  \quad Np_0+(N-Np_0)2^{-H}=NZ_b.
\]
In particular $N<2^{S_a+H+1}$, so the declared $D_1$ bounds the bit length of $M_0N$. At an active site the tilted buffer entropy is $\log(NZ_b)+d_b$. Repeating the finite model, rounding **all** non-designated symbols down (including additional zero-cost symbols) and padding to absorb source defect, as in §3.5, still gives active rate at most $r_f$ in the limit when $v=1$. The active fraction $r_t/r_f$ has total raw cost $P_0-r_t$ and rate at most $r_t$. Translations preserve the list of guesses. There is no need for exact Gibbs type realization at each length.

**The potentially dangerous change is $H\ne2h$.** Write $b=b_p$, $\ell=l_p$, $\theta=[b\le h]$. The best zero-set translate has mass $1-b/H$. Its size $Np_0$ and binary entropy at most one give $\ell\le 1+b C_b/H$. Gibbs and uniform entropy give also $\ell\le\min(b,C_b)$. Consequently:

* If active, $C_b-\ell\ge(h-1)s/H-1\ge s/2-2$. Thus $P_0-\ell-g\ge C+s/2-2-2B\ge s/8$ for every $0\le g\le2B$; the active branch uses $b\ge\ell$.
* If passive, $b-\ell\ge b(1-C_b/H)-1\ge s/2-1$, and $b-\ell\ge C_b-\ell$. Averaging gives $b-\ell\ge s/4-1/2+(C_b-\ell)/2\ge C+s/8+(C_b-\ell)/4$ because $C<2B$ and $s\ge2^{14}qB$. The passive branch itself uses $C_b-\ell\ge0$.

These prove both pointwise inequalities of §6.2 with $H_0=s/8$ and the same nonnegative $J_p$. They hold before averaging the buffer conditionals, which are conditioned on the **whole** main word. For the posterior marginal the buffer minimum is concave, so passing from these conditional costs to the posterior costs has the right direction. The minimum of the two averaged estimates supplies exactly $H_0\min(\bar\theta,1-\bar\theta)$ in (6.1). Algebraically the uncharged constant is $P_0-r_t-C+\log(NZ_b)=\log N-r_t$; subtracting $H(Y\mid X)=\log|\mathcal B|-H(X)$ yields the claimed right side. This step does not fix a decoder mode across queries.

**Downstream dependency check.** The independent/raw-conditional coupling and history-correlation estimates of §§4.2–4.3 and 6.3 concern main fields. They use $H_0/2-8B\ge1$, and the all-Latin rounding uses $H_0/q-2B>1$. Both still hold even for $H_0-1$ as required in §10. In (6.2), $\log T-B+\log Z_s+C=\log T+lk$ did not change. The two entropy deficits sum to $n(r_t+s_{\rm def})$ for the cardinality deficit $s_{\rm def}$ of §6; (6.3) uses only $\log(M_0N)\le D_1$, $r_t\ge r/2$ and $s_{\rm def}\le u^2\le u$. The choices of $u_0,c,E_0,E_2,L_F$ are consequently independent of the shifted target once $r$ is fixed. The rounding to a common active subset loses at most $2n E_0u$, leaving density at least $r/(8D_1)$ for $u\le u_0$. Restricting the §5 maps to that subset keeps the same direction tests; no fieldwise multiplication of the changed-site count is needed. This checks the transfer rather than assuming a limit in $D$.

If $s_{\rm def}=0$, conditional total correlation in $\Gamma$ vanishes. Conditional on each main word the uniform fiber is then a product, hence each marginal is uniform on its support. A Gibbs law on a translated buffer is positive on every symbol with two different probabilities. It cannot agree with any such marginal, so $\ell<b$ strictly. An active site has positive probability by (6.3) as $u\downarrow0$, and the pair construction there has no type disagreement. The active estimate is strict and the other branch has positive slack, contradicting equality in (6.2). This checks the **finite-length** strictness and explains why comparing all individual finite cuts for equality would fail.

The large-alphabet flattening in §7.2 preserves the normalized budget. The tag conversion in §7.3 needs $D>0$ to afford length $\lceil n\delta/D\rceil$ of exact transmission. It preserves gaps, not necessarily contact. At $D=0$ every decoder marginal on a feasible fiber must use common zero actions, so the fractional-cover reduction applies; at $D=1$ all words fit one label. Do not silently extend §12 to all these budgets. In particular for *two* actions with a row zero, fair mixing alone always costs at most $1/2$.

## 2. Executable correspondence

* In umt2_core.py:239–281 the bit-length test is exactly $2H<2^s$. For $D=1/4$ the override uses the **older** §6 choice $h=s$, not the lower bound on $(1-D)h$ of §7.5. This is legitimate: $h\ge 2^{14}qB+4r$ gives $2qB+2h\le4(P_0-r)$ directly, $2H<2^s$ holds, and the entropy estimates still hold. The new lower bound on $(1-D)h$ should not be tested against the override.
* Lines 283–310 use $s/8$ in $E_0$, the full $H$ in the alphabet bound, and the reference rather than the shifted target in the low-density cutoff. I recomputed $L_*$ by multiplying successive inflation factors, then $L_F$ as a maximum of four terms. The strict chart at 440–447 uses the same coefficient before and after shifting by the rational margin. The fallback dense charts are for comparison one at budget $1/4$; use CompilerF or the fixed option for other budgets.
* Lines 312–429 price the active **pair** by duplicating charged indices modulo two, not adding a free action. The passive branch ignores the buffer; the active branch uses $H$ outside the zero set, with $(u-y)\bmod N$ in the expansion. The unreduced $N,Np_0$ match the tilt above. The probe's Latin marker calculation is sound: at most one bad role leaves an intact adjacent pair among the three disjoint pairs, and every candidate is checked against the entire list. The compiler tests main-letter strata, not a dense dump of the general expander.
* I ran the existing check_reduction_compiler.py, check_referee_E.py and check_referee_F.py with assertions and without emit, all exit 0. The latter two cover finite parts of the inherited arguments. In particular the E script uses an upward-slack numerator $L_0+5$ in its example, not an exact computation of $L_0+1$. The ordinary compiler checker exercises default-budget mixed probes. The supplementary block below goes beyond those checks for nondefault budgets. The abstract unbounded expansion is finite mathematically; neither runtime memory nor CPython integer and sequence sizes permit unrestricted physical materialization. No such run is claimed.

## 3. Sparse derivation, §§12.1–12.4

I compared the Boolean specialization to EMFA_E.typ:197–561. The source permits a rational score; here the denominator multiplier in its $A$ is one. I use $a\ge1$ integral, increasing until the stated entropy and gap bounds hold. All quantities below are fixed before an operational length is chosen.

**Lines 15–50: signs, labels, and pressure.** $\Psi\ge0$ because coincident words are allowed. Thus families with $\log|F|<3N$ or $\Psi>n\log|Y|$ are harmless for the upper bound. Both variable numbers of free bits and repeated data define a finite alphabet, with
\[
 |Y|=2^{3|\mathcal O|M}\sum_j 2^{A P(I(j))}.
\]
The scaling multiplier can clear the one-letter denominators and exceed $\lceil\log|Y|\rceil/\tau$, using integer bit lengths. $U\ge-2C$ since $D_*\in[-1,9/10]$. Each color summand lies in $[-2,2]$, so $|V|\le2B$. Unlike the signed terms, $Z$ is nonnegative even across data changes. Therefore $\Omega\le\tau$ forces normalized datum distance at most $\tau(\tau+2C+2\xi B)/(3C+2)<\tau$. A ball centered at any datum in the family suffices; the type-of-errors product law gives every point within radius $n\tau$ probability at least $2^{-n f_q(\tau)}$. Fixing the modal **whole** datum loses at most $n$ bits, proving (12.2). Conversely a true action permutes groups, so the two terms in $U$ match after summation. For $u=vw$ the identity $P_u^\top P_v=P_w^\top$ cancels the composition term. Transporting colors by $P_w$ makes the other terms zero, including $Z$ by proper nonloop coloring. Arbitrary raw and free bits give the left side of (12.1) after taking a supremum, without assuming attainment.

**Lines 54–70: information budgets.** For unit sign vector $Y$ revealing $\sqrt M Y_j$ gains at least $M\sum_i\Sigma_{ij}^2$ in expected squared mean by Cauchy–Schwarz (if variance is zero the bound is zero). Averaging over $j$ gives $\rho$. For the second split a cell of mass $v_0$ has conditional mean displaced by at least $1/4$, since $\|m\|\le1$. Hence the better gain is at least $\max(\rho,v_0/16)\ge p/48$ using $p\le16\rho+2v_0$. Choosing splits separately in known cells costs only one recorded bit per group; refining by all the others cannot lower the expected gain.

With raw columns fixed each nonzero cross product uses an output difference. The six locations per term and output weights at least one suffice for $E|V|\le12BT_j$. Thus $T_j/2\le\tau+2Q_j$; gain in squared mean decreases mismatch by half as much. The recursion sums to $T_k\le C(383/384)^k+2\tau\le3\tau$. Conditional modal error is bounded by two-copy mismatch, and $3\tau<1/2$. Adding the entropy of the transcript gives the first $L_0$. For the second conditioning it is essential to **restart** without the raw columns or first transcript. Weighted squared means can increase by at most one over $K$ rounds, so some fixed pre-round has average $\rho\le1/K$. Its transcript costs at most $nsK$ bits, counted only in $\delta$. Sequential maximal coupling on $3N$ bits and the divergence bound give total expected mismatches at most $\sqrt{3N\cdot N\delta/2}$, averaged over the conditions. Disintegrate once; conditional coordinate directions may then be chosen adversarially, provided each one-side input law stays uniform and the two kernels use independent randomness. No pointwise-in-condition entropy bound is assumed.

**Lines 74–83: near-complement danger.** On complementary inputs the raw excess over $D_*(1)$ costs at most $40Ce$ in expectation. Replacing all differences by ones kills every cross term, including colors. This yields
\[
 (1-12\xi B)S\le\tau+(40C+24\xi B)e
\]
and hence the displayed $h_0$. Two signs with the same conditional law agree with probability at least the absolute mean under *any* coupling. For independent draws the second moment is $\rho+2m^\top\Sigma m+\|m\|^4\le \rho+2\sqrt\rho+\|m\|^2$. This proves the independent bound $q_0$ but does **not** immediately bound the correlated exceptional event.

The Walsh fourth-norm induction has cross coefficient six; $(u_4^2+3v_4^2)^2$ dominates the averaged fourth moment for $u_4=\|u\|_4$, $v_4=\|v\|_4$. Self-adjointness gives the dual bound by Hölder. Independent coordinate pairs ensure the bilinear multiplier is $3^{-|S|}$, not just a prescribed one-coordinate average correlation. After sampling indices with replacement, a fixed index list and condition give one pattern law. Independent inputs give collision $\sum p_\alpha^2$; conditional pattern probabilities on correlated inputs satisfy the cube bound because kernel randomness is separate. Cauchy–Schwarz gives $\sum p_\alpha^{3/2}\le\sqrt{\sum p_\alpha^2}$. The derivative bound on $((1+x)/2)^a$ and Jensen over index lists, groups and conditions give exactly $b$. Possible repeated sampled indices require no independence assumption on the bits of a group.

**Lines 85–106: the noncircular estimate.** The optimum defining $\beta$ is a *conditional* minimum of a maximum that includes the three raw identity columns. There is no assertion yet that it is small. At most six occurrences per term, each altered with averaged probability at most $2\beta$, charge $12B\beta$; the shared error coefficient of a color first factor is bounded by one since its multiplier is a difference of two bits. On correlated inputs the ideal cross expectation vanishes because each product uses distinct columns with identical difference means. It follows that $1-w_1\le4w_0+9\theta/C\le13\theta/C$.

The actual sign, unlike its conditional mean, squares to one. Hölder therefore gives $\|Z_1^2-1\|_2^2\le81e_1$; the fourth moment expansion gives $1-\max_i a_i^2\le 2e_1+81e_1/2$. Dividing by two bounds the best signed-coordinate error by $22e_1$, linear even with a stochastic kernel. The price sum is at most $286\theta\le308\theta$. This estimate alone allows repeated, wrong-column choices.

For independent inputs the selected squared inner product averages to $\sum p_i^2$, since each selected sign cancels and the indexed products have zero pairwise correlations. Changing one side's sign changes the square by at most $4/M$. Under one-column subset flips the mismatch variance is at most $\sum p_i^2/4$, hence Chebyshev gives a factor $25/16<2$. The costs are therefore $40\alpha$ for changing outputs and $4Cq_0+32\alpha$ for linearizing them. The raw upper cost only needs $2Ce$ extra. The cross term uses **the other**, optimal permutation system with vanishing one-column products. The total load excess is at most $6(1+72\cdot308)N\theta=133062N\theta$. Descending repair uses each layer's lower weights summing to at most its own weight minus one. Every wrong slot or duplicate consumes positive excess; moving a copy can add at most its weight. This bounds the maximum per-layer moves by $G$ times the initial excess, with no unaccounted dependence on $N$. Conditional maximum then expectation gives $\beta\le e+308\theta+140000G\theta\le K_0\theta$. The term feeding back is exactly $\beta/4$, proving the stated $\beta_0$.

**Lines 110–120: arbitrary masks.** The recovered permutations can split groups. For instance with $M=16$ take two alternating groups with eight ones each and move all ones to the first group. The nonlinear difference at unit weight is $-1$ despite perfect global linear cancellation. After independent fair thinning its expected difference is $-7/65536$. Thus it would be wrong simply to set $U=0$ here. The proof instead uses independent retained bits within each output group after permutation; the variance bound $1/(4M)$ gives exception probability at most $2/M$. Restoring both raw and output costs at most $80C\beta$. Distinct source columns give the exact thinning factor $1/4$ for each cross product.

Use separate couplings for the maximizing masks and the first-column-only masks. Complementing **both** other columns negates the full summed ideal $V_*$; the changed pair of masks need not preserve the zeroed column. Both are among the allowed directions. Thus $|z_1^\top H_j z_j|\le N\kappa_*$ for either restricted matrix. Positive and negative row indicators give $\|H_jz_j\|_1\le2N\kappa_*$. Each nonzero integer row is nonzero with probability at least $1/2$ on a fair bit vector. This gives $4N\kappa_*$ bad rows, stronger than E's $8N\kappa_*$. Crucially these rows bound **all** summands simultaneously: each matrix entry per summand is in $\{-1,0,1\}$ and the top nonzero binary weight dominates the rest. Color row sums thus need no factor of three. The weaker $8$ bound gives $16$ per multiplication after identifying columns, and at most $32|w|$ after true inversion and prefix evaluation. First-mask-only thinning detects each false positive with probability $1/2$, while the actual-versus-ideal $Z$ term costs at most $4\beta$ per tested word. This proves the union-bound constant $12+32|w|$ with $\kappa$ after averaging. Repeating the datum over the $M$ sites does not change its acceptance fraction; the extracted model acts on $N$ sites, which is allowed.

Finally $\delta=O(2^{-4a})$ and $b=O(\sqrt a(10/(9\sqrt2))^a)$; the ratio has square $100/162<1$. In particular the $sK$ term paid in $\delta$ was **not** divided by $A$ in the counting error. Strict rational stopping can use $h_2(3\tau)\le3\tau(16a+2)$ and dyadic upper square roots with bounded relative slack. The construction may be gigantic but it fixes one finite score before any blocklength supremum.

## 4. Cyclic embedding, §12.5, lines 124–142

I checked against EMFA_E.typ:160–193, 565–625. Here $B_0$ bounds the pre-embedding score, whereas $B$ below bounds the much larger cyclic score.

1. Write $d_{ij}=8^i-8^j$. An equality $d_{ij}-d_{kl}=d_{pq}\ne0$ forces the multisets $\{i,l,q\}=\{j,k,p\}$ by uniqueness of three-term sums without carries or wrap-around. If $i\ne k$ and $j\ne l$, both $i,l$ on the left would need to match the single $p$ on the right, impossible even with repetitions. So every pair shares a first or a last index. Two distinct ordered pairs sharing one index force every other pair to share that index on the same side. Together with the translated origin this is a translate or reflection of a subset of the powers. Symmetry of the old score is needed for reflection.
2. The heavy atoms at site $i$ form a good clique since a single bad ordered pair of masses both above $\sqrt{p_i}$ would already exceed its entire bad probability $p_i$. Negative good scores are bounded below by $-B_0$, so the average $p_i$ is at most $(h+B_0)/D_0$. Concavity gives omitted mass at most $u=m\sqrt{(h+B_0)/D_0}$ on average. Each projected fiber lies in a radius-$2nu$ ball **in the cyclic alphabet**, centered at the sitewise embeddings of the projected word. Two representatives suffer at most $4nu$ altered coordinates, each increasing the score by at most $2B_0$, even if the original score was the large bad value. Thus
   \[
     \log|F|-\Psi'(F)\le nP_W+1+n f_m(2u)+8nB_0u .
   \]
   Apply this to $F^k$ and divide by $kn$ *before* the supremum. To avoid any real comparison, enlarge $B_0$ to an integer and choose $D_0=(h+B_0)2^{2(h+b)}$ for growing integer $b$, so $u=2^{-b}$. The sufficient rational test $2u(b+1+h)+8B_0u<1$, $b\ge3$ terminates.
3. The tagged distance ratio is at most $(J+B)/(J-B)\le3/2$ and the low base digit is translated modulo $2^h$. A per-question swap of charged endpoints is harmless by (1.2); no globally consistent orientation is assumed. If $t$ is the smaller queried atom, the gap in the one-site upper bound is at least
   \[
      (1-2t)\{J-2tW(x,x')-2(1+2t)B\}\ge(1-2t)(J-5B).
   \]
   This includes distinct tags over the same base letter. Drawing two independent **words** from any posterior supported on the zero-score family controls the sum of the expected $W$ terms. The $J$ tag bits cancel in the transitive covering exponent. Arbitrary posterior correlations and joint random decoding are included in the minimax test.
4. In the reverse direction only equal pairs are needed. Given two base words, independent tag-fiber draws bound a coincident letter by the mean of the two maximal marginal atoms. Entropy subadditivity yields the loss $(d_u+d_v)/2+n$. For one bucket $k$ this gives $\Psi\le n(k+1)$, hence at most $2^{n(P_W+k+1)}$ base words, each with at most $2^{n(J-k+1)}$ tags. The $J+1$ buckets do not grow with blocklength. Together with item 2 this accounts for **all three** additive units in (12.3).
5. **Counterexample to reversing this pair test.** In $\mathbb Z/2$ use off-diagonal distance $9/16$ (permitted at $\eta=1/8$). For the four words $000,011,101,110$, every equally mixed pair has total Bayes cost at most $9/16<3/4$. The uniform posterior has fair coordinates and total cost $27/32>3/4$. Pair feasibility alone is not label feasibility. This does not contradict the counting converse.

For $t\eta(t)$ bounded, untransmitted coordinates under fair mixing cost at most $1/4+\eta(t)/2$. A fraction $2\eta(t)/(1+2\eta(t))$ of exactly transmitted coordinates therefore suffices and the midpoint error is at most $t\eta(t)$. This is an existential finite tolerance for each fixed function, not a procedure for determining boundedness of a function index. For unbounded product, $(t-h)\eta(t)$ is unbounded as well. At the threshold $H-A+A\lambda/2$ the YES margin is at least $A\lambda/2$; the NO margin is at least $A\lambda/2-A e_A-3$. Either exceeds any prescribed fixed error by the integer search, using a larger fixed integer for an unspecified real error bound. The alphabet size grows with the source and the error. This is not a lower bound for one individual table.

## 5. Fixed positive cut and large-alphabet bounds, §12.6, lines 146–199

I checked these steps against EMFA_E.typ:630–768 separately because an additive constant in the **unscaled** rate would destroy this reduction. In this part $D_0=1024(B+1)^2$ is a new penalty, not the embedding penalty. Take the digit lengths integral. The raw budget $J+(1-p)D_0$ is a quarter of the price denominator. The largest positive price divided by the smallest is at most $(J+D_0)/(J-B)<2$; the deviation from $1/2$ is bounded by $(D_0+B)/(2J)\le D_0/J$. Equality of the **low** digits ensures identical carry into the base digits, so the same cyclic shift acts on the latter. At the constrained sites $z$ is fixed, arbitrary $y$ is free, and the §12.5 posterior argument works with any tag count. A question with an unsupported endpoint costs zero. The other sites cost at most $J+D_0$ by a fair mixture. Rational repetition therefore proves the upper side of (12.4) without assuming optimal families exist.

**Entropy remainder (12.5).** If $m>3/4$, $b=1-m<1/4$ gives $L-H-Lq\ge L(b-2b^2)-h_2(b)\ge Lb/2-h_2(b)$. At $m\le3/4$ there are at most $2^{L/8}$ heavy atoms. The entropy split gives $L-H-Lq\ge Lb/8-h_2(b)-L\theta$. Both leave $Lb/16$ after using the binary Gibbs bound with slope $L/16$. The remaining error is at most $(L+2)2^{-L/16}$, bounded by $L^{-4}$ because $(2048+2)2048^4<2^{128}$ and the polynomial ratio in a step of 16 is at most $(129/128)^5<2$. The two auxiliary inequalities follow from $q\ge(1-b)^2$ in the peaked case and from $q\le3b/4+\theta$, $\max P_i\le b+\theta$ otherwise. The threshold equality $m=3/4$ belongs to the latter case.

**Fibers (12.6).** A small fiber contributes at most $2^{n(L+U-p(L+h))}$ words; sum over the $2^{nh}$ possible base words. In a large fiber the mean low- and high-digit marginal entropies are at least $L-d_u$ and $U-d_u$ respectively, without requiring independence of digits. The low-digit inequality gives the first half of (12.6) since $L^{-4}\le p$. Under independent draws from the two fibers the chance of equal high digits at a site is at most the largest high-digit marginal atom of the first fiber. Even if the fibers coincide this costs on average at most
\[
 J(1+d_u)/U\le (1+2L)/(4L^4)\le L^{-3}\le p/L.
\]
The exact half-distance includes the discount $-J$ only when the complete letters coincide; then $w_i=0$. Moving this loss to the other side yields the second half of (12.6), with the minus sign on the right.

For a diagonal pair the absence of $B/D_0$ error in $\bar q$ is crucial. Directly
\[
 \bar q^u\ge p(1-1/(D_0L)),\quad
 \bar b^u\le16p(\delta+1/(D_0L))\le32p\delta,\quad
 d_u\ge p(L-1/D_0)-L^{-4}\ge p(L-2).
\]
For a general pair the lower bound is $p(D_0-1/L)/(D_0+B)\ge p(1-B/D_0-\delta)$, and the upper bound follows from $2c^{uv}\le q^u+q^v$. Since $\theta\le L^{-4}\le p\delta$, the errors $65p\delta$ and $66p\delta$ follow by (12.5) and the diagonal estimate. Expanding $|s-c|=s-c+2(c-s)_+$ gives coefficient $66+1+2(32+1)=133$. A **single** large reference fiber handles all pairs: insert $c^{ou}$ and $s^u$ between $s^o$ and $c^{uv}$ and use symmetry of $c$. Projection onto pair-dependent coordinate sets instead would not prove a pressure bound.

The coefficient in the projected score estimate is at most
\[
 D_0\delta+1/L+3B^2/D_0+399B\delta
 < 401/2^{16}+3/1024<1 .
\]
Here $D_0\delta,B\delta,1/L\le2^{-16}$. Also $66h\delta\le1$ and $|S|/n\ge p(1-66\delta)>0$. Every pair of projected words has representatives among the actual base words, so the projected maximum score is at most $np$. Its log count is therefore at most $|S|P_W+np$. Add the unrestricted outside coordinates and the per-fiber deficit. In the rate this costs at most $2p$ for the deficit slack, $p$ for the score and $p$ for the projection-size error: the total is $4p$, **not** four. The factor two for adding the small fibers vanishes as $n\to\infty$ for the single fixed table.

**Final quantifiers.** At the NO end the lower margin is
\[
 p(A\lambda/2-A e_A-5)>pA\lambda/4
\]
by $e_A+7/A<\lambda/4$; at the YES end the upper margin below the cut is at least $pA\lambda/2$. Both outputs differ from $r$ by at most $p(2A+A e_A+6)$. Holding $A,h,B$ fixed and increasing $L$ makes $F/L\to1$, $p=r/F\to0$ and $L^2p\to\infty$. Only now search for $t$. The floor rule gives $U\ge8(J+1)L^4$ and
\[
 J\eta(t)\ge t\eta(t)/(8L^4)
  -((h+L)/(8L^4)+2)/8 .
\]
This is unbounded along arbitrarily large $t$, without monotonicity. Adding the vanishing tolerance test therefore terminates without a modulus. The c.e. claim uses the entire decidably presented class, since for fixed total rational $\eta$ the table tests are finite and the strict cut has a finite blocklength witness. The prescribed neighborhood is a **promise on reduction outputs**. The revised text makes that distinction explicit; no c.e. assertion is justified for simultaneously checking an extra lower open cut. Neither a constant gap at fixed $r$ nor numerical noncomputability of an individual rate follows.

## 6. Deterministic supplementary checks

The following is a single standalone Python block, run from the workspace root using stdin or copied as a sibling of umt2_core.py. It makes no files. Tested with Python 3.12.7, isolated mode, bytecode disabled, UTF-8 forced, assertions enabled. The independent integer/Fraction checks gave:

* 63 (test, budget, reference) triples including $D=1-2^{-2048}$, and 2,772 branch checks; three small tilt identities;
* all 792 denominator-five laws on three signs, 65,536 indicator pairs for noise $1/3$, 6,561 conditional means for a fair-seeded sign;
* 46,656 assignment repairs and the nonlinear countercheck above; 9,216 mask tests for a noncommuting product with both permutation and color corruptions;
* every good clique containing the origin through eight original letters; 3,402 one-site Bayes cases and the pair-only obstruction;
* every pair under the generator of translation in a 64-letter digit mock-up; 18 large-parameter scaling envelopes including a width function tending to zero.

The small tilt, score, tag and carry examples isolate identities rather than satisfying the global proof-size lower bounds. The large-parameter envelopes are algebraic stress tests, not actual sparse tables or claims about $e_A$ at those illustrative values. In the noise test the integer numerator uses denominator $8\cdot27$ and both sides are raised to the fourth power. In the mask test the sum is multiplied by $N$, and all submasks of each mask are used, not random sampling.

```python
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement, permutations
from math import comb, isqrt, prod, ceil
from pathlib import Path
import sys
if not __debug__ or sys.flags.optimize or not sys.flags.utf8_mode:
    raise SystemExit("Use Python -IB -X utf8; assertions must remain enabled.")
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here if (here / "umt2_core.py").is_file() else here / "repro"))
from umt2_core import CompilerF, Test, Main, strict_chart

# Section 7.5: independent formula for L_F and extremal branch prices.
tests = (Test(0, (), (1,)), Test(1, ((1,),), (0, 1)),
         Test(2, ((1, 2), (-2, -1)), (1, 0, 0, 0)))
budgets = (F(1, 2**256), F(1, 4)-F(1, 2**96), F(1, 4),
           F(1, 4)+F(1, 2**96), F(1, 2), F(9, 10), 1-F(1, 2**2048))
refs = (F(1, 10**32), F(1), F(10**40))
npar = nbranch = 0
for test, D, r in product(tests, budgets, refs):
    c, gap = strict_chart(test, F(1, 2), r, budget=D)
    q, B, l, S, A = c.q, c.B, c.l, c.S, c.A
    s = 2**14*q*B+ceil(4*r)
    h = s if D == F(1, 4) else ceil((2*q*B+s+r+5)/(1-D))
    H, H0 = h+s, F(s, 8)
    assert h >= s and h.bit_length()+2 <= s
    assert (s, h, H) == (c.s0, c.h, c.buffer_price)
    assert H <= 2*h and (H0-1)/2-8*B >= 1 and (H0-1)/q-2*B >= 1
    P = B+l*c.k+h-1
    assert c.P == P and h+l*c.k-3 > r
    assert D*max(P, 2*q*B+H) <= P-r
    assert D*(max(P, 2*q*B+H)+4) <= P+1
    assert c.scale*D == P-c.target and c.target == r-gap >= r/2
    size = (4+l)*c.k+16*(B+1)+S+H+2
    assert c.size_bits_bound == size
    e = 1+S*(l+3)+2*B*q*(l+7)
    e *= 1+F(8*10**5*B*q**4, A)
    e *= 1+F(16*B*q*q*l*c.G, A)
    e *= 1+4*B*q/(c.eps*c.K)
    e *= 1+4*B*q/c.eps
    star = max(1, (2+sum(14+16*len(w) for w in test.words))*e/c.eps)
    E0 = 1+S*(l+5)+4*(2*B+H0)+2*B*q*(l+9)
    E2 = E0*(1+8*B+4*B*q)
    LF = max(1, 4*(5+4*size)/r, 16*size*E0/r, star*E2*8*size/r)
    assert star == c.Lstar() and LF == c.LF() == CompilerF(test, r, budget=D).LF()
    assert gap == min(r/2, 1/(8*LF**2)) > 0
    x = Main((0,)*4, (0,)*l, 0)
    y = Main(x.raw, (1,)*l, 0)
    pair = (x, y)
    assert c.cell(x, pair, None)*c.scale == P
    assert c.cell(x, pair, 1) == 0
    assert c.cell(x, pair, 0, True)*c.scale == 2*B+S+H
    for Cb, g in product((F(h-1), h-F(1, 2), F(h)), (0, 2*B)):
        C = P-Cb
        # All breakpoints in b of min(b,Cb,1+b Cb/H); include both sides at h.
        for b in (F(0), F(h), F(H), Cb, H/(H-Cb), (Cb-1)*H/Cb):
            if not 0 <= b <= H:
                continue
            lp = min(b, Cb, 1+b*Cb/H)
            for active in (0, 1):
                if (active and b > h) or (not active and b < h):
                    continue
                base = lp+C+active*(g-C)+(1-active)*(Cb-lp)/4
                assert g+b >= base+(1-active)*H0 and P >= base+active*H0
                nbranch += 1
    npar += 1
for s, h in ((6, 6), (6, 17), (10, 93)):
    # Tractable tilt arithmetic only, not the mandatory compiler sizes.
    q, weights = 4, (4, 8)
    S, H = sum(weights), h+s
    z = prod(2**a+q-1 for a in weights)
    Zs = F(z, 2**S)
    N, N0 = z*(2**H-1), 2**(1+S+s)-z
    Zb = F(N0*2**H+N-N0, N*2**H)
    assert 0 < N0 < N and 2*H < 2**s
    assert Zs*Zb == F(2, 2**h) and F(N0, N) < Zb
    assert F(H*(N-N0), N*2**H)/Zb < F(H, 2**s) < 1
print("interior budget / branch tests", npar, nbranch)

# Conditional cell lemma: all laws on three signs with denominator five.
cube = tuple(product((-1, 1), repeat=3))
def dot(x, y):
    return sum(a*b for a,b in zip(x,y))
def mean(law):
    return tuple(F(sum(v), len(law)) for v in zip(*law))
def score(law):
    m = mean(law)
    return dot(m, m)/3
def gain(law, event):
    groups = [[x for x in law if bool(event(x)) == b] for b in (False, True)]
    return sum(len(g)*score(g) for g in groups if g)/len(law)-score(law)
cells = 0
for law in combinations_with_replacement(cube, 5):
    m = mean(law)
    rho = sum((F(dot(x,y), 5)-u*v)**2
              for x,u in zip(zip(*law), m) for y,v in zip(zip(*law), m))/9
    p = F(sum(dot(x,y) == -3 for x,y in product(law, repeat=2)), 25)
    bybit = max(gain(law, lambda x: x[j] > 0) for j in range(3))
    eventgain = gain(law, lambda x: dot(x,m)-dot(m,m) < -F(3,4))
    assert bybit >= rho and max(bybit, eventgain) >= p/48
    cells += 1
assert cells == 792 and 2*383**384 < 384**384

# All indicator pairs on a 3-cube, weights for the sign correlation 1/3;
# all single output signs obtained from that cube and a fair seed.
sets = [tuple(i for i in range(8) if z >> i & 1) for z in range(256)]
noise = [[2**(3-(i^j).bit_count()) for j in range(8)] for i in range(8)]
for I in sets:
    scores = [sum(noise[i][j] for i in I) for j in range(8)]
    for J in sets:
        n = sum(scores[j] for j in J)
        assert 64*n**4 <= 27**4*(len(I)*len(J))**3
for f in product((-1, 0, 1), repeat=8):
    lin = tuple(dot(f,col) for col in zip(*cube))
    A = dot(lin,lin)
    R = 64-A
    assert R >= 0 and 2*(8-max(map(abs,lin))) <= 11*R
    assert R*R+2*(A*A-sum(a**4 for a in lin)) <= 81*64*R
assert 22*13 <= 308 and 6*(1+72*308) <= 140000
print("conditional cells / noise comparisons / seeded fits", cells, 256**2, 3**8)

# Exhaust the signed-coordinate assignment geometry on three layers of size 2.
weights = [1,1,2,2,4,4]
def excess(rows):
    load = [0]*6
    for i,w in zip(rows, weights):
        load[i] += w
    return sum(max(0, a-b) for a,b in zip(load,weights))
for a in product(range(6), repeat=6):
    rows = list(a)
    initial = excess(rows)
    for j in (4,2,0):
        old = excess(rows)
        missing = [j,j+1]
        move = []
        for i in (j,j+1):
            if rows[i] in missing:
                missing.remove(rows[i])
            else:
                move.append(i)
        assert len(move) == len(missing) <= old and len(move) <= 30*initial
        for i,t in zip(move,missing):
            rows[i] = t
        assert excess(rows) <= (1+weights[j])*old
    assert excess(rows) == 0
# Shuffling a raw alternating word of length 32 into ones then zeros.
def nonlinear(t):
    return t-20*max(0,t-F(9,10))
M = 16
assert (nonlinear(F(1))+nonlinear(F(0)))/2-nonlinear(F(1,2)) == -1 < -F(4,M)
thinned = sum(comb(M,j)*nonlinear(F(j,M)) for j in range(M+1))/(2**(M+1))-F(1,4)
assert -F(4,M) < thinned < 0
print("load repairs / thinned signed loss", 6**6, thinned)

# Miniature cross checks: noncommuting a,b, w=ab, one transported color.
# Perturb column one of w and the datum. Use V multiplied by N=3.
a, b = (1,0,2), (1,2,0)
w = tuple(a[j] for j in b)
assert w == (0,2,1) and w != tuple(b[j] for j in a)
def move(pi,x):
    return tuple(x[pi.index(i)] for i in range(3))
def Vterms(arg):
    x,y,z = [tuple(arg >> (3*c+i) & 1 for i in range(3)) for c in range(3)]
    X,Y,Z = move(trial,x),move(w,y),move(w,z)
    v = [dot(X,move(a,y))-dot(move(b,x),y), dot(X,Y)-dot(x,y), dot(X,Z)-dot(x,z)]
    for j in range(3):
        v.append(sum(X[i]*(Y[i]-Z[i]) for i in range(3) if transported[i] == j)
                 -x[j]*(y[j]-z[j]))
    return tuple(v)
for trial, transported in product(permutations(range(3)), (w, (0,1,2), (1,2,0))):
    terms = [Vterms(mask) for mask in range(512)]
    V = [sum((1<<i)*v for i,v in enumerate(row)) for row in terms]
    assert (max(V) == 0) == (trial == w and transported == w)
    for mask in range(512):
        assert V[mask] == -V[mask ^ 504]
        total, part = 0, mask
        while part:
            total += V[part]
            part = (part-1)&mask
        assert V[0] == 0 and 4*total == V[mask]*(1<<mask.bit_count())
    for matrix in (3,6):
        badrows = 0
        for i in range(3):
            isbad = False
            for j in range(3):
                m = (1<<i) | (1<<(j+matrix))
                assert all(abs(v) <= 1 for v in terms[m])
                assert (V[m] == 0) == (not any(terms[m]))
                isbad |= V[m] != 0
            badrows += isbad
        assert badrows <= 4*max(V)
    guessed = [i for i in range(3) if transported[i] == i]
    false = sum(trial[i] != i for i in guessed)
    assert sum(move(trial,x)[i] != x[i] for x in cube for i in guessed) == 4*false
print("noncommuting/thinning mask tests", 18*512)

# Every good clique containing 0 in the cyclic embedding up to eight old letters.
for d in range(2,9):
    base, m = tuple(8**i for i in range(d)), 8**d
    diffs = {(a-b)%m for a,b in product(base,repeat=2) if a != b}
    replicas = [{(sign*(a-b))%m for a in base} for b in base for sign in (-1,1)]
    triples = {sum(p)%m for p in combinations_with_replacement(base,3)}
    assert len(diffs) == d*(d-1) and len(triples) == comb(d+2,3)
    def count(clique, options):
        assert any(clique <= copy for copy in replicas)
        return 1+sum(count(clique|{x}, [y for y in options if y>x and (y-x)%m in diffs])
                     for x in options)
    assert count({0},sorted(diffs)) == 1+d*(d-1)+2*d*(2**(d-1)-d)
# All signed scores -1,0,1 on three letters, two tags, posterior denominator 4.
# These are tests of the local Bayes inequality, not of the final table sizes.
pairs = list(combinations(range(6),2))
for cost in product((-1,0,1),repeat=3):
    W = dict(zip(combinations(range(3),2),cost))
    w = [W.get((i//2,j//2),0) for i,j in pairs]
    for draws in combinations_with_replacement(range(6),4):
        P = [draws.count(i) for i in range(6)]
        actual = max(8*(5+v)*min(P[i],P[j]) for v,(i,j) in zip(w,pairs))
        bound = 16*5+4*sum(P[i]*P[j]*v for v,(i,j) in zip(w,pairs))
        assert actual <= bound
even = [(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
d = F(9,16)
assert max(sum(i!=j for i,j in zip(x,y)) for x,y in product(even,repeat=2))*d/2 == d
assert d < F(3,4) < sum(min(sum(c),4-sum(c))*d/4 for c in zip(*even)) == F(27,32)
print("cyclic cliques through m0=8; one-site Bayes cases", 27*comb(9,4))

# A small digit geometry checks all carries; these lengths are NOT used in (12.6).
def digitcost(a,b):
    if a == b:
        return 0
    u = 4096 if (a-b)%4 else (0,-1,1,-1)[((a-b)//4)%4]
    return 2*(5*4096+u)
for a,b in product(range(64),repeat=2):
    assert digitcost(a,b) == digitcost(b,a) == digitcost((a+1)%64,(b+1)%64)

# Minimum entropy-remainder base and contraction under L -> L+16.
assert (2048+2)*2048**4 <= 2**128 and 129**5 < 2*128**5
assert F(3,1024)+F(401,2**16) < 1
# Boundary-scale algebra at large L, independent of constructing W itself.
A, lam, err = 2**10, F(1,2), F(1,32)
M = A**8
assert err+F(7,A) < lam/4
large = 0
for h,B,r in product((10**48, 2**350), (1,257,10**60),
                     (F(1,10**10), F(1), F(10**15))):
    D0 = 1024*(B+1)**2
    L = 2**16*(h+2)*(D0+h+1)
    delta = F(h+2,L)
    J = 2**20*D0**2*L**4
    U = 8*(J+1)*L**4
    t = h+L+U
    eta = F(1,8*(isqrt(t-1)+1))
    assert (t-h-L)//(8*L**4)-1 == J and J >= 5*D0 and J*eta > D0
    assert 66*h*delta <= 1 and (D0+399*B)*delta+F(1,L)+F(3*B**2,D0) <= 1
    for p in (F(1,L**2), F(1,L), F(1,3), F(1)):
        assert (p*(L+h)+F(1,L**4))/L <= p*(1+delta)
        assert F(J*(1+2*L),U) <= p/L
        assert 16*p*(delta+F(1,D0*L)) <= 32*p*delta
        assert p*(L-F(1,D0))-F(1,L**4) >= p*(L-2)
        assert (D0-F(1,L))/(D0+B) >= 1-F(B,D0)-delta
        for w in (-B,0,B,D0):
            dist = F(J+w,2)/(J+(1-p)*D0)
            assert abs(dist-F(1,2)) <= F(D0,J) < eta
    p = r/(L+h-3*M-A+A*lam/2)
    assert F(1,L**2) <= p <= 1 and p*(2*A+A*err+6) < F(1,10**12)
    assert F(1,t) < p*A*lam/8
    yes = p*(L+h-3*M-A)
    no = p*(L+h-3*M-A*(1-lam)-A*err-5)
    assert yes == r-p*A*lam/2 < r < r+p*A*lam/4 < no
    large += 1
print("fixed-cut scaling envelopes", large)
```
