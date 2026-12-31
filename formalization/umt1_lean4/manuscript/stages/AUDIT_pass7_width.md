# Pass 7 — independent audit of SF1 and SF2

**Disposition: pass within SL5's sign-only, no-extra-measurement model.** I reviewed the two additional results in [pass 6](AUDIT_pass6_finite.md), its [certificate](../repro/check_referee_finite.py) and their use of [SL1, SL3–SL5 and SL7](M3h_linear.md). I did not assume SL5's asymptotic remainder gives any finite estimate. The new [independent check](../repro/check_referee_width.py) imports no other verifier or data. This pass is about the finite results, not a re-audit of the bank law.

Scope matters. The hidden signs are iid and fair. The reader sees a label, source-independent public tape and any independent reader coins; the sender can have private coins. The upper limit on possible labels is uniform, not an entropy bound. The old sign criterion is **mean** correlation for a uniform independent query. The gain inequalities are **individual** for each selected site and both polarities. Updates can depend on the request but not the tape, realized signs or label; feature rows can depend on their record. The single-site leakage constraint is a **sum** over other sites. No additional nontrivial sign-equivariance of a deterministic codebook is imposed here. I would typeset the tilt as $\theta=(\ln 3)/2$ to remove any possible ambiguity.

## 1. Four labels

**Converse checks.** For every label of positive mass $w$ at a fixed tape let $p(X)$ be the probability of that label given the signs. The contribution to $\sum_i V_i$ is $\sum_i(E X_i p)^2/w$. Replace $p$ by $(p(X)-p(-X))/2$ in these inner products. Orthogonal projection gives a bound by the odd part's squared norm divided by $w$, at most $1/2$. This applies to a kernel and survives averaging over tapes. Equality in the second inequality requires $E(p-p^2)=E[p(X)p(-X)]=0$. With no tape and four labels, attaining $\bar V=1/2$ forces all four labels to be used, with probabilities zero or one at every word because the prior has full support. This does not say that every near-optimal private kernel is deterministic.

For $u=1/4$ write $t(v)=(\sqrt v-\sqrt{v-u})^2$. A prediction of energy $e$ has gain at most $2\sqrt{ve}-e$, so $v\ge u$ and $e\ge t(v)$. In particular SL3 forces $\sum_i t(V_i)/(t(V_i)+\mathcal L)\le2$. For $\mathcal L>0$ this summand as a function of $V_i$ is decreasing and convex by SL4, giving $t(\bar V)\le\mathcal L$; zero leakage is impossible at this rank. Four labels imply $\mathcal L\ge t(1/2)=H$. If $\mathcal L\le\sqrt{HJ}<.054<u$, then $\bar V\ge(u+.054)^2/(4\cdot .054)>27/64$. This beats $3/8$ and excludes three or fewer positive cells. The four-cell necessary tests follow by substituting the cell means; in particular mean old correlation is at most $\sum_{A,i}|s_i(A)|/64$, not a per-site requirement.

**Different exhaustive search.** I tested for omitted isometry classes by not quotienting by any cube symmetry at all. Use scale $d=\operatorname{lcm}(1,\ldots,16)$. For each nonempty mask, remove its lowest word, add that word's sign vector to the previously computed sums and tabulate $P(A)=d\sum_i s_i(A)^2/|A|$. With $U_j=\max_{|A|=j}P(A)$ let
$$
B(1,k)=U_k,\qquad B(m,k)=\max_{1\le j\le k-m+1}[U_j+B(m-1,k-j)] .
$$
This upper bounds the remaining sum for any $m$ cells on $k\ge m$ words, since it ignores compatibility. At each node try every subset containing the least remaining word as next cell. Skip if too few words remain or if the known sum plus this upper bound is below $27d$. At two cells the second is forced. Every unordered partition with sufficient power occurs once: the next cell is uniquely determined by which contains that least word. This gives the following counts **before** geometric rejection, not the representative counts from pass 6.

| Filter applied successively | Remaining |
|---|---:|
| Four nonempty cells, total power $\ge27d$ | 36,814 |
| Also total absolute signed counts $\ge32$, each $V_i\ge1/4$ | 3,568 |
| Distinct sorted power profiles | 19 |
| Partitions on the single critical profile | 96 |

For each of the other 18 profiles I used
$$
\frac{t(v)}{t(v)+L}=\frac{u^2}{u^2+L(2v-u+2\sqrt{v(v-u)})}
$$
with an **upper** square root at $L=.054$. Every lower sum exceeds $2.01782$, ruling out those profiles at every smaller budget. At $(3/8,3/8,1/2,1/2)$, clearing the positive denominators yields $HJ\le\mathcal L^2$. Thus the second search confirms the exact obstruction, including the endpoint.

**Attainment checks.** The four listed cells partition all 16 words; each site has mean absolute posterior $1/2$, and the powers in order are $1/2,1/2,3/8,3/8$. Scaling the mean by $\alpha=1-\sqrt{1-u/v}$ gives gain $v(2\alpha-\alpha^2)=u$ and energy $v\alpha^2=t(v)$. These energies are $H,H,J,J$. The first two scales are below $.3$, the others below $.5$, and $.8<(H/J)^{1/4}=d_0<1$. Hence the two rows per coordinate obey the norm cap after division by $\rho d_0,\rho$, respectively. Only the partner leaks: acting at the first gives $Jd_0^2$, acting at the second gives $H/d_0^2$, and both equal $\sqrt{HJ}$ for either polarity. The old branch remains immutable. The square checks enclose $\sqrt{HJ}$ between $.05360317934095$ and $.05360317934097$. For the public construction, conditioning on the complementary-pair choice and label gives either revelation or zero mean; pooling over the tape gives $V_i=1/2$ and old correlation $1/2$ for every site. Equal-length paired updates give leakage $H$ without tape-dependent updates. Together with the equality argument this excludes attainment of $H$ by private randomness alone; it does **not** assign an exact private optimum. Direct minimization over every pair and triple of old vote vectors gives total distances 20 and 16, respectively. Thus the three-to-four label statement at $1/16$ also holds without coins.

## 2. Large-block converse

For both versions $u=3/16$, $x=1/4$, $c=1/4$ and $z=1/2$. In the singleton case $B_D=1/16$. With exact protection the largest four squared caps sum to at most $b^2=1/4$, so their average and hence the full average is at most $1/16$. In both cases $t(\bar V)\le1/16$ by SL4 or its convex energy argument, giving $\bar V\ge1/4$. Here $n=60\,000\,000$ **signs**, $K=11\,323\,325$ **bits**, $P=(3/4)\ln3-\ln2$. The independent gap enclosure is
$$
-.313081834920182623<K\ln2-nP-\tfrac12\ln n<-.313081834920182622 .
$$
The converse contradiction in log space at $2^{K-1}$ labels has margin greater than $.006229$.

**Checking uniformity in the score vector.** At a fixed tape, each label has one vector $v$ of posterior means, arbitrary on null labels. For its score $S_v=\theta\sum_i(2v_iT_i-v_i^2)$, use the fair input distribution **without conditioning on selection of that label**. Tilt by $e^{S_v}$; signs remain independent. For $t=|2\theta v_i|$, $F(t)=\ln\cosh t-t^2/(4\theta)$ is maximal at $\theta$: $\tanh t/t$ decreases on positive $t$ (differentiate, or use that it averages the decreasing $\operatorname{sech}^2$) and $\tanh\theta=1/2$. The maximum is $\theta/4-P$. Instead of testing the endpoint log moments I used
$$
-F''(t)\ \ge\ 1/\ln3-(1+.53^2/2+.53^4/24)^{-2}>.145
$$
on $[.53,.57]$. Both endpoints are more than $.019$ from $\theta$, so the gap there exceeds $.145(.019)^2/2>1/40000$ and cannot decrease farther out. With fewer than $.96n$ coefficients inside, this yields a penalty at least $60$ in the log moment. The positive-part tilted integrand is at most one and $ne^{-120}<1$.

**Potential failure at the lattice threshold.** Inside the window, oriented tilted probabilities lie in $(.72,.76)$; subtracting $.96(3/4)$ and dividing by $.04$ indeed gives valid residual probabilities. The independent $.96$ choices on $m\ge .96n$ indices fail to give $L\ge.90m$ active signs with probability below $11/m$ by Chebyshev. Condition on the active set, all other signs and an independent ordering, **not** on its binomial cut count. For a given cut size the ordering supplies a uniform subset before conditioning on the ordering, as required by iid Bernoulli signs. Each extra positive sign increases the score by at least $1.06$. Only the first strictly positive excess $y$ may be below one; retain that term exactly before using monotonicity on the rest. With $r=e^{-1.06}$ and $a=1.06r/(1-r)<.564$ the unweighted sum is at most $e^{-y}(y+a)/(1-r)\le e^{a-1}/(1-r)<.9895$. Equality to the threshold contributes zero. No continuity or equal-coefficient hypothesis is used.

For the mode mass, the differences of $A_l$ bound the remaining tail by $\sum_{k\ge l}1/(12k(k+1))=1/(12l)$. I obtained $.9189<A<.9198$ both from $l=100$ and $128$. The binomial successive ratio $3(L-k)/(k+1)$ puts each mode $k$ within one of $3L/4$. At $p=k/L$ the point mass is maximal over parameters, bounded by $e^{-A+1/(12L)}/\sqrt{Lp(1-p)}$. Since $L\ge.864n>50\,000\,000$ this is below $.925/\sqrt L$. Including the exceptional probability, even replacing $.9895$ by one, the coefficient of $n^{-1/2}$ is below $.996621$. This proves the required SF2b for every real threshold in both cases.

Only now consider assignment: the assigned mean score is $\theta\sum_i V_i\ge n\theta/4$ after averaging over tapes, since $E(T_i v_i)=E(v_i^2)$. For any realized input, tape and private coin, assigned score minus $q$ is at most the sum over labels of $(S_v-q)_+$. This validates the label summation even for randomized assignments; a per-tape lower bound on assigned mean is neither needed nor implied. Taking $q=n\theta/4-1$ yields $1\le N e^{1-nP}/\sqrt n$, excluding every width below $K$.

## 3. Large-block achievability and arithmetic

* The list size is $N=2^K-1$; its entries are independent (duplicates allowed), plus one fallback. The gap gives $Ne^{-nP}/\sqrt n>.73$ even replacing $1-2^{-K}$ by $1-2^{-12}$. The central point probability lower bound follows from $A_h+A_{n-h}-A_n<.92$, $e^{-.92}>.398$ and $\sqrt{3/16}<.434$. For the ratios I used one bound rather than each product: the minimum of $1,3(n-h-9)/(h+10),(h-3)/(3(n-h+4))$ raised to the tenth power exceeds $.999$. These bound all adjacent factors after removing $3^{-j}$ for $-4\le j\le10$. The resulting scaled point masses exceed $(2/3)3^{-j}$. Truncating the geometric sum at 10 loses at most a fraction $3^{-5}$ for starts $j\le6$.
* With $M_j=e^{-.995\cdot3^{-j}}$, the lower sum $6-\sum_{j=-3}^{6}M_j-nM_{-4}$ exceeds $.02038497781474$. If the best nonfallback word reaches $h-4$, the four negative layers correspond to strict misses at $h,h-1,h-2,h-3$. On fallback the extra debit $n$ covers the entire loss even when layers are counted too. The rule including ties by index and all-plus fallback is invariant under coordinate permutations. Therefore every site's expected agreement is above $3/4+1/(100n)$.
* A single changed entry can only affect inputs within the qualifying set of one of the two versions. For a fixed entry this proportion is at most $2^n3^{4-h}=3^4e^{-nP}$ by the fair-input exponential moment. The agreement **indicator**, unlike a signed correlation, changes by at most one. Thus the conditional-expectation increments on exposing entries are bounded by $2p_0$ and pairwise orthogonal by iterated conditioning. Their variance sum is at most $4Np_0^2$. The simultaneous union bound in SF2 is below one even using $n^4$ in place of $n^{7/2}$: $4\cdot10^4\,3^8 n^4<2^{132}<e^{nP}$. One deterministic list suffices for all sites. No claim of feasible search time follows.
* Agreement at least $3/4$ gives correlation at least $1/2$ and gain at least $2cz-c^2=3/16$. In the singleton case pair sites on each parameter axis with signed update magnitude $\rho$ and row magnitude $c/\rho$, giving leakage $c^2=1/16$. For exact protection use distinct axes, magnitude $\rho/2$ on at most four selected axes and row magnitude $2c/\rho=b/\rho$. Unselected outputs remain zero. Both choices use the immutable vote and no record-dependent update. This yields the same **minimum whole-bit width** in both regimes and for deterministic or public/stochastic encoders, not an exact label cardinality.

**Independent enclosure method.** The grid is $2^{-160}$. For a positive rational, scale by powers of two into $[1,2]$ and use $-\ln(1-r)=\sum_{j\ge1}r^j/j$, $r=1-1/x\in[0,1/2]$. Round powers and quotients outwards. After 136 terms the tail is at most $2^{-136}/137$ by a geometric sum. For $e^{-t}$, $0\le t\le128$, take alternating degrees 29 and 28 at $t/128$ and square positive intervals outward seven times. The alternating bounds hold because term magnitudes decrease. Integer-square brackets certify all root enclosures. No floating-point approximations or access to the enormous list are required.

**Replay.** Both commands below also passed with the two site-suppression flags removed. The checks verify finite arithmetic, not the analytic reasoning on their own.

    python -B -s -S -X utf8 repro/check_referee_finite.py
    python -B -s -S -X utf8 repro/check_referee_width.py

    PASS SL5-SL7/SF1-SF2 | 8192 mixed records, 384 representatives, 13588 splits, 64 candidates, 19 power profiles; exact width 11323325 bits at n=60000000
    PASS SF1-SF2 re-audit | 36814 power-qualified partitions, 3568 candidates, 19 profiles, 96 on critical profile; 11323325 bits at 60000000 signs
