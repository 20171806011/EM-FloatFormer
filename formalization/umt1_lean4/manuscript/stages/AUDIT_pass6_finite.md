# Pass 6 · Independent audit of locked finite archives

**Disposition: SL5–SL7 pass with their scope and the clarifications below.** I used the locked real-linear feature model of SL1–SL4, not a per-label trainable parameter. I checked the interface to AR1K, FW4/FW5 and the concentration in GE9, not the entire upstream archive proof. I found no need to assume an open tail. SF1 and SF2 below are **additional results for separate review**, not needed to repair SL5–SL7.

| Snapshot | SHA-256 at inspection |
|---|---|
| stages/M3h_linear.md | 107C930604FF26BBF04E08DAF321BE3CA9602A472E3E2EBF8EB0DF20988C60D2 |
| stages/M2e_faces.md | CB39D9CC92592AFF973B950C82A2B3636A39491B1A31D63E06E7C1B81D6A3BE2 |
| stages/M2c_cushion.md | B9D404988E503248C24D711F4FD0D318A265A54B00B147B621CD359620C2EBDE |
| stages/M2b_archive.md | D5B2B82B8399DEFC43C73465EABD9EF41A299E9F19F5C49E88BCB98582D32058 |
| repro/check_linear.py | E8BFF92D3635B08FCE714FFF82CA08B9999B9C28B52A1A59343970FBB6A2F1B3 |

## Findings on the submitted statements

**Rank and energy.** In SL1 there is one feature map per site and one common vector for a request. The singleton rank argument and averaging over independently signed requests both require the feature map not to change with the request. This hypothesis is explicit. With posterior mean $m$ and prediction $g$ of energy $d^2$, the improvement is $2\operatorname{Re} E(\overline m g)-d^2\le2\sqrt V d-d^2$. If $u>0$ is required then $V\ge u$ and $d^2\ge t(V)$, where $t(v)=(\sqrt v-\sqrt{v-u})^2$. The pointwise cap needed at that site is at least $\sqrt{t(V)}$. In the simultaneous case, the mean of the largest $s$ squared caps bounds the mean of all of them, and Jensen gives $t(\bar V)\le b^2/s$. In the singleton case, trace comparison has the direction in SL3: the squared projection of $e_i$ is at least the squared cosine with column $i$. It gives a bound on $\sum d_i^2/(d_i^2+\mathcal L)$, not a bound on $\sum d_i^2$. Jensen must be applied in $V_i$, not energy. SL4 differentiates the right function with the correct signs. In both cases $t$ decreases continuously from $u$ and the inverse relation is $v=(u+t)^2/(4t)$. The extra maximum with $x$ follows by Cauchy–Schwarz, and $z=1$ indeed forces the entire word as a function of label and tape.

**Converse.** For each fixed tape, the possible posterior vectors are fixed before evaluating their scores on an independent uniform test word. Conditional on the actual assigned label the word would not be uniform. SL5 does not make this mistake. Each tilted coefficient $2\theta v_i$ is uniformly bounded, and the single-letter log moment attains its maximum $J_0>0$ at $\pm z$ by the ratio derivative. For small coefficients the slack is uniformly positive, since $z$ belongs to a compact interior set. Otherwise the independent mixture in GE9 makes a positive fraction of the coefficients fair, except on probability $O(1/n)$, and bounded away from zero in absolute value. The antichain argument gives the required uniform local-mass bound for the weighted sum under the tilt. Integrating the tail of the maximum over labels above $n\theta z^2-1$ thus gives the half-logarithm. This argument is uniform in the encoder kernel and in the number of public tapes, and nowhere assumes a uniform fiber.

**All-coordinate deterministic upper bound.** The first admitted lattice score at level $j$ is less than $nz+6-j$, a strict inequality even when $nz+4-j$ itself is attainable. The binomial point-mass estimate follows by changing measure from its own mode. Its elementary $1/(4\sqrt n)$ lower bound uses variance at most $n/4$ and the at most $2\sqrt n+1$ integers in a radius-$\sqrt n$ interval. The lower bound on $\Phi'$ applies to the downward moves $j\ge6$; the remaining finitely many use the uniform upper derivative bound. The cutoff is needed: the positive shortfall expectation of the selected score is bounded by the unit layers up to $J$ and worst loss on the remaining miss event, including the fallback. The chosen tie rule is by **list index**, not coordinate, so the per-position expected correlations agree. On changing one entry, a different winner is possible only where the old or new vector passes the cutoff. Hence a conditional-mean exposure increment is bounded by $4p_n$ and the variance bound is valid even though the coordinate scores are dependent and the list is exponentially large. The union of all failure probabilities is $O(n^3 Np_n^2)=o(1)$ on the stated compact sets. Once a list succeeds it is frozen before encoding; neither the order nor the offset is selected by the reader. Both constructions use actual fixed row features and a single vector per request. The rank-$D$ construction uses $c^2\le B_D$ and the simultaneous construction uses $c^2\le b^2/s$. Neither calls for separate hidden-word controls.

**SL5b scope.** The zero-price criterion is an iff for the leading per-sign function at fixed parameter values. For moving parameters the conclusion should be the expansion with varying $z$, not an iff requiring eventual equality of the two amplitudes. For instance $x=\sqrt u=1/2$, $s=1$, $b_n=1/2-1/n$ for large $n$ gives strictly positive $\Phi(z_n)-\Phi(x)$ at every length but a zero limit. This is only a wording clarification.

**SL6 interface.** The deployed primary cap of FW1 must be present, in particular $D_{\rm dec}\le b_{\rm AR}+\tau\le e_*-\gamma$ and $q\le b_{\rm AR}+\tau$; the $b$ in the feature cap $\rho\sigma$ is not this bank parameter. Proximity of $(p,q)$ alone does not charge the local tree. For small $k_0=\min(n,\max(1,k))$ outside FW5's construction one can store both banks exactly, since $f_n(k)$ is then bounded below. Enlarging the record by the banks and any independent encoder presentation background replaces each sign power by a no-smaller value. Side and fresh reader coins are independent; the frozen vote itself cancels after taking the modulus. Conditional subadditivity then charges at least $n\Phi(z)$ to $H(M|S,R^+)$; inserting this at the **same** background into FW4 is valid. No change is made to the implemented stopping or signal law. The reverse product scheme does not need to infer the latent calibration sign from its own request. There is no claimed additive half-logarithm on top of an unknown sharp bank remainder.

**SL7.** Orthogonal projection onto all $n$ fair signs is appropriate since the odd part of a label-probability function preserves each of its first-order coefficients. The inequality uses $0\le p_m\le1$, not a uniform-fiber assumption. For an independent proof of the old optimum, the expected Hamming distance to the closest of three centers on the four-cube is
$$
 2-\frac14\sum_{i<j} E|S_{d_{ij}}|,
 \quad\text{if }S_l \text{ is the sum of } l \text{ independent fair signs}
$$
where $d_{ij}$ are the pairwise Hamming distances. Indeed write the distances $D_i$. By antipodal symmetry $E\min_i D_i=2-\tfrac12 E(\max_i D_i-\min_i D_i)$. The range of three numbers equals half their sum of pairwise absolute differences, and $D_i-D_j$ is a sum of $d_{ij}$ fair signs. At least one pairwise distance is at most two as their sum is at most eight. For $l=0,1,2,3,4$ the absolute means are $0,1,1,3/2,3/2$, giving a total at most four, attained at distances $(1,3,4)$. Thus the minimum is one error per word. For two centers the corresponding expression is $2-\tfrac12 E|S_{d_{12}}|\ge5/4$. Three labels are necessary and sufficient. For the revised target the power cut forces four labels; the submitted public permutation and rank-two frame work. The next section shows that no seed is even necessary at this leakage budget.

## Additional finite results

### SF1. Four labels: the exact price of withholding a public tape

Keep the four-site SL7 singleton example, now minimizing the allowed leakage with at most four labels. Thus $n=4$, $D=2$, $x=1/2$, $u=1/4$ and $b=1$. Put
$$
 H=\frac{3-2\sqrt2}{4},\qquad J=\frac{2-\sqrt3}{4}.
$$
For a deterministic archive with no public tape, and for archives allowing public tapes respectively, the sharp budgets are
$$
 \boxed{\quad \mathcal L_{\rm det}=\sqrt{HJ},\qquad
             \mathcal L_{\rm pub}=H .\quad} \tag{SF1}
$$
In particular $.05360317934095<\mathcal L_{\rm det}<.05360317934097<1/16$, so the three-to-four label change in SL7 holds even without any coins. Private encoder randomization without a public tape cannot attain $\mathcal L_{\rm pub}$.

**Public optimum.** The antipodal bound gives $\bar V\le1/2$. SL4 yields $\mathcal L\ge t(1/2)=H$. Store two of the four signs, using the public tape to choose each of two complementary pairs with probability $1/2$. Each site's posterior is now its sign half the time and zero otherwise. Its mean absolute value and second moment are both $1/2$. Use the posterior vote and SL4's construction.

**Deterministic achievement.** Index words by the integers $0,\ldots,15$, with site one the least significant bit and signs $-1,+1$ corresponding to bits $0,1$. Partition them into
$$
 \{2,3,6,11\},\quad\{8,10,12,14\},\quad
 \{5,7,13,15\},\quad\{0,1,4,9\}.
$$
Each site has mean absolute posterior $1/2$, so the old vote meets its target. Posterior powers are $(1/2,1/2,3/8,3/8)$. Set
$$
 f_i=m_i\big(1-\sqrt{1-u/V_i}\big),\qquad d=(H/J)^{1/4}.
$$
Each prediction gives the required gain, with squared energies $H,H,J,J$. Pair sites $1,3$ on one coordinate and $2,4$ on the other. On a pair $i,i+2$ use updates of norm $\rho d,\rho$ respectively along its coordinate, with sign set by the polarity. Take the corresponding feature coefficients $f_i/(\rho d), f_{i+2}/\rho$ on that coordinate and zero on the other. Since $.8<d<1$ and $|f_i|<.3$ for the first two sites, the bounds hold. Each leakage is either $H/d^2$ or $Jd^2$, both $\sqrt{HJ}$.

**Deterministic converse, including a finite partition certificate.** It suffices to consider $\mathcal L\le\sqrt{HJ}<.054$. Then SL4 gives
$$
 \bar V\ge \frac{(u+.054)^2}{4\cdot .054}>\frac{27}{64},
$$
since the inverse power decreases up to $\mathcal L=u$. SL7 excludes fewer than four cells. The remaining finite calculation uses only the following necessary conditions on the four nonempty cells. Write $s_i(A)=\sum_{X\in A}X_i$. Then
$$
 V_i=\frac1{16}\sum_A\frac{s_i(A)^2}{|A|}\ge\frac14,\qquad
 \sum_{i,A}|s_i(A)|\ge32,\qquad
 \sum_{i,A}\frac{s_i(A)^2}{|A|}\ge27,\qquad
 \sum_i\frac{t(V_i)}{t(V_i)+\mathcal L}\le 2 .
$$
The first three follow from individual gain, mean old reliability and mean power. The last follows from SL3 because every site's needed energy is at least $t(V_i)$.

Here is the full enumeration rule, implemented in `repro/check_referee_finite.py`. For each nonempty subset $A$ of the sixteen words compute its four signed counts, its contribution $P(A)=\sum_i s_i(A)^2/|A|$, and the maximum $U_l$ of $P$ for each size $l$. Use integer scale $\operatorname{lcm}(1,\ldots,16)$. Enumerate the largest cell first, of size $4$ to $13$, retaining one mask per orbit of bit permutations and XOR translations (384 representatives). These symmetries preserve the conditions up to coordinate permutation. Enumerate the other three sizes in nonincreasing order, positive and no larger than the first, summing to the remaining size. If at the first or second cell the sum of the known contributions plus the remaining $U_l$ is below 27, skip. Otherwise choose the remaining subsets successively in the complement, ordering tied sizes among the last three by increasing mask. These steps test 13,588 ordered splits, with harmless repetitions up to symmetry. The first three conditions leave 64 candidates in 19 sorted power profiles. For each profile except $(3/8,3/8,1/2,1/2)$, the last sum at $.054$ exceeds $2.01$, using integer-square bounds of width $10^{-33}$ in computing $t$. At the remaining profile the test reads
$$
 2H/(H+\mathcal L)+2J/(J+\mathcal L)\le2
 \quad\Longleftrightarrow\quad \mathcal L^2\ge HJ.
$$
This completes the deterministic proof.

Finally equality in the public lower bound would force equality in SL7. At a single tape this requires every used label probability function to be zero-one valued: the nonnegative losses from $p_m^2\le p_m$ and $p_m(X)p_m(-X)\ge0$ in the odd-part proof must vanish. Thus a private stochastic kernel without a public tape attaining that bound would already be deterministic, ruled out above. $\square$

### SF2. An exact large-block count in whole bits

In SL5 take $n=60\,000\,000$ fair signs, $x=1/4$ and $u=3/16$. In the singleton case use $D=n/2$, $b=1$, $\mathcal L=1/16$. Alternatively, in the simultaneous exactly protected case take $s=4$, $D=n$, $b=1/2$. Both have $c=1/4$, $z=1/2$. The minimum **binary fixed width**, in either case, is
$$
 \boxed{\qquad \left\lceil\log_2 N_n^*\right\rceil
          =11\,323\,325 .\qquad} \tag{SF2}
$$
It is the same with public tapes and stochastic encoders as with a deterministic archive. This is a finite existence result, **not** an exact label cardinality or a construction with a practical search time. The argument bounds the whole-bit optimum directly, rather than inserting a finite length into SL5's asymptotic remainder.

**Arithmetic used below.** Write $K=11\,323\,325$, $h=3n/4$, $P=\Phi(1/2)=\tfrac34\ln 3-\ln 2$, $\theta=\ln 3/2$, $J_0=\theta/4-P$. The controlling gap is
$$
 -.314<K\ln2-nP-\tfrac12\ln n<-.313 . \tag{SF2a}
$$
For $l\ge1$ put $A_l=\ln(l!)-(l+1/2)\ln l+l$. At $v=1/(2l+1)$ the log expansion gives
$$
 A_l-A_{l+1}=\sum_{j\ge1}\frac{v^{2j}}{2j+1}
 \in\left(0,\frac{1}{12l(l+1)}\right].
$$
Hence $A_l$ converges to a number $A$, $0<A_l-A\le1/(12l)$, and evaluation at $l=100$ gives $.9189<A<.9198$. This suffices for all factorial estimates.

For clarity, every strict scalar decimal inequality in this proof uses the rational bounds in `repro/check_referee_finite.py`. To reproduce them, shift each positive logarithm argument by powers of two into $[1,2]$ and use $2\sum_{j=1,3,\ldots,95}r^j/j$ with $r=(a-1)/(a+1)$, adding at most $2r^{97}/(97(1-r^2))$. For $0\le a\le128$ enclose $e^{a/256}$ by its through-degree-14 Taylor sum plus between zero and twice the next term, then square outwards eight times. Take reciprocals for negative arguments. Use outward integer grid $10^{-33}$ after the positive unit-interval log series and at each squaring and reciprocal, and integer squares on the same grid for square roots. Log comparisons of large probability bounds avoid evaluating a large exponential.

**Converse: a first-moment bound on weighted chains.** For SL5's fixed command $v\in[-1,1]^n$ write $S=S_v=\theta\sum_i(2v_iT_i-v_i^2)$. We prove, for every threshold $q$,
$$
            E(S-q)_+\le n^{-1/2} e^{nJ_0-q}. \tag{SF2b}
$$
Tilt the fair signs by $e^S/Ee^S$. The single-coordinate log moment at $t=|2\theta v_i|$ is $F(t)=\ln\cosh t-t^2/(4\theta)$. It is at most $J_0$, increasing up to $\theta$ then decreasing by SL5. For $t$ outside $[.53,.57]$ it is at most $J_0-1/40000$ by testing the two endpoints. Writing $E_*$ for the tilted expectation,
$$
 E(S-q)_+=e^{-q}E(e^S) E_*[(S-q)_+e^{-(S-q)}].
$$
If fewer than $.96n$ absolute coefficients are in the interval, the log-moment gap is at least $60$, and $e^{-60}<n^{-1/2}$ suffices since the last integrand is bounded by one.

Otherwise let $m\ge.96n$ be the number in the interval. Orient each of those signs so its coefficient is positive. Its tilted positive probability $1/(1+e^{-2t})$ is between $.72$ and $.76$, so it can be sampled as a biased sign of positive probability $3/4$ with probability $.96$, and as a residual sign otherwise. Use independent mixtures. The number $L$ of active biased signs has mean $.96m$ and variance $.96\cdot .04m$, so $\Pr_*(L<.90m)<11/m$.

Condition on the active indices and all other signs. The positive subset on the active indices is the first $B$ elements of a uniform ordering, with $B$ an independent binomial of parameters $L,3/4$. If $L\ge.90m$, then $L\ge .864n>50\,000\,000$. The greatest point probability of $B$ is at most $.925/\sqrt L$. Indeed by successive mass ratios a mode has frequency $p$ within $1/L$ of $3/4$. The probability of that count is at most its probability at parameter $p$, which by the $A_l$ formula is at most
$$
 \frac{\exp[-A+1/(12L)]}{\sqrt{L p(1-p)}}\le
 \frac{.4}{\sqrt{L\cdot .75001\cdot .24999}}<\frac{.925}{\sqrt L}.
$$

On a fixed ordering, successive scores are separated by at least $w=1.06$. If the first strictly positive value of $S-q$ is $y$, the remaining positive values are at least $y+jw$ for $j\ge1$. The function $u e^{-u}$ decreases for $u\ge1$. Therefore with $r=e^{-w}$ the **sum** of the last integrand over all count choices is at most
$$
 \sum_{j\ge0}(y+jw)e^{-(y+jw)}
 =\frac{e^{-y}}{1-r}\left(y+\frac{wr}{1-r}\right)
 \le \frac{\exp[wr/(1-r)-1]}{1-r}<1 .
$$
For the last inequality $r<.347$, $wr/(1-r)<.564$ and $e^{-.436}<1-r$. The sum is zero if the score never exceeds the threshold. Multiplying by the greatest point probability, and allowing the exceptional active counts, gives
$$
 E_*[(S-q)_+e^{-(S-q)}]\le
 \frac{.925}{\sqrt{.864 n}}+\frac{11}{.96 n}<n^{-1/2}.
$$
This proves SF2b.

For a fixed public tape take $q=n\theta/4-1$ and sum SF2b over the label vectors, then integrate over the tape. Since the assigned score has expectation at least $n\theta/4$ by SL5, $1\le N e^{1-nP}/\sqrt n$. For $N\le2^{K-1}$ this contradicts SF2a since $-.313+1-\ln2<0$.

**Deterministic upper bound with no extra label.** Draw $N=2^K-1$ independent uniform sign words of length $n$ and reserve one all-plus fallback. Score by number of agreements. Select a word having the most agreements if that number is at least $h-4$, otherwise select the fallback. Ties use list index. For any fixed input a candidate's agreement count $Y$ is binomial with fair trials. First $Ne^{-nP}/\sqrt n>.73$ by SF2a. At $h$,
$$
 \Pr(Y=h)=\frac{\exp[-nP+A_n-A_h-A_{n-h}]}{\sqrt{3n/16}}
 \ge\frac{.398\,e^{-nP}}{.434\sqrt n}
$$
since $A_h+A_{n-h}-A_n<.92$. For integer $-4\le j\le10$ the finite products of the adjacent ratios $(n-l)/(l+1)$ give
$$
 \binom{n}{h+j}/\binom{n}{h}>.999\cdot 3^{-j}.
$$
Thus $N\Pr(Y=h+j)\ge (2/3)3^{-j}$. Summing from $j$ through $10$ gives $N\Pr(Y\ge h+j)\ge .995\cdot 3^{-j}$ for $-4\le j\le6$. By independence of the list entries, the probability that all their scores are **below** $h+j$ is at most $M_j=\exp(-.995\cdot3^{-j})$. For the selected agreement count $Y_*$ this yields
$$
 E[Y_*-h]\ge
 \sum_{j=1}^6(1-M_j)-\sum_{j=-3}^{0}M_j-n M_{-4}>1/100.
$$
Indeed below the fallback threshold we have bounded the loss by $n$; the other four negative layers have the stated miss probabilities.

By symmetry the expected agreement probability at each site, as a function of the random list, is above $3/4+1/(100n)$. Replacing one entry changes this probability by at most $2p_0$, where $p_0=3^4e^{-nP}$. For a fixed entry only that proportion of uniform inputs can reach $h-4$, by the moment $E 3^Y=2^n$; include both replaced vectors. The variance of the site's agreement probability over lists is therefore at most $4Np_0^2$ by SL5's orthogonal-increment argument. The probability some site has agreement below $3/4$ is at most
$$
 n(100n)^2\,4Np_0^2\le4\cdot10^4\,3^8 n^{7/2}e^{-nP}<1
$$
by Chebyshev, a union bound and SF2a. A single deterministic list thus gives correlation at least $1/2$ at every site. Use the specified SL5 features with $c=1/4$. They give gain at least $3/16$, the old votes meet the reliability bound, and the requested leakage or exact protection holds. There are at most $2^K$ labels, completing the proof. $\square$

## Reproducibility note

I ran `python -B -s -S -X utf8 repro/check_linear.py`, `python -B -s -S -X utf8 repro/check_referee_finite.py` and `python -B -X utf8 repro/check_referee_finite.py`. The final independent certificate at SHA-256 `9733840C78BDF385A2FFEC413792F134E69919DBB8FC00B1A24C81B5F4B68C72` has 56 static assert statements, a top-level optimization guard, no floating-point or complex literals, and no import from the author checks. Its output:

    PASS SL5-SL7/SF1-SF2 | 8192 mixed records, 384 representatives, 13588 splits, 64 candidates, 19 power profiles; exact width 11323325 bits at n=60000000

An initial draft run used a mistyped representative subtotal (364 in the assertion, not in any enumeration rule). I corrected this to 384 after summing the independent orbit counts by sizes $4,\ldots,13$, respectively $19,27,50,56,74,56,50,27,19,6$. The enumeration and thresholds were unchanged. The 8,192-record check tests conditioning and vote cancellation; it does not prove the asymptotic AR1K theorem. The SF facts use finite inequalities and the displayed analytic arguments; this program neither constructs the codebook of SF2 nor searches it.

