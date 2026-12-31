## Theorem II-F. Exact finite checks beyond the asymptotic remainder

The half-log correction of SL5 has an unspecified bounded term. It cannot by itself determine the minimum number of whole bits at any fixed length. Here we give two direct calculations. The first distinguishes public randomization from a privately randomized archive; the second certifies a particular fixed binary width by taking a first moment under a product tilt. Both keep the locked feature model, not a lookup table of editable offsets.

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

### SF2. An exact large-block minimum in whole bits

In SL5 take $n=60\,000\,000$ fair signs, $x=1/4$ and $u=3/16$. In the singleton case use $D=n/2$, $b=1$, $\mathcal L=1/16$. Alternatively, in the simultaneous exactly protected case take $s=4$, $D=n$, $b=1/2$. Both have $c=1/4$, $z=1/2$. The minimum **binary fixed width**, in either case, is
$$
 \boxed{\qquad \left\lceil\log_2 N_n^*\right\rceil
          =11\,323\,325 .\qquad} \tag{SF2}
$$
It is the same with public tapes and stochastic encoders as with a deterministic archive. This is a finite existence result, **not** an exact label cardinality or a construction with a practical search time. The argument bounds the whole-bit optimum directly, rather than inserting a finite length into SL5's asymptotic remainder.

**Arithmetic used below.** Here $K$ denotes a bit count, not a read cap. Write $K=11\,323\,325$, $h=3n/4$, $P=\Phi(1/2)=\tfrac34\ln 3-\ln 2$, $\theta=(\ln 3)/2$, $J_0=\theta/4-P$. The controlling gap is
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
