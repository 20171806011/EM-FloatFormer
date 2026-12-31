# UMT-1 / Pass 3 — finite fibers, arbitrary laws, and joint calibration

**Verdict.** The weighted thinning argument, sharpened marker, nonuniform successor weight, modal path, and the **displayed** RA8 inequality pass. The half-log entropy loss in AR1C is necessary, uniformly on the stated rectangle. A different proof of the modal estimate and a quantitative two-sided equality construction are below. I found **one scope trap in the sentence following RA8**: a depth/error requirement alone does not buy its optional positive depth term throughout the rectangle. It must include the rate neighborhood and the information restrictions of AR1K. This issue does not affect any term inside the displayed RA8 maximum.

The review concerns §§3, 5, 6 of `stages/AUDIT_pass2_archive.md` and their staging in `stages/M2d_fibers.md`, with AR1K, AR1C, AR4, AR6.3, AR8a/+, AR9a/b, GE1 and FW4 as interfaces. Snapshot SHA-256s:

|Input|SHA-256|
|---|---|
|`stages/AUDIT_pass2_archive.md`|`63DFAC1045E4093C6F9C4846D36D3523A96E83ABE8B6B601D37EBF19A40E6B6C`|
|`repro/check_review_archive.py`|`7D751014245BD6286276E5CEBFB9A7EBE8DCDDD639353E48D222FBB2F3271AEB`|
|`stages/M2b_archive.md` at first reading|`6B8241D5D768B6B5C82E5E54914D2F3BA532E06433CA3B2EA8B103E5C7891C6B`|
|`stages/M2b_archive.md` after exchangeability clarification|`D5B2B82B8399DEFC43C73465EABD9EF41A299E9F19F5C49E88BCB98582D32058`|
|`stages/M2d_fibers.md` (including the optional sentence)|`0492CF19479074C3F411DBC55CE31DE1911EA210B1394D671563FC721D961B5F`|

## 1. RA8: the conservation identity passes; the optional depth term needs its neighborhood

**Suggested edit, line 228 of this snapshot.** “For fixed $\gamma>0$, additionally restrict $(p,q)$ to the intersection with the neighborhood in AR1K. If the primary reader is simulable from $W^+$ in the AR1K probe model with error $\le e_*-\gamma$ and pathwise budget $k$, then the maximum can also include $c_\gamma\ln(e k_0)/k_0$.” At $k=0$ a one-probe cap suffices; if $k>n$, read all distinct positions, then simulate. Extra correlated records are not supplied to that reader for free.

**Why the restriction is essential.** Use $p=.17241$, $q=.06237$ and $\gamma=10^{-5}$. The independent root brackets
$$
 .110027<d<.110029,\qquad .062378<b<.062380
$$
give $2q(1-p)+\gamma<2b(1-a)=e_*$. Take a rational one-letter law with $\Pr(F=1)=(p-q)/(1/2-q)$, $X\mid F=0$ of bias $q$, $X\mid F=1$ fair, $Y=FX$ followed by an independent $q$ flip. The law given $F$ is symmetric in the words. Each marginal bias is $p$, the predictor $FX$ for $Y$ errs at rate $q$, and copying errs at $2q(1-p)$. Also $I_f=I(F;X)=I(F;Y)>0$ and
$$
 I_f+H(X,Y\mid F)=h(p)+h(q).
$$

Here is a deterministic sequence of **actual archives**, not just inner laws. Take lengths divisible by all eight cell denominators. Generate $\lfloor e^{nI_f}n^{-10}\rfloor$ independent product flag words. Sample a uniform table row and draw its conditional word pair coordinatewise. The exact triple type has probability at least $(n+1)^{-8}$, since its counts are a mode of the multinomial law (moving a count from an overfull to a deficient cell increases mass), and there are at most $(n+1)^8$ types. Given such a triple, a fresh flag word has probability at most $e^{-nI_f}$ to match the flag/first-word type: there are at most $e^{nH(F\mid X)}$ candidates by counting with the conditional product law, each of mass $e^{-nH(F)}$. The second word gives the same bound. By the union bound and averaging there is a table retaining probability at least $\frac12(n+1)^{-8}$ of exact-type triples whose row is identified uniquely by **either** word. Each retained triple has conditional sampling mass $e^{-nH(X,Y\mid F)}$ divided by the row count; no retained pair has two such rows. The set of retained pairs therefore has size
$$
 |\mathcal G|\ge \exp(n[h(p)+h(q)]-O(\ln n)).
$$
Some $\lceil(1+n\ln4)4^n/|\mathcal G|\rceil$ XOR translations cover all source pairs, since their expected uncovered count under independent uniform sampling is at most $e^{-1}$. Store the first covering index. After removing the translation, the zero-read rule has error $p$, the full reader recovers the flag from the survivor and has error $q$, and the one-read copy rule has error $2q(1-p)$. The optimal endpoints can only decrease, so $B_0\ge0$.

Ignore the independent calibration signs and use $V_i=W$, so $J=J_0=0$ and the Markov requirement holds. Now $r\le r_{\rm pair}+O(\ln n/n)$. The left side of RA8 tends to zero but a rectangle-wide optional depth term at $k=1$ would require it to be at least $c_\gamma>0$. This is not a counterexample to AR1K or FW4, which **do** restrict the neighborhood. No uniformity of the AR1K depth neighborhood can be inferred from uniformity of the reader-free RA2.

**Independent reconstruction of the displayed RA8.** Write $S$ for the two clean words, $C=(Z^n,E)$ for the signs and an auxiliary independent seed realizing the kernel $P(M\mid S,Z^n,R^+)$ by partitioning $[0,1]$. We need to retain the joint law of $(S,Z^n,R^+,M)$ only for this auxiliary representation. The true records and their $J$ are evaluated before exposure; neither their power nor their posterior is changed. Set
$$
 A=H(M\mid S,R^+),\qquad U_r=nr-H(M\mid R^+)\ge0 .
$$
Then
$$
 n(r-r_{\rm pair}-B_0-J)=\mathscr L^+/2+(A-nJ)+U_r .
$$
Indeed, the two entropy chains subtract $H(S\mid W^+)$ once from the average cross-entropy, and $H(S\mid W^+)=2n\ln2-H(M\mid R^+)+A$. By independence and the given Markov condition,
$$
 A\ge I(Z^n;S,W^+)\ge\sum_i I(Z_i;S,W^+)\ge nJ .
$$
This gives the first two cuts by nonnegativity and RA2. The optional AR1K cut applies to this same $\mathscr L^+$ with the restriction above.

Given $(R^+,C)$ the clean pair is uniform **before** revealing the deterministic function $M$. Hence given $(W^+,C)$ it is uniform on a nonempty fiber a.s.; the **old** residual transformation is a fixed bijection there. Even for an atomless seed, coarsen *after* exposure to the residual support and the old center maps. These take finitely many values, preserving the uniform law and all four costs. By RA1 and RA0,
$$
 \mathscr L^+/2+I(S;C\mid W^+)\ge\ln n-40.
$$
Independence $S\perp C\mid R^+$ and determinism of $M$ with all inputs give
$$
 A-I(S;C\mid W^+)=I(M;C\mid R^+)
 \ge I(M;Z^n\mid R^+)=I(Z^n;W^+)
 \ge I(Z^n;W)\ge nJ_0.
$$
Combining these proves the third cut without double-debiting $J$. In fact the same derivation allows $I(Z^n;W^+)/n$ in place of $J_0$ **in that cut only**. This stronger joint information need not be a deployed per-coordinate posterior. Neither $B_0\ge0$ nor a fixed decomposition of label bits is needed for the displayed theorem.

## 2. RA0/RA0a and RA7

Keeping residuals and reference kernels fixed, the increase in the two marginal and two conditional KLs on disclosing $C$ is twice $I(U,V;C\mid W)$ by pairing each marginal with the *opposite* conditional information. This can also be checked at the likelihood level: the product of the four ratios of refined to old true densities is the square of the corresponding joint ratio. The tiling statement in RA0 is valid for fixed positive slack: after repeating any feasible length, one eventual feasible filler of length in $[b_0,b_0+m-1]$ suffices. Public mixing at common multiples respects both endpoint constraints.

For RA0a, fixing any possible complete stopped history fixes the inspection decisions. Given also the true set and background, the time constraints on remaining variables are Cartesian: inspected true members survived through the preceding round and were then ignored, unprocessed true members survived to the cutoff, and natural arrivals have fixed times. The last arrivals are **not** observed before stopping. This justifies both time redraws and the exact cap for $E\setminus A$ under the coarser report. Under the product reference, the adaptive inspection does not undo the posterior decrease from nonarrival. With $z=y/x\le1/4$, $-\ln z+z-1\ge\ln4-3/4>.63$, so the history charge bounds all expected true inspections by $J/.63$. A zero reference mass at a positive true inspection would contradict finite $J$.

The weights on $N+1,\ldots,2N$ sum to one. At fixed cutoff the positive inspection coefficient is increasing in its round $h$ until the cutoff. For $h\ge N+1$, $s=2N-h+1$ and $d=s/N$, the weights on surviving terms are the exact cell integrals of $3/2-d+t$. The logarithm evaluated at the right endpoint is a lower sum for the weighted integral. Its integral is the stated $\frac12 d(3-d)\ln(1+2/d)+3d/2-3d^2/4$. Substituting the tangent at 3 and $\ln3<1.1$ gives $1+109d/60-29d^2/30$ with maximum at $109/116$. Thus the inspection coefficient divided by $.63$, plus the simultaneous redraw allowance $.05$, is at most $2.993<3$. This is **one cutoff for the summed cost**, not separate $3J_i$ bounds at that cutoff. The $J=0,\infty$ branches require no limit.

For RA7, the joint mass of an atom and a permissible label $j$ is exactly $s_j-s_{j+1}$, so the posterior is uniform even with ties and support holes. Relative to the proposed reference label, the conditional mass ratio is $Zs_j/s_i\le Z$. Averaging the KL also pays the nonnegative output-label KL, so the mutual information is at most $E\ln Z$. The last jump contributes $1$ to $Z$; the others sum to at most $\ln(s_1/s_d)$. Freezing both centers when applying RA0 is essential.

## 3. RA1: no hidden uniform-fiber premise in the new marker

Within this argument write $a=p_0,b=q_0$ locally and use the rectangle in RA1. Fix one direction, $X=U$, $Y=I(W,V)$, $T=J(W,U)$, and suppress $W$. In the mixed order $F_i=(Y_{<i},X_{>i})$, the product comparison gives the first cost in AR6.3 by revealing $V$ and expanding backwards. The second follows because
$$
 \sum_i H(Y_i\mid F_i,X_i)
 =H(Y)-H(X)+\sum_i H(X_i\mid F_i,Y_i)
 \le H(Y\mid X)+k_U,
$$
while adding $T$ leaves a sum at least $H(Y\mid X,T)=H(Y\mid X)$. No uniformity is present. Reversal uses $I(Y;X\mid T)\le I(V;X\mid T)\le k_V$ since the reference for $V$ depends on $X$ only through $T$.

After interchanging the mixed KL order and adding $T$, the posterior of $Y_i$ given $(F_i,X_i,T)$ costs at most $2k_U$ in sum against the ideal posterior. Removing $X_i$ or adding the rest of $X$ costs at most $k_V$ each, by the third AR6.3 inequality. The two comparisons through this intermediate posterior give the $6\sigma$ Hellinger bound after summing directions. Here $Z_i=P(Y_i=1\mid X,Y_{<i},W)$, not merely $P(Y_i=1\mid X,W)$. The entropy telescope contributes $H(T)-H(Y)$ per direction plus $\sum I(X_i;Y_{<i}\mid T,X_{>i})\le k_V$; the entropy differences cancel. This is the point at which both directions are needed.

The squared separation of the two ideal posterior square-root vectors is at least $(4c^2/25)S>.1S$ for $S>0$ by the bounds $16S,S$ on the smaller-side posterior coordinates and the parameter difference $\ge2cS$. Conditional variance gives $\sum E S\bar x(1-\bar x)\le100\sigma$. Together with the other two AR9.1 bounds this is sufficient:

* For the entropy estimates put $v=\max(1,\sigma)$, $L=\ln(2en/v)$. In the nontrivial regime $v\le2\xi$ and $vL\le2\xi(1+\xi-\ln\xi)\le2\xi^2$. In the interior the cost of $h(\bar x)$ is at most $400000 vL$. The curvature bound uses $2(1-c^2)-1/5>1/4$, $c/w<16$ and $320+1/w<340$.
* On the exterior the exceptional $S$ mass costs at most $(400/w+8/w^2)\sigma\le10000\sigma$ (the coefficient comparison itself is strict). Its entropy costs at most $10000 vL$. Off it, $V_*\ge w/2>h(.0005)$. Thus $\tfrac14\sum_{\rm int}E(r-1/2)^2+\sum_{\rm ext}EV_*\le (400000+10000+341)vL\le10^6\xi^2$. The remaining $S$ contribution is bounded by $.001\sum EV_*/w$. Inserting $\bar x$ for the interior and $\bar x,u$ for the exterior gives the two error bounds $10^6\xi^2,4\cdot10^6\xi^2$ respectively. The tests $b/2-.0005c>.03$ and $\eta_{.48}(0)>.057$ are uniform. These estimates include the $\sigma=0$ case without artificially enlarging the frequency term.
* Use the original $K_X+\sigma<2\xi$ for the cell estimates: the three centered sums for the word and the two center strata give the center-count coefficient $18/c^2<24$ and hence the cell coefficient $2(24+2)<100$. This does not assume that $Y$ is iid.

The chosen marker uses only $(W,X)$ because $T$ is deterministic there. Thus before splitting into correctly and incorrectly classified rows one can replace $Y_i$ by $Z_i$ on unmarked zeros in expectation. On the correctly classified portion use $Z_i\le2S+2H_s^2$. The count bound divided by $\xi^2$ is at most $5\cdot10^6/.03^2+60000+24/40<6\cdot10^9$. For marked zeros, besides the same classification failures, the exceptions are interior $r<.48$ or $|Z_i-\eta_r(0)|>.001$, charging $4\cdot10^6/.02^2+12/(40\cdot.001^2)$ on that scale. The $.056$ test then reduces excessive marking to the stated exceptions or a **predictable** martingale sum given $(W,X)$, with variance at most $n$. Both frequency gates hold over the entire rectangle. The RA1 probability bound multiplied by $\xi$ is less than $6.98$ at $40$, and every term $\xi^j e^{-\xi}$ has $j\le3$, so it decreases thereafter.

The uniform-conditional proof can now use AR9b exactly as stated. Its separate geometric decay in the distance variable really uses uniformity. The bad-point allowance becomes $7$ and the directional bound $1+10\ln10+1+7+2<40$ is safe. For ordinary archives the seed is exposed **before** invoking this result. A hidden stochastic encoder is not itself evidence of uniformity.

## 4. RA2–RA6: checking the arbitrary-law change of density

### 4.1 Conditional sampling and projection

Coarsening $W$ to the full pair of deterministic maps, not merely two realized center values, is legitimate: the old reference kernels remain measurable in the coarser context and the four KLs cannot increase. This also gives finite attainment for the optimization over laws in RA2–3: the map pair and the word pair take finitely many values, conditional entropy is continuous as a difference of finite entropies, the moment constraints are closed, and coarsening can only increase the objective entropy. Coarsening to a context in which a varying center is lost need not be harmless. For example let $W$ be a fair bit, $X$ a $b$ flip of $W$ and $V$ an independent bias-$b$ bit with centers $W,0$. If $W$ is discarded and both centers made zero, the marginal saving is at most $\ln2$, but the conditional cost increase is $D(1/2\Vert b)>\ln2$ because $b(1-b)<1/16$.

Fix $(W,V)$, $Y=I(W,V)$, $r=d_H(X,Y)$, and let $\mathcal C_{r,j}$ be the class of words at distance $r$ with $j$ ones among the zeros of $Y$. An unconditional AR9b chain visits each fixed $x\in\mathcal C_{r,j}$ with probability $1/|\mathcal C_{r,j}|$. On the *actual* law the chain is sampled conditional on that visit; this is an added kernel, **not** a claim that the true conditional law on the class is uniform. For any functional of the chain at that visit, its true contribution is obtained by weighting the unconditional visit by
$$
 P(x\mid W,V)|\mathcal C_{r,j}|=e^{\ell(x)}Q_Y(\mathcal C_{r,j}).
$$
Ignore atoms of zero conditional mass. Distinct $r$ do not receive any other distance weights.

For a successor $x'$ obtained by changing $2g$ zeros, fix $W,x,x'$ and let $\mathcal V$ consist of compatible opposite words with both endpoints hits. Denote $D_v=\binom{n_{00}}g\binom{n_{01}}g$, $D_*=\min_{v\in\mathcal V} D_v$, ignoring empty families. Conditional on the start, each compatible step has probability $1/D_v$ by the two independent tail permutations. Write $p_{xv}=P(x,v\mid W)$ and $p_x=P(x\mid W)$. Since the reference atom mass is constant across this step, $e^{\ell(x')-\ell(x)}=p_{x'v}/p_{xv}$. With $u=t-\ell$ this proves the pointwise identity RA4 and the following order of operations:
$$
 \begin{aligned}
 \sum_{v\in\mathcal V} \frac{p_{xv}}{D_v}\min(1,e^{u(x)-u(x')})
 &\le e^{t(x)-t(x')}\sum_{v\in\mathcal V}\frac{p_{x'v}}{D_v}\\
 &\le \frac{p_{x'} e^{t(x)-t(x')}}{D_*}\\
 &\le \frac{\max(p_x,\pi_a^n(x))\,e^{-2Ag}}{D_*}.
 \end{aligned}
$$
The last inequality uses $p_{x'}e^{-t(x')}\le\pi_a^n(x')$ and $e^{t(x)}=\max(1,p_x/\pi_a^n(x))$. The likelihoods use $V$, not a mixture over all words with the same center. The denominator is *not* presumed independent of $V$. The marker used to count subsets is already fixed at $(W,x)$.

The first rare event is estimated under the original uniform tail sampling at a good **start**, using $\min(1,\cdot)\le1$, not conditioning on a good destination. For the complementary event count subsets among *all* $2g$-subsets of its zeros. Both endpoints being good forces $g\le2\delta n$, giving the two $-3\delta$ terms after bounding the denominators. The Chernoff exponents are $2(.06)^2>.007$ and $4(.27)^2$; the upper log-bracket minus the latter is below $-.1$ throughout. Since $\sum_x\max(p_x,\pi_a^n(x))\le2$, the geometric sum is at most
$$
 1/.007+4(1.1)/.1^2+2/.1<603.
$$
This controls $ER$ without a second marginal KL payment.

### 4.2 Chain counting and an independent replacement for the modal path

With $v=\xi/2-s_0$, qualifying hits have $h=\lfloor v-\ell_j\rfloor\ge0$, $t_j<h+1$, $R_j<1000(h+1)$ and $h\le u_j+v<2h+2$. For each **fixed** $h$ there are at most $h+2$ unit bins; the earliest qualifying entry sees every later qualifying entry there with weight at least $1/e$. Summing $e^{\ell_j}\le e^{v-h}$ times the resulting counts uses $\sum_{h\ge0}(h+1)(h+2)z^h=2/(1-z)^3$. The RA5 constant $22000$ follows without a lower bound on $\ell_j$.

The binomial maximizing formula is correct. On consecutive feasible $j$ the ratio is
$$
 \frac{(m-j)(r-j)}{(j+1)(n-m-r+j+1)}.
$$
Subtracting its denominator from its numerator gives $(m+1)(r+1)-(n+2)(j+1)$. The displayed floor picks the upper mode in ties, starts at $0$, ends at $m$ and has increments in $\{0,1\}$. The companion coordinate $r-j_r$ starts at $0$, ends at $n-m$ and also has increments in $\{0,1\}$, proving feasibility throughout.

There is a bound that does not need the modal formula. For **any** two finite unimodal integer pmfs $f,g$, put $F=\max f$, $G=\max g$. Then
$$
 \sum_r\max_{j+k=r}f_jg_k\le F+G-FG .
$$
Indeed let $A_s=\{j:f_j\ge s\}$, $B_t=\{k:g_k\ge t\}$ for positive $s\le F,t\le G$. Each product is the integral of the corresponding two indicators over the threshold rectangle. Moving the maximum inside the integral bounds it by the integral of $\mathbf1_{r\in A_s+B_t}$. The two nonempty superlevel sets are integer intervals, hence $|A_s+B_t|=|A_s|+|B_t|-1$. Integrating proves the inequality. Without unimodality even $F+G$ can fail: uniform laws on $\{0,1,2\}$ and $\{0,3,6\}$ give all nine distinct sums and left side one. Here the two binomial pmfs are unimodal regardless of the true conditional law.

At any fixed $(W,V)$ admitting a good hit the lengths are at least $.1n$. The AR9b single-binomial estimate therefore gives RA6, and $40\cdot22000<10^6$. If no hits exist, that conditional contribution vanishes. Integrate the capped tail on good points; bad points cost at most $7/2$ on the half-log scale plus negative log parts. For each of the two inverse-density negative parts the bound $1/e$ follows by integrating $z\ln(1/z)\mathbf1_{z<1}$ under its reference. Undoing the truncation only once gives the per-direction deficit $1+6\ln10+.603+7/2+2/e<20$. This proves RA2 by summing, not averaging, the two directional deficits. The trivial cases $\xi<40$ or $\mathscr L\ge2\xi$ need no marker.

## 5. Equality order: both target moments can be imposed exactly

The RA3 upper bound follows immediately by expanding the four costs, because the two signed moment corrections are nonpositive. It works even for moment upper bounds averaged across the two words. Below is an independent quantitative check of the other direction; it gives **equalities** rather than the weak center-error inequality. It is not a coding theorem.

For every $n\ge2^{16}$ and every $(p,q)$ in the full RA1 rectangle there is a word-swap exchangeable pair $(X,Y)$, with $W$ constant and a deterministic nearest-center map $C$, such that
$$
 E|X|=np,\quad E d_H(X,C(Y))=nq,\quad
 H(X,Y)\ge n[h(p)+h(q)]-\tfrac12\ln n-70.
$$
The symmetric statements hold for $Y$. These are specified-center moment equalities, not a claim that the optimal Bayes errors must equal those moments.

**Construction.** Set $R=h(p)-h(q)>.1$ by $h'(p)>1$ and $p-q>.1$, and write $\theta=(p-q)/(1-2q)\in(.12,.13)$, $\alpha=h'(p)$, $\beta=h'(q)$. Take $N=\lfloor2^{-18}\sqrt n\,e^{nR}\rfloor$ independent center words of bias $\theta$. A center $z$ is typical if $m_1=|z|$ satisfies $|m_1-n\theta|\le\sqrt n/2$. Its probability exceeds $1/2$ by Chebyshev since $4\theta(1-\theta)<1/2$. Then $m_0=n-m_1>.8n$ and $m_1>.1n$.

Draw $X$ as a $q$ flip of $z$. Use the two signed bands $\sqrt n/32\le |j-np|\le\sqrt n/16$ for $j=|X|$. For each $j$ let $l^-$ be the greatest integer of parity $j-m_1$ at most $nq+\alpha(j-np)/\beta$ and set $l^+=l^-+2$. In each band take two strips according as the distance $l=d_H(X,z)$ is $l^-$ or $l^+$. In either case the two flip counts are
$$
 d_0=(l+j-m_1)/2,\qquad d_1=(l-j+m_1)/2.
$$
Their deviations from $m_iq$ are bounded by
$$
 \frac{|l-nq|+|j-np|+(1-2q)|m_1-n\theta|}{2}
 \le 5\sqrt n/16+1<.32\sqrt n.
$$
This uses $\alpha/\beta<1$ and $p=q+(1-2q)\theta$; the counts are feasible. For a binomial of length $m$ and count $d$, changing the parameter from $d/m$ to $q$ multiplies its mass by $e^{-mD(d/m\Vert q)}$. At $d/m$ that count is a mode, with mass $\ge1/(4\sqrt m)$ by the variance bound on a radius-$\sqrt m$ interval. The total exponent loss of the independent counts is at most
$$
 \frac{.32^2}{q(1-q)}\left(\frac1{.8}+\frac1{.1}\right)<20
$$
by the Bernoulli quadratic KL upper bound. Thus each $j$ contributes at least $e^{-20}/(16n)$, and each of the four strips has mass at least $e^{-20}/(1024\sqrt n)$ since each band contains at least $\sqrt n/64$ integers.

For a fixed strip word $x$, the ideal posterior of a fresh iid center given the $q$-flip output $x$ has independent coordinates. At the $j>.1n$ ones its error probability $(1-\theta)q/p$ lies in $(.25,.4)$, so the posterior distance mass is at most $11/\sqrt n$ by the single-binomial bound and convolution. At distance $d$ the unconditional center mass relative to that posterior is $e^{-nR+\beta(d-nq)-\alpha(j-np)}$ by Bayes. Summing through $l^+$ gives a rival probability at most
$$
 \frac{11}{\sqrt n}\,e^{-nR}\,\frac{e^{2\beta}}{1-e^{-\beta}}
 < 2^{13}e^{-nR}/\sqrt n
$$
using $e^\beta<16$ and $e^{-\beta}<1/2$. Multiplying by $N$ gives at most $1/32$. Thus, for any fixed typical row, the expected lost fraction of each strip on requiring unique nearest decoding is at most $1/32$. The chance any of its four strips loses more than half is at most $1/4$ by Markov and the union bound. Some deterministic table has at least $N/4$ typical rows retaining all four half-masses.

Choose a uniform row among these rows. For its two lower strips mix their normalized retained laws to set $E[j\mid z]=np$; do the same separately for the two upper strips. The resulting mean distances bracket $nq$, because $l^-\le nq+\alpha(j-np)/\beta<l^+$. Mix these two laws again to obtain exact mean distance $nq$ without changing $E[j\mid z]$. Draw the two words independently from this mixture given the same row. The fixed nearest-center map recovers that row from either word alone. A normalized retained strip of original mass $P_{\rm ret}$ has conditional entropy
$$
 nh(q)+\beta E[l-nq\mid z,\text{retained strip}]+\ln P_{\rm ret}.
$$
Concavity and the two moment equalities give each conditional word entropy at least $nh(q)-20-11\ln2-\tfrac12\ln n$. The row contributes at least $\ln(N/4)\ge nR+\tfrac12\ln n-21\ln2$ **once**. The joint loss is thus at most $\tfrac12\ln n+40+43\ln2<\tfrac12\ln n+70$.

Combining this with RA2 gives
$$
 \ln n-40\le \inf \mathscr L_{p,q}\le\ln n+140,\qquad
 -70\le \max H(X,Y\mid W)-n[h(p)+h(q)]+\tfrac12\ln n\le20
$$
for these lengths, uniformly. The entropy sandwich holds for the original upper constraints or for exact prescribed moments. No simultaneous coordinate-permutation invariance is asserted. These claims concern unrestricted inner laws and do not weaken the larger uniform-fiber charge.

**Full-depth check.** For $d=e_*-\gamma\ge b$, RA2 and the moment construction at $(a,b)$ give RA6a's half-log for $\mathscr L/2$. For $0\le d<b$, first replace the specified centers by Bayes centers, decreasing the costs. Projecting the conditional KLs to single sites, summing by the product comparison and using convexity gives $\mathscr L\ge 2nD(d\Vert b)\ge4n(b-d)^2$, since the mean Bayes error is at most $d$. For fixed $d<b$ this is linear and the all-zero law gives a linear upper bound. Even the endpoint $d=0$ is feasible; $U=V$ equal to one iid bias-$a$ word with identity centers attains $2nD(0\Vert b)$ exactly.

**Local full-depth consequence.** For a full-depth error cap $d$ let $t=\min(d,q)$ and suppose $(p,t),(p,q)$ are both in the RA1 rectangle. In the AR1K model take the infimum over laws and specified centers admitting some full-depth reader of mean error at most $d$. Then for $n\ge2^{16}$,
$$
 \ln n-40\le \inf \mathscr L_{p,q}-2nD(t\Vert q)\le\ln n+140 .
$$
Indeed, replacing the given centers by full-information Bayes centers cannot increase the cost at $q<1/2$. For these centers let $e$ be the mean error. Changing the reference from $t$ to $q$ changes the cost by exactly $2nD(t\Vert q)+2n[h'(q)-h'(t)](e-t)$. The correction is nonnegative: either $t=q$ or $e\le d=t<q$. Invoke RA2 at $(p,t)$ for the lower side. The exact-moment construction at $(p,t)$ gives the upper side by using its prescribed centers and their reader. This is a full-depth statement; no leading adaptive constant for $k=o(n)$ follows.

## 6. Independent replay and limits of evidence

Both runs passed under Python 3.12.7 with optimization zero:

- `python -B -X utf8 repro/check_review_archive.py` — the reviewer's original PASS, 504 adjusted tests and 504 intentional failures of the old formula.
- `python -B -X utf8 repro/check_review_finite.py` — independent standard-library code, SHA-256 `CEFCEE72A2F98C03D3C828674C629EA2B91313E6CDBD160693F22AF5EB04D347`. No author imports, outside inputs or random sampling. The script rejects optimized execution.

The new script bounds logarithms by a rational positive series in $1-1/x$ after binary scaling and uses integer powers for the RA8 entropy identities. It certified the gates on the rectangle, both strata's flip-count windows and the parity mixing at the four corners for $n=65536$ (not an enumeration of the codebook). Complete configurations of the inspection times in two dependent three-site laws yielded 1,547 stopped set/history cells, including histories with inspections only after a natural arrival. All Cartesian counts, posterior caps and thinning charges passed. It checked 1,225 binomial splits through length 48 including empty groups, with 1,500 tied maxima, and 16,641 pairs of unimodal integer arrays. All 1,295 nonzero $2\times2$ integer tables with entries through five passed the superlevel test.

The nonuniform test uses two coarse backgrounds, additional hidden mixing, support holes, many-to-one centers and both directions on five sites. The true mixed-order posteriors satisfy the exact likelihood and martingale identities. A toy hit filter using the actual predictable marks was necessary because no five-site law meets the large-length frequency gate. Independent pair counts and complete chain sampling agree on all **3,431** projected steps. The old weight fails on 3,430; the wrong sign in $u$ fails on 3,431. Replacing the conditional likelihood by its same-center mixture breaks the pointwise RA4 identity in all 3,431 tests (it is not a disproof of a separately reconditioned proof). In 56 projected pairs the denominator varies, and in 41 the marginal inequality without the inverse-density penalty fails.

The 768 elementary RA8 outcomes include a private encoder draw, extra presentation seed and two different pre-panel records. Here $J^+>J>J_0>0$ where $J^+$ denotes the information after also revealing the presentation seed to calibration. The primary fibers are nonuniform at $W^+$ and uniform after $C$. Reoptimizing endpoints there changes the two mistake totals from $(1216,1216)$ to $(832,544)$, illustrating why the conservation equality freezes the old predictions. These finite checks test mechanisms, not the positive-logarithm range of RA8 or the asymptotic existence proof. No author chapter was edited.
