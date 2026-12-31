# Pass 6 · The deployment reserve, conditional trees and Gaussian tail trimming

**Disposition: accept ZR1–ZR5 under their stated protocol and inherited hypotheses.** I find no blocking error. In particular, free interleaving has the ordered **order of excess rate** at zero deployment reserve; this is neither equality of optimal policies nor a statement for arbitrary channels. The varying reserve and the two different powers of frame loss are essential. I give a separate explicit bound for the tail comparison, a stress test showing that changing the trimming probability at fixed depth can fail arbitrarily badly, and independent enclosures of the last finite calculation. The latter tests are not the argument for the general rate law.

| Reviewed file | SHA-256 of inspected version |
|---|---|
| `stages/RESEARCH_zero_reserve.md` | `F9DB07B88F9C113AF06CDBAF25418685EE0C981673128C3A7D59323A280ADDE0` |
| `stages/M3d_interleaved.md` | `1AEA22927831E15FAC084E7E14089C62C70062C0A3371E89BAAB88DD8BFB331C` |
| `stages/M3e_tangent.md` | `CC93D87564F9D32EAA9A578A3CB3159D4CFBDC83C112CAE29E8FE2EC53D6323A` |
| `stages/M3c_shared.md` | `1CA7C2EEFBF31723BCAB95E1B760EFA16EDA3699FB60466E15D20BD8696964F9` |
| `stages/M3b_physical_joint.md` | `F4D720D44887BFF85BE4DB8C97A0B64FD627997FD6EF0BD34FB7B801B44E7F0F` |
| `stages/M2c_cushion.md` | `B9D404988E503248C24D711F4FD0D318A265A54B00B147B621CD359620C2EBDE` |
| `stages/M2b_archive.md` | `D5B2B82B8399DEFC43C73465EABD9EF41A299E9F19F5C49E88BCB98582D32058` |
| `repro/check_reserve.py` | `80F4ECA35C49B7C26B5D158ED28E07AB456B6599C2135B473B4AE9C7C27AC17E` |
| Independent `repro/check_referee_allreserve.py` | `0F6A92B9438F3909203EC19AA2A782868C4DDC0725C632C0D08272891DDBDB88` |

I checked the interfaces with AR1K, FW4–6, GX2–4, SC7, FI1–4 and QC1–3. I use those proved results, not a sharp version of AR1K and not any conjecture about its critical window. This report is not a new audit of the entire two-bank subproof. I reviewed the staged ZR text, not typographical changes in a later assembly.

## 1. Pilot conditioning and the bank error floor

An apparent counterexample would be a label that entangles the bank with a calibration sign, then uses the panel to undo that mixing on just the expensive pilot paths. Thus a proof that *deletes* the panel on each history while bounding the cost by a generic $\sqrt{s}$ TV estimate would not establish the desired order. ZR3 avoids this in two steps, each with different uses for the extra information.

* Let $W^+=(M,R,T')$ with $T'$ the independent raw simulation data. It need not include private encoder randomness. The raw pair $O$ is a function of the latent banks $S$ and $T'$. The law of $(Z^n,M)$ given $S,T',R$ is the same as given $O,R$. Hence $H(M\mid S,T',R)\ge n J_*$, and conditional on $O,M,R$ any extra bank simulation background is still uninformative about the calibration signs. This proves that the enlarged endpoint terms, the auxiliary sign cost, and the four KL terms really can be added. Replacing $D_n^+$ by the less informed original endpoint in a purported *identity* would be incorrect.
* With the full latent survivor, specified side and position, the bit has error $e$ about its Bayes center. For each side the conditional reference KL in AR1K against the product of $q$-flips equals the sum of its coordinate KLs plus conditional total correlation. Averaging over both sides and the independent uniform index gives $E d(e\Vert q)\le\mathscr L^+/(2n)$. There is no extra factor of two. At the two contacts FI2a and QC3a center the auxiliary sign price at $R_{\rm ref}$; their derivations use raw endpoint constraints and no positive deployed-error allowance. As $q<.068$, $h'(q)>1$, the endpoint term in ZR3 implies $D_n^+\ge q-s$.
* At fixed potential pilot observations, the full oracle can simulate all original data available to the deployed bank vote, including calibration outcomes. For each bit value the full panel distribution remains a mixture of exactly the FW1 rows. Its pointwise density is in $[1-\beta,1+\beta]$ with respect to uniform, so any likelihood ratio is at most four. The pre-panel answer is therefore optimal on **every** outcome if $e\le1/5$. Equality allows indifference but no smaller expected loss. At larger $e$ the possible reduction is at most $e\le1/2$. Pinsker now charges at most $s/[4(1/5-.068)^2]<15s$ for positive $s$. This is linear, not a square root. The argument fails if multiple informative full products can be bought, or the pre-panel likelihood odds lack a uniform separation from their reciprocal likelihood threshold.
* The complete potential pilot stream $\Pi$ is independent of the joint nonpilot primitives. Conditioning on $\Pi=\pi$ is **not** the same as conditioning on the pilot count, released subset or deployed outcome. For almost every such $\pi$ the floor $q-16s$ follows. The mean of $D(\Pi)-q+16s$ is at most $h+16s$. The lower bound $e_*-.01-q>.025$ from the stated primary box gives the factor 40 in ZR3a. A bad-pilot event is a set in the space of $\Pi$ alone; it does not select bank instances after their outcomes are seen.

Only after obtaining that conditional floor does the proof need some accurate *short* reader on every good pilot stream. It can pay a fixed, small loss to separate out the panel. Given the latent signs and simulation table, label and question, the calibration bias is the full-raw $m$, so the entire panel TV from independent uniform signs is $\beta m/2$ by summing its two parity masses. At fixed $\pi$ this holds with the same $E m$ as before. Simulating the uniform panel costs only independent coins. Selecting a path adaptively from the panel can never raise TV under this coupling. In particular it does not matter whether the panel product changes the set of visited addresses. Keeping a possibly correlated panel as a free coin in an AR1K tree would be invalid.

## 2. ZR4: extracting one depth, then paying the frame cost

For $s<c\beta^2$, the stop mass estimate of FI2c or QC3 tends uniformly to $w=1/1024$ as $c\downarrow0$. Also $E m\le2wz+\sqrt{32s}$ and $\Pr(m>t)\le2w+32s/t^2$ on the chosen small neighborhood. Since $z\le.8$ and $t\ge3\beta/5$, both displayed thresholds in ZR4 follow. At the tangent it is $g_+=O(\beta\sqrt s+s)$, not $O(s)$, that can be used; the factor $1/k$ in the bound on normalized frame loss is correct. On the noncompletion paths $b'=m$, so the clipping penalty and $E_2$ force the radius term for either contact.

First cut the bank tree at $L=K-d$. A path requiring more bank probes cannot complete, so replacing its answer by a fair guess costs at most $w$. The uniform panel simulator costs less than $.0006$. The resulting AR1K tree lies in the common small neighborhood for gap $.01/4$. In particular $s\gtrsim f_n(L)$ with the dummy-depth convention. Since $f_n(1)=f_n(0)=1$ and we may further decrease $c$, the least depth $j$ in ZR4 exists and is at least two, even when the argument started at $L=0$ (that case has been ruled out). Depth above $n$ can be simulated by retaining every survivor bit. The lower bound is unaffected if some histories repeat addresses.

If a good pilot stream had $\Pr(N\ge j\mid\pi)<.01$, truncating before $j$ costs at most $.005$, and the panel replacement costs less than $.0006$ at the *same* stream. This is below the available $.0075$ gap. Hard-code $\pi$ in the tree, use independent coins and the same $W^+$, and simulate each raw probe by one latent probe. Only the tree has changed. The four information costs and distribution over index and side have not. AR1K at depth $j-1$ would contradict the definition of $j$. Conversely for $s\ge c\beta^2$ the radius and capped scheduling terms cost only $O(\beta^2)$; either $\beta>.01$ and $s$ is bounded below by an absolute positive constant or the untruncated simulator costs at most $.005$. This covers the case where the relative contact estimates need not be small.

Several possible selection errors remain after the conditional depth bound:

1. When the controller can stop a panel partially, the event of completion is decided before the last informative sign because every strict subset is fresh uniform. Nevertheless bank depth on completion may depend on that last sign. The proof uses a **pointwise** bound: for $m\le t$, both possible terminal posterior magnitudes exceed or equal $(\beta-t)/(1-\beta t)\ge\beta/3$. This is sufficient without asserting conditional independence of the informative sign and depth. Giving the whole raw banks to the predictor makes the posterior factorization exact: conditional on the realized history the likelihood of chosen actions cancels, and only the observed panel and consumed pilots contribute to the two separate factors. A known bank vote has unit magnitude and does not invalidate this calculation.
2. Given all nonpilot primitives, on $F'\cap\{P=p'\}$ the branch is determined by the prefix of length $p'$; unseen pilots do not change the recorded event. The projected variance $R_j$ is a supermartingale in the pilot filtration. Consequently $E[1_{F'}R_P]\ge E[1_{F'}R_l]$ for each event and its bound $l$ in ZR4. This is a weighted conditional comparison, not $E[1_{F'}R_l]=\Pr(F')\Delta(l)$.
3. Before subtracting noncompletion at $m\le t$, the conditional fraction of paths at $m\le t$ and $N\ge j$ is at least $.01-.003=.007$ at **each** good pilot stream. The corresponding fraction without the bank-depth requirement is at least $.997$ everywhere. The subtracted mass is only $O(s/\beta^2)$ because $z-t\ge13\beta/30$. This proves both weighted inequalities using only $R_l\le1$.
4. The good-pilot event can depend on future pilots beyond $L-j$. Its conditional selection probability given the prefix is a legal fractional selection of the same mass and cost on the prefix. Thus its cost is at least $\mathcal T_{40h}(L-j)-640s$ when $h\le1/320$; omitted probability costs at most its mass. This argument handles $h=0$ as well. Since $s\le s/\beta^2\le(s/\beta^2)^{1/k}$ here, the extra term is absorbed. For $h>1/320$ a fixed-reserve comparison has absolute constants. Halving $j$ in the remaining case changes $f_n(j)$ by a factor at most three, including the floor and blocklength cutoff.

In the matching code the late $h$ fraction uses no bank probes. The independence of the bank code and pilot screen makes the deployed error at most $(1-h)q+h/2$. The primary reader in the early branch reaches $q$ itself by FW5 with the MAP correction in GX3a. The codebook for the endpoints does not change with the release outcome. This is why zero reserve does not require a continuity argument at positive reserve. All paths still have $d$ signs available. Conditional on the actual panel-assignment record the matching FW2 certificate remains valid, because the pilot schedule is independent of the calibration signs. The prior used to price the calibration policy is **not** the extra raw information used by the converse. The omitted-panel branch is justified by the feasibility construction of SC7 and the inequality $a_K^2\lesssim S_*$ in that branch. At the tangent the same construction uses $U$ and $a_K\ge\sqrt U>\beta>x$. It does not require an unjustified comparison of a randomly selected posterior variance to $\Delta(P)$ at the same random $P$.

## 3. ZR2 and a second proof of ZR2a

For the lower bound one may choose the lowest variances with an invariant tie split and use the posterior report. The unnormalized risk and selection probability are then the same at every true root. A binary comparison at two adjacent roots has the same total selection, and a classification error costs at least $\kappa^2$. With coordinate laws $N(\pm a,1/2)$ the posterior likelihood ratio depends only on that coordinate; ranking by its absolute value is optimal even with ancillary observations. At a discarded interval $(-b',b')$ the selected mistake is $Q(a+b')$. If $a\le1$, then $Q(a-b')\le5/8$ forces $b'<a+1$. If $r\ge Q(a)$ use $Q(a-b')\le2r$. Otherwise $a\ge1$ implies $b'\le a$, and the shifted lower bound gives $ab'\le\ln2$ and $Q(a+b')\gtrsim Q(a)$. At $P=0$ the pilot variance is exactly one.

For the upper bound the log likelihood for root one against rival $j$ divided by four has noise coefficient $a r_j$ and deterministic part $a^2r_j^2$. The simultaneous lower bound follows since $r_j\ge1$, $|\cos(j\pi/M)|\le\cos(\pi/M)$; the noise controlling both sides is the minimum of two Gaussian projections. No independence between those projections is necessary. A gap of $4v$ against every rival is observable from the likelihoods, with acceptance at least $1-r$. The weighted error sum follows from the distance $2\kappa r_j$, counting each distance at most twice. The square difference at $t=v/a^2$ is $a^2(r_j^2-1)(1-t^2/r_j^2)\ge(r_j-1/r_j)^2$ for $a\ge1$. Its exponential is summable with the $r_j^2$ weight by the indicated sine bounds.

Here is an alternative comparison in the steep part of ZR2a. It removes the unspecified $O(1/A)$ displacement inside the tail. Write
$$
 w=z_{2r},\quad z=z_{r'/2},\quad
 x=\min(A,Y(a,w)),\quad y=Y(a',z).
$$
The depth change gives $a'\ge\sqrt{(a^2+A^2)/2}\ge(a+A)/2$. If $x\le y$ nothing is lost. If $x>y$, then $r>0,r'>0$, $x\le\min(A,2a)$, $y\ge a'$, $0<w\le2a-x$ and $z\ge2a'-y$. In particular
$$
 \begin{aligned}
 z^2-w^2-(x^2-y^2)
 &\ge 4(a'-a)(a'+a-y)-2(x-y)(x+y-2a)\\
 &\ge0.
 \end{aligned}
$$
Indeed $2(a'-a)\ge A-a$, $x+y-2a\le2(A-a)$, and $a'+a-y\ge2(x-y)$ since $a'+a+y\ge A+2a\ge2x$. The shifted Gaussian tail inequality now gives
$$
 e^{x^2-y^2}\le e^{z^2-w^2}\le Q(w)/Q(z)=4r/r'\le160 .
$$
Writing $e^{t^2}Q(t)=\pi^{-1/2}\int_0^\infty e^{-2ts-s^2}ds$ and substituting $v=ts$ shows that $t e^{t^2}Q(t)$ is increasing for $t>0$. Thus
$$
               Q(y)\le 160\sqrt2\,Q(x),
$$
using $x/y\le\sqrt2$. This constant is for the scalar-tail step only, not for the complete ZR1 law. The original shifted-tail proof is also valid. The $A\le2$ case follows by the half-count comparison of the two branches of GX2a; the circle never needs the tail displacement argument.

## 4. ZR5 and stress at a fixed split

At $h=0$, $Y(a,z_0)=a$, so the added $\Delta(L)$ is absorbed by $\Delta(L-j)$ for the actual trim. For binary $h>0$ the surrogate also works below $a=1$ since $0\le Y\le2$. With $\ell=\ln L$, $A^2=\ell/k$, $B=\ln\ell+(A^2-\ln(1/h))_+$, the proposed upper split has $a^2\ge A^2-B/10$. The identity $(2a-z_h)^2-(2a^2-z_h^2)=2(a-z_h)^2$ on $a>z_h$ and monotonicity on the other branch justify $Y^2\ge A^2-\ln\ell/5$. Hence the $k$-power of the tail costs at most $O(\ell^{k/5}/L)$, dominated for both $k$. The lower argument distinguishes $B\ge A^2/16$ (use $f_n(L)$) from the complementary range. In that range $\ln(4LB/A^2)=\ell+O(\ln\ell)$ uniformly, so the bank bound holds up through the cutoff. Above it $a^2\le A^2-4B$ while $z_h^2\ge A^2-2B$ eventually, including the untrimmed endpoint by convention. The $k$-power tail is then at least a constant times $e^{4kB}/[L(1+A)^k]$, more than sufficient. The positive fixed contact dependence does not change this shrinking order. These comparisons are uniform for the stated $h$ range and imply the $1/k$ power boundary; nothing extends them to arbitrary $k$.

**A trap at fixed depth.** The step changing the depth in ZR2a is substantive. It would be wrong to infer the same bounded ratio simply by replacing $h$ by $40h$ in a fixed summand. For a binary pilot, fixed $0<r<1/2$ and $a\to\infty$ let $b_r$ solve $Q(a-b_r)-Q(a+b_r)=r$. Then $a-b_r=z_r+O_r(Q(a))$ by the nonzero derivative at $z_r$. The exact integral at the end of ZR5, bounded by replacing the denominator by its endpoint value and by one, gives
$$
 \mathcal T_r(P) \sim 4Q(2a-z_r).
$$
Indeed the displacement $O_r(Q(a))$ changes the tail by relative $o(1)$ since $|(\ln Q)'(v)|\lesssim1+v$ on $v\ge0$. For the ZR5 experiments take $L$ divisible by four, $P=L/4$, $j=3L/4$, and $h=1/400$. Then $2a=A$, and at either fixed $r=h$ or $r=40h$,
$$
 \mathcal T_r(P)^k\asymp_r
 \frac{\exp(2k A z_r)}{L A^k}.
$$
Since $z_r>0$, this dominates both $f_n(j)$ and $\Delta(L)^k$. The ratio of the two fixed-split expressions diverges since $z_h>z_{40h}$. Here the larger trimming probability is merely the mathematical relaxation in a lower bound, not an additional deployment reserve in the theorem. This example supports the chapter's caution: the **optimized** tradeoff survives the constant-factor change; a single predetermined split need not. It does not contradict ZR1.

## 5. Independent finite checks and release notes

The independent program [check_referee_allreserve.py](../repro/check_referee_allreserve.py) uses integer counts, exact rational operations and outward enclosures. The following are diagnostics, not claims of optimal finite rate for any specific device.

* In a two-bit latent bank with independent raw noise, public error class, a calibration sign masked by a noisy raw cell, and informative panel parity, the oracle experiment has 1,344 exposed conditional tables. There are 128 strict improvements and total reduction $1/512$. The full panel helps on some histories, but never crosses the $1/5$ low-error margin. The script checks both enlarged and original Bayes errors and the exact parity TV after revealing the hidden simulator. This is a margin test, not a near-optimal code.
* Finite, independent, conditionally noisy sign pilots with unequal precisions give 424 attained terminal records and 1,008 extensions to the full potential stream. Bank use can depend on pilot observations and the informative product; pilot count can depend on the bank. Each actual posterior factors. For both selected events the weighted stopped variance strictly exceeds the weighted longer-prefix variance, and the latter is **not** event probability times unconditional variance. A discrete experiment suffices to stress those conditional steps; it does not establish the Gaussian tail profile.
* The alternative square-gap bound in §3 passes 30,990 integer test cases. Its general proof is the displayed algebra, not that enumeration.
* The last ZR5 finite pilot check is independently enclosed using
$$
 J_i(x)=\int_0^\infty t^i e^{-t^2-2xt}dt,\qquad
 r_i=J_i/J_{i-1}=\frac{i}{2(x+r_{i+1})},\qquad
 e^{x^2}Q(x)=\frac1{2\sqrt\pi(x+r_1)}\quad(x>0).
$$
Integration of the derivative of $t^i e^{-t^2-2xt}$ gives the ratio, and integration at $i=0$ gives the last identity. Bracket $0<r_{197}\le197/(2x)$, and descend outward with reversed endpoints. To integrate the binary selected variance, expand $(1+e^{-4av})^{-1}$ through the first four alternating terms and bound the remainder by the next. Term $i$ before its factor $4(-1)^i$ is
$$
 e^{-(a+b')^2-4aib'}\, e^{x_i^2} Q(x_i),\qquad
 x_i=b'+(2i+1)a .
$$
This follows by completing the square, so there is no catastrophic subtraction in a small Gaussian tail. Exponentials are reciprocal positive Taylor sums on $[0,1]$ through degree 49, with twice the next term as upper remainder and repeated outward squarings. The common grid has denominator $10^{170}$. The normalizer uses the alternating arctangent enclosures at $1/5,1/239$ with $\pi/4=4\arctan(1/5)-\arctan(1/239)$ (double twice and subtract; both sides in $(0,\pi/2)$), and integer-square-root comparison. At the original $a=4$ the ratio lies in
$$
        (71444.16994219811029527378,\ 71444.16994219811029527379).
$$
For the stress test $a=8$ the central thresholds for dropping $1/400$ and $1/10$ lie respectively in $(6.015127,6.015128)$ and $(7.093806,7.093807)$, by checking endpoint masses. Bounding the integral denominator between one and $1+2^{-150}$ gives a ratio in $(4.661\cdot10^{13},4.662\cdot10^{13})$. The latter is a ratio of **trimmed prefix variances at fixed depth**.

I ran the independent program with both `python -B -X utf8` and `python -B -s -S -X utf8` and reran [the author's certificate](../repro/check_reserve.py) in the latter mode. All passed with assertions enabled.

**Editorial precision.** In the last paragraph of ZR1 I recommend specifying “the uncapped scheduling functional $\mathcal B_h$” for the fixed-positive-reserve simplification. The formula is correct for that functional; if calling $\min(\delta,\mathcal B_h)$ the scheduling term, retain the minimum on **both** sides. For instance $L=1$ and $\beta\downarrow0$ separate these two readings. In ZR4's filtration argument, “nonpilot data” means the independent bank, sign, panel and tape primitives, not the latent frame or edited target containing it. Finally an earlier statement in FI1 that it does not itself cover zero reserve is still correct: ZR3's separate no-flip bound is what makes the extension valid.

