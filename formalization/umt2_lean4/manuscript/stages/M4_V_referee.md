# Specialist referee report V — exact optima at every information block

**Verdict.** I find no fatal error in Theorem V. I get the two finite-block inequalities independently, in the stated direction, with slack in the numerical estimates. This is an argument for the information functional on **exactly** $n$ vertices; nowhere may one replace $v_n$ by a maximum over smaller sets, or $R_n$ by $\log K_n$. In fact the latter replacement is always false at finite length in V. I give additional checks below: the equality structure of the finite exponential problem, and a variant giving the same embedding on an entire prescribed compact subinterval of interior budgets with **one** table.

**Scope and version.** Lines below are within each document, counting from its chapter heading. The reviewed snapshots (SHA-256) were:

| Chapter | Staged name | Lines | SHA-256 |
|---|---|---:|---|
|14|M3_70_value.md|129|A449855A60A2515C47D431BEC8FF97F37B9795527707932862878C5D4E6ACE38|
|15|M3_80_adaptive.md|95|F5BFB87F3C888F942B5D26A9D42BC6AEAE2ADAAC35730D0F96E6383951EB1D1F|
|16|M3_90_spectrum.md|137|F0A7EC7F14ADF91D3C4667F269FA8B0929873D63D9997E25B4494C9D53CAC09A|

The test interface is the finite permutation action of §2, with an arbitrary rational output in $[0,1]$ on the vector of tested fix bits, as in §13. The proof of V itself needs neither a hardness theorem nor W. I checked the implication from W to the individual-degree conclusion, not the machine-to-game theorem or W's clock construction; those are separate reviews. I use base-two entropy, natural $\ln$ in the one real-variable estimate, Euclidean norms on categorical vectors and **averaged** uniform inner products on arrays indexed by symbols.

**Conventions worth making explicit.** In Lemma D the dimension is positive ($3n$ here), not the number $d$ of bits used to expand the score. Freeze a choice of the sequential kernels (e.g. deterministic tie breaking in the residual decomposition), including the all-Latin kernel, before selecting read slots. Sample fresh randomness at each step. The conditional laws are specified on supported histories; arbitrary definitions on null histories do not change the argument. The same all-Latin experiment must be used for every row; no coupling depending on a sampled word is selected after seeing that word. The selected candidate slots can then be tested under **other** masks. These are clarifications, not extra regularity assumptions.

## A. Basic reductions actually needed

* **§1.2, (1.3).** For each fixed question string minimize the worst excess of the total expected price above the proposed vector $l$, over products of action marginals. Convexification loses nothing: total expectation ignores all action correlations. The dual adversary is a distribution on input words, and at this distribution the decoder minimizes separately at each position. The criterion is nonpositivity for every law and every question string, hence equivalently $\sum_i g(p_i)\le E l$ for every law. It is essential that the criterion holds also after splitting a law into many posteriors. There is no new observation available to the operational decoder in any of the posterior experiments.
* **§8.2.** A decoder's vector of worst expected prices is in the clipped upper polytope. It can be replaced by a distribution of its vertices, drawn conditional on the decoder, without changing mean price or increasing information. Conversely every vertex has an implementing decoder. For a prior $P$ and any channel to vertices with mean loss at most $nd$, a direct lower bound is
  \[
  I+n d\ \ge\ I+E l\ \ge\ -\log\max_y E_P2^{-l(\cdot,y)}.
  \]
  Indeed with output law $\pi$, apply nonnegative divergence in each input row to the tilt $\pi_y 2^{-l(u,y)}$ divided by its sum, then use Jensen on $-\log$. This verifies the only dual slope needed below, independently of the optimization over slopes in (8.1).
* **(8.2).** For clarity about which infimum is used: any deterministic code gives the upper bound $R_n\le\log K_n$. Conversely, for fixed $b$, separate types on the alphabet of $b$-words. Round joint counts of an optimizing vertex channel down in each input row and restore the deficit in cheapest positive-remainder cells, one unit per such cell. The fractional remainders were feasible with those unit caps, so this incurs no additional total price. For $j$ blocks information changes by $o(1)$ per block uniformly over the types, since the alphabets here are fixed. The ratio of conditional-type size to output-type size gives each word probability at least a reciprocal polynomial times $2^{-j(R_b+o(1))}$ of a compatible output under uniform sampling of the rounded output type. Sampling and a union bound, with only polynomially many types, yield a deterministic cover. Exact tails cost $o(1)$ per letter. This proves $R_J=\inf_b R_b/b=\lim_b R_b/b$, not a finite code identity. The causal equality uses i.i.d. inputs from an arbitrary prior: recursively fix the worst current question for the realized letter with the past questions fixed. The one-letter strategy before this choice is a function of label and past input. Decompose its vector into vertices. Chain rule, independence and data processing bound the sum of the individual informations by the label entropy, and a random position gives a feasible one-letter channel. This gives $R_C\ge R_1$; the type argument at $b=1$ gives the other direction. These uses do not presuppose a computable general convergence rate.

## B. §14, table and upper contact

**Lines 1–19.** There are finitely many actions on $[n]$ and at least one, so the maximum really is attained at each $n$. Choose a positive common denominator $d$. Then the $d$ tests $[d h_{\rm test}\ge b]$ have sum exactly $d h_{\rm test}$, including at both endpoints. They are evaluated on one fixed datum per position, not on $d$ separate actions. Repeated formal words can be merged in the score table. Keep literal prefixes and inverses; the empty word has the identity positional matrix. A constant test or an empty list of words poses no problem.

**20–36.** There are $3|\mathcal O|$ bases, three of them raw, and $3|\mathcal O|$ markers, hence $l=6|\mathcal O|-3\ge3$ signals. None of the marker rows has a new raw designation. The absolute mismatch sum is at most $d$; at most $|\mathcal W|$ is paid by the fixed-point squares, and each weighted cross expression has magnitude at most twice its weight, even with a wrong datum. Thus the stated $K$ works. The powers $w_\ell$ are not the cross weights. The choice of $M$ dominates $A,K,B,L,lG$; e.g. $\epsilon K=256(l+1)K c/(10^4 M^4)<1$. All parameters are chosen before $n$. Although the exponents in the alphabet sizes can be prohibitive, the construction involves finite integer and rational operations, and the square root appearing in error bounds is an integer for this $M$.

**38–44.** Retain the pair question only for distinct main letters with the same whole raw tuple. For a question on $b$ distinct specified letters the supported actions have Bayes price $bH$ times the smallest specified probability, where $H$ is its height; a zero action added for padding would invalidate this. On a probe the empirical distribution has grid $1/q$. Near uniform implies at least $q-1$ distinct symbols. Two different slopes modulo $2^k$ agree on at most $q/2$ symbols for any intercepts (a nonzero difference has a kernel of size at most $q/2$). Repeating a symbol adds at most one agreeing role in a near-Latin list. Two fits at the $q-2$ threshold need at least $q-4>q/2+1$ common agreements. Rule 3 has a nonempty set of active bases, hence determines the datum when successful. Intercepts can change separately under independent translations of paired fields, but slopes do not change. $V$ ranges in $[-1/q,1]$, so the probe height lies between $B-(1+1/q)S_a-1$ and $B+(1+1/q)S_a+1$, contained in $(0,2B)$. Pair heights also lie there. Every fixed-mode main Bayes price is between zero and $2B$, **not** necessarily every pure action price.

**46, with §3.4.** Fix a mode, a datum and fixed intercepts. A hidden center need not be determined by the observed main letter. For each signal put
\[
 e_\ell=\Pr(A_\ell\ne C_\ell)+V(p_{C_\ell})-V(p_{A_\ell})\ge0.
\]
The sign is by coupling and the 1-Lipschitz property of both branches of $V$. The following are all the required contact cases.

1. At a pair contact the raw terms are zero and $V$ of a signal is half its pair-disagreement indicator. With no positive center flags all crosses vanish and the rest of the polynomial is nonnegative. A positive flag implies $d_U(p_C)<1/2$, hence $V(p_C)=d_U(p_C)-1/q$ by $\max p_C\le1/q+d_U(p_C)$. Then error plus $V(p_C)$ is at least $d_U(p_A)-1/q\ge1-3/q$, leaving $e_\ell\ge1/2-3/q>1/4$.
2. On a probe a non-near signal gives $-K$, already dominated. For a near-pure observation with a positive center flag the preceding bound, less $1/q$ for $V(p_A)$, suffices. For a near-uniform observation with center flag less than one, the error is at least $1/4-1/q$, $V(p_C)\ge-1/q$, $V(p_A)\le0$. So a flag mismatch leaves at least $1/4-2/q$. Raw flags need no such estimate: a raw field is its own center.
3. With matching observed and center flags, each pair has equal flags because its two centers are related by a symbol permutation. If all are zero the height's extra term is zero and the polynomial is nonnegative. Otherwise failure of the **true** fit on an active pair requires at least three roles where the observed affine equality is false. On every such role at least one field must miss its center, also for random hidden centers conditional on that role. Both observed $V$ values are nonpositive and both center values at least $-1/q$. Hence $e_{\rm base}+e_{\rm marker}\ge1/q$, counting a raw base's contribution as zero. The weighted surplus is at least $A/q>2\epsilon K$. If the true relations pass, uniqueness gives exactly the correct datum. Merely having one distinguished marker would not justify this case for arbitrary active bases.
4. To pass from contacts to arbitrary laws, peel off mass $u=b\min p(\text{specified letter})$ uniform on the contact, retaining its conditional center kernels and hence the same fixed affine relations. The normalized contact differs by TV at most $1-u$. The right side of (3.1) has Lipschitz constant at most $3S_a+32\epsilon K$: each flag costs four, each product of two flags at most eight, each square of a difference at most sixteen and each color expression at most 32; the mismatch constants are fixed. This is below the minimum height. The contact bound therefore gives at least $uH$. At $u=0$ positivity suffices. No product or disjoint-error assumption entered this upper bound.

## C. §14, entropy slack in the converse

**48–60.** For $Z_\ell=1+(q-1)2^{-a_\ell}$, summing over all integers $j\ge A$ bounds $\sum_\ell(Z_\ell-1)$ by $q2^{1-A}<1/4$, so $1<Z_s<2$ by comparison with the geometric series. Also $q2^{-A}<1/(200q(l+1))=\omega/2$. For active guesses $(1+2^H2^{-2H})/(2^H+1)=2^{-H}$. For the tuning buffer $2^{-2H}<2^{-H}/Z_s<1$, so the displayed cyclic zero fraction is strictly between zero and one and realizable on its reduced denominator. The signal and tuning log terms cancel in $P_0=B+lk+(d+1)H$. Every row has a zero: all-active modes, a supported action charging another main letter, correct active guesses and a tuning guess in the zero set. The maximum $2qB+2H(d+1)$ is valid. The regular translation group can include cyclic tag translations and every buffer translation. The constant passive price is rational and positive. This is not the whole-site passive branch of §6: here every bit has its own mode and the main question is present in **every** mode.

**62–75.** Work with an arbitrary law on all core words, conditional buffer marginals at the **entire** main word $x$, and arbitrary upper vector $l'$. Let active mean mode zero. For a given marginal $p$ the optimal active price $b_p$ is at least $l_p$ by the Gibbs identity, and $H-l_p=\log N-H(p)\ge0$. Separating a largest atom of mass $a=1-b_p/(2H)$ gives $H(p)\le1+(1-a)\log(N-1)=1+(1-a)H$. Thus when $\theta=0$, $a\ge1/2$ and the passive price is at least $l_p+H/2-2$. When $\theta=1$, $b_p-l_p\ge b_p/2-1>H/2-1$. Relative to $l_p-\alpha\theta/d$, either wrong choice costs more than $2B$ extra, including at $b_p=H$ with the specified tie convention. A single bit mismatch is enough to pay for **all** changes in the main Bayes price.

**77–83.** The order of minimization is important. In one lifted posterior, hold the decoder's mode vector $t$ fixed. The main term is bounded below by $g_Q^t(\lambda_i)$, not by the zero cost of observing a letter. Giving just the guesses access to $x$ supplies the pointwise buffer bounds. For each such $x$,
\[
 g_Q^t(\lambda_i)+2B[t\ne\theta_i(x)]\ge g_Q^{\theta_i(x)}(\lambda_i).
\]
Average over $x$, then minimize over $t$ (or randomize). Thus the expression involving the varying $\theta_i(x)$ is a valid lower bound, not a fictitious observation by the decoder. The kernel lifting each posterior is the same. Summing the conditional scalar entropies gives at least $H(Y\mid X)$, with nonnegative slack equal to the average divergence of the conditional law from the product of its marginals. Inserting this and (14.2) leaves the offset
\[
 \log m-\sum_b\log(NZ_b)-\log(N_tZ_t)-P_0
   =3k+\log T+\log Z_s-B .
\]
This proves (14.3) even when each question string and posterior are coupled through extra randomness in the ensemble.

**85–95.** Check the two-role argument at the new prices. Draw a common raw word. For two signal conditionals sharing an atom of mass at least $3/4$ on both sides, disjoint errors make $L$ the average divergence to the noise about that atom. Otherwise independent draws disagree with probability at least $1/4$ (if both maxima exceed $3/4$ they lie at different symbols), giving $L\ge a_\ell/8-\log q\ge1$. For tags with both maxima at most $1/4$ a diagonal-free coupling exists: any diagonal mass in a minimizing coupling can be reduced by a swap with an entry outside its row and column. The ordinary tag slack is the average divergence to uniform; on an exceptional step it is at least $(\log T)/8-1/2-B\ge1$. The pair question charges at least $B[Z_i\ne Z'_i]$ plus weighted half signal disagreements; when the main letters coincide the lower bound is just zero. The pair price is mode independent. Summing the slacks, the negative conditional entropies are exactly $-H(X)+H(R)$. Rearrangement of (14.3) gives (14.4), not merely an asymptotic inequality.

**92–103.** Conditional on $R$, the covariance of two scalar signal functions in the common-center coupling equals minus the product of the two off-center probabilities times the two changes in conditional mean. Dividing by the standard deviations gives at most $1/3$ in absolute value; exceptional independence gives zero. The history bound follows by expanding functions of their own histories into successive conditional differences, whose cross-time terms vanish even in the joint filtration. Applying it to the two conditional modal letters, summing symbol indicators, gives disagreement at least $(2/3)(1-\max p_{\rm mode})$ conditional on $R$. Such disagreement is possible only on an exceptional step. Freezing a most probable mode at each $R$ thus costs at most $2ns$ in expectation. This argument uses no property of the later tag coupling. Applying Gibbs to each scalar given its own past with those frozen centers gives exactly (14.5), with the true error term.

For signal violations, charge exceptional steps by $ns$, changed modes by $2ns$, and the rest by the first-side ordinary divergence sum $\le2ns$. A violation on the latter set costs at least $2(\omega/2)^2$ by the binary divergence inequality. For tags the corresponding TV gap is at least $1/(2q)$, and for raw letters it is $\tau/(8q)$ with total divergence $\le ns$. These give respectively the three coefficients in lines 99–101. These are **probabilities of histories**, not probabilities of seeing any noise. A direct comparison of mean error frequencies to equilibrium via TV would not preserve linearity.

## D. §14.4, coupling real posterior marginals

**105–111.** A good role's marginal $p$ has each entry within $\tau/(8q)$ of $1/q$. The residual row $P=(p-(1-\tau)U)/\tau$ therefore has entries in $[7/(8q),9/(8q)]$. The pure masses $\overline P_x-1/(2q)$ sum to $1/2$ and are nonnegative. Subtracting them leaves entries at least $1/(4q)$, row and column sums $1/2$. The positive permutation decomposition is valid over real weights: equal line sums imply the matching condition; a proper tight set gives two smaller matching problems, and without such a set deleting an arbitrary positive edge's endpoints preserves the condition. Subtracting the minimum along the resulting permutation removes at least one positive entry. The rectangular case follows by adding rows whose entries fill the column deficits (sum equal to the number of missing rows). No rationality of the law is required.

At an ordinary step the conditional chance of residual sampling, given the joint past and one role's realized symbol, is at most
\[
 \tau\,(9/8)/(1-\tau/8)\le 2\tau .
\]
A switch needs the residual branch. At an exceptional step the effective bit is **defined** as the request, not as a classification of the actually drawn list. Given the realized symbol and joint past, the one-role continuation law is the original continuation law regardless of the realized branch: this follows by backward induction because every next-step marginal depends only on that role's own past. Equivalently keep all past branch choices in the filtration and use fresh randomness at each step. Conditioning further on the whole one-role continuation and averaging out the other histories thus preserves the bound. This last argument is what permits the later conditioning on mode bits and predictor errors. It does not imply a bound conditional on two entire roles.

**113–117.** Disjoint signal errors exist since the total conditional miss probability is at most $q\omega<1$; the one erroneous role, if any, receives the correct conditional wrong-symbol law. For tags the column sums of the $q$-by-$T$ matrix are at most one. Independent sampling on a violation also preserves the required marginals. The union bound coefficient for all such violations and exceptional raw slots is no larger than
\[
 q(4+4/\omega^2+4q^2+32q^2/\tau^2)\le\Omega.
\]
It bounds expected counts of violations, thus also counts of discarded positions, without imposing independence. Each scalar role history has its true marginal, even if the joint history depends on a different mask.

**119–129.** The equal mixture of the sampled words is a posterior in (14.3). At each retained position distinct tags give a genuine contact at the selected question, even if the modes differ across roles. Since the true error probability equals $E N_e/q$ in each row, (14.5) in (14.3), multiplied by $q/A$, leaves $w_\ell(qV-N_e+\tilde z_{r(\ell),i})$ on retained positions and coefficient $q\epsilon/A=\eta$. Extending the row expression to discarded sites adds at most $qB/A+(q+1)S_a/A\le10q(B+1)$ per site, with their probe contributions set to zero. This accounts for missing heights and not counting a negative error term twice.

For a $q$-tuple with multiplicities $n_x$ and support size $s'$,
\[
 qV=\min(q-\max n_x,\ q-s'-1).
\]
Starting at Latin, $qV$ is $-1$, or $0$ after one error; starting at pure it is zero, or one after one error. For any other tuple $qV\ge0$ before noise and $qV\ge-1$ always. Thus $qV-N_e+1$ is the claimed $\phi$ on the prototypes and has conditional expectation at least $1-2q\omega\ge1/2$ on the other tuples at an ordinary step. On a violating step $N_e\le q$, so a loss of at most $3q$ covers it. Take these expectations **before** any later success indicator. The total right side fits
\[
 \big(q/A+10q(B+1)+3qS_a\big)W_*\le \sqrt M\,W_* .
\]
This proves (14.6) with a common set of frozen centers and conditional mode functions. No replacement of an arbitrary center by its value on a perturbed input was made.

## E. §15, scrutiny of the dimension-free step

**Lines 1–20.** There are two quantitatively different tasks. The all-Latin experiment must charge a nonnegative amount proportional to the final one-role defect $u$; for other requests only an error of order $u$ and a simultaneous predictor are needed. In particular a bound on non-Latin outputs alone would not suffice: the quantity subtracts a *random* complement of the read bit. The constants are extremely small but dimension independent. The coarse closeness step below uses $b+\tau$; only the subsequent rare-event argument removes the additive $\tau$.

**22–31, (15.1).** Work on one fixed joint past. A centered vector array $D$ under the role's prescribed marginal obeys
\[
 \|E_U D\|\le(\tau/8)\|D\|_U,\qquad
 \|D\|_U^2\le (1-\tau/8)^{-1} E_p\|D\|^2\le(1+\tau)E_p\|D\|^2 .
\]
The first inequality uses the coordinatewise relative error, not just an absolute error summed $q$ times. The ordered uniform distinct pair average equals
$(1+\lambda)\langle E_U D,E_U D'\rangle-\lambda\langle D,D'\rangle_U$.
The residual joint law may be arbitrary subject to the specified marginals; its contribution in absolute value is at most $(9/8)\|D\|_U\|D'\|_U$ before weighting. Hence after adding $\lambda\langle D,D'\rangle_U$ the coefficient on the product of marginal root mean squares is at most
\[
 (1+\tau)\big((1+\lambda)\tau^2/64+\lambda\tau+9\tau/8\big)\le5\tau .
\]
On an exceptional step the pair is independent, not necessarily uniform. Absolute scalar correlation is therefore at most $\lambda(1+\tau)+5\tau<1/2$ on ordinary steps and zero otherwise. For functions of whole histories, let each successive difference be the change in its conditional expectation under the **own** history. Its conditional mean given the entire joint past is zero. Unequal-time inner products vanish; the equal-time conditional estimate and Cauchy–Schwarz over histories and steps give the same factor $1/2$. The argument works also for Hilbert-valued functions by summing components. Pair exchangeability is not required.

**33–43, (15.2).** I checked the real-variable inequality including the signs at $0<f<1$. For a nonnegative function of second moment one on an ordinary marginal, $0\le f\le\sqrt{2q}$. From $e^z\ge1+z$,
$f^p\ge f^2(1-\xi\ln f)$, with continuity at zero. Put $G(x)=x^2\ln x-(x^2-1)/2$. It has $G(1)=G'(1)=0$ and $G''(x)=2+2\ln x\le2+\ln(2q)$ on this range, so
\[
 E G(f)\le (2+\ln(2q))E(f-1)^2/2\le4q\operatorname{Var} f.
\]
Here $E(f-1)^2=2(1-E f)\le2(1-(Ef)^2)$. Only an upper bound on the second derivative is needed. Convexity of $z^{2/p}$ at $1$ gives
\[
 \|f\|_p^2\ge1-8q\xi\operatorname{Var} f
   =(Ef)^2+\tfrac34\operatorname{Var} f.
\]
By homogeneity, the covariance bound and two-dimensional Cauchy–Schwarz (even using $1/2$ instead of $3/4$), $E(fg)\le\|f\|_p\|g\|_p$. At an exceptional step this follows from independence and $p>1$, with no lower bound on atom masses.

For arbitrary nonnegative functions of two full one-role words, condition on the joint past through the penultimate step and apply the last inequality. Each resulting conditional $p$-norm depends just on its **own** history, also when another role alone made the step exceptional. Repeat. The iterated norm telescopes by the tower identity for the $p$th powers. Indicators now give (15.2). A proof by assuming that the entire pair law is a tensor product would not work here.

**45–68, (15.3).** Let $D_t,D_t'$ be the vector increments in the first two roles and use $A_t$ equal to the entire array on own-good histories and zero on own-bad ones. The collision probability is
$\|\mu\|^2+\sum_t E\langle D_t,D_t'\rangle$. It is at most $b$. The error terms in (15.1) sum to at most $5\tau W$ by Cauchy–Schwarz. For the term with coefficient $-\lambda$, one needs an **upper** bound on the array inner product restricted to all-good histories. The proposed upper bound is $\|A+A'\|_U^2/4$, nonnegative even if a third role alone has a bad history; on good histories its difference from the inner product is $\|A-A'\|_U^2/4$. The history correlation estimate gives $E\|A-A'\|_U^2\ge E\|A-EA\|_U^2$ since the two marginals are identical. Thus
\[
 b\ge \|\mu\|^2-\lambda(1+\tau)(W-W_b)
 +(\lambda/4)\sum_t E\|A_t-EA_t\|_U^2-5\tau W.
\]
Using $W=1-\|\mu\|^2$ and $(1+\lambda)/q=\lambda$ gives line 65. Each of the three quantities in (15.3) is bounded by $4(q-1)(b+6\tau)\le Z$. The indicator of all histories being good cannot simply be deleted from a signed expression.

**70–75, (15.4).** This is a new one-role coupling, not a claim that the original joint law is close in TV to a product. Draw an independent-uniform coordinate $U_t$ at each step maximally coupled to the true conditional. Both $D_t(H,R_t)$ and $d_t(U_t)$ are centered given the joint past. Their differences at different times are orthogonal. At a single step replacing $d_t$ by the uncentered $EA_t$ can only increase the expected square, by the squared norm of the constant removed. Do this **after** splitting the total error into step energies. The three successive squared error sums are at most
\[
 W_b,\qquad
 \frac{\tau}{8q}\,4q\sum_t E\|A_t\|_U^2,\qquad
 \sum_t E\|A_t-EA_t\|_U^2 .
\]
The middle estimate uses the conditional mismatch bound only on good histories, where the squared distance of two array entries is at most $4q\|A_t\|_U^2$; on bad histories the array is zero. The last uses the uniform marginal given both pasts. Multiplying their sum by three gives at most $6Z+(3/2)\tau(1+\tau)\le8Z$. This does not evaluate $f$ on a modified word.

**77–81, predictor.** Represent the original categorical output using the uniforms and an independent seed by sampling the conditional kernel at the uniform word; a finite product of the kernels supplies such a seed. Projection onto constants and centered single-uniform spaces has squared residual $e_0\le8Z$. I checked the portion of §5.1 being reused without its independent-substitution pair hypothesis:

1. The sum $W'$ of first-level squared projection norms is $1-\|\mu\|^2-e_0>3/4$. For any coordinate split $S,T$ form a rectangle by resampling each block independently, with independent seeds at the four corners. The alternating sum of the projected additive function vanishes. A nonzero alternating sum of categorical unit vectors has squared norm at least one, so its probability is at most $16e_0$. Both edges out of the first corner changing their categorical value force that event, by inspecting the first corner's coordinate.
2. Each true edge changes with probability at least the corresponding block projection weight $W_S$ or $W_T$, by conditional variance upon resampling that block and the seed. On an edge the projection difference is within $1/4$ of the true difference except with probability at most $64e_0$. The two **projected** edge differences are independent, since they use disjoint pairs of block variables. The chance that both exceed $1/2$ in norm is thus at least $W_SW_T-128e_0$ and at most $16e_0+128e_0$. Therefore $W_SW_T\le272e_0$.
3. A fair split has $E W_SW_T\ge W'(W'-\max_j W_j)/4$, whence $W'-\max W_j\le1500 e_0$. At a maximizing $j$ the conditional variance, hence the modal error, is at most $1501 e_0$. Because $Z\le500q c$ in this case, $1501\cdot8Z<1/(2q)<1/q-\sqrt Z$, so every symbol must occur in that predictor. It is a permutation.
4. The projected norm at $j$ is at least $\sqrt{3/4}$ since $W_j\ge1-1/q-Z-1501\cdot8Z$. Projecting the error in (15.4) gives $\|d_j\|_U\ge\sqrt{3/4}-\sqrt{8Z}>1/2$, so $\|EA_j\|_U^2\ge1/4$. As $A_j=0$ on own-bad histories, $w\le4Z$. Transferring $\sigma(U_j)$ to $\sigma(R_j)$ costs at most $w+\tau/(8q)$ in probability. Counting $w$ once more for the separate bad-history event gives $u=e+w\le13000 Z\le u_0$. Under **any** mask these two one-role probabilities are unchanged. Outside their union across the $q$ roles the chosen slot is ordinary and a common symbol permutation gives exactly the corresponding list, so $\phi=1-\tilde z_j$. On the union the difference is at least $-1$. This proves both parts of assertion 2 without using correlation under non-Latin requests.

**83–95, the linear charge.** Write $v'=u^{1+\kappa}$. For distinct roles (15.2) bounds the intersection of their own error-or-bad events by $v'$, since $2/p=1+1/(64q-1)$ and each one-role probability is at most $u$. The inequality $u^\kappa\le1/(10^5 q^4)$ follows from the exponent $64q$ in $u_0$.

* An ordinary switch can hurt only if some role errs. Its negative part has expectation at most $2q\tau e$ by conditioning on the erring role alone; bounding it just by $\tau$ would lose the theorem.
* On an ordinary Latin read, one predictor error and no other errors force a collision of outputs. Requiring that role one err, excluding its bad history, a switch and errors or bad histories of other roles, gives at least $(e-w-2\tau e-qv')/2$. The actual contribution is nonnegative even if this lower bound is negative.
* The event of role one alone having an own-bad history has probability at least $w-qv'$. It is a past event, so roles two and three draw independently there and coincide with probability at least $(1-\tau/8)^2/q\ge1/(2q)$. The probability lost to errors of these roles is at most $2v'$ **unconditionally** by intersecting with the bad history of role one. At an exceptional slot the effective bit is one. The resulting contribution is at least $\frac12((w-qv')/(2q)-2v')\ge w/(4q)-2v'$. This is what handles errors supported exclusively on the bad histories.

Taking $1/(4q)$ of the second nonnegative contribution and all the others gives $u/(8q)-(2q+1)\tau u-3v'\ge u/(16q)\ge c u$. This includes $u=0$. When $b\ge b_0$ take $u=1$ and any predictor: $E\phi\ge b_0/2$, and the random subtractand has expectation at most $\tau\le b_0/4$; assertion 2 is then vacuous or follows from the bound $-1$. This establishes Lemma D under the stated coupling without a residual dimension-dependent term.

## F. §16, simultaneous tests and extraction

**Lines 1–20.** Choose predictors for all rows using one experiment and compute loads **before** repair. Adding and subtracting the complements of the read bits gives exactly the sum of the Lemma D differences, with weights, plus $\sum(T_r-L_{ri})\tilde z_{ri}$. The discrepancy has total sum zero and $\ell^1$ norm $2P$, so its expectation differs from the value on the requested mask by at most $2\tau P$. On all-Latin the requested value is zero and the charges sum to at least $c E_*$ since every $w_\ell\ge1$; generally the errors cost at most $qS_a E_*$. This verifies (16.1).

The descending-weight repair works even when several rows of one field read the same slot. After removing already repaired heavier layers, a slot outside the current weight's designation has target at most $w-1$, and a designated slot at most $2w-1$. Thus $j$ copies in a wrong slot force at least $j$ excess, and $j\ge2$ in a right slot force at least $j-1$. Move precisely those copies to missing designated slots. One move increases positive excess by at most $w$, so the per-layer increase is bounded by the factor $1+w$. Removing a corrected layer from both loads changes no discrepancy. There are at most $lG P$ moves. Do **not** substitute repaired loads in (16.1). Count a changed row as a failure regardless of the realized symbols. The expected number of sites with any failure is at most $q E_*+lG P+W_*=U_*$, using also the raw bases at their own sites. Outside these failures every row reads an ordinary slot by the stated symbol permutation and after at most one role error its flag is exactly the effective read bit.

**22–31.** Defectiveness, and the data after filling in arbitrary data at defective sites, depend on the deterministic repaired maps and not on the sampled mask. In particular a common datum at a good site means that for **each** pair its map on all $q$ symbols has a fit of at least $q-2$ with that slope; separate intercepts are allowed. Repeated tests of the same words cannot choose a fresh datum. As a bilinear form the cross sum has two integer matrices. Each unweighted summand is a difference of partial permutations, with row $\ell^1$ norm at most two per matrix. Thus a combined row has norm at most $2K$. The chance that either endpoint of a product is switched is at most $2\tau$, regardless of correlations. Bounding only **after** combining terms gives (16.2). Bounding uncombined summands would introduce an inadmissible $O(n\tau)$.

**33–47.** At a nondefective, correctly read site with a Latin base, the noiseless paired lists fit the true map on at least $q-2$ roles. One base and one marker error can leave as few as $q-4$. A different map passing the observed $q-2$ test would then have at least $q-6$ common agreeing roles with the true one, impossible since $q-6>q/2+1$. Same-slope maps with different intercepts cannot coincide either. Failure to find a datum gives $K$, which dominates the bounded polynomial. If all bases are pure, the crosses and fixed squares vanish; there is no entitlement to the mismatch term then. Thus outside failures and defects we can always charge the effective crosses and squares, and charge the role-averaged mismatches whenever at least one base is Latin. At most $2K$ per failed or defective site covers the comparison loss. This and (16.2) imply the first line of (16.3).

**49–51.** With only one column requested, all cross products vanish pointwise on the request. At a defective site without a relevant switch or a failure they still vanish for **every possible datum**, and the observed price contribution is nonnegative. The loss to the effective cross comparison at defective sites is therefore at most $2K(U_*+a\tau m_*)$ in expectation, in addition to the switch estimate for the combined matrices. This proves the second bound with room. On all-Latin, with no relevant switch or failure, all cross differences vanish pointwise, again regardless of datum. On a nondefective site a single raw base remaining Latin suffices for the mismatch penalty. Conditional on each entire role, switching the first raw slot costs probability at most $2\tau$. Hence the expected mismatch amount is at least $(1-2\tau)D_*$ before subtracting failures. This argument does not require the mode to be a function of the raw data alone.

**53–57.** To force a positive charge at a defective site presample the independent primary uniform Latin lists. If slots match pairwise but the required common fit does not exist, noiseless primary lists necessarily give $K$. Otherwise fix one conflicting pair by the deterministic maps. The relative symbol permutation of two independent uniform Latin lists is uniform, even after their respective fixed output relabelings. For a given affine map a permutation differing on at most two symbols is that map or its composition with a transposition. Thus the chance some permitted map fits is at most $Jq(1+\binom q2)/q!<1/8$, using $J\le q/2$, true at $32$ and decreasing with $q$. Neither claim conditions on later success.

Each raw slot can appear in at most $a=2(l+3)$ relevant readings across sites, since each repaired field uses a positional permutation. The expected number of exceptional relevant readings is at most $a W_*$. Subtract further at most $U_*$ failures, $a\tau m_*$ residual draws and $l q\omega m_*$ ordinary signal errors; the last is valid by the per-step conditional bound. Since $a\tau+l q\omega<1/4$, the surviving positive charge relative to the **zero** effective cross there is at least $K(m_*/2-U_*-aW_*)$. Elsewhere the adverse comparison at defective sites is bounded exactly as in the one-column test. Adding the nondefective mismatch estimate, allowing the failures again where necessary, and applying (16.2) gives the third bound with the stated $8K$. The positive event and the possible negative contributions need not be independent.

**59–78.** Here are my less compressed intermediate estimates from (14.6), (16.1), (16.3):
\[
\begin{split}
 cE_*+\eta(m_*+D_*)/2
 &\le \sqrt M W_*+2\tau P+4K\eta\tau Z_*+
      8K\eta(U_*+a\tau m_*+aW_*),\\
 P&\le3\sqrt M W_*+6\tau P+3q S_a E_*+
      12K\eta(\tau Z_*+U_*+a\tau m_*),\\
 \eta(C(z)+E F(\tilde z_1))
 &\le\sqrt M W_*+(1+2\tau)P+qS_aE_*+
      4K\eta(\tau Z_*+U_*+m_*).
\end{split}
\]
The second inequality sums three requests, each only in its own column and only at **positive deficits** $T_r-L_{ri}>0$. Their total is $P$. The last uses the unrestricted request lower bound $-P$ for the signed load. The one-mask coefficient bound in line 77 dominates each entry after expanding $U_*$; it is below $M/8$ by the displayed product for $M$ (already $\sqrt M$ dominates each of $4,q S_a,20K(1+q+lG+a)$ and $\sqrt M>32$). Thus (16.5) holds. The three-column sum still fits $M$.

Complement **both** secondary columns of a requested mask. Composition and column-alignment checks change sign in the sum because permutations preserve sums, and color differences change sign pointwise. Thus $C$ changes sign, not necessarily the *realized* cross on effective masks. Dropping the nonnegative expected squares from (16.5) for the two requests bounds $\eta |C(z)|$ by the same right side. With column three zero and column two arbitrary, testing the indicators of positive and negative rows as column one bounds $\|H_2 z_2\|_1$ by twice this cut bound divided by $\eta$. Each nonzero integer row contributes at least one with probability at least $1/2$ under uniform bit $z_2$, by fixing all but one nonzero coefficient. This gives the factor four for $H_2$; repeat for $H_3$. The total factor eight cancels the $1/8$ in (16.5). All three lines of (16.4) follow.

**80–85.** Set $Q_*=W_*+3\eta H_*$. With $\tau=\eta$, $c\le1/2$, the first inequality gives $A_*\le M Q_*/c$. The second gives $P\le M(1+M/c)Q_*$ and the third $\eta Z_*\le M(1+M/c)(1+M)Q_*$. The sum is at most $10M^3 Q_*/c$. The coefficient of $H_*$ reintroduced on the right is $30M^3\eta/c=30/(10^4 M)<1/2$, so the claimed $20M^3 W_*/c$ follows, including $W_*=0$. This is a simultaneous absorption, not an iteration over word lengths.

**87–93.** Adding (16.5) at complementary requests bounds the expected squares at either request by $M(W_*+H_*)/(4\eta)$, below $Y_*$. The two expectations may involve different laws of the effective mask; their nonnegativity suffices. Also $m_*,D_*,Z_*\le H_*/\eta\le Y_*$. For a false positive on a nondefective site the two requested indices in the first column are different. Under independent fair bits their square is one with probability $1/2$, and at most $2\tau$ is lost to switches. Hence there are at most $3Y_*$ such pairs of site and word, in total.

The composition matrix at a relation is $P_{u,1}^{\top}P_{v,2}-P_{w,1}^{\top}$, not $P_{u,1}^{\top}(P_{v,2}-P_{w,1})$. Its row disagreement count is the Hamming disagreement of $\pi_{u,1}$ and $\pi_{v,2}\pi_{w,1}$, by invariance under inversion and multiplication. Zero combined entries force zero in each separate matrix: the largest nonzero power exceeds the sum of all smaller powers and individual entries are $0,\pm1$. Hence each relation has at most $Z_*$ discrepancies, and $u=u\,1$ aligns the first two columns up to $Z_*$. Passing fully to the first column costs at most $2Z_*$ per relation. The inverse relations give at most $2Z_*$ per inverse literal, and each extension by a signed literal adds at most $4Z_*$. Thus the actual word on the recovered generators differs on at most $4|w|Z_*$ sites. The empty word is exact.

For color $t$, the column-two matrix applied to the all-ones vector is
$P_{w,1}^{\top}[b_w=t]-[c_w=t]$. At a fixed point, equality for the three colors implies $I_w=1$. Thus at most $3Z_*$ fixed points per word are missed. This direction does not follow from the squares. Taking a union bound and paying at most one per incorrect site gives
\[
 n(\bar p-v_n)\le m_*+D_*+3Y_*+
    \sum_{w}(3+4|w|)Z_*\le(10+4L)Y_* .
\]
Here the mean acceptance of the recovered action is at most $v_n$ and $D_*/d\le D_*$. These are genuine permutations on the original $n$ positions. Finally $(10+4L)M(1+20M^3/c)\le10^4 M^6/c$, so the asserted $C_Vns$ suffices.

**94–101.** For every law and upper vector the exact excess of $n\log m-H(X,Y)+E l'$ over $n(P_0-\alpha v_n)$ equals $n(s-\alpha(\bar p-v_n))\ge ns/2$. The slope and the sign both matter here. Taking the law proportional to $2^{-l'}$ identifies the first expression with $-\log E_{\rm unif}2^{-l'}$. This proves (16.7). In particular equality at this slope requires $s=0$ for that tilted law, not just that the extracted model be optimal.

## G. §16.4–5, attaining the information bound and using W

**103–110.** On $[n]$ choose a maximizing permutation action. For each word color nonloop cycle edges properly (two colors on even cycles, three suffice on odd ones) and set $b_w=P_wc_w$. Then $I_w$ is exactly the true fixed-point indicator, including singleton cycles. Fix its data and modes beforehand. Transport the raw fields by these permutations, and give every marker the affine image of its own base. Under **every** posterior the marginal $V$ differences sum to zero by these permutations and the bijectivity of symbol relabelings. The center flags are transported raw flags, which can be fractional. Composition cancels because $P_u=P_vP_w$; e.g. $P_u^\top P_v=P_w^\top$. Column and color checks cancel as well, and all marked squares and bit mismatches vanish. The upper contact applies separately to each coordinate with the same fixed modes across all questions. Fixed buffer guesses can be used regardless of posterior correlations. Equation (1.3) now proves implementability of $l_0$. No high-probability restriction to a set of typical words enters this argument.

**112–117.** The law $\mu_0$ is exactly proportional to $2^{-l_0}$: the main normalizer is constant over raw words and tags, passive prices are constant per affected coordinate, and all remaining tilts are independent given the raw data. The uniform exponential mean per block is
\[
 2^{-nB}(Z_s/q^l)^n Z_t^n 2^{-ndH}
       2^{(\alpha/d)\sum_{ib}\theta_{ib}}
   = 2^{-n(P_0-\alpha v_n)} .
\]
This also verifies (16.8) by Gibbs equality. The normalized tilted passive law is uniform, even though its unnormalized constant need not be rational. All probabilities in $\mu_0$ are rational; thus $d_0$ is rational, and $B\le d_0\le B+S_a+2H(d+1)\le J_0$. This is a finite attaining law, not a sequence of types.

**119.** Sample $U\sim\mu_0$ independently of the input word $x$ and output the translation $x-U$ in the product of cyclic groups. Translate an implementing strategy by this output. The worst cost at $x$ is at most $l_0(U)$ and the information is $H(x-U)-H(U)\le n\log m-H(\mu_0)$. This holds for every source prior, not only uniform. Passing from the output strategy to a vertex sampled from its vector decomposition preserves the mean upper price and cannot increase information. One may instead defer vertex decomposition until after combining channels. This is not a randomized encoder for (1.1).

**121–127.** Since $D<1$, an integer $h\ge\max(2J_0+1,D(J_0+1)/(1-D))$ exists. The final raw maximum $J_0+h+1$ is at most $h/D$; scaling both price and budget gives the requested rational $D$. The extra guess has uniform exponential mean
$(1+(2^{h+1}-2)2^{-h-1})/(2^{h+1}-1)=2^{-h}$, the same as the constant action. Each combined row still has a zero. For any joint strategy choose, at each core word $w$, a whole question string maximizing the **projected core** loss. The resulting core vector $l'(w)$ is an upper vector; the string is common to every extra word $z$ at that $w$. Hence a combined upper vector satisfies
\[
 l(w,z)\ge l'(w)+\sum_i E\,c_{\rm extra}(z_i,A_i(Q_w)).
\]
The extra outputs may depend on all core questions. The uniform average over $z$ of the exponential of the negative right side factors by input positions. Jensen in each action law bounds the product by $2^{-nh}2^{-l'(w)}$, without asserting independence of the actions. Averaging over $w$ and using (16.7) gives the lower bound on $R_n/n$ via the direct dual inequality in A.

For the reverse direction the extra tilt gives error probability $(N'-1)/(2N')$, mean $d_1=(h+1)(N'-1)/(2N')\le(h+1)/2\le h-J_0$, and information at most $h-d_1$ by the translation calculation. Use it with probability $d_0/(h-d_1)$ and otherwise use the constant-price action. Revealing the independent coin leaves information at most $d_0$ per position and price $h-d_0$. Combine independently conditional on the two inputs. Subadditivity of the two output entropies and conditional independence give an information upper bound equal to the sum even for dependent inputs. Each output pair describes a combined strategy and its upper costs add. Vertex sampling is legitimate as above. Thus (16.8) gives exactly the desired upper bound and (8.2) yields $R_J=P_0-\alpha\sup_n v_n$. In particular the coefficient is chosen **before** any optimization over lengths.

**129–137.** The strict upper cut of any rate is c.e. directly from $\inf_n(\log K_n)/n$ and finite integer comparisons with rationals. It computes real estimates by bisection. For a fixed irrational value, estimates to arbitrary requested precision decide the cut by separation from a queried rational. For a fixed rational value both are computable, with no uniform rationality decision claimed. Thus every individual degree is c.e.; W and the invertible rational affine map in V give the converse. The zero-loss fractional-cover formula and the trivial full-budget code handle the endpoints. For a noncomputable rate equality with one finite information value or finite count would be impossible, as each is computable. Even a computable selector of one sufficiently accurate length for each precision would yield estimates by evaluating that length. This is about a fixed table's real value, not hardness of one predetermined truth value. Finally $R_C-R_J=R_1-R_J=\alpha(v-v_1)$, consistent with finite improvements even when all numbers happen to be computable.

## H. Further adversarial checks and consequences

The following deductions are not needed to close (14.1). They test the equality cases and the normalizing gadget more stringently than a check of the limits alone.

### H.1 Finite counts are strictly larger

Write $r_n=P_0-\alpha v_n>0$. If a label serves a family $\mathcal B$ in the combined table, its finite raw worst vector $l$ obeys
\[
 \frac{|\mathcal B|}{(m N')^n}2^{-nh}
 \le E_{\rm unif}2^{-l}\le2^{-n(h+r_n)}.
\]
In particular $\mathcal B$ is proper. Every exterior word has strictly positive summand, so the **first inequality is strict**. Counting any cover gives $\log K_n>n r_n=R_n$ at every length, even for a perfect finite source model. The second inequality can be an equality for the tilted strategies.

More generally, whenever $D>0$ and $K_n>1$, one has $R_n<\log K_n$. If $R_n=0$ this is immediate. Otherwise use an attaining finite dual slope $s$ from (8.1) and a minimizing prior for its exponential game. If a label serves prior mass $a$, its moment is at least $a2^{-snD}$, while the game's worst upper-vector moment is $2^{-R_n-snD}$. Hence $a\le2^{-R_n}<1$, and the positive exterior mass makes the first bound strict. Summation over $K_n$ labels proves the claim. Finite $s$ is essential; this argument is not for zero budget.

### H.2 Equality in the core moment leaves no hidden mode or approximate slope

Let a finite upper vector $l'$ attain equality in (16.7), and use its strictly positive normalized Gibbs law. Section F gives $s=0$ and $\bar p=v_n$. Then (14.4) forces uniform raw data, no exceptional pair steps, zero ordinary divergences, and zero discrepancies between history modes and frozen centers. In the one-role law each conditional signal therefore has the specified positive noise about its frozen center, and each tag is uniform. These conditional kernels give product noises given the raw word, followed by independent uniform tags.

The absorption gives $E_*=P=m_*=D_*=Z_*=0$. The centers are now exact symbol permutations of raw slots (full raw support removes null ambiguity), the loads are exact, all pairs read matching slots, and each has the common affine fit within two symbols. The extracted action is optimal; the data satisfy $b_w=P_wc_w$ and the exact fixed-point test. In particular $\theta_i(X)$ is fixed for every $X$.

To probe the remaining freedom, use (14.3) on **exact uniform Latin lists at every raw slot**, independently by slot, with disjoint errors in each row and independent such trials across rows, and uniform lists of distinct tags independently at each position. This is now an admissible ensemble without any residual branches because the raw law is uniform. All center lists are Latin, all observed fields are near Latin, and the main heights have expectation
\[
 n(B+d_s)+\epsilon E\sum_i\psi_i,\qquad \psi_i\ge0 .
\]
Indeed $V$ increases by $1/q$ per error and the expected number in that row is $q\delta_\ell$. The right side of (14.3) is exactly $n(B+d_s)$, so every such contact has $\psi_i=0$, and all intervening lower bounds on expected loss are equalities.

A paired symbol permutation at distance one from a valid affine map is impossible, since both are bijective. If it differs in two symbols, take a marker-only error on a role where it previously agreed. That event with no other errors has strictly positive probability. It destroys the $q-2$ fit and no different affine map can pass: the original base list is Latin and at least $q-5>q/2$ common agreements would be required. This gives $K$ instead of zero, impossible. Thus the marker relation is actually exact, not just within two symbols.

Equality in the conditional entropy subadditivity in (14.3) yields independence of the buffer scalars given $X$. At any of the positive-probability Latin posteriors above, a minimizing action exists per question. It must use the fixed modes, since the price for a different mode exceeds the entire possible main saving strictly. For each active or tuning guess, equality in the conditional Gibbs inequality forces the conditional marginal at **every role** to be the tilt at that very guess; passive equality forces uniform. In particular these marginals agree across every pair of main words in the support of the same such posterior. The graph of these co-occurrences is connected: given two arbitrary main words, choose a third with each raw symbol and tag avoiding both corresponding symbols and tags, and with every signal correct. Each of the two resulting pairs extends to $q$ words in this ensemble by filling the Latin lists and distinct tag lists and taking no further signal errors. Such a tuple has positive probability because even multiple errors of the original word are in separate rows, each with positive error and positive no-error probabilities. Thus the conditional buffer law is constant in $X$, and fixed guesses realizing all these tilted marginals can be used.

Consequently $l'$ equals a vector of the form of the attainment display in §16.4, allowing arbitrary symbol permutations of individual nonraw base rows and arbitrary intercepts in the exact affine marker relations. Indeed its Gibbs law is now precisely that vector's Gibbs law, and the common exponential mean fixes the additive constant. Conversely the same contact proof and tilt work for these relabelings. This check rules out an alternative extremum based on choosing hidden modes from the actual input.

For a combined upper vector saturating the combined uniform moment, even the auxiliary price profile separates. Project an implementing strategy to its core worst vector $l'$. All inequalities from G's projected-core argument must be equalities, so $l'$ is one of the just-described core optimizers. For **any** core-maximizing string at a given core word $w$, equality holds pointwise in the combined inequality for every $z$, by positivity of the uniform probabilities. Equality in Jensen for each auxiliary letter forces a deterministic extra price vector at each position: all pure actions of positive mass have identical prices on every extra input. For the Latin ensembles just used, the chosen probe strings are maximizing strings for the projected strategy simultaneously at every core word in a lifted posterior. In fact the strategy costs at most $l'$ pointwise and reaches its expectation there, by equality throughout (14.3). The conditional buffers have full support, so the same connectivity argument now links all core words. Thus $l(w,z)-l'(w)$ is the same fixed sum of pure auxiliary prices for all $w$. No assumption that auxiliary answers ignored the core questions was required to get this conclusion.

### H.3 One table, a whole budget interval, and every $n$

There is a useful stronger variant. For any rationals $0<D_- \le D_+<1$, the same core can be completed to a **single** transitive rational table with
\[
 R_n(D)/n=P_0-\alpha v_n+h-\frac{hD}{D_+},\qquad
 R_J(D)=P_0-\alpha v+h-\frac{hD}{D_+}
 \quad(D_-\le D\le D_+)
\]
at every rational budget in the interval. In particular the same c.e. degree and the same difference $R_C-R_J$ can hold throughout an arbitrary compact rational interval in the interior. This is not an assertion that one finite table can have a positive rate up to $D=1$.

Here is a direct proof. Put $\lambda=(1/D_+-1)/2>0$ and choose $h$ a sufficiently large positive multiple of its denominator. Use positive price $b=(1+\lambda)h$ for a new one-question cyclic guess, zero fraction
\[
 f=\frac{2^{-h}-2^{-b}}{1-2^{-b}}\in(0,1),
\]
and constant action of price $h$. The alphabet size is the reduced denominator of $f$ and the zero residues form a consecutive interval. Each pure action has uniform exponential mean $2^{-h}$. The tilted guess price is $e=b(1-f)2^{h-b}\le b2^{-\lambda h}$; its translation channel has information at most $h-e$ per symbol. Require
\[
 J_0+b\le h/D_+,\qquad J_0+b2^{-\lambda h}<hD_-/D_+ .
\]
These eventually hold and can be tested by rational arithmetic. Divide **the one table** by $h/D_+$. At budget $D$ the raw target is $d'=hD/D_+$. For every core maximizing choice used above, $0\le d_0\le J_0$, so $e\le d'-d_0\le h$. Mix the auxiliary tilted channel with the constant action, with tilted weight $(h-d'+d_0)/(h-e)$. Its price is $d'-d_0$ and its information is at most $h-d'+d_0$. Combining with (16.8) proves the displayed finite upper bound; the projected-core moment gives exactly the matching lower bound at raw slope one. Taking the infimum gives the rate identity. No budget-dependent modification of the table is used.

## I. Independent finite certificates and limits of the checks

The single code block below needs only the Python standard library and enabled assertions. It is designed to be extracted without edits. The constant checks use one **legal** smallest-$q$ instance with five listed cross terms (including formally zero ones); reciprocals avoid constructing enormous alphabets. The residual test checks a heterogeneous $32$-role marginal matrix with nonuniform column averages. The two-slot experiment uses a deliberately much larger stress parameter, not the small-constant hypothesis of D: after a first Latin draw exactly one of the $32$ histories is singular, so even the two apparently good roles at a pair of distinct nonzero histories are conditionally independent at the second step. First-pure histories instead include ordinary second steps. The checks use exact powers to eliminate the rational exponent in (15.2). Other checks concern slope ambiguity and a marker-only error, the sign of the composition relation, cancellation with a nontrivial color permutation, the normalized buffer and tangency identities at small exponents, mixing on an interval, a joint auxiliary example with correlated answers, and a test with genuinely varying exact-size optima.

These are finite consistency and regression tests, not exhaustive enumeration of a construction-sized table, an independent numerical solution of $R_n$, a proof of hypercontractivity on arbitrary laws, or a proof of an undecidability result. Those steps require the analytic arguments above.

```python
import sys
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial, isqrt
if not __debug__ or sys.flags.optimize:
    raise SystemExit("Do not optimize away assertions.")

# Legal parameters: one tested empty word, no generators, denominator 3.
q, l, d, L = 32, 3, 3, 2
K, G = 1+d+1+2*(2**5-1), 2*3*5
A = 256*q*(l+1)
Sa = A*(2**l-1)
B = 100*(Sa+K+1)
M = (1000*(q+1)**2*(l+1)**2*(K+1)**2*(G+1)*(B+1)*(L+1))**2
U = (10**5*q**4)**(64*q)                 # reciprocal u_0
C = 4*10**8*q**3*U                       # reciprocal c
T = 10**4*M**4*C                         # reciprocal tau and eta
O = 100*q*(l+1)                          # reciprocal omega
a = 2*(l+3)
assert A*K < q*T and 2*q*O < 2**A
assert 4*a < T and 4*l*q < O and 4*(a*O+l*q*T)<T*O
assert q*(4+4*O**2+4*q*q+32*q*q*T*T) <= 10**4*q**3*T*T*O*O
assert M>8*(isqrt(M)+4+q*Sa+20*K*(1+q+l*G+a))
assert 60*M**3*C <= T and (10+4*L)*(1+20*M**3*C) <= 10**4*M**5*C
assert 13000*500*q*U <= C and 4*q*q*500*q < C
assert 2*q*1501*8*500*q < C
p = 2-F(1,32*q)
assert 2/p-1 == F(1,64*q-1)
t = F(1,10**5*q**4)
assert t*T >= 1 and (2*q+1)*t+3*t <= F(1,16*q)
r = F(1,q-1)
assert (1+t)*((1+r)*t/64+r+F(9,8)) <= 5
assert r*(1+t)+5*t <= F(1,2)

# A heterogeneous ordinary slot. All entries below are counts over 8 q^2.
X = range(q)
R = [[8+(x==i*i%q)-(x==(i*i+1)%q) for x in X] for i in X]
pure = [sum(col)-4*q for col in zip(*R)]
mat = [[q*z-pure[x] for x,z in enumerate(row)] for row in R]
assert min(pure)>0 and len(set(pure))>1 and sum(pure)==4*q*q
assert all(min(y)>=0 and sum(y)==4*q*q for y in [*mat,*zip(*mat)])

# Exactly two slots. Use a larger stress tau, not the theorem's tiny value.
# First slot is pure with probability t/2 and otherwise uniform Latin.
# At history h=0 the second marginal is singular. Thus after a Latin list
# (even when both displayed histories are good!) slot 2 is exceptional.
t = F(1,4096)
def prob(h,x):
    if not h:
        return F(x==0)
    return (1+t*((x==h)-(x==(h+1)%q))/8)/q
off = (1-t/2)/(q*(q-1))
diag = {h:{x:prob(h,x)-(1-t/2)/q for x in X} for h in X if h}
for h in diag:
    assert sum(diag[h].values())==t/2
    assert all(0 <= v <= 2*t*prob(h,x) for x,v in diag[h].items())
ev = [lambda h,x:not h, lambda h,x:h and h==x, lambda h,x:x==0,
      lambda h,x:x<h, lambda h,x:h==3 or x==1, lambda h,x:h==1 and x==1,
      lambda h,x:True]
sets = [[{x for x in X if f(h,x)} for h in X] for f in ev]
marg = [[sum(prob(h,x) for x in row) for h,row in enumerate(f)] for f in sets]
for i,j in product(range(len(ev)),repeat=2):
    u,v = marg[i],marg[j]
    x,y = F(sum(u),q),F(sum(v),q)
    joint = off*(sum(u)*sum(v)-sum(b*c for b,c in zip(u,v)))
    zz = u[0]*v[0]
    for h in diag:
        s1,s2 = sets[i][h],sets[j][h]
        both = s1 & s2
        zz += off*(len(s1)*len(s2)-len(both))+sum(diag[h][z] for z in both)
    joint += t*zz/(2*q)
    assert 0 <= joint <= min(x,y) and (i!=6 or joint==y)
    assert 4*(joint-x*y)**2 <= x*(1-x)*y*(1-y)
    assert joint**(64*q-1) <= (x*y)**(32*q)

# Affine ambiguity, and an equality-breaking error on a near-affine pair.
assert q-6>q//2+1 and 8*(q//2)*q*(1+q*(q-1)//2)<factorial(q)
marker = list(X)
marker[0],marker[1],marker[2] = 1,0,4
for s,b in product(range(1,q,2),X):
    aff = [(s*x+b)%q for x in X]
    if s!=1:
        assert sum(x==a for x,a in zip(X,aff))<=q//2
    assert sum(x==a for x,a in zip(marker,aff))<=q-3

def qV(row):
    return min(q-max(row.count(x) for x in row),q-len(set(row))-1)
for row in ([0]*q,list(X)):
    for x in X:
        changed = [x]+row[1:]
        assert qV(changed)-(x!=0)+1 == (len(set(row))==1)

# Three positions, one name s and relation s=s 1, all color terms.
# Use read-index permutations, hence inverse to transport convention.
idx = range(3)
P = (2,0,1)
bits = list(product(range(2),repeat=3))
unit = [tuple(int(i==j) for i in idx) for j in idx]
z0 = (0,0,0)
for R,Bc in ((P,P),(tuple(idx),P),(P,(0,0,1))):
    def cross(x,y,z):
        return sum(x[P[i]]*y[R[i]]-x[i]*y[i]+2*(x[P[i]]*z[P[i]]-x[i]*z[i])
                   +(4<<Bc[i])*x[P[i]]*(y[R[i]]-z[P[i]])
                   -(4<<i)*x[i]*(y[i]-z[i]) for i in idx)
    Z = sum(any(cross(x,y,z0) for y in unit)+any(cross(x,z0,y) for y in unit)
            for x in unit)
    cut = 0
    for x,y,z in product(bits,repeat=3):
        val = cross(x,y,z)
        cut = max(cut,abs(val))
        assert val == -cross(x,tuple(1-i for i in y),tuple(1-i for i in z))
    assert (Z==0)==(P==R==Bc) and Z<=8*cut
    if not Z:
        assert cut==0

# Small exponent identities only, not construction-sized alphabets.
for H in (4,7,11):
    N = 2**H+1
    assert F(1+(N-1)*F(1,2**(2*H)),N)==F(1,2**H)
    Zs = F(5,4)
    z = F(1,2**H)/Zs
    f = (z-F(1,2**(2*H)))/(1-F(1,2**(2*H)))
    assert 0<f<1 and (f+(1-f)/2**(2*H))*Zs==F(1,2**H)
    Np = 2**(H+1)-1
    assert F(1+(Np-1)*F(1,2**(H+1)),Np)==F(1,2**H)
    d1 = F((H+1)*(Np-1),2*Np)
    for d0 in (0,F(1,4),F(H-1,2)):
        mix = d0/(H-d1)
        assert 0<=mix<=1 and mix*d1+(1-mix)*H==H-d0

# Compact-interval variant in this report, with a test upper bound J0=93.
lo,hi,J0 = F(1,19),F(7,8),93
r = (1/hi-1)/2
h = r.denominator
while True:
    b = h+int(h*r)
    if J0+b <= h/hi and J0+F(b,2**(b-h)) < h*lo/hi:
        break
    h *= 2
f = F(2**(b-h)-1,2**b-1)
assert 0<f<1 and f+(1-f)/2**b==F(1,2**h)
e = b*(1-f)/2**(b-h)
for d0,D in product((0,J0),(lo,(lo+hi)/2,hi)):
    target = h*D/hi-d0
    mix = (h-target)/(h-e)
    assert 0<=mix<=1 and mix*e+(1-mix)*h==target

# Two sites, h=2, coupled answers depending on the whole core question.
for prior in ((2,1),(0,2),(1,1),(3,2)):
    tot = 0
    for x,y in product(range(7),repeat=2):
        def loss(j):
            return prior[j]+sum((x!=(i+j)%7)+(y!=(2*i+3*j)%7) for i in range(3))
        tot += F(1,2**max(loss(0),loss(1)))
    assert tot/49 <= F(1,2**(4+max(prior)))

# Rational score: fixed point 0, 2-cycle 2/3, longer cycle 1/3.
for n in range(1,7):
    def num(pi):
        return sum(0 if pi[i]==i else 1+(pi[pi[i]]==i) for i in range(n))
    assert max(map(num,permutations(range(n))))==4*(n//2)
print("PASS: V constants, adaptive pair, slopes, buffers, mixed auxiliary, finite scores")
```
