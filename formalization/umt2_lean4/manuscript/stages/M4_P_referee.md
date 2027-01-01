# Specialist referee report P — exact contact for a single table

**Disposition: mathematical pass, conditional on the stated finite-action source interface.** I find no counterexample to Theorem P. The proof works with a single finite rational table, including at equality, for the deterministic-before-query encoder and whole-query randomized decoder. I would make the small proof edits in §A before publication. In particular, there is a genuinely bad interpretation of the type-rounding prescription; I give a concrete counterexample to that interpretation, not to the theorem. The estimates below rederive both directions rather than inferring exactness from the feasibility of a few small codes.

This is a specialist review, **not** one of the two complete monograph/certificate passes. I checked the model at `source_archive/EMFA_U.typ`:115–138 against the reduction. The source is used only as defined in `stages/M2_10_source.md`:3: finite generators, literal words with formal inverses, composition rightmost first, uniform finite nonempty action, Boolean fixed-point predicate, supremal score $v$. No source undecidability theorem, other parts of the archive, or final compiler/verifier are certified here. The proof is about finite descriptions with no complexity bound, not resource-feasible materialization.

Line numbers below refer to these unmodified byte snapshots (SHA-256):

| Key | File | Digest |
|---|---|---|
| U | `source_archive/EMFA_U.typ` | `6ec057c65c1bc88f9ffcd9aabb812155fdbd1abf2db7d0f4d38b9a0dd4bad318` |
| C | `stages/M2_20_compiler.md` | `1cd11f749adc7f8f0e567236dbfd005aeb6b6a33febd97a6d85bbca2af228b70` |
| E | `stages/M2_30_entropy.md` | `f2f34da2cb46de4eb504362b008979f12889c33a1790e6b82b5a8b162a9a8538` |
| R | `stages/M2_40_rigidity.md` | `9cc08b0387f2ceb0e9389a32ea4684562f88112fbd0fe8731387a7efa230dad6` |

Here $l$ is the number of signals, $\ell$ a signal index. Heights, distortions and all Bayes losses are unscaled unless specified. Logs are binary.

## A. Recommended localized edits and attempted counterexamples

1. **C:132, round every symbol except one distinguished zero-cost symbol.** More precisely, for target law $p$ and repeated length $m$, give each $x\ne x_0$ count $\lfloor mp_x\rfloor$ and give $x_0$ the remainder, with $c(x_0)=0$. This always converges and never overspends. The stated requirement that the types tend to the target laws is sound. But the instruction about rounding positive-cost counts would be unsafe if implemented as “give *all* zero-cost mass to one symbol.” There can be very many zero-cost symbols. For the empty test, no generators, one marker, $q=32$, $K=7$, $B=205600$, $h=13158400$, $s=2^{2048}$, one has
   \[
   p_0=\frac{s-31}{(s+31)(2^h-1)},\qquad
   \gcd(s-31,(s+31)(2^h-1))=375.
   \]
   Hence $m_0=Np_0=(s-31)/375>1$. The zero-cost symbols have positive tilted mass $\beta=p_0/Z_b$ in total. Collapsing them loses precisely $\beta\log m_0$ in entropy, independent of length. This cannot be dismissed in an equality proof. The corrected construction is already allowed by the parenthetical in C:132.
2. **E:19–24, use equality of conditional entropies, not a reversed Jensen inequality.** Write $\lambda_\nu=\nu(dx)\mu(dy\mid x)$ with common fixed kernel. Then $\mathbb E_\nu H_{\lambda_\nu}(Y\mid X)=H_\mu(Y\mid X)$ by linearity in $\nu$. Concavity alone gives the other direction. For $X=Y$ a fair bit and an ensemble revealing $X$, even $\mathbb E H_{\lambda_\nu}(Y)=0<1=H_\mu(Y)$. The displayed bound is correct with the common kernel, as proved below.
3. **E:65–81, state the disintegration explicitly.** In the new $q$-role experiment, sample true words conditionally on the ideal raw words, their seeds and ideal noisy words using the conditional kernels of the previous coupling. Do not newly sample unconditional true words. Each *role* retains the original one-copy coupling. No independence of the roles' true words is needed. The seed is essential: for even $q$ and a uniform raw word, add one modulo $q$ to the last symbol with probability $1/2$ when the sum is odd. This costs $1/4$ expected raw changes and leaves full support, but the map repeating parity at every one of $n$ outputs changes $n/4$ outputs in expectation. Substitution of a nearby raw word into all centers is not justified by a normalized Hamming bound.
4. **R:50, cancellation is in conditional expectation over the prescribed noise.** For instance, on an all-Latin mask a particular no-error realization has $V(A)-V(r)-\delta_\ell=-\delta_\ell$, not zero. The argument uses (4.4), which is averaged, so no inequality changes. Also C:124 should be read as giving a single dominating expression for *all choices of question at a coordinate*, not forbidding coordinatewise choices.
5. **R:39, do not simplify by asserting monotonicity of excess.** With two slots in each of four fields and weights $1,2,4,8$ assigned to fields $1,2,3,4$, place both 4's on the first slot of field 4 and the 8's on the first slot of field 3 and the second slot of field 4. Leave smaller layers correct. Excess is 4; correcting the 8 layer raises residual excess to 8. The factor $1+w$ in the actual proof handles this. Similarly the tests in R:41 must be applied *before* changing any readings.

None of these issues needs a different table, slackening of $D$, change in $r$, or change to the announced constants.

## B. Model and counting, U:115–138

- **115–121.** The code must work separately on every input/query pair, in expectation over decoder randomness, with total budget $nD$. A distribution of action sequences has the same risk as the product of its marginals; the reverse realization is immediate. A deterministic encoder is a map to labels, not a distribution over labels. A singleton is feasible by the row-minimum assumption. Concatenating two codes gives submultiplicativity of $K_n$. For any fixed $m$, writing $n=tm+j$, $0\le j<m$, gives $\log K_n\le t\log K_m+\max_{j<m}\log K_j$ with $K_0=1$; hence the asserted limit equals the infimum.
- **122–129.** For fixed query $v$ and nonempty candidate label $\mathcal F$, let $C_v$ be the convex hull of the vectors of total losses indexed by $u\in\mathcal F$ for deterministic action sequences. Feasibility is intersection with the downward orthant of upper corner $nD\mathbf1$. If disjoint, minimize $\sum_u(x_u-nD)_+^2$ on $C_v$. Its nonzero gradient at a minimizer $x_*$ is proportional to $p=(x_*-nD\mathbf1)_+$. Along every line segment out of $x_*$, $p\cdot x\ge p\cdot x_*>nD\sum p_u$. Normalizing $p$ exhibits a posterior defeating every action. Conversely any such posterior separates. Minimizing its expected risk decomposes by position. Both remaining extrema are maxima, over $v$ and over the common posterior on whole input words; they commute. Maximizing over $v$ then decomposes by positions. Thus $\max_\mu\sum_i g(\mu_i)\le nD$ is necessary and sufficient. This does **not** replace the common posterior by arbitrary unrelated marginal choices. Overlaps in a cover can be assigned by a deterministic priority rule.
- **130–138.** Counting gives $K_n\ge M^n/\max|\mathcal F|$. Independent group elements by position preserve feasibility (questions/actions relabeled), and any fixed word is hit with probability $p=|\mathcal F|/M^n$. With $\lceil(1+n\ln M)/p\rceil$ random translates the expected uncovered count is at most $M^n e^{-1-n\ln M}<1$. Apply this to $\mathcal F^t$, feasible by concatenation, then divide by $tn$ and send $t\to\infty$. This gives $R_J\le\log M-\log|\mathcal F|/n$ with no finite-cover overhead at rate level. For fixed length all pure sequence constraints are finite and rational; enumeration and finite linear feasibility suffice. This is not a two-sided approximation guarantee.

## C. Table, prices and achievability

### C:1–51 — parameters and signed checks

- **1–12.** It suffices to prove $R_J\ge r+((1-v)/L_*)^2$ for all tests and $R_J\le r$ when $v=1$. Neither implication requires a finite maximizing action. The supremum concerns finite actions, not any infinite limiting structure.
- **14–19.** Literal prefixes plus formal inverses contain both operands for every retained relation. Equating *identical* tested words in the predicate changes no finite model; names with different spellings may remain different. The empty word is fixed to identity, not an unknown signal. Relations $u=u\,1$ later compare two copies of the same permutation; $1=s\,s^{-1}$ suffices on finite permutations, with no need for a separate left-inverse test. Length-one negative letters get their estimates from this last relation.
- **20–25.** $J=3^{2|\mathcal W|}$. Odd slopes in $[1,2J-1]$ are distinct units modulo the power of two $q$. A difference of two slopes is nonzero modulo $q$; its congruence against an intercept difference has either zero or $\gcd(q,\Delta)$ solutions, at most $q/2$. Same slope, different intercept gives zero agreements. Two maps each agreeing on $q-1$ of $q$ Latin inputs would agree on $q-2>q/2$ inputs. No field assumption is used.
- **26–31.** $l=3(|\mathcal O|-1)+1\ge1$, even with no generators. There is exactly one marker. Indexing from zero gives $S_a=A(2^l-1)\ge64q$ and $G\ge2$, all integers. The three distinct ordinary raw fields, not three copies of a single mask, are needed in the cross products.
- **32–46.** On $[0,1]$ each reject term costs at most 1, each square at most 1, each of the first two differences at most 1 in absolute value, each color difference at most 2. Thus $K$ is a valid two-sided bound, including when identity terms vanish identically. All weights on the *signed* tests must be globally distinct powers of two. The rejection and square terms need no such weights; they are stripped away by complementation.
- **47–51.** $\epsilon K=1/(1000q(l+1)G)<1$, $B$ is a positive integer and $T\ge q$. The marker, tag and flags play separate roles. All parameters are fixed without knowing the eventual sample size.

### C:53–75 — contact prices

- **55–61.** For TV distance, each singleton probability is 1-Lipschitz, and so are the maximum singleton, distance to $U_q$, and the minimum of two 1-Lipschitz maps. Hence $-1/q\le V\le1$ and $F$ is 4-Lipschitz. At a point, a fair distinct pair and the uniform law the distances to uniform are $1-1/q,1-2/q,0$, yielding respectively $V=0,1/2,-1/q$. Within $1/q$ of a point the distance is $\ge1-2/q>1/2$; within $1/q$ of uniform it is $\le1/q<1/4$. Flags are 0 and 1, respectively. The neighborhoods are disjoint by distances between prototypes.
- **63–68.** For support size $b$ a targeted action has expected price $bHp(x_j)$; minimizing gives $bH\min_jp(x_j)$. An all-zero padding action would destroy the bound; copying a fixed role's action is fine. At a point mass at least one targeted action costs zero. A pair with the entire raw tuple equal may have equal tags if a signal differs. The common-raw condition is essential to the coupling in E:42.
- **69–75.** Distinct tags ensure the $q$ letters are distinct even for pure raws. All tests are finite rational comparisons of empirical laws, discrete counts and affine agreement. Every height is between $B-(1+1/q)S_a-\epsilon K$ and $B+(1+1/q)S_a+\epsilon K$, also bounding the pair prices. This interval is inside $(0,2B)$, and its lower endpoint exceeds $3S_a+32\epsilon K$. Bayes loss is at most the height since $b\min p\le1$; individual prices need not be. Independent additive translations of raw/signal fields leave the scalar quantities unchanged. Translating $t$ by $a$ and $m$ by $b$ sends an intercept $\gamma$ at slope $s$ to $\gamma+b-sa$; the datum and agreement count survive. Permuting tags also preserves the list. Include all orders and use a fixed role-based duplication rule; no simultaneous conflicting action relabeling is required. The independent translations and tag permutations are transitive.

### C:77–104 — exact rationality and normalization

- **79–85.** For $N_\ell(c)$ the negative log density is $\log Z_\ell+a_\ell[x\ne c]$, so its mean is the claimed entropy. The $a_\ell$ are distinct integers $\ge A$. Thus with $x_\ell=(q-1)2^{-a_\ell}$,
  \[
  \sum x_\ell\le q2^{1-A}<1/4,\quad
  \sum a_\ell\delta_\ell\le q(A+1)2^{1-A}<1,\quad
  \delta_\ell\le q2^{-A}\le1/(8q).
  \]
  The geometric sums follow by shifting $j=A+t$ and using $\sum_{t\ge0}t2^{-t}=2$; each numerical comparison already holds at $q=32$ and the exponential dominates the linear/quadratic factors increasingly for larger integer $q$. Expanding the product gives $1<Z_s\le(1-\sum x_\ell)^{-1}<2$.
- **87–93.** $0<p_0<1$, and reducing its fraction gives $1\le Np_0<N$, so both buffer costs occur. Direct substitution yields $2^h Z_b=1+(2^h-1)p_0=2/Z_s$. Each translate has the same normalizer $NZ_b$ and mean $d_b=h(1-p_0)Z_s/2<h$ (strict inequality follows from positive mass at cost zero). Also $p_0Z_s<2/(2^h-1)<2^{-A}\le Z_s-1$, since $h=2qB>A+2$ and the first signal contributes $(q-1)2^{-A}$. Thus $d_b\ge h/2$. No continuum of guesses is needed.
- **95–104.** A main price is at most $2qB=h$ and the buffer at most $h$, so $2h\le4D_0$. Zero is available simultaneously by avoiding a targeted role and guessing the correct buffer letter. For any joint posterior the expected prices add and the action space is a Cartesian product; minimizing independently, then maximizing the main question, gives the sum of the two marginal Bayes losses. Cyclic buffer translations act on guesses as well. The input count $M=q^{4+l}TN$ and
  \[
  \log M-H_*=lk-\log(Z_sZ_b)-d_s-d_b=lk+h-1-d_s-d_b
  \]
  are correct. This last expression is rational and $>lk-2\ge3$. It does not assert that the separate entropies are rational.

### C:106–124 — domination for arbitrary posteriors

- **108–119.** Fix $j,\gamma$ for the coordinate throughout the extension, and impose only the stated marker equality on the hidden centers. On a contact, set $E_\ell=\Pr(A_\ell\ne C_\ell)+V(C_\ell)-V(A_\ell)$, writing laws implicitly. The coupling bound for TV and 1-Lipschitzness give $E_\ell\ge0$. On a pair the right side of (3.1) minus height is $\sum a_\ell E_\ell+\epsilon\Psi_j$; on a probe it is $\sum a_\ell E_\ell+\epsilon(\Psi_j-\psi)$.
- **120.** Raw flags in a pair are zero; if all center flags are zero there is no negative term. Otherwise pick one positive center flag. Writing $d=d_U(C_\ell)<1/2$, the bound $\max p_C\le 1/q+d$ forces $V(C_\ell)=d-1/q$. Therefore
  \[
  E_\ell\ge d_U(A_\ell)-1/q-V(A_\ell)
        \ge 1/2-3/q>1/4.
  \]
  Even one such weighted term pays $\epsilon K$. This covers mixtures of hidden centers conditional on either contact letter, not only deterministic choices.
- **122.** A non-near signal gives $\psi=-K$ and is safe. If a near-pure signal has a positive center flag then the preceding estimate improves to $E_\ell\ge1-4/q$ since $V(A_\ell)\le1/q$. For a near-uniform signal with center flag $<1$, TV between the two laws exceeds $1/4-1/q$ and $V(C_\ell)-V(A_\ell)\ge-1/q$, so $E_\ell>1/4-2/q$. Each pays $2\epsilon K$ after weighting. With matching flags and pure $t$, the deterministic affine center is pure, so the observed marker flag is zero; the minimum over data is no greater than the true datum's score. With Latin $t$, the center marker is uniform and the observed marker is near uniform. If the true map misses at least two roles, $E_m\ge 2/q-1/q=1/q$ even if another map is read; $a_m/q\ge64$. Otherwise uniqueness reads the true datum. This exhausts both invalid and ambiguous-looking marker cases.
- **124.** For any question let $u=b\min_jp(x_j)$. When $u>0$ the original joint law is $u$ times the uniform contact with its correct conditional center laws, plus a nonnegative remainder of mass $1-u$. The contact retains the fixed affine constraint. The distance to that contact is $\le1-u$. The RHS has TV Lipschitz constant $\le3S_a+32\epsilon K$: changing a probability costs one TV, each $V$ one, each flag four, a product eight, a difference of two products sixteen, a squared flag difference sixteen and a full color term at most twenty-four per weight. The predicate uses the **fixed** datum, not an unstable new slope. Since this constant is below every height, the RHS is at least $H-(1-u)H=uH$. For $u=0$ use the strictly positive lower bound $B-(1+1/q)S_a-\epsilon K$. The same RHS works when the maximizing question depends on the coordinate and the posterior. It is unnecessary and would be unsafe to assert global concavity of the maximum of Bayes losses.

### C:126–136 — finite models and exact achievability

- **128.** With $(P_u x)_i=x_{\pi_u^{-1}i}$ one has $P_{vw}=P_vP_w$. On each permutation cycle of length at least two there is a proper coloring of consecutive vertices with three colors, including the last-to-first edge; loops impose no inequality. Taking $b_w=P_wc_w$ makes $I_w(i)$ exactly the fixed-point indicator. The data are independent of the varying raw words and posteriors.
- **130.** For *any common posterior*, each ordinary center column has the corresponding raw marginals permuted; the marker only relabels symbols at a position. The $V$ terms cancel by sums, and $z_{u,r}=P_u z_r$. For a retained relation, $(P_uz_1)^\top P_vz_2=z_1^\top P_w^\top z_2$. The anchors use $P_u^\top P_u=I$. Color checks cancel by taking $P_w$ of the whole masked product, since $[b_w=d]=P_w[c_w=d]$. A marked position has $I_w=1$ only if its own raw index is read, so its square vanishes. Only the predicate failures, in number $n\alpha$, remain. A pointwise cancellation of all signed terms is neither true nor needed.
- **132–136.** Repeat disjointly to length $m$ a multiple of the model size and use the rounding in §A. Form the observed signal as the raw-derived center plus a freely chosen error word modulo $q$. The raw word recovers the center, so the cardinality is exactly $q^{4m}T^m$ times all the type cardinalities, including the buffer's. For counts $m_x$, the multinomial log is $mH((m_x/m)_x)+O(s\log(m+1))$ for fixed alphabet size $s$: bound $\log t!$ by the integral of $\log x$ from $1$ to $t$ and that integral plus $\log t$ when $t\ge1$, using $0!=1$. Continuity gives exponent $H_*$, also for the enormous but fixed buffer. Each realization has signal cost $\le md_s$ and loss against guess zero $\le md_b$, which bound their expectations for **every** posterior. Summing (3.1) then gives cost at most $m(D_0+\epsilon\alpha)$. Append $\lceil m\epsilon\alpha/D_0\rceil$ common fixed letters, which contribute zero. The longer family meets the exact threshold and keeps the same cardinality. The transitive rate bound in §B and then $m\to\infty$ give the claimed upper bound. For every model it bounds the *same* $R_J$, so taking a sequence with $\alpha\to0$ needs no exchange of limits or effective speed.

## D. Entropy converse

### E:1–24 — the buffer cannot subsidize an arbitrary ensemble

- **1–9.** Take a nonempty feasible label, arbitrary length $n$, uniform law $\mu$ only for counting. Then $H_\mu(X,Y)=\log|\mathcal B|$. Feasibility still applies to every posterior supported there. No argument assumes this law is product, exchangeable or optimal.
- **11–18.** For a tilt $N_c(x)=2^{-c(x)}/Z$, expansion of divergence gives $H(p)-E_pc=\log Z-D(p\Vert N_c)$. Coarsen to $\{p>N_c\}$ and its complement by the convexity of $x\ln x$. For a nontrivial binary reference, $D''(x)=1/(x(1-x)\ln2)\ge4/\ln2$. The value and slope vanish at equality, giving $D\ge(2/\ln2)\operatorname{TV}^2\ge2\operatorname{TV}^2$ in bits, with endpoints by limits. For the buffer, **every** guess has the same normalizer, so even the best guess costs $\ge H(p)-\log(NZ_b)$.
- **19–24.** Let $\nu$ range over an ensemble of posteriors with mean $\mu_X$. They have no mass outside $\operatorname{supp}\mu_X$ almost surely. Lift by the original conditional law of the whole buffer word. Then
  \[
  \mathbb E_\nu\sum_i g_b((\lambda_\nu)_{Y_i})
   \ge \mathbb E_\nu H_{\lambda_\nu}(Y\mid X)-n\log(NZ_b)
   = H_\mu(Y\mid X)-n\log(NZ_b).
  \]
  Indeed the sum of marginal entropies bounds joint entropy, which bounds the conditional entropy; the last equality uses the common kernel. Subtract from the averaged label constraint to get (4.1). No charge of the equilibrium mean $d_b$ separately to each lifted word is legitimate.

### E:26–50 — coupling, slacks and all constants

- **28–35.** Condition on the same entire raw word. The sequential kernel uses the prescribed single-copy conditionals, hence reproduces each whole law by induction. With $p_c,p_c'\ge3/4$, the mass at $(c,c)$ is $p_c+p_c'-1\ge1/2$ and the remaining masses off the diagonal give exactly $(1-p_c)+(1-p_c')$ disagreement. The slack is then half the sum of the two divergences to the same tilt. Without a common such symbol, independent agreement is at most $3/4$: use a small maximum or the union of the two non-modal events for distinct large maxima, of mass $<1/2$. Thus $L\ge a/8-\log q\ge8q-\log q>1$.
- **36–40.** If both tag maxima are $\le1/4$, a minimum-diagonal coupling exists by compactness. A positive diagonal entry $(j,j)$ leaves total mass $1-p_j-p'_j+\Pr(j,j)>0$ outside its row and column. A positive entry $(i,k)$ there allows an exchange from $(j,j),(i,k)$ to $(j,k),(i,j)$, strictly decreasing diagonal mass even if $i=k$. Hence disagreement one is attainable and the slack is average divergence to uniform. Otherwise at least one law has entropy at most $1+\frac34\log T$ by splitting at its largest atom. Using only nonnegativity of disagreement, $L\ge(\log T)/8-1/2-B=B+3/2>1$.
- **42–45.** The equally weighted posterior on the two words has the required mean. Distinct same-raw main letters form a pair even if the tags coincide. If the main letters coincide all charged terms vanish. This proves the lower bound on posterior cost, not an assertion that the maximizing question is necessarily this pair.
- **46–50.** Denote the expected total lower charge by $Q$. The entropy chain rule gives
  \[
  \sum E L=n(\log Z_s+\log T-B)-H(X)+H(R)+Q.
  \]
  Here the negative signal/tag entropies are single-copy conditional entropies, not those of the joint pair. Adding $4nk-H(R)$ and applying $Q\le nD_0-H(Y\mid X)+n\log(NZ_b)$ yields exactly $nH_*-\log|\mathcal B|=ng_*$ as an upper bound. Every slack is nonnegative, and the expected number of exceptional steps is at most $ng_*$. This also establishes $g_*\ge0$ for every feasible label, not only for near maximizers.

### E:52–77 — freezing histories and constructing an ideal copy

- **54.** Given the common raw word and joint past, write $a,b$ for the two deviation probabilities in an ordinary signal step. If either is zero the covariance is zero. Otherwise the two deviations are disjoint; for functions of the next symbols, with changes in conditional means $\Delta,\Delta'$ from their values at the common center, the covariance equals $-ab\Delta\Delta'$. The two variances are at least $a(1-a)\Delta^2$ and $b(1-b)(\Delta')^2$. Absolute correlation is bounded by $\sqrt{ab/((1-a)(1-b))}\le1/3$. Exceptional steps are independent given the joint past. For any two functions of the signal histories, let $U_j,V_j$ be their own-filtration martingale differences. Each has zero conditional mean given the joint past by the single-copy marginal property, so $E U_iV_j=0$ for $i\ne j$. The equal-time bound, conditional then unconditional Cauchy–Schwarz, gives
  \[
  |\textstyle\sum_j E U_jV_j|\le\tfrac13
      \sqrt{\sum_j E U_j^2\,\sum_j E V_j^2}.
  \]
  Each sum is the corresponding function variance. No tensorization of arbitrary dependent inputs is presumed, and no tag step occurs in these histories.
- **56–61.** The modes have the same law $p$ on each side conditional on the raw word. For each indicator the joint probability of that value is $\le p_c^2+p_c(1-p_c)/3$. Summing gives disagreement $\ge(2/3)(1-\sum p_c^2)\ge(2/3)(1-\max p_c)$. Modes cannot differ on ordinary steps. Choosing the most probable mode given the raw word thus costs at most $(3/2)ng_*$ expected changes, bounded by $2ng_*$. Fixed tie rules make the centers deterministic. Values on unused raw words may be defined arbitrarily.
- **63.** On ordinary histories first-side KL summed with their probabilities is at most $2nu^2$ when $g_*\le u^2$. Pinsker bounds the corresponding TV squares by $nu^2$ in sum; Cauchy–Schwarz over $ln$ signal slots gives $n\sqrt l\,u$. Exceptional histories cost at most $nu^2$, and moving the center costs at most $2nu^2$. This is bounded by $n(l+3)u$ for $l\ge1$, $u\le1$. For tags one gets $nu+nu^2\le2nu$. The chain rule for KL against the uniform raw product gives a sum of $4n$ expected conditional divergences bounded by $nu^2$, so the TV sum is at most $\sqrt{4n\cdot nu^2/2}\le2nu$.
- **65–70.** Couple at each raw step using overlap masses $\min(p_x,p'_x)$, then couple remaining disjoint masses; mismatch equals TV. Reverse the resulting finite joint law to sample $R$ from $X^0$ and an independent finite seed (a tuple of kernel draws, one for each possible $X^0$). For fixed $X^0$ and seed, use the prescribed ideal scalar kernel and actual history-dependent kernel in another maximal coupling. The ideal conditional marginal at each step is the required product factor irrespective of earlier draws. The real marginal retains its actual law. Position discrepancies are bounded by scalar discrepancies, totaling $n(2+l+3+2)u=n(l+7)u$. This constructs one fixed collection of maps of raw input and seed usable in all subsequent experiments; it is not a claim that the observed words are product.
- **70–77.** At a frozen signal center, Gibbs gives $H(p)\le\log Z_\ell+a_\ell\Pr(A_\ell\ne C_\ell)$ conditionally. The excess of that probability over $\delta_\ell$ is at most the TV gap to the frozen tilt. Since $\max a_\ell\le S_a$, summing gives the stated bound on $H(X)$ after including the raw and tag entropy ceilings. Substituting $H(Y\mid X)=n(H_*-g_*)-H(X)$ into (4.1) leaves $n(B+d_s+g_*+S_a(l+3)u)$. Since $g_*\le u^2\le u$, (4.3) follows.

### E:79–92 — one common set of maps for all directions

- **81.** Require each role's raw word to be uniform product, not merely symbolwise uniform. Use independent one-role seeds. Given the ideal raw words and seeds, each slot chooses a unique error role with probability $\delta_\ell$ per role, or none with probability $1-q\delta_\ell\ge7/8$. A uniform replacement among the other symbols gives exactly the prescribed single-role noise. Independent choices by slot and random injective tags at each position give each role its correct full marginal including tags. Lift by the previous joint kernel as in §A. The empirical posterior of the $q$ true main words, counting repetitions, has mean the actual main law. No joint realizability of the roles inside one transmitted word is required.
- **81–89.** At a position with no main discrepancy the ideal contact is valid, so actual empirical Bayes loss is at least its height. At a discrepancy one can lose at most $2B$. The expected number of affected positions is bounded by the sum over roles $qn(l+7)u$. Insert in (4.3), subtract $nB+n\sum a_\ell\delta_\ell$, divide by $n$, giving exactly $e=[1+S_a(l+3)+2Bq(l+7)]u$ in (4.4).
- **90.** For an empirical law on $q$ samples, $d_U=(q-\#\operatorname{supp})/q$. With one error a pure tuple has $V=1/q$ rather than 0, a Latin tuple has $V=0$ rather than $-1/q$. Both remain in the appropriate flag neighborhood. Expected increase is $q\delta_\ell/q=\delta_\ell$. A non-Latin tuple starts with $V\ge0$; on an error $V\ge-1/q$, so its expectation is at least $-\delta_\ell$. It is not required to remain non-Latin.
- **92.** When maps are edited on $nD'$ expected one-role scalar rows, couple the experiments with the same raw words, seeds and error choices (use uniform nonzero additive errors). At most $qnD'$ positions in expectation change any center and hence potentially the height. The heights lie in $[0,2B]$; subtracting constants does not change their difference. This gives $2BqD'$ in normalized units. The bound is uniform in all allowed raw directions, as it uses only the one-role product law. Choosing a mask after inspecting deterministic maps is allowed; choosing it after seeing the random realizations in a way that changes the one-role marginal is not needed.

## E. Rigidity and quantitative extraction

### R:1–22 — independent proof check of the finite coloring lemma

- **1–12.** A row is one signal field at one original position. The lemma's random seed can be taken finite by E:67; a general seed can also be replaced by the finite vector of its function values at all inputs. $\eta$ concerns independent copies of the seed and a fresh distinct symbol independently at each raw slot, not two independent input words. $C_d=10^5q^2$ does not depend on dimension.
- **14–18.** With $Y$ a one-hot vector, $g_i=E[Y\mid X_i]-\mu$, and $e_0=1-\|\mu\|^2-W$, the mean-zero single-slot eigenvalue is $-\lambda=-1/(q-1)$. Tensoring gives $(-\lambda)^j$ at degree $j$; every nonconstant seed component is killed because the seeds are independent. The lowest residual eigenvalue is bounded below by $-\lambda^3$, not $-\lambda^2$ by a parity assumption. Consequently
  \[
  \eta\ge\|\mu\|^2-\lambda W-\lambda^3e_0
    =(1+\lambda)\|\mu-U_q\|^2+(\lambda-\lambda^3)e_0,
  \]
  since $(1+\lambda)/q=\lambda$. Also $\lambda-\lambda^3=q(q-2)/(q-1)^3\ge1/(2q)$. If $\eta\ge1/C_d$ the conclusion is automatic. Otherwise $e_0\le2q\eta$ and $W\ge1-1/q-(1+2q)\eta>3/4$ for all $q\ge32$.
- **20, rectangle.** Take independent pairs of draws of disjoint blocks $S,T$ and four independent seeds. The vector-valued $L=\mu+\sum g_i$ has zero alternating sum. By the squared triangle inequality the expected squared alternating sum of its four residuals is at most $16e_0$. A nonzero alternating sum of $Y$ has squared norm at least one. If both edges from the first corner change that category, its coordinate in the alternating sum is nonzero, regardless of the fourth corner. Hence the probability both categorical edges change is $\le16e_0$.
- **20, edge comparison.** On resampling $S$ and the seed, the disagreement probability is $1-E\|E[Y\mid X_T]\|^2\ge W_S$ by orthogonality. An edge difference of $Y-L$ has squared norm in expectation at most $4e_0$, so exceeding $1/4$ in norm has probability at most $64e_0$. A changed category has edge norm $\sqrt2$, hence the $L$ edge exceeds $1/2$ with probability at least $(W_S-64e_0)_+$, and likewise for $T$. The two **$L$** edges are independent by additivity on disjoint pairs of blocks; independence of the two $Y$ edges would be false in general. Thus
  \[
  W_SW_T-128e_0\le (W_S-64e_0)_+(W_T-64e_0)_+
         \le16e_0+2\cdot64e_0,
  \]
  proving $W_SW_T\le272e_0$. This includes empty blocks.
- **22.** Averaging over independent fair block assignments gives $(W^2-\sum W_i^2)/4\ge W(W-\max W_i)/4$. Hence $W-\max W_i\le1088e_0/W<1500e_0$ if $e_0>0$, and vanishes when $e_0=0$. The conditional modal predictor for a maximizing slot errs with probability at most the expected conditional categorical variance $1-\|\mu\|^2-\max W_i\le1501e_0$. Every output mass is at least $1/q-\sqrt\eta>1/(2q)$, while $1501e_0\le3002q\eta<0.03002/q<1/(2q)$. No symbol can be absent from predictions. A surjective map on $q$ symbols is a permutation, and $3002q\le C_d$. This gives the required **linear** error bound; taking a square root at this step would weaken the final modulus.

### R:24–46 — assigning each signal to its designated raw column

- **26–30.** Uniform independent Latin lists in all $4n$ slots give every ordered pair of roles exactly the lemma's edge law with independent seeds. Conditional on the center tuples, a Latin center contributes zero expected $V$ difference after subtraction. Each non-Latin row contributes at least $a_\ell(1/q-2\delta_\ell)\ge A/(2q)$. When all centers at a position are Latin, all flags remain one, signed terms and squares vanish, and the marker gives $K$ or a nonnegative rejection. At a position with at least one non-Latin center the only extra lower bound needed is $-K$. Writing $L_{\rm bad}$ for the sum of non-Latin probabilities over rows, (4.4) implies
  \[
  (A/(2q)-\epsilon K)L_{\rm bad}\le ne,\qquad
  L_{\rm bad}/n\le4qe/A.
  \]
  First-two-role collisions imply non-Latin. The coloring lemma for each raw-and-seed map gives a deterministic slot and symbol permutation with total expected changed rows $\le C_d L_{\rm bad}$. The replacement rule yields exactly (5.1).
- **32–37.** For a fixed mask choose an independent uniform Latin list on each selected slot and a fresh shared uniform letter at each unselected slot. Every role is still uniform product. Every new center reads one slot, so post-noise flags are the selected bits on the slots read. Its expected $V$ minus noise baseline is $-z_{\rm read}/q$. Subtracting the designated raw contribution adds $z_{\rm designated}/q$. Grouping equal slots proves the sign $T_r-L_{ri}$ and the factor $A/q$ in (5.2). Total actual and target weights agree because each field has $n$ rows; the two one-sided excess sums agree.
- **39.** Remove previously corrected larger layers from both profiles. Denote a current weight by $w$. The remaining smaller weights sum to $w-1$. In a wrong slot with $h\ge1$ copies, positive excess is at least $hw-(w-1)\ge h$. In a correct slot with $h\ge2$ copies it is at least $hw-(2w-1)\ge h-1$. Summing shows the number of extra copies is at most current excess. Keep one in each occupied designated slot and move extras to missing designated slots. Their numbers agree because there are $n$ rows and $n$ designated slots. Each move raises positive excess by at most $w$, and subsequent removal of the corrected layer from both profiles leaves excess unchanged. At most the product of earlier factors $1+w$ times initial excess is moved at a stage. Therefore $lGP_+$ bounds the total rows changed. This proof does not assume reads initially injective or in the correct field.
- **41–46.** Fix a possible repair but use the uncorrected inequality. Activate just the deficit slots of one raw field in each of four masks. At positions with no changed row, every reading is from its own designated field. Every cross term contains two *distinct* ordinary fields, so it vanishes; rejection and squares are nonnegative. A special marker charge is $K$ or a minimum of nonnegative scores, never $-K$, since all fields are near. There are at most $lGP_+$ other positions. Summing yields
  \[
  (A/q-4\epsilon KlG)P_+\le4ne_1.
  \]
  Here $4\epsilon KlG=4l/[1000q(l+1)]<A/(2q)=32$. Absorption gives $P_+/n\le8qe_1/A$, and the replacement rule for the repair adds at most $2Bq\,lG\,8qe_1/A$ as in (5.3). In particular no error independent of $e_1$ remains.

### R:48–58 — a fixed datum across masks

- **50–53.** With corrected permutations the linear expectations sum to zero for every fixed mask. Set the first three masks identically zero; ordinary signed terms and squares vanish. When $P_m z_t\ne z_t$ at a position, a pure source and Latin marker force $K$, or a Latin source and pure marker give at most two agreements with a bijective affine map even after one error, also forcing $K$. Elsewhere scores are nonnegative. A fair random mask catches each moved index with probability $1/2$. Consequently the moved fraction is at most $2e_2/(\epsilon K)$, and resetting the marker reading to the same index costs at most $2Bq$ times that fraction, proving (5.4).
- **54–57.** In the all-Latin mask the corrected marker is a symbol permutation of that position's own $t$. An invalid permutation differs from every allowed map in at least two symbols since two bijections cannot differ in exactly one place. With no marker error, probability $1-q\delta_m\ge7/8$, this costs $K$; otherwise the all-Latin score is still nonnegative. A valid rejecting datum costs one even with a single error. Thus the union of invalid and valid-rejecting positions has fraction $\le2e_3/\epsilon$. Replace the invalid ones only, adding at most $2Bq\,2e_3/\epsilon$. The new rejection fraction cannot exceed that union. This proves (5.5), without assuming an accepting color tuple exists.
- **58.** With $t$ always Latin thereafter, every corrected marker is an allowed affine map with at most one changed value and is uniquely read by the overlap bound. The resulting datum $j_i$ is fixed independently of directions, role order, tags, raw symbols and allowable errors. A proof picking new favorable colors for different masks would not suffice.

### R:60–89 — recovering words and the two directions of the fixed-point test

- **62–66.** Let the three masks vary independently and keep the fourth Latin. The actual probe score now equals the deterministic $\Psi_{j_i}$ in every noise realization; only the linear part needs averaging. Summing gives $D_{\rm fail}+Z+C\le n\nu$ with $\nu=e_4/\epsilon$. Complement both masks 2 and 3. In a composition term the new sum is the negative old sum plus $\sum_i((P_{u,1}z_1)_i-(P_{w,1}z_1)_i)=0$ as an additive correction. The anchor is identical in structure; color differences flip pointwise. Hence $D_{\rm fail}+Z+|C|\le n\nu$. A false fixed-point claim on the first recovered word permutation, $I_w(i)=1$ with a moved index, is caught in its square with probability $1/2$ over fair $z_1$. The false-positive fraction is at most $2\nu$ for each word.
- **68–75.** With $z_3=0$, using $z_{u,r}=P_{u,r}z_r$ yields exactly the two displayed matrix types. With $z_2=0$ the anchor matrix is $P_{u,1}^{\top}P_{u,3}-I$ and the corresponding color matrix has the opposite sign. Every entry in each individual summand belongs to $\{-1,0,1\}$. A largest active power of two cannot be canceled by the sum of all smaller distinct powers, so a zero entry of the weighted sum implies zero in each summand. For fixed $z_2$, indicators of positive and negative components of $Hz_2$ as choices of $z_1$ bound the two one-sided sums by $n\nu$ each. Thus $\|Hz_2\|_1\le2n\nu$. Each nonzero integer row gives magnitude at least one with probability at least $1/2$ on fair bits, by fixing the other bits and varying a single nonzero coefficient. Taking expectations gives at most $4n\nu$ nonzero rows. The reasoning repeats for the column-three matrix. Arbitrary signed weighted sums would not suffice here.
- **77–83.** For any two permutation matrices the number of unequal rows equals $n$ times normalized distance of the inverse permutations, also the distance of the permutations themselves. Multiplication on either side preserves this distance. In particular
  \[
  d(\pi_{u,1}^{-1}\pi_{v,2},\pi_{w,1}^{-1})
    =d(\pi_{u,1},\pi_{v,2}\pi_{w,1}).
  \]
  Hence all retained relations cost at most $4\nu$ with the indicated fields. The special relation $u=u\,1$ and the column-three anchors give the two copy bounds $4\nu$. Replacing $\pi_{v,2}$ by $\pi_{v,1}$ yields $8\nu$ for a single-family relation. For an inverse letter the inverse relation bounds distance to the actual inverse by $8\nu$. Induction on a literal word of length $m>0$ adds at most $8(m-1)\nu$ from prefix products and $8\nu$ per negative letter, hence at most $16m\nu$. Empty word distance is zero. No promise that distinct names define a consistent exact representation was used.
- **85–89.** Multiplication by $\mathbf1$ in the first color matrix leaves $P_{w,1}^\top[b_w=d]-[c_w=d]$. On fixed positions of $\pi_{w,1}$ this is exactly the difference of the two same-index color indicators. At most $4n\nu$ rows fail per color, so at most $12n\nu$ fixed points are missed. Together with false positives, $I_w$ mismatches the recovered fixed-point bit on a fraction $\le14\nu$. Changing the permutation to the actual word evaluation changes the bit only where the two arrows differ, at most $16|w|\nu$ more. The predicate can differ only on the union of bad bit positions or a direct rejection, and $D_{\rm fail}/n\le\nu$. This proves (5.6) even with 1 instead of 2 in its first constant. In particular arbitrary negations in the Boolean test cause no issue.

### R:91–97 — modulus and quantifier order

- **93.** A useful independent check on the nesting of constants is to put
  \[
  \begin{aligned}
  c_0&=1+S_a(l+3)+2Bq(l+7),\\
  c_1&=c_0(1+8Bq^2C_d/A),&
  c_2&=c_1(1+16Bq^2lG/A),\\
  c_3&=c_2(1+4Bq/(\epsilon K)),&
  c_4&=c_3(1+4Bq/\epsilon).
  \end{aligned}
  \]
  Then $\nu=c_4u/\epsilon$ and $L_*=\max(1,(2+\sum_w(14+16|w|))c_4/\epsilon)$. Everything is positive rational and fixed by the test. For $0<g_*\le1$ use $u=\sqrt{g_*}$. For $g_*=0$ let $u\downarrow0$ for that same label and length (indeed choose $L_*u<1/n$ to force a perfect finite model). For $g_*>1$ use $1-v\le1$. No lower bound on the density of good labels or exchange of extrema with limits is used.
- **94–97.** Every feasible label at every length therefore has size $\le2^{n(H_*-((1-v)/L_*)^2)}$. Since the $K_n$ labels cover $M^n$ words, even allowing overlaps, $n^{-1}\log K_n\ge r+((1-v)/L_*)^2$. Taking the infimum preserves the bound. C:132–136 gives the matching upper bound at $v=1$. An actual gap $1-v\ge\lambda>0$ would imply the rational separation $(\lambda/L_*)^2$ for rational $\lambda$; equality alone does not supply such a gap. No claim about differently randomized encoders, other budgets on individual queries, fixed input dimension, or a universal numerical separation follows.

## F. Independent finite stress checks and evidence boundary

I ran assertion-enabled, local `python -B -X utf8` checks using integers and rational arithmetic for the following invariants. These were in-memory experiments, not the project's standalone reproducibility suite, and do not prove statements at unbounded $n$.

| Attack | Finite exploration and observed outcome |
|---|---|
| Probe values on the smallest alphabet | All 8,349 integer partitions of 32 padded to length 32 and 173,449 distinct donor/receiver count classes of a one-unit move. Used $q d_U=q-\#\mathrm{supp}$ and $qV=\min(q-\max n_i, qd_U-1)$. Verified the grid lower bound off Latin, prototype-neighborhood flags, one-error increments, and move Lipschitz constants. Four near partition types. |
| Marker aliasing | All 512 odd-slope affine maps modulo 32 are permutations; all 130,816 unordered pairs have at most 16 agreements, attained. This tests even more slopes than needed in the smallest test. |
| Adaptive signal correlation | On four binary steps embedded in two of the $q$ symbols, initial probabilities $(3/4,1/4)$, then first probability $(1,2,4,6,7,5,3)_j/8$ at prior bit string $x$, with zero-based $j=(s+3|x|+\sum_{i=0}^{|x|-1}(2i+1)x_i)\bmod7$, $s=0,\ldots,6$. Built the exact coupled joint matrix $J$ using E:30–35. With common margin $p$, $D=\operatorname{diag}(p)$, $B'=J-pp^\top$, exact Schur elimination verifies $(D-pp^\top)/9-(B')^\top D^{-1}B'\succeq0$ in all seven cases (14 positive pivots of 16, zero residual rows at null pivots). This tests the $1/3$ correlation bound against **all** functions of these histories, not just bit indicators. |
| Nonmonotone load repair | Two positions, four designated fields with weights $1,2,4,8$. Each layer has 36 unordered two-read placements on eight slots. Enumerated the signed lower-layer load states, merging identical loads, then tested all added placements: 36, 1,296, 40,608, 1,244,160 transitions respectively. Each transition satisfies the extra-copy bound and the residual-excess bound by $1+w$. At the final layer 20,953 transitions increase excess on repair, maximum ratio 2. |
| Matrix orientations and cancellation | For $n=3$, all 13,824 choices of three permutations and two bit masks verify the composition bilinear formula and complemented sign, along with the distance relation and row estimate. All 78,732 choices of two permutations, two ternary color columns and one color verify the color row-sum formula. All $3^{10}=59,049$ signed coefficient strings of length ten have zero binary weighted sum only for the zero string. |

For the buffer issue in §A the integer check is particularly short. The reduced denominator has 13,160,440 bits even for this degenerate source. This is also a warning against conflating a finite, computable entry rule with a physically printed dense array of entries.

```python
from math import gcd
assert __debug__
q = 32
A, K = 64*q, 7
B = 100*(A+K+1)
h = 2*q*B
s = 1 << A
g = gcd(s-31, (s+31)*(pow(2, h, s-31)-1))
assert (h, g) == (13158400, 375)
m0 = (s-31)//g
assert m0.bit_length() == 2040 and m0 > 1
N = (s+31)*((1 << h)-1)//g
assert N.bit_length() == 13160440
assert 0 < m0 < N
```

**Bottom line.** The inequalities force a finite action from each large feasible label with a defect controlled by the square root of its entropy deficit. Achievability uses one fixed alphabet and exact budget after padding. Their combination supports the claimed equality equivalence and the quantitative lower bound. The numerical probes above address only specific local failure modes; the mathematical derivations, not a finite sweep or any unexamined source hardness claim, establish this conditional result.
