# A missing resource in causal experiment comparison
## Common addresses across a live one-bit cut

**Research note.** Uniform synthesis, not a Bayes-risk identity. The checked finite core is separate from the written limit theorem. This is a mathematical model, not a physical validation, benchmark or claim of priority.

### Question and model

One module sees a record $x$ in a finite alphabet $A$. A second module must report an address $j$ and a noisy Boolean predicate $Y$ of that record. The benchmark $F$ has the full record at reporting time. It draws $J\sim w$ independently of the record and of the past, with $w_j>0$, $1\le j\le n$, $n\ge2$, and reports
$$Y=f_J(x)\oplus N,\qquad N\mid J=j\sim\mathrm{Bernoulli}(p_j),\qquad 0<p_j<1/2.$$
The competing protocol receives the identical $x$, but its current input may cross the cut only as a single bit $M$. The decoder chooses $(J,B)$ and the mandatory reporting device emits $Y=B\oplus N$ with the *same* fresh noise law as above, inaccessible until after committing $(J,B)$. No prespecified encoding or action policy. A hidden common seed $U$, independent of the records and the tester's coins, has at most $r$ possible values with any chosen distribution. Private coins and offline program size are not charged. Parties can keep arbitrary states of their respective pasts, even see all previous $x,M,J,B,Y$ after each round, but cannot exchange other secret randomness. The tester sees only $x,J,Y$, may choose future inputs adaptively and scores the transcript after the simulator has been fixed. The live communication and shared seed, not total working memory, are the resources being bounded.

For $h$ rounds let $\Delta_h(r)$ be the infimum over **one** such protocol of the supremum, over input testers, of total variation (TV) between its visible transcript law and the benchmark's. Include tester coins in its own records if desired. Equivalently use all post-revealed losses in $[0,1]$ with the same scoring rule on both transcripts: the positive difference on a measurable set gives TV. Subtracting the same full-history reference risk cancels. This comparison neither grants the simulator uncharged access to $x$ at the decoder nor equates a simulator chosen *after* learning the loss with a universal one.

In fact for each fixed tester and loss separately, some protocol with no shared seed does at least as well as $F$: fix the entire address string to the best member of its ex ante mixture, then always send its requested bit. Conditioning this mixture is legitimate even under adaptive inputs, since the benchmark can draw its address string in advance. The one-sided taskwise gap is thus zero. The universal gap below can approach one. Convexifying protocols by a common lottery is a **resource**, not a harmless minimax swap.

**Composition rule.** If kernels on a common retained interface have conditional TV errors $\delta_t$ uniformly on matching prefixes, causal maximal coupling gives error at most $1-\prod_t(1-\delta_t)$ for every adaptive tester: the chance of staying matched multiplies. The bound is sharp for a constant ideal output and independent contaminations bearing an unmistakable marker. Subsequent common processing is contractive; a chain of two compatible whole-transcript simulations obeys the triangle bound with their resources charged jointly. Compatibility includes common randomness seen by any continuations; matching standalone marginals alone is insufficient. For example, reuse a single uniform address in place of $h$ iid uniform ones. Each one-time address marginal is correct; with predetermined inputs so is each output marginal. Yet joint TV is exactly $1-n^{1-h}$, also for adaptive inputs: the reused law is the ideal law conditioned on equal addresses. This does not assert every protocol with $n$ seeds must repeat an address.

### 1. Exact one-shot frontier on the Boolean cube

Take $A=\{0,1\}^n$, $f_j(x)=x_j$, $\lambda_j=1-2p_j$, $a_j=w_j\lambda_j$. Put the $a_j$ in decreasing order. Then
$$\boxed{\Delta_1(r)=\tfrac12\sum_{i>r} a_{(i)}}\quad (r\ge1).$$
For the lower bound allow the decoder to produce arbitrary output rows even without the mandatory noise. The vector of signed output contrasts $P(j,1)-P(j,0)$ is in an affine translate of the span of at most $r$ decoder-row differences. Indeed, for each seed its output is a point of a fixed segment, scaled by the seed mass. Choose $v$ annihilating all these directions in $[-1,1]^n$ with at most $r$ unsaturated coordinates. Start at zero; while more than $r$ coordinates are free a nonzero kernel direction supported there exists by elimination. Move to the first box face, freezing at least one new coordinate. For $x$ matching the signs of $v$ and its antipode, the benchmark expectations of the test $\pm v_j$ are $\pm\sum a_j|v_j|$ whereas the simulator expectation is the same for both. At least one row has L1 error at least this sum, hence at least the displayed tail before halving. This is a lower bound for one protocol, not a common witness against all protocols.

For achievability, protect the largest $\min(r,n)$ coordinates. Allocate every other address to one protected anchor. The common seed selects a group with probability equal to its $w$ mass. Send its anchor bit. Choose the actual address with the conditional group weights; use the message on an anchor and a fair bit otherwise, then pass through the reporting device. The L1 error is exactly the discarded contrast. At $p=.1$, $w$ uniform on 1024 addresses, one seed value gives TV $1023/2560$ despite zero one-sided taskwise gap. The construction only needs one anchor at a time, not an implicit second record.

### 2. A rigidity bound for balanced dictionaries

Suppose a witness distribution $\mu$ on $A$ balances every predicate. The $2n$ signed predicates $d_i=f_j\oplus o$, indexed by $i=(j,o)$, are pairwise separated by disagreement probability at least $d>0$, with $d\le1/2$. A fresh input follows $\mu$. Conditional on existing common information the sender and decoder tapes are independent. Write $a_i=P(d_i(x)\ne M)$, $a=\min_i a_i$ and choose a minimizing $i_*=(j_*,o_*)$ from the **sender alone**. On hypothetical message $m$ let $D_m=(J,B\oplus m)$ have the decoder's branch law. Put $u_m=P(D_m\ne i_*)$, $u=(u_0+u_1)/2$, $s=P(M=1)$. Then
$$e=P(B\ne f_J(x))=\tfrac12\{E a_{D_0}+E a_{D_1}\}
\ge \max\{a,a+(d-2a)u\}.$$
Indeed $P(M=0,d_i=1)=(a_i+1/2-s)/2$ and $P(M=1,d_i=0)=(a_i+s-1/2)/2$; the offsets cancel. Distinct labels have $a_i+a_{i_*}\ge d$. The probability $m_*$ that $(M,J,B)$ differs from the canonical triple $(d_{i_*}(x),j_*,f_{j_*}(x))$ is at most $a+(1-s)u_0+su_1\le a+(1+2a)u$, since $|s-1/2|\le a$. Consequently
$$d\max(m_*,u)\le 2e,\qquad
 6e\le d\ \Longrightarrow\ d\max(m_*,u)\le e.$$
For $2e<d$ the preceding inequality forces $u\le1/2$ and $du\le e$; then $d+2du\le1$ proves the first bound. For $6e\le d$ use $u\le1/6$ and $1-d-2u-2du\ge0$ in $e-d[a+(1+2a)u]\ge a(1-d-2u-2du)$. For $2e\ge d$ use the trivial cap one. The local slope is attained by switching the decoder with small probability to a nearest alternative. This is not a presumption of deterministic policies.

### 3. What shared latent must actually pass an interface?

In a single round replace the common seed by arbitrary finite $(S,T,Z)$ independent of $x$. The sender knows $S$, the decoder knows $T$, the auditor sees $Z$ and the report. Private tapes are independent of the triple and of each other. The benchmark product is $P_Z F_x$. Let $\Delta$ be the best worst-record joint TV and define
$$C=\min_{\ell,g}\{P(\ell(S)\ne g(T))+
 \operatorname{TV}(P_{Z,\ell(S)},P_Z w)\},$$
where $\ell,g$ are deterministic address maps. With $\lambda_{\min}=\min_j\lambda_j$,
$$C/(1+4/(d\lambda_{\min}))\ \le\ \Delta\ \le\ C.$$
For the upper bound send $f_{\ell(S)}(x)$ and report it at $g(T)$, coupling with the fictitious address $\ell(S)$. For the converse the statistic $(1\{Y\ne f_J(x)\}-p_J)/\lambda_J$ has expectation $E e$ under the competitor, zero under the benchmark, and range width at most $1/\lambda_{\min}$, so $E e\le\Delta/\lambda_{\min}$ for an optimal protocol averaged over $\mu$. At each $s$ apply Section 2 after mixing the decoder over $T\mid S=s$. It follows that $\ell(s)=j_*(s)$ disagrees with the actual address with probability at most $2 E e/d$. A decoder given $T$ and an independent fair hypothetical message disagrees with $\ell(S)$ at most as often as the uniform-branch bound $2 E e/d$. Choosing a deterministic conditional mode $g(T)$ cannot do worse. Use TV triangle inequality on the joint law with $Z$. This argument also works by approximation to the infimum.

In particular exact passage is equivalent to a simultaneous binning problem. Color the connected components of the bipartite support graph of $(S,T)$ by addresses. In every positive $Z$ slice the resulting color masses must equal $w$. Necessity follows because agreement on every edge forces a common color; sufficiency follows from the protocol. A perfectly shared uniform address works while private, but not if the identical address leaks to the auditor with a product target. Independent uniform tapes also fail. These obstructions are invisible to a per-loss analysis.

### 4. Fully causal common-seed law, balanced isotropic case

Here the dictionary is fixed as $h\to\infty$. Add one hypothesis to Section 2. For each $j$ there is a distribution $\rho_j$ on signed predicates $(k,o)$ with $k\ne j$ such that **for each record** $x$ the substitution $f_k(x)\oplus o$ differs from $f_j(x)$ with probability exactly $d$. Examples:

* The Boolean cube and any pairwise independent unbiased bit family, including all nonconstant binary linear characters with a uniform vector input: $d=1/2$; use a different address and a fair sign.
* On $2t$ equiprobable points take all balanced bipartitions modulo complement, $t\ge2$. The minimum signed distance is $1/t$. Swap one uniformly chosen positive point with a uniformly chosen negative point; this changes the label of every given point with probability $1/t$. For example ten such addresses on six points have $d=1/3$, unlike ten independent coordinates with $d=1/2$.

Write natural logarithms, $\Phi$ for the standard normal cdf, $H(w)=-\sum w_j\log w_j$,
$$g_h=\sqrt h\log h,\qquad \sigma^2=\sum_j w_j p_j(1-p_j)/\lambda_j^2.$$

**Theorem (written proof).** If $(hH(w)-\log r_h)/g_h\to c\in\mathbb R$ then
$$\lim_h \Delta_h(r_h)=2\Phi(\max(c,0)d/\sigma)-1.$$
The endpoint limits are zero and one as the normalized deficit tends to minus or plus infinity, respectively. Thus for fixed $0<\varepsilon<1$ the least seed support satisfies
$$\boxed{\log r_h^*(\varepsilon)=hH(w)-
 \frac{\sigma}{d}\Phi^{-1}((1+\varepsilon)/2)\sqrt h\log h+o(\sqrt h\log h).}$$
The logic of this scale is that a fresh reporting channel with positive noise can hide order $\sqrt h$ rare substitutions, and their *locations* can encode order $\sqrt h\log h$ nats. The comparison weighs disagreement geometry, not just the entropy or fidelity of an individual report.

At zero TV the answer is instead $r_h^*(0)=n^h$. Indeed under iid witness inputs the centered statistic in Section 3 forces zero logical errors at every turn. Section 2 then forces a deterministic canonical triple given seed, full past and current record, almost surely. Fix any positive input string and a reported bit string. Their pair and every address string have positive ideal probability by full reporting support. Each seed can realize at most one such address string by induction, while a seed drawn according to $w^{\otimes h}$ suffices. Arbitrary seed probabilities are allowed; this is a support cost, not a uniform-bit exact-sampling assertion.

#### 4.1 Converse

Fix $c>0$ and use iid inputs from the witness $\mu$. For any competing protocol, condition on the common seed and all past $x,M,J,B,Y$, not on private tapes. Conditional independence of the residual tapes is preserved: the likelihood of each fixed such history factors into sender consistency, decoder consistency, and exogenous input and noise factors. This holds even if the machines retain private coins across turns. The fresh record is independent of this history. Thus Section 2 applies conditionally, without assuming iid policies, fresh common randomness or forgetfulness.

Write $e_t$ for predictable logical error, $E_h=\sum_t e_t$. Given this full past and $x_t$, let $Q_t$ denote the distribution of $(M_t,J_t,B_t)$, with an arbitrary valid continuation at impossible histories, and set $I_t=-\log Q_t(M_t,J_t,B_t)$. Conditional on past only,
$$H_t=E[I_t\mid\mathrm{past}]\le(e_t/d)\log(1/e_t)+C e_t.$$
To see this, encode the triple by flagging deviation from its deterministic canonical value and, if needed, naming one of $4n$ triples. The entropy is bounded by the binary entropy of the failure probability plus that probability times $\log(4n)$. Use $m_*\le e_t/d$ for $6e_t\le d$ and enlarge the constant otherwise; take $0\log(1/0)=0$. The conditional second moments of $I_t$ are uniformly bounded because $z\log^2 z$ is bounded on $[0,1]$. Martingale orthogonality yields $\sum(I_t-H_t)=o_P(g_h)$. By concavity (choose $C$ to make the bound increasing), on $E_h\le b\sqrt h$,
$$\sum H_t\le (b/(2d)+o(1))g_h.$$

Choose $0<b<2cd$ and $b/(2d)<s<c$. Declare a visible path **compressible** if some seed and some latent messages and logical bits on this path have $\sum I_t\le s g_h$. This is a test depending on the fixed protocol description, not a read of its hidden state. The competitor's probability of small $E_h$ and noncompressibility tends to zero. Under the benchmark the compressible probability tends to zero as well:

* Define typical counts by $|\#j-hw_j|\le\sqrt{h\log h}$ for every address; this holds with probability tending to one. Each typical address string has probability $\exp(-hH(w)+O(\sqrt{h\log h}))$.
* Fix the record string and independent ideal noise tapes, one tape per address consumed by visit number. A candidate address string now determines the ideal reported bits causally. For each seed the sum of $\prod Q_t$ over all latent triples is one by the causal probability tree with these deterministic reported bits inserted. Hence at most $r_h\exp(sg_h)$ address strings are compressible at the fixed tapes. Multiply by the typical mass bound. In particular the counting test does **not** need to assume that the physical noise used by the competitor equals the tape used in this argument.

For the visible score
$$R=\sum_{t=1}^h \frac{1\{Y_t\ne f_{J_t}(x_t)\}-p_{J_t}}{\lambda_{J_t}}=L+D,$$
$L$ sums the centered genuine noise terms $(N_t-p_{J_t})/\lambda_{J_t}$ and $D$ sums $D_t=1\{B_t\ne f_{J_t}(x_t)\}(1-2N_t)/\lambda_{J_t}$. Conditional on past, $E D_t=e_t$ and $E D_t^2\le e_t/\lambda_{\min}^2$. For fixed $\gamma>0$,
$$P(E_h>b\sqrt h,\ D<(b-\gamma)\sqrt h)\longrightarrow0.$$
Indeed Taylor's inequality for bounded increments gives $E[\exp(-aD_t)\mid\mathrm{past}]\le\exp(-(a-C'a^2)e_t)$ for small fixed $a>0$. Multiplying the compensated factors and applying Markov with $C'ab<\gamma$ proves the assertion.

On typical-count paths $L/\sqrt h$ differs by $o_P(1)$ from a variable converging to $N(0,\sigma^2)$ even under adaptive scheduling. Use independent noise tapes for each address and sum first to the deterministic lengths $\lfloor hw_j\rfloor$. The independent central limit theorem applies. The maximum forward or backward centered tape fluctuation over $\lceil\sqrt{h\log h}\rceil+1$ additional or removed terms is $o_P(\sqrt h)$ by the maximal second-moment inequality. This is an unconditional bound on the intersection with typical counts, **not** a claim of independence conditional on those counts.

The observable event “typical counts, not compressible, $R\le b\sqrt h/2$” has limiting ideal probability $\Phi(b/(2\sigma))$ and competitor limsup at most $\Phi(-b/(2\sigma))$ by letting $\gamma\downarrow0$. All bounds above are uniform over the protocols. Take $b\uparrow 2cd$. The converse uses only balance and separation, not isotropic substitution.

#### 4.2 Matching causal synthesis

Fix $\kappa>\max(2c,0)$. Define
$$\theta_j=\frac{\kappa p_j(1-p_j)}{\sigma^2\lambda_j^2\sqrt h},
\qquad \sum w_j\theta_j=\kappa/\sqrt h.$$
For large $h$ define a reverse law: draw $J\sim w$, then set center $C=J$ and orientation $o=0$ with probability $1-\theta_J$, and otherwise choose $(C,o)$ from $\rho_J$. In forward operation both parties know $C$, the sender sends $f_C(x)$ and the decoder draws $(J,o)$ conditional on $C$, emitting logical bit $M\oplus o$. With independent centers of the indicated marginal, every input yields $J\sim w$ and conditional physical error $p_j+\lambda_j d\theta_j$. The same statement holds given any adaptive visible past.

Against this idealized iid-center law the benchmark likelihood expansion (log perturbed over benchmark) under the benchmark is
$$\kappa d R/(\sigma^2\sqrt h)-\kappa^2d^2/(2\sigma^2)+o_P(1).$$
Indeed expand each Bernoulli log ratio through degree two; cubic remainders total $O(h^{-1/2})$, the quadratic term concentrates by independence, and the first derivative is the displayed score. The address and noise innovations remain iid under every tester. TV is the expectation of the bounded continuous function $(1-\exp z)_+$ of the log ratio $z$, so the limit is $2\Phi(\kappa d/(2\sigma))-1$ by integrating the normal density on $z<0$.

We must pay for centers. Uniformly draw a row from a deterministic $r_h$-row codebook of length-$h$ center strings. We prove existence of a book simulating the iid-center visible law to $o(1)$ **simultaneously for all adaptive testers**. Draw the book iid from the center marginal. For each fixed $x^h$ and report string $v^h=(j^h,y^h)$ a single row's likelihood ratio
$$Z=\prod_t D_{x_t}(v_t\mid C_t)/\overline D_{x_t}(v_t)$$
has mean one; $D$ is the above forward law and $\overline D$ averages its center. Delete ratios with $\log Z>\log r_h-\gamma g_h$ for $0<\gamma<\kappa/2-c$. The retained variables are bounded by $r_h\exp(-\gamma g_h)$, with second moments at most this bound. The probability their empirical mean falls more than $1/h$ below its truncated expectation is at most $\exp(-c_0\exp(\gamma g_h)/h^2)$ by Bernstein's inequality for a universal $c_0>0$. Union bound over at most $(2n|A|)^h$ string pairs. There exists a book satisfying every pointwise lower bound. Summing positive mass deficits along a deterministic tester's tree gives TV at most $1/h$ plus the probability of truncation under the iid-center law with that tester. Random testers follow by conditioning on their own coins.

Conditional on each current $x$, the information density in $\log Z$ has mean
$$I(C;J,Y)=H(C)-H(C\mid J)+I(C;Y\mid J)
 \le H(w)-\frac{\kappa\log h}{2\sqrt h}+O(h^{-1/2}).$$
Here $H(C)=H(w)+O(h^{-1/2})$ by positive weights, $H(C\mid J)$ is at least the weighted binary entropy of the substitution flags (since $C\ne J$ on every substitution), and $I(C;Y\mid J)=O(h^{-1/2})$ by bounding average divergence to the unmodified reporting channel, whose probabilities are positive. The conditional second moment is uniformly bounded by the finite alphabet, a positive lower bound on $\overline D$, and bounded $z\log^2z$. Martingale Chebyshev now bounds the discarded probability by $o(1)$ uniformly. No number of adaptive strategies enters a union bound. Let $\kappa$ decrease to $\max(2c,0)$. Monotonicity in $r_h$ and continuity yield both infinite endpoints and the inverse formula. This construction uses no feedback; thus removing all past private feedback does not change this particular theorem provided both sides can identify the current codebook symbol from the common seed and the clock. No bound on codebook size or computational efficiency is asserted.

### 5. Verification boundary and prior work

* Affine.lean proves finite-list elimination and box saturation. Channel.lean proves the signed contrast lower bound for arbitrary seed-mass rows. Achieve.lean proves implementability and **Reset.one_bit_frontier**, an iff with the residual outside a set of at most $r$ retained indices. Lean's $D$ there means twice TV. All numerical kernels here are rational. Sorting, interpretation of normalized decoder ports, mandatory noise implementation and the extension to real coefficients are written; the elimination and box arguments work over the reals unchanged.
* Rigidity.lean proves **Reset.dictionary_rounding** for an arbitrary enumerated signed dictionary with rational positive linear averaging operators, including the exact balance identities, sharp small-error bound, and uniform hypothetical-message bound. Representing actual distributions as these operators and conditioning on private histories are written.
* Sections 3 and 4, the testing interpretation, causal couplings, probability and asymptotics are **written mathematics**, not Lean claims. The normal limit is not a numerical observation. Finite spot checks in exact.py use Python fractions and include an adaptive reused-address negative control, leakage and independent-tape controls, exhaustive small-grid rounding, exact one-shot comparison, and the balanced-partition geometry. They do not prove the limit.
* This is a resource-constrained directed comparison. [de Oliveira's proof of Blackwell's theorem](https://henriquedeoliveira.com/wp-content/uploads/2020/12/blackwells-informativeness-theorem-using-diagrams.pdf) and [van Rooyen on constrained data processing](https://arxiv.org/abs/2611.00510) clarify the significance of the admissible strategy class. [Cuff on distributed channel synthesis](https://arxiv.org/abs/1208.4415) is a basis for soft covering. [Yu and Anantharam on sequential channel synthesis](https://arxiv.org/abs/2202.03100) already address causal use of previous communication under a prescribed input process and normalized divergence. Compare also [Watanabe and Hayashi on second-order resolvability](https://arxiv.org/abs/1404.5507) and [Cao et al. on finite-block channel simulation](https://arxiv.org/abs/2212.11666). The issue here is finite *initial* shared support at a saturated one-bit live cut, obligatory fresh output noise, and one protocol in whole-path TV for all adaptive inputs. No priority claim is made.
* Reproduce with Python 3 and stock Lean 4.36.0 (Linux x86-64 release, lean and leanchecker on PATH): run **python3 exact.py** and compare standard output with exact.json; run **python3 verify.py** and compare with verify.log. The latter works in a new temporary directory, pins binary hashes, checks four modules separately, audits the named theorem dependencies and repeats the merged body under a fresh kernel. No downloaded data or external proof service is needed once Lean is installed.
