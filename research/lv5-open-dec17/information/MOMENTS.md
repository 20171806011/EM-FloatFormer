# Growing-order failure statistics can be exactly identical while safe forgetting differs

**Main result.** On $k=q^2$ binary tracks with $d=q$ simultaneous failures, for arbitrary integers $q$ growing to infinity, there are two failure processes with identical joint failure laws on **every** set of up to $t=\Theta(q/\log q)$ tracks. Yet worst-support zero-error memory can be $O(q)$ in one process and $\Theta(q\log q)$ in the other. The short code is a fixed binary syndrome. The failure distribution compatible with it is generally weighted, not uniform on its support. Neither the encoder nor the decoder is granted an uncharged shared random tape.

**Learning result.** If the process is unknown before sealing, an experiment that exposes at most $t$ failure indicators per independent calibration replicate can never distinguish the two processes, regardless of adaptivity. Full calibrations can help, but support-level guarantees must account for rare decisive events. We give (a) an exact, finite-cost mode-selection law for a contaminating geometric example and (b) a separate construction, without an assumed contamination mechanism, in which **$2^{q+o(q)}$ full calibrations are necessary and sufficient** for choosing a safe low-memory mode at a specified high reliability, even with freely chosen cheap previews. These statements concern worst-support recovery, not average error under the calibration sample law.

## 1. Model and fixed-code existence

One binary payload on $k$ tracks is sealed. The true failed set $F$ has exactly $d$ tracks and is not known at sealing. After the seal the decoder is told $F$, receives one target and may read all surviving bits. This is a **full surviving-read** statement. It does not solve small-read geometry; earlier artifacts give local results for specialised supports. The payload and final target can be arbitrary. The failure law's support specifies admissible $F$; probabilities are used separately for calibration, not to average away rare worst-support errors.

Denote by $\Omega=\{F\subseteq[k]:|F|=d\}$ the constant-weight slice, distributed uniformly under $U$. Let integers $1\le t\le d<k$. Write $m_t=\binom{k}{t}$, and set
\[
 V=\operatorname{span}\{\phi_T(F)=\mathbf 1\{T\subseteq F\}: |T|\le t\}\subseteq L^2(U),
 \qquad D=\dim V\le m_t.
\]
The inequality holds because every lower degree indicator is a constant multiple of the sum of all $t$-degree indicators extending it. That sum, when $S\subseteq F$, is $\binom{d-|S|}{t-|S|}$. In particular constants belong to $V$.

**Symmetry bound.** Let $P_V$ be the $L^2(U)$ orthogonal projection onto $V$. A coordinate permutation acts unitarily on the slice and preserves $V$ and its orthogonal complement; hence $P_V$ commutes with it. The orthonormal point masses $|\Omega|^{1/2}\mathbf 1_{\{F\}}$ are permuted transitively, so the diagonal of $P_V$ in this basis is constant. Since its trace is $D$, the diagonal is $D/|\Omega|$. For $f\in V$, application of Cauchy–Schwarz against the projected point mass gives
\[
 \|f\|_\infty\le\sqrt D\,\|f\|_2 .
\]
This argument does not depend on selecting an orthogonal basis of low-degree monomials. For nonzero centred $f$ the bound implies strict two-sided mass:
\[
 U(f>0)\ \ge\ \frac{\mathbb E_U f_+}{\|f\|_\infty}
 =\frac{\mathbb E_U |f|}{2\|f\|_\infty}
 \ge \frac{\|f\|_2^2}{2\|f\|_\infty^2}
 \ge\frac1{2D};
\]
apply the same to $-f$.

**Delete bad erasures, retain all moments.** Draw a binary $b\times k$ matrix $H$ with independent uniform entries, with $b=d+\lceil\log_2(4m_t)\rceil$. For fixed $F$, the restricted matrix $H_F$ fails to have rank $d$ with probability at most $(2^d-1)2^{-b}$: every nonzero column combination is uniform. Therefore there is a **fixed** matrix with bad family mass $\delta\le1/(4m_t)<1/(2D)$. Raw $k$-bit storage is always an alternative; the statement is interesting when $b<k$.

Let $\mu=\mathbb E_U\phi(F)$ be the vector of moments. If $\mu$ lay outside the convex hull of the feature vectors of full-rank sets, strict separation would give a nonzero centred $f\in V$ positive only on discarded sets (flip the sign if needed). This contradicts the mass bound. Thus there is a law $P_0$ on full-rank sets with $\mathbb E_{P_0}\phi=\mu$. Its weights can be taken rational on at most $D\le m_t$ sets. Indeed the features include a constant, so a linear dependence among positive columns of a feasible combination yields a zero-sum weight perturbation; move until one weight hits zero. Repeat to make the remaining columns independent, and solve their linear equations with rational input. This is a finite exact feasibility argument, not an approximate-moment or numerical-convergence claim.

Under $P_0$, saving the $b$ syndrome bits $Hx$ recovers every possible $F$ exactly from all surviving values. Neither the law nor the matrix needs a runtime seed once the fixed design is chosen. This construction is exponential as an algorithm in the worst case; the theorem is a memory existence bound. Since inclusion moments through $t$ determine every presence/absence pattern on at most $t$ tracks by inclusion-exclusion, $P_0$ and $U$ give identical complete joint laws on those observations.

For the fully supported law $U$, two archives differing in at most $d$ bits are confusable; a $d$-set can contain their differing coordinates and one of those is a legal target. For zero-error require at least $\log_2 L$ bits where $L=\sum_{j\le\lfloor d/2\rfloor}\binom{k}{j}$, by the clique of archives in a Hamming ball of radius $\lfloor d/2\rfloor$. Greedy colouring gives the matching order $O(d\log_2(1+k/d))$; see tranche 3, which also bounds positive-error codes. For $k=q^2,d=q,t=\lfloor c q/\log_2 q\rfloor$ with fixed $c>0$, $\log_2 m_t=(c+o(1))q$ and $\log_2 L=(\frac12+o(1))q\log_2 q$. The restricted support admits $(1+c+o(1))q$ exact bits, and needs at least $q$ for any one fixed bad set because the bits there can vary arbitrarily. The width ratio is therefore $\Theta(\log q)$ despite order $t$ of joint-law agreement. No field-power restriction on $q$ is used in this argument.

## 2. Active calibration and cost: an exact two-mode law

For an exact calibration example, use a geometric uniform law $P_0$ from tranche 3 (an affine-plane line with $t=2$, or an inversive-plane circle with $t=3$). Let $G$ be its support and assume it is a proper subset of the slice. The unknown world is either $0$ with law $P_0$ or $1$ with law $P_1=(1-\alpha)P_0+\alpha U$, $0<\alpha<1$. Replicate draws used for calibration are conditionally independent given the world. The future lost set for evaluation is any element of the respective support, not any sampled replicate and not averaged under that law. Thus world 1 really requires a writer safe against every $d$-subset.

There are two types of observations: reveal individual failure indicators, at most $t$ per replicate before upgrading, or pay one unit to reveal the entire replicate. A replicate may be upgraded after its cheap adaptive preview. An adaptive binary query tree of depth $t$ has leaves specified by at most $t$ tested coordinate values; its entire transcript law is identical under $P_0$ and $U$. This remains true across arbitrarily many independent cheap replicates, and for a preview that decides where or when to upgrade based on previous replies. No canonical internal-world estimate can escape that information constraint.

Because $P_0=U(\cdot\mid G)$ in the geometric uniform example, write
\[
 P_1=(1-w)P_0+w U(\cdot\mid G^c),\quad
 w=\alpha\bigl(1-|G|/\binom{k}{d}\bigr).
\]
The outside law also matches the low-order moments: solve $U=(|G|/|\Omega|)P_0+(1-|G|/|\Omega|)U(\cdot\mid G^c)$ using equality of all the moments. Consequently the hidden outside-$G$ flag has conditional probability $w$ given **any** cheap prefix on that replicate. A whole-sample reveal provides a decisive positive signal when it lands outside $G$, but silent samples do not certify world 0.

### 2.1 Resource and lower bound

Using a fixed hard cap smaller than the eventual requirement in even a *known* world 1 cannot succeed simply by learning. Instead compare two physical retention tiers. Before seeing the payload, the agent uses calibration to select low mode with $b$ retained bits or high mode with a larger permitted width $B$. All retained transcript-derived state or seeds count in the respective cap; a constant extra bit records the mode if necessary. The decoder may get the actual lost set and the late target, but no free calibration transcript or time/coin tape. It is harmless to grant the world index at query time in the lower bound. The scientific goal is to retain low width often in the geometric world while meeting one common pointwise recovery standard.

Let $\eta$ be the probability of selecting low in world 0, $M$ the number of full replicates revealed, $C=\mathbb E_0 M$, and $\lambda$ the world-1 probability of both selecting low and seeing **no full diagnostic event**. The likelihood of a finite nondiagnostic calibration path in world 1 equals its world-0 likelihood times $(1-w)^M$. Cheap replies, conditioning on cheap prefixes before upgrading, and calibration policy choices do not change this factor. The assertion extends to almost-surely finite paths by summation. Hence, with $a=1-w$,
\[
 \lambda=\mathbb E_0[\mathbf 1_{\rm low}\,a^M]\ \ge\ \eta L_a(C/\eta),
 \tag{2}
\]
where $\eta>0$ and $L_a(s)$ is the piecewise-linear interpolation of $a^j$ over integer $j\ge0$. The interpolation is convex and decreasing. Condition on low, apply Jensen, and use $\mathbb E_0[M\mid\rm low]\le C/\eta$. The elementary continuous lower $\eta a^{C/\eta}$ follows too.

Let $D_{\rm all}(b)$ be the minimax per-query error for a blind $b$-bit encoder in the full-support problem with the same late probe model, and let $\epsilon$ be the required overall conditional-on-world error. Condition the world-1 encoder on the event defining $\lambda$. Its calibration distribution stays independent of the future payload, final lost set and query, since the physical mode is chosen before observing the payload. It is therefore **one** blind randomised $b$-bit encoding channel, not a family of encoders from which the adversary must choose after seeing a transcript. The decoder has no free copy of that conditional draw. Its worst fixed $(x,F,\text{target})$ is at least $D_{\rm all}(b)$. Taking that fixed input in the original protocol gives
\[
 \epsilon\ge\lambda D_{\rm all}(b)\ge\eta L_a(C/\eta)D_{\rm all}(b).
 \tag{3}
\]
No condition of success within each transcript is imposed. Conversely, selecting a retention tier after seeing the actual payload would require another argument for (3); that setting is not claimed here.

### 2.2 Tight policy class and high-reliability threshold

Pin low mode to the known geometric syndrome, high mode to any fixed exact full-support code. Geometric low mode is exact in world 0. In world 1 there is some unsupported erasure for which two payloads have identical low messages and identical surviving values but opposite desired bit. Choose a fair guess if the low output is ambiguous. Thus worst error in low mode in that world is $1/2$: even conditioning on extra calibration unrelated to the payload cannot distinguish that pair at the fixed low-code collision. This observation gives the exact term $\lambda/2$ for a policy which never chooses low after full evidence for world 1.

To attain equality in (2), initially plan to try low with probability $\eta$; otherwise take high immediately. On the planned-low branch, choose the two adjacent deterministic cutoffs around $C/\eta$ with the mixing weights interpolating their expected count. Draw independent full replicates until a decisive event or the cutoff. On evidence use high; after the cutoff with no evidence use low. Then world 0 uses low with probability $\eta$ and expected count $C$; world 1 uses the ambiguous low code only with mass $\eta L_a(C/\eta)$. The exact feasibility condition for these pinned codes is therefore $\eta L_a(C/\eta)/2\le \epsilon$. Such optimality means optimal resource tradeoff with these two fixed coding choices, not globally optimal choice of every possible $b$-bit encoder. Equation (3) allows arbitrary low encoders.

For an arbitrary permitted low code whose width satisfies $b<\log_2 L$ (Hamming-ball size from Section 1), tranche 3 gives $D_{\rm all}(b)\ge2^{-b-1}$: if the risk were smaller, the mode label of each pair of confusable payloads in the ball would have distinct most-likely message labels, too many for $2^b$ states. Thus exact worst-support error ($\epsilon=0$) is impossible with positive $\eta$ and finite expected full-replicate cost whenever $w<1$ and $b<\log_2 L$. At fixed $\eta>0$ and $b=O(q)$, in the regime $\log(1/\epsilon)\gg q$, the two bounds force and achieve the same leading conditional full-sample budget
\[
 \frac C\eta = (1+o(1))\,\frac{\ln(1/\epsilon)}{-\ln(1-w)}
\]
for $w$ bounded below 1, with a possible one-sample integer rounding. The worst-case low-width memory gap is paid for by learning enough about the **support**, not by a small improvement in fitting marginal noise.

This exact likelihood equality used $P_0=U(\cdot\mid G)$. For the weighted moment law of Section 1, the same mixture $P_1=(1-\alpha)P_0+\alpha U$ can still be analysed by conditioning on **no latent contamination on whole-sample purchases**, with factor $(1-\alpha)^M$ and the same lower argument. One must not claim that simply not seeing an outside-support set has that conditional law. Here a fixed-cutoff upper uses the observed hazard $\alpha(1-|G|/|\Omega|)$ on fresh nonscreened full samples. Since the weighted support has at most $\binom{k}{t}$ points, its fraction of the slice vanishes very fast in the growing family.

## 3. Directly close laws with no contamination parameter

For a second learning lower bound, construct $P_0$ and $U$ that are already extremely close on **full** replicates, rather than assuming an external mixture parameter. Unlike the small-support existence proof, we want $P_0$ to have support on **all** full-rank sets of the chosen matrix.

### 3.1 Exact repair of a slightly deleted distribution

Use an orthonormal basis of the centred subspace of $V$ to identify the centred feature space with Euclidean space (equation invariance makes this basis change harmless). Suppose the fraction $\delta>0$ of discarded sets is at most $1/(16D)$, and call the uniform law on retained sets $U_G$. For each centred $f$ of unit $L^2(U)$ norm, $\mathbb E_U f_+\ge1/(2\sqrt D)$. If $\max_G f\le1/(4\sqrt D)$, then
\[
 \mathbb E_U f_+\le1/(4\sqrt D)+\delta\sqrt D\le5/(16\sqrt D),
\]
a contradiction. Thus the moment hull of $G$ contains the entire ball of radius $1/(4\sqrt D)$ about $\mu$ in the centred feature coordinates: otherwise separate the outside point from the hull in some unit direction. No lower-dimensional issue with directions outside the feature span is being used.

Let $\mu_G$ be the moment vector of $U_G$. Its distance from $\mu$ is at most $\delta\sqrt D/(1-\delta)$, since in any unit direction the mean over the removed set differs by at most $\sqrt D$. Set $\ell=8D\delta<1$. The point
\[
 \mu_C=\mu+\frac{1-\ell}{\ell}(\mu-\mu_G)
\]
lies inside the moment hull, by that radius bound. Although orthonormal coordinates can be irrational, this point is rational in the original indicator coordinates, since $\ell,\mu,\mu_G$ are rational. There is a rational law $P_C$ on $G$ with moment vector $\mu_C$, by the same exactly-evaluated linear system argument as in Section 1. Then
\[
 P_0=(1-\ell)U_G+\ell P_C,\quad
 P_0[G^c]=0,\quad \operatorname{supp}P_0=G,\quad
 \mathbb E_{P_0}\phi=\mu,\quad
 \operatorname{TV}(P_0,U)\le\delta+\ell\le(1+8D)\delta.
 \tag{4}
\]
The equality of support uses $1-\ell>0$. If $\delta=0$, take $P_0=U$ instead; that case does not separate them.

### 3.2 A planted circuit controls the exponentially rare witness

To control the size of the deleted set from **both** sides, designate $s\le d$ coordinates $J$. Choose all columns independently and uniformly except one column of $J$, which is the binary sum of the other $s-1$ columns of $J$. Every erasure containing all of $J$ is rank-deficient. Let
\[
 \delta_*=\Pr_{F\sim U}(J\subseteq F)=\frac{\binom{k-s}{d-s}}{\binom{k}{d}}.
\]
For an $F$ **not** containing all of $J$ the chosen columns in $F$ are still jointly independent uniform random vectors *before freezing the matrix*. If $F$ omits the derived column this is immediate. If it contains that column, at least one of its independent parent columns is omitted; the omitted sum is uniform and independent of every selected independent parent, so the derived column conditional on all other selected columns is uniform. Thus the rank-failure probability for such $F$ is at most $(2^d-1)2^{-b}$. With $b=d+\lceil\log_2(1/\delta_*)\rceil$ the mean bad fraction is at most $2\delta_*$. There exists a fixed matrix whose bad fraction obeys
\[
 \delta_*\le\delta\le2\delta_*.
\]
The planted dependence need not be the only dependence. We use no hidden draws in the sealed code.

### 3.3 Adaptive screening cannot remove the exponential cost

For any preview (possibly chosen adaptively) of at most $t$ indicators of a replicate, the two worlds have the same probability $p\ge p_{\min}$ of that feasible transcript. For $t\le\min(d,k-d)$,
\[
 p_{\min}\ \ge\ \left(\frac{\min(d-t+1,k-d-t+1)}{k}\right)^t.
\]
Indeed reveal its distinct coordinates sequentially under $U$. At most $t-1$ earlier draws were of either type, and each new required value has conditional probability at least the displayed base. Variable stopping and adaptively chosen coordinates lead, on any fixed leaf and fixed policy randomness, to exactly such a cylinder. No normalization by a zero-probability event is needed.

Let $\zeta=\operatorname{TV}(P_0,U)$. Because the preview leaf has equal probability in both worlds, revealing the full remaining sample conditional on that leaf has TV at most $\zeta/p_{\min}$: restrict the numerator defining total variation to the cylinder and divide by its common probability. In an interleaved adaptive policy, unopened replicas stay independent conditional on their respective observed prefixes and fixed policy randomness, by the product factorisation of independent replica likelihoods. Until the first coupled disagreement, each cheap response can be coupled identically and each chosen full reveal can fail the coupling with probability at most $\zeta/p_{\min}$. Therefore any policy with at most $m$ full reveals has transcript TV at most $m\zeta/p_{\min}$, **even if it takes arbitrarily many cheap previews and selects which whole samples to see**. The statement assumes no sample is probed beyond $t$ without paying a full-reveal unit; repeatedly probing one sample by separate commands without that cap is outside the model.

An $A=\mathrm{low}$ decision of probability $\eta$ under $P_0$ still has probability at least $\eta-m\zeta/p_{\min}$ under $U$. Condition on choosing low in world $U$, again before the future payload is observed. The indistinguishability lower now reads $\epsilon\ge[\eta-m\zeta/p_{\min}]_+D_{\rm all}(b)$. An expected $P_0$-cost variant follows by truncating to high mode at a cutoff of order the expected budget divided by $\eta$ (Markov); this preserves the required correctness under $U$ because replacing low by exact high cannot worsen risk, and loses at most half of the $P_0$ low-branch probability.

For example, take $k=q^2,d=q$, $t=\lfloor\sqrt q\rfloor$ for large $q$ and $s=\lfloor q/\log_2 q\rfloor$. Then
\[
 \log_2(1/\delta_*)=s\log_2 q+O(s^2/q)=q+o(q),\quad
 \log_2 D=o(q),\quad \log_2(1/p_{\min})=o(q).
\]
The exact low-width code needs $b=(2+o(1))q$ bits. Equations (4) and the previous bound imply that to choose low with probability bounded away from zero in $P_0$, at error $\epsilon_q=2^{-\lceil q\log_2 q\rceil}$, one needs at least $2^{q-o(q)}$ paid whole samples. Here $b<\log_2 L$ for large $q$ and $\epsilon_q/D_{\rm all}(b)\to0$. Conversely under $U$, an unselected independent full sample is outside $G$ with probability exactly $\delta\ge\delta_*$. Take $O(\delta_*^{-1}\ln(1/\epsilon_q))=2^{q+o(q)}$ whole samples, switch to exact high upon first outside set, and otherwise use the low rank code with fair guesses on any ambiguity. This gives the claimed **matched exponent** without separation or noise of the payload encoder. With $t=\lfloor q/(4\log_2 q)\rfloor$ the same proof still gives exponentially large matching coarse orders $2^{\Theta(q)}$, but not this common leading exponent. This extra construction is an existence theorem, not an empirical claim about observed physical rare events.

## 4. Exact fixtures and reproduction

**MOMENTS_PREDICTIONS.md** contains the prewritten tests, including one failed conjectured fixture retained as a negative control. Verify with Python 3.10+ standard library:
~~~sh
PYTHONDONTWRITEBYTECODE=1 python3 moment_audit.py > replay.json
cmp moment_audit.json replay.json
~~~
Optional initial certificate generation with `--construct` uses local SciPy HiGHS for a feasible basis, then rational Gaussian elimination. The verifier does not require SciPy or trust a numerical feasibility tolerance. Generation can choose a different valid basis on a different solver build, so compare verification conclusions, not necessarily identical weights after regenerating.

* The successful fixture has $k=17,d=6,t=4$, with an 8-bit fixed parity-check column sequence in $\mathbb F_{256}$ indexed by the powers of an element of order 17. The certificate consists of 140 cyclic orbits, 2,380 distinct supported $d$-sets, all full rank. The verifier expands their rational weights (89-bit common denominator) and checks all $17,136,680,2{,}380$ subsets of sizes one through four, respectively. The matched probabilities are $6/17,15/136,1/34,3/476$. The six-set $[0,1,2,4,5,11]$ is an explicit excluded rank-deficient set; the fully supported rival Hamming lower is 10 bits, not necessarily its exact optimum.
* The predeclared 31-track, 5-bit, three-moment fixture is **infeasible**. Its columns at $[0,1,18]$ have binary rank 2. Every full-rank support excludes that triple, but the uniform triple law requires inclusion with probability $2/899$. This exact obstruction explains the numerical LP rejection and is more informative than retuning it. The general theorem does not claim that any fixed short matrix will work.
* An optional explicit three-moment example uses all $2^m$ points of $\mathbb F_2^m$ and columns $(1,x)$, choosing $m+1$ affinely independent points uniformly. The affine group is transitive on ordered triples because any triple of distinct points is affinely independent in characteristic two, so its moments through order three match exactly. Width is $m+1$. At $m=4$, the checker independently verifies all combinations, 2,688 supported sets, all $\binom{16}{3}$ triple inclusion probabilities equal to $1/56$, and the complete-support lower of 8 bits. This is supplemental, not a replacement of the negative 31-track test.
* The purely analytic growth panel reaches $q=16{,}384$ and $t=292$. The sufficient width formula gives 22,587 bits for the matched-support model versus at least 134,691 for the fully supported rival. These are evaluated bounds on an existence argument, not a construction of matrices with hundreds of millions of columns.
* The small exact calibration fixture is the order-3 affine plane, $\alpha=1/4$: 12 geometric worlds versus 84 total, and full diagnostic chance $3/14$. One- and two-indicator preview laws, including an adaptive two-read preview, agree under all three laws. To achieve error $1/128$ with the pinned low stripe, planning low whenever no evidence occurs, **18**, not 17, full samples are needed. A random cutoff over 5 and 6 verifies the exact likelihood interpolation at its declared $\eta=3/5$. These check the finite mixture formula, not the large-$q$ exponential construction. The latter is a mathematical lower and upper argument, with no massive numerical trial claimed.

The exact certificate and Python proof checks above are not full kernel verification of the moment separability, convex geometry, or calibration theorem.

## 5. Relation to prior art

The subset incidence feature space is classical (cf. [Gottlieb, *A Certain Class of Incidence Matrices*](https://www.math.purdue.edu/~gottlieb/Bibliography/5.pdf)). Positive moment representations related to Carathéodory/Tchakaloff are standard; see [Bayer and Teichmann](https://arxiv.org/abs/math/0502473). [Kuperberg, Lovett and Peled](https://arxiv.org/abs/1302.4295) also use symmetry of invariant feature spaces to study exact regular combinatorial designs. Here we use rational weights and robustness of the moment hull to **delete all bad rank sets**; it is not a construction of uniform unweighted designs in general. The small-error memory converse relies on the standard binary sphere bound and the modal-label argument in tranche 3. Total-variation coupling and binary testing are classical; the specific contribution is the controlled construction of support-constrained, exactly moment-matched laws and the resulting costs for **calibrating safe forgetting**.

For applications, the crucial physical decisions are whether a missed failure mode is ruled out or merely rare, whether calibration can open a full replicate, whether those replicates are independent of the future failure, and whether the target guarantee averages over failure frequencies or must hold on the support. The memory separation and calibration cost rely on these decisions. There is no claim that this protocol has already been run on real sensors, or that it covers indefinite streaming, arbitrary experiments that modify the environment, or a universal law of intelligence.

