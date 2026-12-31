## M1. What the encoder knows changes the exponent

### G1. The physical action and two obstructions

On functions on the real line use angular frequency and the left action
$$
(T_{g,\phi,u,\omega}x)(t)=g\,e^{i(\phi+\omega t)}x(t-u),\qquad g>0.
$$
The product with $(g',\phi',u',\omega')$ is $(gg',\phi+\phi'-\omega'u,u+u',\omega+\omega')$ by substitution. Thus the phase is already central in the represented Heisenberg group. If an additional external circle and a central phase are both written, their opposite rotations act trivially. There are four effective real parameters before stabilizers, not five independently identifiable parameters. Time and modulation alone do not commute.

**Obstructions and proof.** A faithful continuous Weyl relation $M_\omega D_u=e^{i\omega u}D_uM_\omega$ with invertible $n$-by-$n$ matrices for all real $u,\omega$ would give $e^{in\omega u}=1$ by determinants, a contradiction. Cropping, interpolation, or an external clock is a modeling choice, not such a representation. Also a finite-alphabet *exactly equivariant* quantizer with an action by permutations of labels must be invariant under each one-parameter subgroup: each element has an $m!$th root in that subgroup, and every permutation of $m$ labels has $m!$th power the identity. These subgroups generate the physical group. So a finite raw grid cannot both distinguish positions along an orbit and carry that action, however small the step. Quantize **after** passing to a chart if the output should be invariant. A fixed independent output noise floor is not preserved by gain ($gZ$ has variance $g^2 E|Z|^2$). One cannot take a uniform probability prior on all gains: the disjoint translates $[2^j,2^{j+1})$ would have equal mass. These are separate obstructions. $\square$

### Marked physical chart, units and query cost

One exact realization uses a marked sample record, not an unmarked cropped vector. Fix the clock spacing and recorded tick mask when comparing orbits. For J and W all reference metadata and design variables are fixed ancillary parameters or, together with the public tape, jointly independent of the chart source and receiver noises. Include them in the conditioning background when supplied. A chart distribution alone does not imply this: a tap angle could otherwise encode the source. The encoder cannot use a noisy observation of the survivor disguised as metadata. On a clock $t_j=t_0+jh$ with $h>0$, a shift sends the tag to $t_0+u$ and the sample $z_j$ to $g e^{i(\phi+\omega(t_j+u))}z_j$. Two nonzero recorded reference taps $r_0,r_1$ at ticks 0 and 1 transform the same way. Put
$$
d=\frac{r_1/r_0}{|r_1/r_0|},\qquad q_j=\frac{z_j}{r_0 d^j}.
$$
The new $d$ is $e^{i\omega h}d$; hence the tick, magnitude ratio $|r_1/r_0|$ and all $q_j$ are invariant (the tick is the relative integer $j$). Conversely map one origin to the other, choose the gain and phase at tick zero, then a frequency realizing the ratio of the two $d$'s. This maps any two such marked records with equal invariants to one another. Frequencies separated by $2\pi/h$ have the same action up to phase. A phase-only chart uses a unit phasor $r_0$ and $d=1$. The reference taps can be shared measured metadata; the assumptions below are about the law **in the chart**. An arbitrary noisy ratio does not leave Gaussian coordinates Gaussian. A realization with the exact law first draws the Gaussian coordinates including noise, then applies a common unknown action to those coordinates and unit reference taps. Treating two measured taps as a known ground-truth carrier without this assumption would be incorrect.

A chart read below costs one original surviving complex coordinate, not a matched-filter output across many samples. If the reference is stored with the raw record rather than supplied by the instrument, add at most two reads per question (one for phase only); giving it for free is valid for lower bounds. The clock origin must be registered. A noisy unmarked acquisition experiment and its failures are treated separately in G2–G4. In this chart arbitrary gain and phase, time-origin shifts and carrier ramps need no entropy budget. M2 treats actual fixed-clock resampling.

### Common archive convention

All logarithms are natural; $\mathcal{CN}(m,t)$ has density $(\pi t)^{-1}e^{-|z-m|^2/t}$ on the complex plane. MSE is per **complex** coordinate. With a public random tape independent of the data, the encoder sends a discrete $M$ with $\log|\mathcal M|\le nR+o(n)$ for every tape. There is no other source-dependent advice. Public randomness can equivalently be included in background $W=(M,\text{tape})$; private independent coins can be made public for lower bounds. Rate concerns the compressed index, not the size of the original physical recording.

A uniform question $J$ is drawn after encoding, independently of the source, all observations, the index and all tapes. Erasure direction when used is independently drawn as well. A tree may see all of $W$, the question, and at most $k$ original surviving samples along **every** path. No cross-question cache. Repeats give the same value and can be discarded. Distinct budgets can use different decisions but the same index. Let $D_0,D_k,D_{\mathrm{all}}$ denote optimal expected MSE (infima over decision rules). Conditional means minimize MSE since the residual is orthogonal to any function of the conditioning variables. We use the closed asymptotic region: take limits of risks along unbounded lengths with the stated rate and upper constraints up to $o(1)$, equivalently take the closure by diagonal subsequences. Bounded risks suffice since the zero decision costs one. Fix all other parameters **before** this limit. The results in strict interiors can use rate $\le R$ by leaving arbitrarily small margins. The convention matters at a finite-alphabet endpoint.

The same physical symmetry admits at least the following two inequivalent information structures.

### J. Symmetric joint archive: one-read Gaussian endpoint

Let $X^n,Y^n$ be independent standard proper Gaussian words in the chart, both available to the encoder; either can be lost with equal probability. The target is the missing **measured** sample in the chart. A physical realization is any independent proper Gaussian input plus independent proper Gaussian receiver noise in each word, normalized to total variance one. Fix $0<b<a\le1$ and $R=-\log(ab)$. Require $D_0\le a+\varepsilon,\ D_{\mathrm{all}}\le b+\varepsilon$.

**Theorem J.** Every joint code satisfies $D_0D_{\mathrm{all}}\ge e^{-R-o(1)}$. The endpoint $(D_0,D_1,D_{\mathrm{all}})=(a,b,b)$ is attainable in closure, even when $a+\sqrt{a(a-b)}>1$. Thus with a fixed positive gap $b+\tau<a$ and sufficiently small slack the least number of chart reads is one. No fixed-positive-depth versus vanishing-slack gap occurs. With a finite Cartesian front end on **both** words, the cost in simultaneous endpoint slack is $\Theta(\Delta^2)$ (Q3). The alphabet cost is not an additive $\log(1/\Delta)$ in $R$.

**Proof of necessity.** Nonnegativity of relative entropy follows from $-\log z\ge1-z$. Comparing a conditional law to a product proper Gaussian of variance $D$ centered at the estimate gives $h(V^n|B)\le n\log(\pi e D)$ for average MSE $D$ by integrating its log density. The chain rule follows by splitting a joint log density into marginal and conditional terms; hence conditioning reduces entropy by nonnegative mutual information. Now
$$
2n\log(\pi e)-nR-o(n)\le h(X^n,Y^n|W)
= h(X^n|W)+h(Y^n|W,X^n).
$$
Average this expansion with the reversed one, apply the preceding bounds and concavity of log. This proves the inequality and forces $D_0\ge e^{-R-o(1)}/(b+\varepsilon)$.

**Proof of achievability.** Write $c=\sqrt{a(a-b)}$. Form an auxiliary *matched* law
$$
X'=U+E,\qquad Y'=V+F,\qquad
(U,V)\sim\mathcal{CN}(0,(1-a)I_2),\qquad
(E,F)\sim\mathcal{CN}\left(0,\begin{pmatrix}a&c\\c&a\end{pmatrix}\right)
$$
with independent pairs; use zero centers if $a=1$. Its two sample marginals are standard, though the matched samples are not independent. Predict by the centers at zero reads and by $U+(c/a)(Y'-V)$ and $V+(c/a)(X'-U)$ at one read. Their risks are $a$ and $a-c^2/a=b$. The divergence of the auxiliary law from $P_X P_Y P_{UV}$ is $-\log(a^2-c^2)=R$: the centered Gaussian quadratic terms cancel in expectation. This law **does not** purport to synthesize the original unpermuted joint source.

Here are the covering details. Quantize the four auxiliary variables by finite partitions, temporarily using bounded representatives. Draw a table entry by a uniform permutation $\pi$ of the $Y$ word and independent iid center pairs with the auxiliary marginal. Match $X_i$ to $Y_{\pi(i)}$. Given typical empirical marginals of the two original quantized words, the probability of an empirical joint table close to the auxiliary table is at least $\exp[-n(R+o(1))]$ as tolerances shrink slowly. Indeed round counts $n p_{xyuv}$ down and distribute the $O(1)$ remaining counts to supported center pairs. Then change $o(n)$ row and column symbols to reach the two exact margins (first change $x$, then $y$ within the existing list of tuples). The product reference is positive on every retained tuple after deleting zero marginal cells. For fixed $x^n$, all strings of permuted $y$ of that type are equally likely. The desired count divided by the total and weighted for centers is
$$
\frac{\prod_x n_x!/\prod_{xyuv}n_{xyuv}!}{n!/\prod_y n_y!}
\prod_{uv} p_{uv}^{n_{uv}} .
$$
Bounding $\sum_{j\le m}\log j$ between the two adjacent integrals of the increasing logarithm gives $m\log m-m+O(\log(m+2))$. Thus the log probability per letter tends to minus the divergence of the target table from the product reference. This is at most $R$ in magnitude: splitting divergence into cell-label divergence and average within-cell divergence proves data processing. Typical marginals have probability tending to one by the variance bound for empirical counts. Independent table entries at rate $R+\eta$ miss with probability at most $\exp[-\exp(n\eta/2)]$ on those types for large $n$. Send the selected entry index, with one default zero-action entry for a miss. All positions of the permutation are thereby known; reverse questions use its inverse. No list of $n$ addresses travels for free.

For fixed partitions, bounded representative risks converge to the prescribed table risks. With expanding truncation and shrinking mesh the representatives converge in $L^2$ by finite second moments. The difference between actual and representative inputs in the selected matching has exactly the original average squared norm **regardless** of permutation. Triangle inequalities therefore transfer both linear predictors and the target back to actual samples, and misses cost $o(1)$ by Cauchy–Schwarz and finite fourth moments. Send $\eta\downarrow0$ and refine partitions diagonally. The converse forces the endpoint. This use of a selectable permutation is why a feasibility check on a single fixed-coordinate posterior covariance would give the wrong answer. $\square$

### W. Decoder-only side information: the continuous transition

Here $X_i$ are iid $\mathcal{CN}(0,1)$; only $X^n$ (or its specified ADC output) is known to the encoder. One surviving word has independent chip noises:
$$
C_{ip}=u_{ip}X_i+Z_{ip},\quad 1\le p\le P,\quad
\|u_i\|_2=1,\quad Z_{ip}\ \text{iid }\mathcal{CN}(0,s),\quad s>0 .
$$
The design $u_i$ is fixed and known. If a random design is supplied, condition on it and use the same deterministic bound $\mu$ for all lengths and almost every design. For $P=1$ take $u=1$. Unitary change of coordinates preserves the product Gaussian density by the norm and real volume Jacobian. Thus $Y_i=u_i^* C_i=X_i+Z_i$ with variance-$s$ noise is sufficient at full read; transverse noise is independent. The archive may **not** use this sufficient statistic at encoding. Set
$$
v_t=\frac{t}{1+t},\quad v=v_s,\quad R>0,\quad b=v e^{-R},\quad
F_{k,\Delta}(\varepsilon)=\inf D_k\ \text{subject to }D_{\mathrm{all}}\le b+\varepsilon,
\quad K^*=\min\{k\ge 0:F_{k,\Delta}(\varepsilon)\le b+\tau\}.
$$
Use $+\infty$ for empty sets and $\Delta=0$ for analog. The infimum is over the closed region just defined. $D_0\le1$ automatically and actually $D_0\to1$ near the frontier. Here and below $b$ is local to the experiment, not the binary constant.

**Theorem W (adaptive, no column limits).** Fix $R,s>0$ and $0<\tau_0<v-b$. For $0<\tau\le\tau_0$, $\varepsilon>0$ and $h_*=\min(\varepsilon,\tau)$ sufficiently small, flat chips $|u_{ip}|^2=1/P$ satisfy
$$
\boxed{\quad K^*_{G,W}(\varepsilon,\tau;0,P)
\asymp_{s,R,\tau_0} P\,h_*^{-2}\log(e/\tau).\quad}
$$
The upper bound also holds for arbitrary unit chips; the lower bound holds with $P$ replaced by $1/\mu$, $\mu\ge \sup_{n,i,p}|u_{ip}|^2$ a deterministic positive envelope (take equality for a fixed array). The constants for analog chips are independent of $P$. There is no code at finite depth with $D_k=b$ in closure. At fixed $P$ and $k\ge P$, $\lim_{\varepsilon\downarrow0}F_{k,0}=v$; for each $\varepsilon>0$, $\lim_{k\to\infty}F_{k,0}=b$. When $k=0$ the first limit is one. At and above $\tau=v-b$, $P$ reads without the index suffice. The displayed comparison is not uniform through that critical edge.

Proofs W1–W4 give both directions, Q1–Q4 give the ADC threshold, the inner clearance law and both sets of six iterated limits. For a fixed nonzero improvement this is an inverse **square**, not the binary inverse times log. The logarithm here is in the *local excess tolerance*. No decoder pays pilot or chip reads by counting compressed bits instead.

For orientation only, the full-read formulation is related to [Wyner–Ziv's side-information problem](https://www.mit.edu/~6.454/www_fall_2001/kusuma/wynerziv.pdf) and [Wyner's general-source extension](https://www.sciencedirect.com/science/article/pii/S0019995878900347). W1 is a noise-variance version of the [Gaussian information–estimation relation](https://arxiv.org/abs/cs/0412108). Those references are not used to supply a locality theorem. The proof here counts probes to the **uncompressed side word**, not probes to the compressed index.
