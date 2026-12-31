# UMT-3 · Continuous gauges, local Gaussian reads and two-source identification

**Research monograph · analysis, exact identities and finite experiments.** A rate, a symmetry group and a noise variance do not specify a read problem. The decisive choices are *who saw the survivor at encoding*, *what a probe returns*, *which variables define the target*, and *how many independent views reach the receiver*. Each positive result below fixes those choices. Explicit collisions show why several unrestricted versions cannot hold.

### Executive results

**Joint encoding versus side information.** Selectable permutation covering attains the symmetric joint Gaussian zero/full MSE frontier with **one** surviving-symbol read (J). The correlated pair also needs just one read if the encoder can store the innovation (J0). In contrast, let $X\sim\mathcal{CN}(0,1)$, $Y=X+\mathcal{CN}(0,s)$ with independent noise, and allow only the decoder to inspect $Y$. At $R>0$ nats the full-read endpoint is $b=v e^{-R}$ with $v=s/(1+s)$. At vanishing full slack every fixed positive depth in this one-chip experiment tends instead to $v$. More generally spread one side measurement across $P$ equal-energy raw chips with independent noises. For full excess $\varepsilon$ and local excess $\tau$,
$$
\boxed{\displaystyle K^*\asymp P\,\frac{\log(e/\tau)}{\min(\varepsilon,\tau)^2},
\qquad 0<\tau\le\tau_0<v-b .}
$$
This inverse **square** counts worst-case adaptive probes, not index bits. The lower bound transfers a rare estimation failure; the matching code separates local binning from a global rank repair. W5 gives the whole fixed-depth limit for nonflat chips too. At the opposite edge, with local target $v-\eta$, W6 determines all powers for $\eta=\varepsilon^\alpha$. W7 proves that even one read gives an improvement of order $\varepsilon\log(e/\varepsilon)$, sharp at every fixed positive depth. W8 improves growing-depth achievability. W9 matches the logarithms for ordered packet access using a dimension-dependent reverse Gaussian smoothing bound. Arbitrary overlapping adaptive trees are a different question.

**Two limit failures.** The genuine one-chip locality gap is $v-b$. The separate infinity in three orders of limits denotes infeasibility of a fixed ADC against an analog benchmark. For a square mesh on both inputs the leading W cost is $\Delta^2[1-e^{-R}+e^{-R}/(1+s)^2]/6$ at fixed chip design. Q1–Q3 distinguish the six limits, the finite full endpoint criterion and the separate joint-archive coefficient. At fixed chip design Q4 subtracts the **actual** finite-ADC loss from both tolerances. The inverse-square law in the remaining clearance holds even below every power of the mesh. With this re-centering all six limits are finite: three give $b$ and three $v$.

**Gauges and scoring.** Phase is already central in the represented time-frequency group. A finite label grid cannot resolve the motion within continuous orbits exactly. G2s charges for actual serial pilots. G5 uses no pilot port: under a registered pulse design a vanishing-rate share of the index can point to informative positions. With one chip per row and absolute loss the fixed-depth threshold moves from one to two or three probes. O1–O2 prove the W order even if scoring removes a common phase or carrier ramp *after* evaluating the local word. Unresolvable aliases can still make a different target impossible; a near-alias has an inverse-squared contrast cost. O3 proves equivalence of the entire registered and globally aligned regions after recoding in known-channel W. Conversely, G6 shows that if *all* positive gains are admitted with fixed post-gain noise, the minimax endpoint is simply $e^{-R}$ and uses zero reads. No universal tax per gauge dimension follows.

**Intersymbol mixing.** G7 gives the exact vanishing-slack, fixed-depth risk for known unitary mixing from the average energy captured in the strongest entries of each column. G8 constructs a continuous waveform with identical integer samples under distinct spectral aliases. In the allowed-delay experiment, the limiting fraction of symbols mixed in packets longer than $L$ scales as $L^{-\alpha}$. One carrier, one delay, one gain and one phase suffice to give the sharp order
$$
\min(\varepsilon,\tau)^{-2}\log(e/\tau)+\tau^{-1/\alpha}.
$$
At equal small tolerances the exponent changes at $\alpha=1/2$ despite an unchanged full-read endpoint. This example uses a designed guard, not an ideal band limit. Q5 proves that even an arbitrary growing unitary does not change the leading full-read ADC coefficient when the ADC is on the raw axes. G9 preserves the aperture law at a strict relative mesh margin using ordinary short pairs as internal references, despite the dependence of the rounded inverse outputs. For unmarked ideal Nyquist pulses with $U=1$ across periodic, zero-exterior and independent-exterior conventions, G10 preserves the full endpoint, the leading ADC expansion and $K^*\asymp m_*$ via two-resolution demodulation and a $3m$-halo local inverse without restoration noise. For an unknown sublinear delay range $U_n=o(n)$, G11–G12 establish the matching two-sided order $m_*+\mathcal A_n$, separating $D\ll\log n$, $D\asymp\log n$ (with $\log\log\log n$ in analog) and $D\gg\log n$ alongside the ADC denominator $B_\Delta=1+\log(1+\log(1/\Delta))$ via Laguerre density-ratio coupling and cross-zero ADC flag synthesis.

**Streaming.** S1–S5 give eight causal complex layers, contraction, clock/grid and prehistory errors, and a transported BF16 residual. S6 adds a reference-free triplet front end with exact sample-clock carrier cancellation and a completeness result off the zero set. S7 gives an online complete invariant even with arbitrary silent gaps, using the entire emitted sequence. S8 replaces a worst-case amplitude floor by Gaussian mean-square bounds and computes the rank-one fade logarithm. S9 specifies integer arithmetic from finite binary64 samples to a compensated BF16 store, including coefficient evaluation. Through $10^7$ ticks the row error is below 0.00509 or 0.00527 in its two storage formats; an uncompensated example exceeds 0.275. Exact pure-text noninterference requires a bypass. A $10^7$-tick synthetic replay is not a measurement on a pretrained host.

**Hardware and simultaneous emitters.** H1–H3 cancel frequency-dependent image mixing in clean CAF loops and fourth-order ratios. I1–I2 give a necessary and sufficient two-view moment criterion, including rank-one links; I3–I5 give local Newton inversion, an all-cycle flat-steering alternative, and a sparse growing-band FFT separator. I6 gives a second linear criterion: connectivity and a real nullity at most two. I6e verifies positive spectral thresholds for recorded dyadic matrices with integer arithmetic. I7 gives a sharp angular registration condition. H4 gives complete signatures of the identified moment lists modulo invertible view changes. H5 gives a two-scale single-trajectory estimator and I8 lifts the graph criterion to finitely many spectral nodes of continuous cyclostationary processes. A single arbitrary complex superposition cannot generally be separated, even at population level. A noisy finite record cannot certify exact non-identifiability in general.

**Testing unknown populations.** I9 removes the compatibility promise on exact unpowered selected lists: the linear-work test constructs an explanation, two inequivalent ones, or detects a mismatch. I10 tests an acquisition design before any coefficients are known. In H6 two *real* sources on one complex port through common IQ and a scalar filter satisfy an extra common-diagonal condition. Even an off-diagonal CAF tree may then be enough. I11 decides this case; I12–I13 show why identifiability need not imply a differentiable inverse, and supply such a local inverse where regular. A double root forces square-root error, and unbounded solutions may escape even at a regular center.

**What hardware invariance costs.** A single fixed nonzero image plus arbitrary smooth postfilters generates the entire independent invertible two-view group on non-mirror nodes or bands (H7). A universal invariant on one unrestricted raw pair per node can consequently see only which pairs vanish. Repeated aligned panels, restrictions on steering and known matched input/output pairs are different experiments. H8 compares arbitrary moment lists modulo hardware without separating sources when auxiliary signal powers are known.

**How much gain is hidden in a near-fit?** In the unrestricted two-view model, an incompatible moment list may lie arbitrarily close to a compatible one. I14 decides whether *some* positive rejection radius exists. For lists on the closure I15 computes the best possible worst linear demixing gain for fits at distance at most $\delta$. It is of order $\delta^{-\nu}$ at the given list, where $\nu$ is a nonnegative integer or half-integer. Every such value occurs, already on paths with one self fourth block. I16 recovers the exponent by removing layers of the measured graph, using every pair of surviving slots, even those with the same sign.

### How to use this book

| Question | Read | Check first |
|---|---|---|
| Which facts came from prior EM work? | M0 | Snapshot, units, non-dependencies |
| What counts as a read or a distortion? | G1, J, W, O1 | Encoder access, local tree, common orientation |
| Where does the log enter? | W1–W4, O2 | Local accuracy versus full slack |
| What if the target improvement shrinks? | W5–W9 | Chip mass, critical band versus fixed depth |
| Which step makes the ADC harmless? | Q1–Q5, G9 | Placement, clearance and chosen benchmark |
| Can phase or timing be eliminated? | G2–G12, O1–O3 | Guard, pilots, saturation, mixing aperture, recoding, delay range |
| What happens for unknown sublinear delay? | G10–G12 | Ideal Nyquist conventions, Laguerre coupling, window flags, $B_\Delta$ |
| What is independent of duration? | S1–S9 | History, precision, support, emitted outputs, error norm |
| What is removed with the device? | H1–H4 | Image legs, clean cycles, denominators, list support |
| Can two contributions be recovered? | I1–I7 | Views, power assumptions, global registration, error budget |
| What changes for a single trajectory? | H5, I8 | Period, window span, dependence, linear boundaries |
| Can incompatible lists be recognized? | I9–I10 | Selected blocks, exact data, positive margin |
| Can one complex port suffice? | H6, I11–I13 | Real directions, image and filter order, stability versus identifiability |
| What must device invariance lose? | H7–H8 | Domain closure, paired panels, clean powers |
| Can a near-fit be forced at bounded gain? | I14–I16 | Closure, all surviving slots, unobserved powers, error radius |
| What was tested? | M5, M4 ledgers | Exact checks, numerical stress, exclusions |

The chapters supply proofs; the programs check selected finite consequences and counterexamples. Symbols are local to each experiment. A star on a matrix denotes conjugate transpose; norms are Euclidean for vectors and induced spectral for matrices unless otherwise indicated. Proper Gaussian laws are circular about their means. Every claimed complexity specifies its input size. No novelty priority, deployment result or formal proof status is inferred from a passing script.

<!-- source: stages/M0_baseline.md -->

## M0. Baseline, units and evidence boundary

### Snapshot, not a moving checkout

The working EM-FloatFormer checkout pointed to `29905aab834f52d7680eabde162506a642a15b67`. Its `research/u1_shared_evidence` files were present; the two other named research directories were **absent from that checkout**. No checkout, pull, build, import of upstream code, or edit was needed. In the **same local object database** the requested trees at the toolkit commit `9e48fc2b7c95837bbd35fd7396503068f3213fe2` and the discovery commit `3b43e7d46a92cad49659cb1dd7f275ad02b5db10` have empty path-restricted diffs against the pinned [EM snapshot](https://github.com/20171806011/EM-FloatFormer/tree/333b60a777cb24769235c75572b503e2bae8fa7c/research). The five working U1 texts agree with this snapshot after LF normalization. This is not a claim about a live remote tip.

`stages/M0_sources.json` lists the exact UTF-8/LF SHA-256 and line count of every inventoried item, including all four Python engines, package exports, Lean files and axiom manifest. The optional `python -B -X utf8 repro/snapshot_baseline.py --check` compares against those **read-only** sources; the portable tests do not need those directories. In R304-L2 only the acceptance matrix is used for status and the frozen opening definitions for notation. No unfinished argument, training checkpoint, Phase 2 tail, Theory B tail, UMT-1 or UMT-2 lemma is an input to a proof below.

### What was actually inherited

* **U1 README, MODEL_A (A1–A5), MODEL_B §§1–3.** Proper $\mathcal{CN}(0,1)$ has real variances $1/2$. A pilot has mean $\sqrt{\gamma_0}e^{i\Theta}$; payload $j$ has mean $\sqrt{\gamma_j}e^{i(\Theta+\tau_j\Omega+\Phi_j)}$. A has independent uniform local angles, cosine score, and posterior phasor $h_{\gamma_0}(R_0)h_{\gamma_j}(R_j)e^{i(\beta_j-\beta_0)}\chi(\tau_j)$ with $h_g(r)=I_1(2\sqrt g\,r)/I_0(2\sqrt g\,r)$. B has independent fair signs, BER gain $\delta_j/2$ times sign correlation; its zero-CFO likelihood weights are $I_0(2|t_0+\sum s_jt_j|)$, $t_j=\sqrt{\gamma_j}Z_j$. Soft posterior scores, not votes on hard decisions, enter a finite table. One common pilot is not an independent pilot per row.
* **CFO.md.** A uniform CFO on $[-\omega,\omega]$ gives $\chi(t)=\sin(\omega t)/(\omega t)$, extended by one. Relative to $t_1$, A uses the integer span of pilot differences. B adds $2(\tau_i-t_1)$ for energized payloads. Blindness requires the *whole* translated lattice to lie in the nonzero sinc zeros. With spacing $d$ the CFO alias period is $2\pi/d$; for a fiber of $h$ equiprobable branches the oracle cosine factor is $|\sum_{r<h}e^{irz}|/h$. A visible target, a uniquely unwrapped trajectory and a well-conditioned estimate are three different statements.
* **RATE_DISTORTION.md.** At zero offset and equal query weights the linear cache budget is in nats per question. The posterior-source dual uses $R=\lambda L'(\lambda)-L(\lambda)$, $L_A=E\log I_0(\lambda S_\gamma)$ or $L_B=E\log\cosh(\lambda D_\gamma)$, with $S_\gamma=h_\gamma(|Z|)$ and $D_\gamma$ a soft binary posterior on the recovered axis. The corresponding external multipliers are $E S_{\gamma_0}$ and $(\delta/2)\operatorname{erf}\sqrt{\gamma_0}$. These **cache-only** utilities are not Gaussian sample MSE or local side-read complexity. A constant-modulus input plus Gaussian noise is not a jointly Gaussian pair.
* **Universal mathematical toolkit.** `QuadraticFlux.lean` and `quadratic_flux.py` use right products $P_{t+1}=P_tA_t$, dissipation $M-A_t M A_t^\top$, and $S_{t+1}=S_t A_t+B_t$; the full transport sum equals $M-P_K M P_K^\top$. Window contraction requires a *uniform* positive floor. `QuotientHarmonicSieve.lean` includes code-tree attainment, surrogate regret, a Gibbs converse and coset identities; `harmonic_sieve.py` also treats $M_i$-fold private symmetries. A floating rationalization failure is not proof that a subgroup is dense (one irrational generator still gives a discrete group). `IncidenceCulling.lean` needs nonnegative local budgets $\mu_k^3\le A^2 h_k^2\nu_k$ and sums bounded by $H,V$ to infer $(\sum\mu_k)^3\le A^2H^2V$; `incidence_converse.py` supplies related scalar kernels and strip probes. No disjointness of adaptive reads is assumed here. `ArchitectureGate.lean` and `architecture_gate.py` separate a collision on observation fibers from network capacity. The toolkit's 24 reported Lean roots are **not** a formalization of this monograph.
* **Uncut IQ README and THEORY §§1–4.** For a unit-modulus preamble of length $L$ the normalized true-slot response is $D_L(\omega)=L^{-1}\sum_{\ell<L} e^{i\ell\omega}$; nontrivial $L$th roots cancel. For $B$ disjoint equal segments, $2S_B$ at the true slot has noncentral chi-square parameters $(2B,2\gamma L|D_{L/B}|^2)$. The coarse/fine tests share data: the miss split uses an intersection, not independence. A true-slot null does **not** remove every off-slot statistic. At even $L$ the two Nyquist endpoints are one DFT cell. The partition surrogate $c-c'/B^2-c''\sqrt B$ is not globally concave (its second derivative eventually becomes positive). A Fisher lower bound is not an estimator guarantee. No speedup, real-capture claim, or uniform detector converse is imported.
* **Actual Stage 24 definitions.** `stage24_em_native_gdn/operators/hermitian_resonant_gdn.py`, lines 215–288: envelope-conditioned keys, queries, negative softplus log decay and sigmoid write; counter-rotate the paired complex values on a span clock, run the delta kernel, rotate back; compare $\overline z_t\cdot R(\omega_h)y_{t-1,h}/\sqrt{C_v}$. `hermitian_l24_bridge.py`, lines 46–153,175: active split at 20% of peak power, early/late periodogram power sum, 256-bin coarse maximum, parabolic refinement and **13** fine offsets in executable code, then a common derotation and normalized cross-gap Hermitian product. Hard selections, span statistics and absolute floors are not globally smooth, causal, exactly homogeneous primitives. Stage 26's README describes retaining that coherent core. The Dot 94 synthesis §§A–C is context for a continuous hold, ambiguities and device confounds, not a proof for eight implemented host layers. M2 constructs a different, explicitly causal family. Text acceptance means `byte_equal=True` **and** `max_abs_diff=0.0`, not the Boolean `byte_equal=0.0`.
* **R304-L2.** The binary experiment has two independent fair words, an index of at most $2^n$ values, uniform erasure direction and row, maximum adaptive path depth and the *same* index at budgets $0,k,n$. With $h(d)=\log(2)/2,\ a=b+d,\ h(a)+h(b)=\log 2$, slack is $\max(D_0-a,D_n-b)$. The acceptance matrix T1.1d reports order $\varepsilon^{-1}\log(1/\varepsilon)$ below a fixed gap from $\delta_*=b(1-2a)$; T1.2b, T2.1b/T2.2c and T3.2b explicitly retain gaps. Here neither a binary sharp coefficient nor a new closure of those rows is asserted.

The results below start from stated statistical experiments and elementary identities. In particular they do not treat the word “gauge” as specifying who can see a waveform, how a clock is registered, which random variable is charged for storage, or what counts as a read.

<!-- source: stages/M1_experiments.md -->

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

<!-- source: stages/M1_converse.md -->

### W1. Entropy, degradation and the zero-read endpoint

Write $Y_t=X^n+\sqrt t\,Z^n$ with standard proper noise; $d(t)$ is optimal full MSE given $W,Y_t$, and $L(t)=I(W;Y_t)$. All statements allow a tape, with expectations over it. Completing the square gives $X_i|Y_{t,i}\sim\mathcal{CN}(Y_{t,i}/(1+t),v_t)$. Conditional independence $W-X^n-Y_t$ gives
$$
h(X^n|W,Y_s)\ \ge\ n\log(\pi e v)-nR+L(s)-o(n).
$$
Consequently $d(s)\ge b\exp(L(s)/n-o(1))$. More precisely, for any vector $f$ of row estimates from $W,C$ of mean risk $D$, realized by running the row trees separately, one has
$$
E\,{\mathrm{KL}}\big(P_{X^n|W,C}\ \|\ \mathcal{CN}(f,bI)\big)
\le n(D-b)/b-L(s)+o(n). \tag{1}
$$
Indeed the cross-entropy is $n\log(\pi b)+nD/b$ and the transverse noises supply no information. This also applies to estimates using a quantized record by giving the observer the analog record. Thus if both budgets are met then $L(s)/n\le h_*/b+o(1)$. Also, comparing $P_{Y_s|W}$ with its unconditional Gaussian and splitting the log density at the Gaussian with the same covariance but translated to the conditional mean yields
$$
L(s)\ge E\|E[Y_s|W]\|^2/(1+s)=n(1-D_0)/(1+s).
$$

For $t_1>t_0>0$,
$$
L(t_0)-L(t_1)=n\int_{t_0}^{t_1}\frac{v_t-d(t)}{t^2}\,dt. \tag{2}
$$
**Proof.** In $2n$ real coordinates the variance-$t$ kernel solves $\partial_t p=\tfrac14\nabla^2 p$ by differentiation, where $\nabla^2$ denotes the Laplacian. Each conditional convolution density $p_w$ satisfies the same equation. Integration by parts in its entropy gives $\frac14\int p_w|\nabla\log p_w|^2$. For a fixed tape and a positive-probability cell, the conditional input is dominated by the Gaussian prior divided by that cell probability. On compact positive time intervals the convolution and its first two spatial and first time derivatives have Gaussian upper tails times polynomials by completing the square. Positive conditional mass on some bounded ball gives $-\log p_w(y)\le C_w(1+|y|^2)$ there and globally (with enlarged $C_w$); the density is bounded above as well. These estimates justify the time differentiation and the vanishing boundary term on expanding balls. The score obtained by differentiating the convolution is $-2(y-E[X^n|w,y])/t$; it is square integrable against $p_w$ by conditional Jensen. The unconditional score is its conditional average given $y$. Subtraction of the entropy derivatives for $Y_t$ and for $Y_t|W$ therefore gives minus one quarter the expected squared score difference. Orthogonal projection gives (2). First do this for a fixed tape (a finite sum); then integrate the nonnegative difference form (2) over tapes. $\square$

In particular, for any fixed $\zeta>0$, for sufficiently small $h_*$ and large $n$ there is some $t=s+\delta$ with $0<\delta\le C_\zeta h_*$ and $d(t)\ge v_t-\zeta\ge v-\zeta$. Otherwise (2), with $t\le2s$ and $C_\zeta>8s^2/(b\zeta)$, contradicts $L(s)/n\le h_*/b+o(1)$. If the cap is zero use an arbitrarily small positive upper cap first. We shall increase noise in **only the matched direction** in each chip group: replace its covariance by $sI+\delta u_i u_i^*$. This realizes precisely the degraded experiment above with unchanged transverse channels.

### W2. Adaptive chip lemma

**Claim.** Conditional on a background with the same law in two experiments, suppose the groups are independent proper Gaussian, with common known means (possibly functions of that background) and within-group covariances $wI$ versus $wI+\delta u_i u_i^*$ respectively, $0\le\delta\le w$, $w>0$. Include the background in the transcript even if the algorithm sees only part of it. For any adaptive depth-$k$ observer,
$$
{\mathrm{KL}}(\mathcal L_{\mathrm{increased}}\|\mathcal L_{\mathrm{base}})
\ \le\ 9(\delta/w)^2\mu k . \tag{3}
$$
This is a statement about the observed transcript and background, not the entire array. The means must stay the same **conditional on that background**.

**Proof.** Remove means and divide by $\sqrt w$ in the calculation. Write $a=\delta/w$. In one group let $r=\sum_{\text{seen}} |u_p|^2$ and $S=\sum_{\text{seen}}\overline u_p z_p$. Under the increased law represent $z_p=\xi_p+\sqrt a\,u_p G$ for independent standard proper Gaussians. Completing the square for $G$ gives the predictive mean $a u_p S/(1+a r)$ and variance $1+a|u_p|^2/(1+a r)$ for a fresh $p$. Selection imposes no further constraint given the observed history and coins; this follows also by factoring the likelihood of a path. The divergence to standard proper noise is $|m|^2+x-\log(1+x)$ for mean $m$ and variance $1+x$, hence at most
$$
a^2\big(|u_p|^2 |H|^2+|u_p|^4/2\big),\qquad H=S/(1+a r).
$$
Under the increased law $H$ is a complex martingale across the **entire** adaptive history: at this read its increment is $\overline u_p$ times the innovation divided by $1+a(r+|u_p|^2)$. Its conditional squared increment is at most $2|u_p|^2$. It stays fixed while other groups are queried. Stop at the budget, padding idle steps. For completeness $E\max |H|^2\le4E|H_{\mathrm{end}}|^2$: stopping at the first crossing of $z$ gives $z\,P(\max|H|\ge z)\le E[|H_{\mathrm{end}}|1_{\{\max|H|\ge z\}}]$ by conditional Jensen and finite-time iteration. Integrating in $2\,dz$ and applying Cauchy–Schwarz proves the bound. Orthogonality of increments gives $E|H_{\mathrm{end}}|^2\le2E r_{\mathrm{end}}$. Thus the expected sum of the first terms over each group without $a^2$ is at most $8E r_{\mathrm{end}}$, since total squared chip weight per group is at most one. The second terms sum to at most $\sum_i r_{i,\mathrm{end}}/2$. Finally $\sum_i r_{i,\mathrm{end}}\le\mu k$. The log density ratio of a transcript is the sum of predictive log ratios (query choices have identical conditional rules); averaging proves (3). $\square$

### W3. Matching lower bound, including the small-tolerance logarithm

First let $g_0=v-b-\tau_0>0$ and choose $\zeta=g_0/8$. At the worse noise in W1 no decision can have risk less than $v-\zeta$. A row estimator with risk $\le b+\tau+o(1)$ at $s$ would transfer to a strictly better decision there if (3) were too small. To see this quantitatively, clip the estimator to the complex disk of radius $L$. Projection to a disk is 1-Lipschitz (the projection residual has nonpositive inner product with any direction into the disk, and adding the two such inequalities gives nonexpansion). Hence clipping increases root MSE by at most $(E(|X_J|-L)_+^2)^{1/2}$. Choose a fixed large $L$ so the MSE increase at $s$ is $<g_0/8$. Truncating the clipped decision's loss on $|X_J|>H$ costs at most $E[(|X_J|+L)^2 1_{\{|X_J|>H\}}]$, below $g_0/8$ for fixed large $H$ under either law. For a loss in $[0,(H+L)^2]$ the difference of expectations is at most $(H+L)^2$ times total variation (integrate level sets). KL is at least twice squared total variation: reduce to an event by data processing, then differentiate binary KL twice in its first argument to get $1/[p(1-p)]\ge4$, and take the supremum. Use (3) with background $X^n,W,J$, $w=s$. Thus $\mu k h_*^2\ge c>0$ is necessary, uniformly up to $\tau_0$.

For small $\tau$ that argument loses a logarithm. A sharper comparison must transfer a **rare failure**, not the average risk of a decoder. The device is an enhanced common observation.

Let $r=s/2$, take $C^r_{ip}=u_{ip}X_i+Z^r_{ip}$ with noise variance $r$, and generate $C^s=C^r+$ independent variance-$(s-r)$ noise. Write $Y^r,Y^s$ for matched projections, $a=1-r/s$, and
$$
B=\frac{b}{ab+r},\quad A=1-Ba=\frac{r}{ab+r},\qquad
g=E[X^n|W,C^r].
$$
At the base law, conditional on $X^n,C^s$, $Y^r-(r/s)Y^s=aX^n+\xi$ with variance $ra$ per independent coordinate. This follows by subtracting the regression of the $r$ noise on its sum with the extra noise; the Gaussian residual is independent. The transverse part of $C^r$ adds no conditional information about $X^n$. Feed this same conditional kernel to the reference Gaussian in (1) centered at the vector $f(W,C^s)$ of local estimates. Its posterior is a product Gaussian with variance $bA$ and mean $Af+B(Y^r-(r/s)Y^s)$. The actual enhanced posterior mean is $g$ by $X^n,W\to C^r\to C^s$ (conditional independence given $C^r$). KL splits into marginal and conditional KL by the log chain rule, and KL to a Gaussian is at least squared mean mismatch divided by its variance, by translating that Gaussian to the true mean. Therefore (1) yields
$$
E\left|g_J-A f_J-B\big(Y^r_J-(r/s)Y^s_J\big)\right|^2
\le A\tau+o(1). \tag{4}
$$
The argument does not condition on success of any queried path.

Keep the enhanced background fixed in law and increase the **added** covariance in direction $u_i$ by $\delta$ from W1. Call the resulting record $C^t$. The observable comparison variable
$$
T_t=A^{-1}\{g_J-B(Y^r_J-(r/s)Y^t_J)\}
$$
for this proof needs just the background $(C^r,W,J)$ and all $P$ chips of row $J$ in addition to the tree. For the KL calculation we may include $X^n$ as well. The algorithm need not have this extra information. Applying W2 to the extra noise costs at most
$$
9(\delta/(s-r))^2(\mu k+1), \tag{5}
$$
since the appended chips add squared weight at most one, as the proof of (3) shows. At $s$, $P(|T_s-f_J|>\ell)\le(\tau/A+o(1))/\ell^2$ for any fixed $\ell>0$.

At $t$ the same failure event, using the same formula for $T$ and decoder on the new observation, has probability at least a constant $p_0>0$ for fixed sufficiently small $\ell,\tau,h_*$. Indeed couple $C^t=C^s+\sqrt\delta\,u_i G_i$ per group. Then
$$
\|X_J-T_t\|_{L^2}\le\sqrt{b+\tau+o(1)}
+\sqrt{\tau/A+o(1)}+\frac{Br}{As}\sqrt\delta .
$$
Let $p$ be the failure probability at $t$. With $\Pi_L$ disk projection, the $L^2$ distance of $\Pi_L f_J$ to $X_J$ is at most the last display plus $\|(|X_J|-L)_+\|_2+\ell+2L\sqrt p$, by comparing first with $\Pi_L T_t$. The decision $\Pi_L f_J$ uses only the original tree. Its root risk is at least $\sqrt{v-\zeta}$. Choose $L$ large, then $\ell$ small, then $\tau,h_*$ small relative to $\sqrt{v-\zeta}-\sqrt b>0$; this forces $p\ge p_0$.

Binary KL of the failure indicator is at least $p_0\log(1/q)-\log2$ for base probability $q<1$ (binary entropy is at most $\log2$). Thus (5) is at least $p_0\log(1/\tau)-O(1)$ after the length limit. Absorbing constants for small $\tau$, and using the previous constant-gap estimate otherwise, proves
$$
k\ \ge\ c\,\mu^{-1} h_*^{-2}\log(e/\tau).
$$
All transfers are between laws of a **single** question and its adaptive transcript, not the union of $n$ row trees. For the infimum in closure take approximating sequences, or first enlarge both tolerances infinitesimally. Setting $\tau\downarrow0$ excludes equality at finite depth. For fixed $k$ no positive improvement below $v$ survives $\varepsilon\downarrow0$ by applying the constant-gap bound to every fixed gap. Reading all $P$ chips of the requested row gives $v$ even if the index is ignored. Existence of admissible archives follows next. $\square$

<!-- source: stages/M1_construction.md -->

### W4. A local spherical code with a global repair index

The distinction between two rates is essential. Demanding that a short inner decoder itself have error $O(\varepsilon)$ would insert a spurious $\log(1/\varepsilon)$ at fixed $\tau$. The full reader can instead repair the undecoded inner indices with a **single additional part of the same archive**.

**Coding lemma.** Suppose $(X,A,B)$ are iid across coordinates. $A$ is available at encoding, $B$ at decoding; $X$ is the target. Regard vectors as real $2m$-vectors with inner product $\operatorname{Re} z^*w$ and use real linear prediction. Use moments
$$
x=E|X|^2,\quad a=E|A|^2,\quad d=E|B|^2,\quad
e=E\langle X,A\rangle,\quad f=E\langle X,B\rangle,\quad c=E\langle A,B\rangle.
$$
Assume a uniform bound on $E\exp(\eta(|X|^2+|A|^2+|B|^2))$ for some $\eta>0$, and parameters in a compact neighborhood of $A=X,B=Y_s$ where $a,d>0$ and $\rho=c/\sqrt{ad}\in(0,1)$. For target inner rate $R'$ in a compact positive interval define
$$
D_{\mathrm{lin}}(R')= x-f^2/d-
(1-e^{-R'})\,\frac{(e-fc/d)^2}{a-c^2/d}. \tag{6}
$$
For sufficiently large $m$, $0<z<z_0$, there is a sequence (lengths multiples of $m$) of archives of rate at most $R'+z+C/\sqrt m+o(1)$ with
$$
D_{\mathrm{all}}\le D_{\mathrm{lin}}(R')+C/\sqrt m+o(1),\qquad
D_m\le D_{\mathrm{lin}}(R')+C/\sqrt m+C\exp(-c_0 m z^2)+o(1). \tag{7}
$$
Here $D_m$ counts $m$ side **symbols** $B$, not the cost to acquire one. Constants can be uniform in the indicated neighborhood. No claim of fast codebook search is made.

**Proof.** Choose $l\in(0,1)$ so that
$$
I=-\log(1-l^2),\quad J_0=-\log(1-l^2\rho^2),\qquad I-J_0=R'.
$$
Equivalently $l^2=(1-e^{-R'})/(1-\rho^2e^{-R'})$; both $l,l\rho$ stay in compact subintervals of $(0,1)$. Independently per block draw $L=\lceil e^{mI}\rceil$ independent uniform vectors $U$ on the real sphere of radius $\sqrt m$ in $\mathbb C^m$. Choose the index maximizing the real cosine with $A^m$. Zero vectors use a fixed direction; ties use the first index. The selected $U$ has norm $\sqrt m$. If recovered, use the predictor
$$
\widehat X = (f/d)B + \lambda (U-\theta B),\quad
\theta=\frac{lc}{\sqrt a\,d},\qquad
\lambda=\frac{l(e-fc/d)}{\sqrt a(1-l^2\rho^2)} .
$$
This is the least-squares projection for limiting inner products $m^{-1}\langle A,U\rangle=l\sqrt a,\ m^{-1}\langle B,U\rangle=lc/\sqrt a,\ m^{-1}\langle X,U\rangle=le/\sqrt a$. Subtract the projection onto $B$ and minimize the remaining scalar quadratic: the decrease is $l^2(e-fc/d)^2/[a(1-l^2\rho^2)]$, giving (6).

Here are details of the finite-$m$ bounds used for the selected vector and for decoding. Throughout this proof an exponential tail bound means $C\exp(-c_1 m y^2)$ for $0<y<y_0$ with fixed positive constants, allowed to change between uses.

1. Any empirical inner product or squared norm of $X,A,B$, divided by $m$, has that tail about its expectation. Each summand is bounded in modulus by the sum of squared norms. For a centered such scalar $V$, the inequality $e^t\le1+t+t^2 e^{|t|}/2$ gives $E e^{uV}\le e^{C u^2}$ uniformly for small $|u|$. Apply Markov to both signs with $|u|$ a sufficiently small constant times $y$. Denominators involving norms thus stay away from zero outside an exponentially small event.
2. For a fixed unit direction, the cosine of a uniform sphere vector has density proportional to $(1-t^2)^{(2m-3)/2}$ on $(-1,1)$. This follows by parametrizing by $(t,\sqrt{1-t^2}\,\xi)$ with $\xi$ on the unit $(2m-2)$-sphere: the tangent radius factor is $(1-t^2)^{(2m-2)/2}$ and the meridian speed is $(1-t^2)^{-1/2}$. The normalizer is between a constant and $C\sqrt m$ by integration over $|t|\le1/\sqrt m$ and the full interval. For $t$ in a compact subinterval of $(0,1)$ the cap probability $p_m(t)$ therefore has $\log p_m(t)=m\log(1-t^2)+O(\log m)$ uniformly: integrate over the full cap for the upper bound and its first $1/m$ for the lower. The maximum of $L$ cosines deviates from $l$ with the stated tail, using $L p_m(l+y)$ and $\exp[-L p_m(l-y)]$. Indeed $-\log(1-t^2)$ has derivative bounded below there, so for $my\ge C'\log m$ the polynomial factors are absorbed; otherwise $my^2$ is bounded and a larger prefactor suffices.
3. Conditional on the data and on the selected cosine, the perpendicular direction is uniform in the orthogonal sphere, since selection used only the cosines. Its projection onto a unit vector has the same type of tail down to $y=0$: bound its density by $C\sqrt m\exp(-c_2 mt^2)$ and integrate. Decomposing $U$ along and perpendicular to $A$ proves the three inner product claims with these tails. Large-norm exceptional events have exponentially small effect on expectations by Cauchy–Schwarz and the fourth-moment bound. Integrating the tails gives $O(1/\sqrt m)$ errors for expected inner products and hence for recovered risk. In particular the selected cosine with $B$ is within $y$ of $l\rho$ except with the same tail.
4. Rank **all** the candidate indices by decreasing real cosine with $B$ (deterministic tie rule). Let $D$ be the rank of the chosen one. For $0<y<y_0$,
$$
P\{\log D>m(R'+y)\}\le C e^{-c_3 m y^2}. \tag{8}
$$
Except on the tail event in step 3 the selected cosine exceeds $l\rho-\kappa y$, where $\kappa>0$ is small enough that the cap exponent decreases by at most $y/3$. The expected number of codewords above this threshold is $L p_m(l\rho-\kappa y)$ since the **unselected codebook** is independent of $B$; no independence conditional on winning is assumed. Markov's inequality and step 2 give (8), absorbing the same polynomial factors. Also $\log D\le\log L=O(m)$, so $E(\log D-mR')_+\le C\sqrt m$ by integration and the bound at $y_0/2$.

Assign independent uniform labels from $Q=\lceil e^{m(R'+z)}\rceil$ labels to the candidates. Store the chosen label. The local reader returns the first ranked index with that label. Its probability of using a wrong index is at most $P\{\log D>m(R'+z/2)\}+e^{-mz/2}$ by a union bound on earlier matches. A wrong codeword changes the root mean square prediction by at most $2|\lambda|$ on the block in normalized Euclidean norm. Cauchy–Schwarz and the uniform second moment bound give the last exponential in (7), with a possibly smaller exponent.

The encoder knows neither $B$ nor the within-label rank $D'$ of its chosen index. Nevertheless $E\log D'\le E\log(1+D/Q)\le\log 2+C\sqrt m$ by conditional Jensen on the labels. Over $q$ independent blocks, with probability tending to one $\sum\log D'_j\le q(C'\sqrt m+1)$ for a fixed sufficiently large $C'$: the summands are independent bounded for fixed $m$, so Chebyshev suffices. The number of candidate index tuples with that log-rank budget is at most
$$
e^{2q(C'\sqrt m+1)}\left(\sum_{j\ge1}j^{-2}\right)^q\le e^{2q(C'\sqrt m+1)}2^q
$$
by weighting rank tuples by their inverse squared product and comparing the tail to an integral. Use a further independent public random assignment of *whole index tuples* to that many labels times $e^q$, rounded up. Send just the actual tuple's label. The full reader lists using $B$ and the first labels and takes the unique match, with collision probability at most $e^{-q}$ conditional on list inclusion. Use a bounded codeword default otherwise. By the same norm estimate the loss increase tends to zero. The extra rate is $O(1/\sqrt m)$ including rounding. All tables are independent of the realized source; the hard message-cardinality bound holds for every table. This establishes (7). $\square$

**Application to W.** With $A=X,\ B=Y_s$, (6) is exactly $v e^{-R'}$. Choose $R'=R-2z$ with $z=c_4 h_*$ small enough that $v(e^{-R'}-e^{-R})<h_*/4$. Choose
$$
m=\left\lceil C_4 h_*^{-2}\log(e/\tau)\right\rceil
$$
with fixed $C_4$ large enough for the overhead to be $\le z$, the linear-risk remainder $<h_*/4$, and the local exponential $<\tau/4$. Acquire $B$ by reading all $P$ original chips in each of the $m$ rows. The full and local caps follow with room to spare. This proves the upper bound and, by arbitrarily small positive caps, existence of full-read archives approaching $b$. In particular taking $k\to\infty$ first at fixed $\varepsilon$ gives $b$, without moving the full budget when optimizing a row. $\square$

### W5. The entire fixed-depth limit

For fixed $P$ and the same known unit direction $u$ in each group let $w_k$ be the sum of the largest $\min(k,P)$ values of $|u_p|^2$, with $w_0=0$. Then
$$
\lim_{\varepsilon\downarrow0}F_{k,0}(\varepsilon)=\frac{s}{s+w_k}. 
$$
This is not a Gaussian approximation to an adaptive tree. For flat chips the curve is $s/(s+\min(k/P,1))$.

**Proof.** The upper bound ignores the index, uses the strongest chips and completes the Gaussian square. The case $w_k=0$ follows from W1. Otherwise increase the noise as in W1 using only the full cap $\varepsilon$. Give the decoder $H=(W,Y^t_{-J},J)$, enough to simulate all other groups with independent transverse noise. In the target row write the shared signal as $L=X_J+\sqrt\delta\,G$ with independent standard $G$, so the row is $uL+$ iid variance-$s$ noise. Multiplying a chip by $\overline u_p$ gives a Gaussian increment of mean $|u_p|^2 L$ and variance $s|u_p|^2$. Zero chips can be simulated independently. The sum of widths requested along any path is $\le w_k$. Give a still stronger observer the endpoint divided by its width,
$$
U=L+\sqrt{s/w_k}\,G_1 .
$$
It can simulate all adaptively chosen increments: split a remaining increment $V$ of width $w$ into one of width $z\le w$ and the remainder by taking $(z/w)V$ plus independent variance-$sz(1-z/w)$ Gaussian noise, then subtracting from $V$. Conditional on $L$ these two increments have the right means and variances and zero cross covariance, hence are independent. At every step condition on the exposed history only; the unused increment still has the required conditional law given $L$ and the remaining width. This proves the simulation, including decisions based on other rows.

Couple the scalar side as $U=Y^t_J+\sqrt\alpha G_2$, $\alpha=s(1/w_k-1)$, with $G_2$ independent of the whole matched observation and archive. The law of $(H,X_J,U)$ is unchanged. Regression conditional on $X_J,H$ gives
$$
E[Y^t_J|X_J,H,U]=(\alpha X_J+t U)/(t+\alpha).
$$
It follows that
$$
E[X_J-Y^t_J/(1+t)|H,U]=
\frac{t(1+t+\alpha)}{(t+\alpha)(1+t)}
\left(E[X_J|H,U]-\frac{U}{1+t+\alpha}\right).
$$
By conditional Jensen the left side has squared $L^2$ norm at most $v_t-d(t)\le\zeta$ since $U$ is a degradation of the whole side record given $H$. The multiplier is at least $s/(1+s)$. Therefore the best enhanced decision has risk at least $v_{t+\alpha}-\zeta(1+s)^2/s^2$ by projection. Transfer the **original** depth-$k$ decision between $s$ and $t$ by clipping as in W3 and (3); for fixed clipping levels the loss difference vanishes as $\varepsilon\to0$ since $\delta\le C_\zeta\varepsilon$. Send both truncation errors to zero, then $\zeta\downarrow0$. This gives $v_{s+\alpha}=s/(s+w_k)$. $\square$

<!-- source: stages/M1_edge.md -->

### W6. The approach to the critical edge: all power exponents

This supplement concerns the analog one-chip W experiment, not a uniform-in-aperture ADC claim. Let $0<\eta\le\eta_0<v-b$ be the **improvement over the no-index side estimate**. Put $\tau=v-b-\eta$ and $L_\eta=\log(e/\eta)$. There are positive constants depending on the fixed $s,R,\eta_0$ such that
$$
1\le K^*\le C\left(1+\frac{\eta^2}{\varepsilon^2}\right),\qquad
\eta\le C\varepsilon\left(L_\eta^2+\sqrt{K^*+1}\,L_\eta^{3/2}\right) . \tag{8a}
$$
These bounds hold for sufficiently small $\varepsilon>0$. In particular $\eta=\varepsilon^\alpha$, $\alpha>0$, gives the **exact logarithmic power**
$$
\lim_{\varepsilon\downarrow0}\frac{\log K^*}{\log(1/\varepsilon)}
=2(1-\alpha)_+ .
$$
For fixed positive improvement W already gives the exact order. We do **not** claim matching logarithmic factors throughout the shrinking critical band.

**Upper proof.** Pick a fixed $\eta_1\in(\eta_0,v-b)$. On a fraction $p=\eta/\eta_1$ of positions use W4 with local improvement $\eta_1$ and full slack $\min(c_1,\varepsilon/(2p))$ for a small fixed $c_1$. On the remaining positions use a full-read code with arbitrarily small slack and for local decisions just read the requested side symbol. Combining the two independent indices costs the weighted rate and maximum depth, with fractions implemented by lengths tending to the desired ratio. The risks have the required bounds. W1 excludes $k=0$ for small slack since $v<1$. This proves the upper statement.

**Lower proof.** Fix a length, a code, and a tree achieving the improvement up to a vanishing error. Append the requested side sample if absent, and pad to $m=k+1$ fresh variance-$s$ noise draws (independent dummy draws permitted). Include the question and all public coins. At the base noise level let
$$
h=E_s[X_J\mid\text{observable transcript}]-Y_{s,J}/(1+s),\qquad g=E_s|h|^2 .
$$
The conditioning includes $W$, not $X^n$. By projection $v-g$ is the resulting risk, so $g\ge\eta-o(1)$. Also $g\le v$ and $E_s|h|^4\le C$ by conditional Jensen. Use this same measurable function of the observations at other noise levels. Fix $g>0$, $A=\log(e/g)$, $\ell=(s/8)\min(1,\sqrt{A/m})$.

Condition on $X^n,W,J$ for a likelihood computation, not for the decoder. At each fresh index the innovation is independent of the past with variance $s$. Thus under the base law their total standardized energy $V$ has $E_s e^{uV}=(1-u)^{-m}$ for real $u<1$, by integrating the exponential density. At extra variance $x\ge0$ the dummies too use variance $s+x$. The conditional likelihood of this augmented transcript given the source and initial variables is the real specialization of
$$
\Lambda(z)=(1+z/s)^{-m}\exp\{z V/(s+z)\},\qquad
F(z)=E_s\!\left[\bar h\left(X_J-\frac{Y_{s,J}}{1+s+z}\right)\Lambda(z)\right].
$$
In this definition $Y_{s,J}$ is the realized coordinate argument, not re-drawn as $z$ changes. Initial data have the same law, and the conditional choice rules cancel, just as in W2. For $0\le x\le\ell$, $F(x)$ is therefore the corresponding correlation at $t=s+x$. In particular $F(0)=g$. Conditioning on the whole record, with the dummies independent, gives
$$
|F(x)|^2\le E_{s+x}|h|^2\,[v_{s+x}-d(s+x)]. \tag{8b}
$$

We need two elementary analytic estimates. First on $|z|\le2\ell$, $E_s|\Lambda(z)|^2=(1-|z|^2/s^2)^{-m}\le\exp(C A)$ by the displayed moment generating function. Cauchy–Schwarz and the fourth moments give $|F(z)|\le C e^{C A}$. It has a convergent power series there: on the larger disk of radius $s/3$ the absolute power expansions of the rational factors and exponential are bounded by constants depending on $m,s$ times $e^{V/2}$, integrable even with the input factors by Hölder using all fixed moments of conditional Gaussian averages. More explicitly use any exponent strictly between one and two on the exponential and the conjugate exponent on $|h|(|X_J|+|Y_{s,J}|)$. Extract each coefficient by integrating against the opposite Fourier harmonic on $|z|=2\ell$, which bounds its modulus by $C e^{C A}(2\ell)^{-j}$. Hence a Taylor polynomial $P$ of degree $d=\lceil C_1 A\rceil$ has $P(0)=g$ and uniform error $\le C e^{C A}2^{-d}$ on $[0,\ell]$.

Second, for $0<x\le\ell$ put $p=\max(2,\ell/x)$, $u=x/s$. Then $pu\le1/4$ and
$$
\log\|\Lambda(x)\|_p=-m\log(1+u)-(m/p)\log(1-pu/(1+u))
\le C m p u^2\le C A x/\ell .
$$
Here use $-\log(1-y)\le y+2y^2$ for $0\le y\le1/4$ and $\log(1+u)\ge u/(1+u)$ by integration. Hölder and interpolation give
$$
E_{s+x}|h|^2\le\|\Lambda(x)\|_p
\,g^{1-2/p}(E_s|h|^4)^{1/p}
\le C g \exp(C A x/\ell).
$$
Indeed the interpolation inequality follows by splitting powers between first and second moments of $|h|^2$ using Hölder, and $1/p\le x/\ell$. This estimate includes $x=0$ by continuity.

For completeness, a degree-$D$ polynomial $Q$ satisfies
$$
|Q(0)|^2\le (D+1)^2\ell^{-1}\int_0^\ell |Q(x)|^2 dx .
$$
On the unit interval take $p_j=(d/dt)^j[t^j(t-1)^j]/j!$. Integration by parts $j$ times gives orthogonality to all lower degrees, since the first $j-1$ derivatives and the polynomial vanish at the ends for $j>0$. Its constant is $(-1)^j$ and leading coefficient $\binom{2j}{j}$. The same integration against $p_j$ gives norm squared $\binom{2j}{j}\int_0^1 t^j(1-t)^jdt=1/(2j+1)$; integrate by parts repeatedly for the factorial ratio $(j!)^2/(2j+1)!$. Expanding $Q(\ell t)$ in these polynomials and applying Cauchy–Schwarz proves the inequality since $\sum_{j=0}^D(2j+1)=(D+1)^2$.

Apply this evaluation bound to $Q(x)=(1-x/\ell)^l P(x)$ with $l=\lceil C_2 A\rceil$, $C_2$ large enough to absorb the growth in (8b) when squared. Choose $C_1$ sufficiently large that the Taylor error on this interval is $\le g/[4(d+l+1)]$; this is possible uniformly since $A\ge1,g=e^{1-A}$ and exponential decay beats the linear degree factor. The inequalities $|Q|^2\le2(1-x/\ell)^{2l}|F|^2+2|P-F|^2$ and $1-y\le e^{-y}$ now imply
$$
g^2\le C\frac{A^2}{\ell}\,g\int_0^\ell (v_{s+x}-d(s+x))\,dx+g^2/8 .
$$
By (2) the integral is at most $(s+\ell)^2 L(s)/n\le C(\varepsilon+o(1))$. Divide by $g$, take the length limit with fixed positive $\eta$, and use $g\ge\eta-o(1)$ and $\ell^{-1}\le C(1+\sqrt{m/A})$. This proves (8a). For $0<\alpha<1$ the first term of (8a) is $o(\eta)$, giving the lower order $\eta^2/(\varepsilon^2 L_\eta^3)$ and hence the asserted logarithmic exponent by squeezing. For $\alpha\ge1$ the upper bound is constant. $\square$

### J0. Same correlated pair, different encoder

For direct comparison, take W at $P=1$ but allow the encoder to see both $X^n,Y^n$. Conditional on $Y$, $E=X-Y/(1+s)$ is an independent proper Gaussian of variance $v$ by completing the square. Quantize the innovation at rate $R$ and add the surviving row's conditional mean at the reader. This needs one read. To see attainment without an external Gaussian coding theorem, take W4's sphere selection steps 1–3 on $E/\sqrt v$ with $l=\sqrt{1-e^{-R'}}$, send the unbinned index, and predict by $\sqrt v\,l U$. The mean squared innovation error tends to $v(1-l^2)=v e^{-R'}$ by the cosine and norm estimates. Send $R'\uparrow R$. The entropy comparison conditional on $Y$ still gives $D_{\mathrm{all}}\ge b$ because $I(X^n;M|Y^n,\text{tape})\le nR+o(n)$ without a Markov assumption. With no reads, $D_0\ge e^{-R}$ by the unconditional entropy comparison. Thus one read is sharp for $\tau<e^{-R}-b$ even at zero asymptotic slack. This pairs the **same** analog measurement law with W, without imposing J's symmetric two-erasure objective.

A sequence of iid copies of any nonsingular jointly proper scalar Gaussian pair with positive variances and nonzero correlation reduces to W's channel after centering and rescaling if the encoder has only the first component: normalize it to variance one, divide the second by its regression coefficient on the first, and the uncorrelated proper Gaussian residual is independent (the joint Gaussian density factors). If the magnitude correlation is $\rho$ then $s=(1-\rho^2)/\rho^2$. At $\rho=0$ the side is independent, and at $\rho=1$ it is noiseless after scaling; the strict-gap W theorem assumes neither endpoint. The chart ADC is defined **after** this choice of units.

<!-- source: stages/M1_quantization.md -->

### Q1. Finite alphabets without paying for the raw alphabet twice

Use a square step $\Delta$ in each real component **in the chart**, with central cells of side $\Delta$ and overflow cells beyond the last mesh boundary at or beyond
$\sqrt{100(1+s)\log(1/\Delta)}$ in each direction ($0<\Delta<1/2$). One may take boundaries at integer multiples of $\Delta$, symmetrically. The target is **not** quantized. Denote by $A_0=Q_\Delta X$ the source cell label and by $B_0=Q_\Delta C$ the vector of raw side labels. For W take fixed finite $P$ and one fixed unit $u$ for all groups. Analog is $\Delta=0$. The encoder sees only $A_0^n$, each side probe one chip's label. Postprocessing an analog experiment simulates this one. An ADC placed before an unknown analog gain is not this experiment.

**Theorem Q.** With $\mathcal D_\Delta(R)$ the minimum asymptotic full-read risk in W,
$$
\mathcal D_\Delta(R)
=b+C_Q\Delta^2+o(\Delta^2),\qquad
C_Q=\frac{1-e^{-R}+e^{-R}/(1+s)^2}{6}. \tag{9}
$$
The two contributions are respectively source and survivor quantization; the leading term is unchanged by fixed unit-energy spreading. In particular for any fixed $0<\eta<1$:

* if $C_Q\Delta^2\le(1-\eta)h_*$ and $h_*$ is sufficiently small, the read law of W still holds for flat chips (constants may depend on $\eta,P$);
* if $C_Q\Delta^2\ge(1+\eta)h_*$ as $\Delta,h_*\downarrow0$, the joint target is infeasible even at full read.

Thus $\Delta$ scales as $\sqrt{h_*}$, with the displayed first-order constant; $o(\sqrt{h_*})$ removes the leading ADC tax. This expansion alone does not give uniform read costs in the boundary layer near equality. The finite variational criterion (12) and Q4 below give the centered read order there for fixed design.

**Elementary cell estimates.** Put $d_\Delta=\Delta^2/6$. For a fixed finite centered proper Gaussian vector $V$ with nonsingular covariance and component variances $\le1+s$ (or a correspondingly increased cutoff constant), write $\hat V=E[V|Q_\Delta V]$, $E_V=V-\hat V$. Then
$$
E E_V E_V^*=d_\Delta I+o(\Delta^2).
$$
The same expansion for the full jointly nonsingular vector shows that residuals from two disjoint subvectors quantized separately have cross moments $o(\Delta^2)$. Here are details. On a compact box, conditioning on a full cell and rescaling by its side gives a unit cube with density tending uniformly to one by positivity and continuity. The centroids of marginal cells differ from their geometric centers by $O(\Delta^2)$ uniformly on compacts by first-order Taylor expansion. Unit-cube second moments about the center are $1/12$ per real direction, with zero cross moments. Outside a fixed compact but not in overflow, residuals are bounded by the cell diameter. The overflow contribution divided by $\Delta^2$ tends to zero: Gaussian real tails obey $P(|V_j|>L)\le2e^{-L^2/\operatorname{Var}_{\mathbb C} V_j}$ for a centered proper complex coordinate's real component (apply the Gaussian exponential moment to both signs); use the union bound, Jensen on the overflow labels and Cauchy–Schwarz with fourth moments. Here all physical coordinate variances are at most $1+s$; for a general fixed Gaussian increase the cutoff constant accordingly. Let the compact grow. This also proves the cross-moment assertion by the same cube argument on both subvectors.

A second cell fact: if smooth positive densities $p,q$ have bounded first and second **log** derivatives on an enlarged compact, then on a real cube of side $\Delta$ about $z$ their conditional KL is
$$
\frac{\Delta^2}{24}\|\nabla\log p(z)-\nabla\log q(z)\|^2+O(\Delta^3). \tag{10}
$$
Indeed in centered unit-cube coordinates the normalized densities are $1+\Delta a\cdot t+O(\Delta^2)$ and $1+\Delta b'\cdot t+O(\Delta^2)$ for the two gradients. In $p\log(p/q)$ subtract the zero-integral linear difference $p-q$; the remaining Taylor term is $\tfrac12(p-q)^2+O(\Delta^3)$. Integrate. For complex Gaussians the real gradient is twice the vector of real and imaginary parts of the complex score $-\Sigma^{-1}(z-m)$, so the multiplier of squared complex score difference is $d_\Delta$. One may replace the cell center by a point in the cell at $o(\Delta^2)$ cost on compact sets.

**Converse for (9).** Since $Y=u^*C$ is sufficient,
$$
h(X|B_0)-\log(\pi e v)= I(X;C|B_0)
=E\,{\mathrm{KL}}(P_{C|X,B_0}\|P_{C|B_0}).
$$
Use (10) on compacts, discard other nonnegative terms and let compacts increase. With $\Sigma=sI+uu^*$ the liminf of this quantity divided by $d_\Delta$ is at least
$$
E\|-(C-uX)/s+\Sigma^{-1}C\|^2
=\operatorname{tr}(s^{-1} I-\Sigma^{-1})=\frac{1}{s(1+s)}.
$$
The equality follows by expanding the square using $E[(C-uX)C^*]=sI$.

Let $m_i=E[X_i|W,B_0^n]$ and let $D$ be its mean risk. The cross-entropy calculation of (1) now gives
$$
\frac{D-b}{b}+o_n(1)\ \ge\
I(X;C|B_0)+\frac1n E\,{\mathrm{KL}}
\left(P_{X^n|W,B_0^n}\,\|\,\mathcal{CN}(m,bI)\right). \tag{11}
$$
Split the last KL on all $A_0$ labels. Given these and $B_0^n,W$, the true within-cell laws factor and each is just $P_{X_i|A_{0i},B_{0i}}$, because the encoder cannot see inside the cells. The reference within-cell laws also factor. At a uniform coordinate, suppress subscripts and use (10) with $p=P_{X|B_0}$ and the variance-$b$ Gaussian about $m_J$. On compact $X,C,m_J$ the first score approaches $-(X-Y/(1+s))/v$ uniformly: differentiate the joint Gaussian density under the integral over the side cell, divide by that integral, and use that every point in the cell is $O(\Delta)$ from $C$. Second log derivatives stay bounded there by the same quotient calculation. The second score is $-(X-m_J)/b$.

We only need sequences with $D\to b$, since (11) excludes smaller limits and the upper bound below approaches $b$. The average squared difference of these limiting score formulas tends to $1/b-1/v$. In fact $E|X-Y/(1+s)|^2=v$, $E|X-m_J|^2=D$, and
$$
E\operatorname{Re}\big[(X-Y/(1+s))\overline{(X-m_J)}\big]=D+O(\Delta)
$$
by replacing $Y$ with $E[Y|B_0]$ and using orthogonality. Jensen bounds $E|m_J|^4$ by $E|X|^4$ uniformly, so truncating the squared scores to compacts and then expanding the compacts loses arbitrarily little by Cauchy–Schwarz. Thus the last term of (11), divided by $d_\Delta$, has liminf at least $1/b-1/v$. For a sequence of endpoint codes take lengths with rate and risk remainders $o(\Delta^2)$ by the definition of closure. Multiplying both lower contributions by $b$ proves the coefficient in (9).

**Matching upper bound.** Use W4 with $A=\hat X$ and $B=u^*\hat C$ from the cell estimates. Gaussian regression gives $E[C|X]=uX$, $E[X|C]=u^* C/(1+s)$. Orthogonality of centroid errors and the cell estimates give, writing $D_q=d_\Delta$ and $d_0=1+s$,
$$
x=1,\quad e=a=1-D_q+o(D_q),\quad d=d_0-D_q+o(D_q),\quad
f=1-D_q/d_0+o(D_q),\quad c=1-D_q-D_q/d_0+o(D_q).
$$
For example the two subtractions in $c$ are the regressions against the two residuals, whose mutual inner product is $o(D_q)$. Put $V=x-f^2/d=v+D_q/d_0^2+o(D_q)$. Then
$$
e-fc/d= V-(1-1/d_0)D_q+o(D_q),\qquad
a-c^2/d=V-(1-2/d_0)D_q+o(D_q).
$$
The quotient in (6) is $V-D_q+o(D_q)$, so (6) yields (9) from above as $R'\uparrow R$. Uniform exponential moments follow from Jensen for conditional centroids and the Gaussian moment integral (combine the three factors by Hölder). In the fixed-margin regime use $z$ a sufficiently small fixed multiple of $\eta h_*$ and $m$ as in W4 with enlarged constant. Formula (6) changes by $O(z)$ under that rate change. This proves the read upper bound; W3 applies by analog simulation. $\square$

**Exact finite-alphabet full endpoint.** With these cell labels, define $p(a,b_0)=P(A_0=a,B_0=b_0)$ and the cost $\ell(a,b_0,y)=E[|X-y|^2|a,b_0]$. Then
$$
\mathcal D_\Delta(R)=
\min_{\substack{T-A_0-B_0,\ I(A_0;T|B_0)\le R\\ |\mathcal T|\le|\mathcal A_0|+2}}
E\,\ell(A_0,B_0,E[X|T,B_0]). \tag{12}
$$
Here $T$ is generated solely from $A_0$ by the chosen kernel, independently of $X,B_0$ given $A_0$. For the converse set $T_i=(W,B_{0,-i})$. Expanding $I(A_0^n;W|B_0^n)$ and using conditional subadditivity lower bounds it by $\sum_i I(A_{0i};T_i|B_{0i})$; the upper bound is $nR+o(n)$. Include the independent uniform coordinate in $T$. For each posterior vector of $A_0|T$, record all but one component, the induced conditional entropy of $A_0$ given $B_0$, and its conditional minimum risk. These are continuous on the compact simplex: each risk is an infimum over decisions in the compact convex hull of finitely many conditional means, with a uniform modulus from bounded affine costs. Any finite convex combination in dimension $d'$ can be reduced to $d'+1$ points by subtracting a multiple of a nontrivial affine dependence until one positive weight vanishes. Approximating an integral by finite combinations and taking a compact subsequence proves the same for arbitrary tapes; $d'=|\mathcal A_0|+1$. Bayes' rule converts the reduced combination back to a kernel.

For attainability fix a finite kernel. Draw $\lceil e^{n(I(A_0;T)+\xi)}\rceil$ iid words with law $P_T^n$; select the first jointly typical one with $A_0^n$ (empirical proportions close on the support, forbidden pairs absent). To verify covering, for each typical $a^n$ round the counts within each $a$ according to the kernel, preserving that count and its support. The product of multinomial counts times the word probabilities, using the factorial bounds in J, is at least $e^{-n(I(A_0;T)+\xi/2)}$ for sufficiently small tolerances and large $n$. Thus the miss probability vanishes. Given the observed $a^n$ and selection, the side symbols are independent with their prescribed conditional laws; variances of triple proportions are $\le1/n$, so the triple is typical with high probability using a slightly wider tolerance. Independently label each word uniformly in $\lceil e^{n(I(A_0;T|B_0)+3\xi)}\rceil$ bins. The expected number of other words typical with the side and sharing the selected label is at most the codebook size times $e^{-n(I(B_0;T)-\xi/2)}$ divided by the bin count: drop the condition of losing selection after taking label probability, use independence of every original word and the side, and sum the factorial bound over at most $(n+1)^{|\mathcal T||\mathcal B_0|}$ empirical tables. The exponent is negative by the Markov identity $I(A_0;T)-I(B_0;T)=I(A_0;T|B_0)$. Decode the unique match, with a bounded default. Expected loss tends to the desired one by the finite conditional cost table, then shrink tolerances and $\xi$ diagonally. This proves (12) without invoking an external coding theorem. Equation (11) gives $\mathcal D_\Delta>b$ at **every** fixed nontrivial finite ADC: $I(X;C|B_0)>0$ since $E[X|C]$ varies on a positive-volume cell. $\square$

### Q2. Six iterated limits and the feasibility wall

For $P=1$ (or any fixed $P$, taking $k\ge P$ eventually), extend $F$ by $+\infty$ for infeasibility. The order in this table is **first operation on the left**.

| First | Second | Last | Limit of $F_{k,\Delta}(\varepsilon)$ |
|---|---|---|---:|
| $\Delta\downarrow0$ | $\varepsilon\downarrow0$ | $k\uparrow\infty$ | $v$ |
| $\Delta\downarrow0$ | $k\uparrow\infty$ | $\varepsilon\downarrow0$ | $b$ |
| $k\uparrow\infty$ | $\Delta\downarrow0$ | $\varepsilon\downarrow0$ | $b$ |
| $k\uparrow\infty$ | $\varepsilon\downarrow0$ | $\Delta\downarrow0$ | $+\infty$ |
| $\varepsilon\downarrow0$ | $\Delta\downarrow0$ | $k\uparrow\infty$ | $+\infty$ |
| $\varepsilon\downarrow0$ | $k\uparrow\infty$ | $\Delta\downarrow0$ | $+\infty$ |

**Proof.** For fixed $\varepsilon>0,k$, $\lim_{\Delta\to0} F_{k,\Delta}=F_{k,0}$. One inequality is simulation. For the other, take a near-optimal analog code sequence, mixing a small fraction of independent blocks of a better full-risk code to give strict full slack and using bounded zero decisions on those local questions if necessary. A tiny further fraction with zero rate gives strict rate slack, since $R>0$. Concatenation gives the weighted risks and the same worst depth. Fix one sufficiently long such block and repeat it. For this finite block clip decisions to a large ball, losing arbitrarily little by square integrability. Public tapes may first be reduced to a finite mixture by approximating the two expected risks with empirical averages (bounded decisions and fixed source second moments suffice). For each message and each finite tree path, approximate each measurable next-address rule and bounded terminal decision in probability by finite rectangular step functions of the visited sample vector. The same holds for the encoder and the full decision. To justify this: the sets approximable in symmetric-difference probability by finite unions of rectangles form a sigma algebra (truncate a countable union by continuity of probability and approximate a finite union). It contains the generating rectangles; approximate bounded values by simple functions. Each nonrepeating path has a fixed list of coordinates whose unconditional law has a density; the probability of an error on that path is bounded by the unconditional approximation error. There are finitely many paths. Mesh representatives converge to the inputs, so rectangular boundaries are crossed with probability tending to zero. Bounded actions and finite fourth moments transfer MSE by Cauchy–Schwarz. The new tree has the original depth. For fixed chart directions this proves convergence, without assuming an arbitrary optimal decision is continuous.

For fixed $\Delta$ and strict full feasibility, repeat a finite near-endpoint block from (12) with arbitrarily small slack (mix in silence for rate if needed). Reading that entire block costs a finite number independent of the number of repetitions. Thus the infinite-depth limit is $\mathcal D_\Delta(R)$ in this case. At fixed $\Delta>0$ sufficiently small slack is **infeasible**, not a divergent physical distortion. Combine these facts with (9) and W. $\square$

The on-path analog and ADC statements are stronger than a list of iterated limits: for fixed $P,u$ with a strict relative ADC margin and fixed gap, $k=o(P/\varepsilon^2)$ cannot buy the gap for flat chips, while $k\varepsilon^2/P\to\infty$ suffices to approach $b$ (apply W to each fixed $\tau>0$). Exact endpoint equality at a finite ADC is decided for the full risk by (12); no uniform local leading constant at its boundary is claimed. Q4 proves that if the benchmark is re-centered at the finite-ADC frontier, those infinite cells disappear while the locality gap survives. Merely counting all ADC labels costs about $2\log(1/\Delta)$ nats per raw complex sample up to cutoff terms, but that is **not** the rate of the index in W4.

### Q3. Why discretizing J does not create a genuine depth gap

For J quantize both words as above, with unit coordinate variances. Write $d_q=\Delta^2/6$. The minimum simultaneous slack, even if one requires the *one-read* risk in place of the full risk, is
$$
T_J d_q+o(d_q),\qquad
T_J=\begin{cases}
1-2ab/(a+b),& b<a<1,\\
1-b,&a=1.
\end{cases} \tag{12a}
$$
The endpoint $a=1$ is not a uniform continuation of the interior formula.

**Lower bound.** In the entropy argument of J use Gaussian comparisons with **fixed** variances $a,b$ and posterior means. Averaging the two chain expansions, the sum of the averaged marginal and conditional reference KLs per letter is at most $(D_0-a)/a+(D_{\mathrm{all}}-b)/b+o_n(1)$. If both caps tend to their endpoints then $D_0\to a,D_{\mathrm{all}}\to b$ by the product lower bound. For the conditional term give the entire analog survivor (the unused within-cell information is independent of the missing word given the survivor labels and message). Within a missing sample cell the conditional law is its original truncated standard Gaussian. Apply (10) as in (11), now with the prior score $-X$ and the full-read reference score $-(X-m_J)/b$. The limiting mean squared score difference is $1/b-1$ by orthogonality, with the same fourth-moment truncation. Averaging over erasure direction makes this calculation valid without assuming equal directional risks. Similarly the marginal contribution is at least $(1/a-1-o(1))d_q$. Thus in the interior the weighted sum is at least $(1/a+1/b-2-o(1))d_q$. At $a=1$ use in addition $D_0\le1$, so only the full-risk excess can pay for the conditional KL. These give (12a) from below.

**Upper bound.** Use J's matched law with parameters $a',b'$ differing by $O(d_q)$ from $a,b$, $c'^2=a'(a'-b')$. Keep centers continuous for this calculation. Quantizing the two matched samples to cells reduces the covering divergence from $-\log(a'b')$ by **at least**
$$
[2(1/b-1)-o(1)]d_q.
$$
Indeed split the divergence from the independent reference on centers and two cell labels. Within those cells the auxiliary density is the matched Gaussian conditional on centers, whereas the independent reference has the two truncated standard marginals. The score difference before truncation is $-\Sigma'^{-1}(E,F)^\top+(X',Y')^\top$ with residual covariance $\Sigma'$ from J. Its expected squared norm is $\operatorname{tr}\Sigma'^{-1}+2-4=2/b'-2$. Apply (10) on compact boxes, discard other nonnegative terms and grow the boxes as in Q1. Parameters stay in a compact positive-definite neighborhood for the residual; the centers may collapse to zero, which causes no difficulty since they are conditioned upon and have uniformly bounded fourth moments.

Put $\hat X=E[X'|QX']$ and similarly $\hat Y$ under the matched marginals. Use centers $(1-d_q)U,(1-d_q)V$. Under the matched law let $A$ be the variance of $\hat X-(1-d_q)U$ (the same for the other word) and $C$ the covariance between these two centered residuals. Gaussian regression gives $E[\hat X\bar U]=(1-a')(1-d_q)+o(d_q)$. The two marginal centroid errors have cross moment $o(d_q)$ by the cube estimate above, since the joint samples have nonsingular covariance uniformly. Also $X'$ is independent of $V$ and $Y'$ of $U$. Consequently
$$
A=a'+(1-2a)d_q+o(d_q),\qquad C=c'(1-2d_q)+o(d_q).
$$
Predict the missing centroid residual from the surviving one by scalar linear regression, using $C/A$ or its conjugate. After selecting a matching, **under the original independent source law**, the actual within-cell error is centered given all labels and the tape. Its average variance is $d_q+o(d_q)$ since the matching permutes all original coordinates once. This is not a conditional centering assertion given the other matched variable under the auxiliary Gaussian law. Therefore
$$
D_0\le a'+2(1-a)d_q+o(d_q),\qquad
D_1\le A-|C|^2/A+d_q+o(d_q)
=b'+(3-2b-b/a)d_q+o(d_q).
$$
These are achievable bounds: refine and truncate the centers to finite representatives with $o(d_q)$ root-mean-square error, which can only reduce divergence, then use the finite permutation covering argument at each fixed $\Delta$.

For fixed $\xi>0$ and $a<1$, take
$$
a'=a+[T_J-2(1-a)+\xi]d_q,\quad
b'=b+[T_J-(3-2b-b/a)+\xi]d_q.
$$
The sum of the two shifts divided by their respective base variances is $[-2(1/b-1)+\xi(1/a+1/b)]d_q$. Thus expansion of $-\log(a'b')$ and the divergence saving leave strict rate margin at $R$. For $a=1$ instead use $a'=1,\ b'=b+[-2(1-b)+\xi]d_q$, leaving margin $\xi d_q/b+o(d_q)$ and keeping $D_0\le1$. Send $\xi\downarrow0$. This proves (12a) and shows that there is no genuine extra depth penalty at this order. $\square$

<!-- source: stages/M1_clearance.md -->

### Q4. A uniform read law inside the ADC boundary layer

The first-order expansion (9) does not resolve what happens when the tolerances nearly coincide with the quantization loss. Here the exact finite-alphabet optimization (12) gives the right centering even for a clearance much smaller than **any** power of the mesh. We prove both bounds. In particular, the noncommuting limits are not an artifact of assigning infinite risk to an infeasible constraint.

Use **W in the chart**, with $P$ fixed, the same known unit $u$ in every row, independent noises, and both raw ADCs as in Q1. No calibration uncertainty is included. Write $D_\Delta(r)=\mathcal D_\Delta(r)$ in (12), $D_0(r)=v e^{-r}$ here (not the zero-read risk), and
$$
d_\Delta^*=D_\Delta(R)-b.
$$
Use $a_0,c_0>0$ for the full and local **excesses over $D_\Delta(R)$**, respectively, and $h=\min(a_0,c_0)$. Denote the corresponding minimal depth by $K^{\mathrm{cen}}_\Delta(a_0,c_0)$. As always the length limit is first.

**Theorem Q4.** For $R,s>0,\ 0<c_0\le\tau_0<v-b$, there exist $\Delta_0,h_0,c,C>0$ depending only on the fixed experiment and $\tau_0$ such that for $0\le\Delta\le\Delta_0$ and $0<h\le h_0$,
$$
c\,h^{-2}\log(e/c_0)
\ \le\ K^{\mathrm{cen}}_\Delta(a_0,c_0)
\le C P\, h^{-2}\log(e/c_0). \tag{12b}
$$
The constants are uniform in the relative sizes of $h$ and $\Delta$; **not** in the number of chips. In particular substitute
$$
a_0=\varepsilon-d_\Delta^*,\qquad c_0=\tau-d_\Delta^*
$$
for the original analog target. A negative clearance is infeasible even at full read. At zero minimum clearance, for any fixed positive gap between the local target and the higher side-only limit and all sufficiently fine meshes depending on that gap, no finite depth suffices: otherwise enlarge zero clearances by arbitrarily small positive amounts in (12b). This is a statement of order, not of a sharp multiplicative constant. A numerical approximation to $d_\Delta^*$ without a controlled error smaller than the clearance does not in general suffice to decide the regime.

In the proof let $A=Q_\Delta X$, $B=Q_\Delta C$ denote **labels** and $Y=C$ the full vector of analog chips. The symbols in this chapter supersede W4's centroid notation. Write $p$ for the single-row law, $\pi_b=P(B=b)$, with $b$ also used locally as a cell index. We prove the $\Delta>0$ assertion; W handles zero.

#### Q4a. Rate stability and conditional dependence

For $r\in[R/2,R]$, the convex nonincreasing function $D_\Delta(r)$ has supporting slopes $-\lambda$ with uniform bounds
$$
0<\lambda_-\le\lambda\le\lambda_+<\infty,\qquad
D_\Delta(t)\ge D_\Delta(r)-\lambda(t-r)\quad(t\ge0). \tag{12c}
$$
Indeed time sharing with the choice included in the auxiliary proves convexity. Left and right secant slopes are ordered by the convex combination inequality, giving a supporting slope between their one-sided limits. For $R/2\le r\le R$ compare to rate zero for the upper bound $2/R$ on $\lambda$ since risks lie in $[0,1]$. Compare to $R+1$ for a positive lower bound using $D_\Delta(r)\ge b$ and $D_\Delta(R+1)\to b/e$ by Q1. Shrink $\Delta_0$ as needed. In particular at these rates every optimizing kernel in (12) spends all its rate, by the strict supporting inequality to its left.

For an arbitrary code put $\ell=I(W;B^n)/n$ and define the conditional total correlation
$$
\Gamma=\sum_i H(A_i|W,B^n)-H(A^n|W,B^n)\ge0 .
$$
The index and tape obey the Markov property in W. With $T_i=(W,B_{-i})$ the chain rule gives
$$
nR+o(n)\ge I(W;A^n)
=n\ell+\Gamma+\sum_i I(A_i;T_i|B_i). \tag{12d}
$$
The last sum divided by $n$ is an admissible rate for the random-coordinate auxiliary in (12), so the full conditional mean risk is at least $D_\Delta(R)+\lambda(\ell+\Gamma/n)-o(1)$ by (12c). If both targets hold the full observer can also simulate the local observer. Consequently
$$
\ell+\Gamma/n\le C h+o(1). \tag{12e}
$$
All small length remainders are taken at fixed mesh and tolerances. The constants in front of $h$ do not depend on the mesh.

#### Q4b. Uniform achievability by exponential clocks

Two issues with direct type bounds are the growing cardinalities in (12) and the possibility of large logarithms in rare cells. We first bound the **relevant** information density without a bound on the number of cells.

Fix an optimizer $q(t|a)$ at $r\in[R/2,R]$, discarding unused $t$. Set $p_t=P(T=t)$, $M_t(b)=P(B=b|T=t)/\pi_b$, $m(t,b)=E[X|T=t,B=b]$. For every label $a$, $P(B=b|A=a)>0$ for every $b$ because the receiver noise is nonsingular. With the decoder $m$ frozen, this kernel minimizes expected distortion plus $\lambda I(A;T|B)$ by (12c): changing the kernel and reoptimizing the decoder could only improve the new cost. Every $q(t|a)>0$. Otherwise shift a small mass at that $a$ to the zero entry from a positive one. In the rate
$$
\sum_{a,t}p(a)q(t|a)\log q(t|a)-\sum_{b,t}\pi_b p(t|b)\log p(t|b)
$$
the new zero-to-positive term has derivative $-\infty$, the other affected terms have finite derivatives since all $p(t|b)>0$, and the distortion is affine in this variation. This contradicts minimality since $\lambda>0$. Equating directional derivatives within each row now gives
$$
L(a,t)+\lambda\left(\log\frac{q(t|a)}{p_t}
  -E[\log M_t(B)|A=a]\right)=c_a,\qquad
L(a,t)=E[|X-m(t,B)|^2|A=a]. \tag{12f}
$$
The expectation in this display uses the physical conditional law at $a$, independent of which $t$ is being tried.

Let $z_b$ be the point of the closed cell nearest the origin, and $H_b=\sup_x P(B=b|X=x)$. For some fixed $K$,
$$
1\ge P(B=b|X=x)/H_b\ge e^{-K(1+|x|^2+\|z_b\|^2)} .
$$
For the upper bound on $H_b$, integrate each finite real interval using the maximum density times $\Delta$, and each overflow coordinate using one. For the lower bound integrate each finite interval and a unit segment from the inner end of each overflow interval. All those points have norm at most $\|z_b\|+\sqrt{2P}$, and the Gaussian mean has norm $|x|$. Constants in what follows may change, but not with $\Delta,r$. Put $U_a=E[|X|^2|A=a]$, $V_t=E[|X|^2|T=t]$ and $Z_t=\log E[e^{|X|^2/2}|T=t]$. By Jensen and the preceding bound,
$$
-K(1+V_t+\|z_b\|^2)\le \log M_t(b)\le K(2+\|z_b\|^2).
$$
Moreover
$$
|m(t,b)|^2\le 2\log E[e^{|X|^2/2}|t,b]\le
2Z_t+2K(1+V_t+\|z_b\|^2)
$$
by bounding the likelihood in the numerator by $H_b$ and the denominator from below. Under $p_t$, $E V_t=1$ and $E Z_t\le\log 2$; $E[\|z_B\|^2|a]\le U_a+Ps$. Average (12f) with weights $p_t$; the average of $\log(q(t|a)/p_t)$ is nonpositive. The other estimates yield $c_a\le K'(1+U_a)$. Returning to (12f), discarding $L\ge0$, gives
$$
\log(q(t|a)/p_t)\le K''(1+U_a).
$$
Thus under the optimal joint law the conditional information density
$$
I_*=\log\frac{q(T|A)}{p(T|B)}
=\log\frac{q(T|A)}{p_T}-\log M_T(B)
$$
has $E e^{\kappa |I_*|}\le C$ for fixed $\kappa>0$. For the positive part use the upper bounds, $\|z_B\|\le\|Y\|$, Jensen for the conditional second moments, Gaussian exponential moments and Hölder. For the negative part $E e^{-I_*}=1$ by summing out $t$. Its mean is $r$. The scalar argument of W4 step 1 gives
$P(\sum_{j=1}^m I_{*j}>m(r+y))\le C e^{-c m y^2}$ for iid rows and $0<y<y_0$. For larger $y$ a fixed positive tilt gives $C e^{-c' m y}$, by choosing the tilt small enough that the centered log moment generating function is below half the tilt times $y_0$.

**Exact selection at any block length.** For each possible auxiliary word $t^m$ generate one independent, public mean-one exponential $E_t$ (subscripts now index words). Choose the minimum of $E_t/q^m(t|A^m)$. Conditional on the source and side words, the winning label has law $q^m(\cdot|A^m)$ and its minimum $V$ is an independent mean-one exponential. Indeed the joint density of winner $t$ and minimum $v$ is $q^m(t|A^m)e^{-v}$ by multiplying the winner density and other survival probabilities. The other clocks, conditional on these results, equal $v q^m(j|A^m)$ plus independent mean-one exponentials, by the exponential survival ratio. In particular **the selected word has exactly the desired iid joint law** with the physical variables, averaged over the clocks (not conditional on a realized tape). Use fresh independent tables across blocks. There is no typical-type approximation.

Rank by increasing $E_j/p^m(j|B^m)$ at the decoder. Conditional on the data, winner and minimum, the expected number beating the winner is at most
$$
V\frac{q^m(t|A^m)}{p^m(t|B^m)}\sum_{j\ne t} p^m(j|B^m)
\le V\exp\!\left(\sum I_{*j}\right)
$$
because the probability that a residual exponential is below $x\ge0$ is at most $x$. In the sum in the exponent the index denotes coordinates of the winning word. Average $V$ out. For its rank $D$, conditional Markov on the event $\sum I_{*j}\le m(r+y/2)$ gives
$$
P(\log D>m(r+y))\le C\exp[-c m\min(y^2,y)]\quad(y>0).
$$
Indeed the additional term is bounded by $(1+e^{m(r+y/2)})e^{-m(r+y)}$. Integration yields $E(\log D-mr)_+\le C\sqrt m$ independently of alphabet size.

Use the independent bin labels and tuple repair of W4, with $Q=\lceil e^{m(r+z)}\rceil$. The same within-label rank bound and inverse-square tuple count give total rate $\le r+z+C/\sqrt m+o(1)$ and local wrong-word probability $\le C e^{-c m z^2}$ for small $z>0$. For the tuple concentration each fixed mesh and block length has *finite* rank support; the outer length may depend on them. The full reader's recovery error vanishes at fixed mesh and $m$, so its risk approaches $D_\Delta(r)$: the decision table is finite there, and $X$ has finite fourth moment. A wrong locally selected word need not have bounded moments uniformly over meshes. Project all **local** outputs onto a disk of radius $L=\sqrt{C_1\log(e/c_0)}$. The correct selected predictions have $E\exp(|m(T,B)|^2/2)\le2$ by Jensen, so their root-mean-square clipping error is $\le C e^{-L^2/8}$ (bound $x^2 1_{x>L}$ by $C e^{x^2/2-L^2/4}$). A wrong selection adds at most $2L\sqrt{C e^{-c m z^2}}$ in root mean square. Choose $C_1$ large and then $m$ large enough that these errors together are $\le c_0/10$, so the MSE increase is $<c_0/2$ since the ideal risk is at most one and $c_0<1$.

Take $z$ a sufficiently small fixed multiple of $h$, $r=R-2z$ and $m=\lceil C_2 h^{-2}\log(e/c_0)\rceil$. By (12c) the ideal risk increase is at most $2\lambda_+ z<h/4$. Enlarging $C_2$ meets both the local requirement and the rate cap. Read the $P$ chips of each of the $m$ rows. This proves the upper bound with one common archive and no $\log(1/\Delta)$ overhead. $\square$

#### Q4c. A small, localized degradation of a finite ADC

For the converse it is essential that a per-read change of law be cheap **even conditionally on very large source values selected adaptively**. A fixed probability of redrawing from the entire label alphabet need not have this property. We use a local reversible channel instead.

Take $d=2P$ real dimensions and a fixed cube $[-H,H]^d$, enlarged by a margin of three for the calculations. Take the mesh small enough that this enlarged cube lies inside the ordinary cells. In this section $b$ indexes cells, $y_b$ their centers when ordinary, $p_x(b)=P(B=b|X=x)$. Choose $w(y)=\min(1,(H+2-\|y\|_\infty)_+)$, where $\|\cdot\|_\infty$ is maximum coordinate magnitude. Between nearest ordinary neighbors $b,b'$ define the off-diagonal entries of a kernel $K_t$ by
$$
\pi_b K_t(b,b')=t\Delta^{d-2} w((y_b+y_{b'})/2).
$$
There are no other off-diagonal entries. Set the diagonal to complete the rows. For $0<t\le c_H\Delta^2$ the diagonal is at least $1/2$ since $\pi_b\ge c\Delta^d$ at all affected cells by the positive Gaussian density. The kernel is reversible with stationary law $\pi$; so is $L_t=(I+K_t)/2$. Constants with subscript $H$ can also depend on the fixed channel. We need two properties.

**First: a uniform quadratic cost.** For the full label vector of a row,
$$
\sup_{x\in\mathbb C}{\mathrm{KL}}(p_x K_t\|p_x)\le C_H t^2 . \tag{12g}
$$
Write $\phi_x(y)$ for the Gaussian density of $Y$ given $x$, $\phi$ for its marginal. On the enlarged cube $\phi_x/\phi$ and all its derivatives through order two are at most
$$
C_H E_x,\qquad E_x=(1+|x|^2)\exp(-|x|^2/s+C_H|x|)
$$
in magnitude by differentiating the Gaussian, using $\|u x\|=|x|$. The cell ratio $r_x(b)=p_x(b)/\pi_b$ is the $\phi$-weighted average of $\phi_x/\phi$. It equals its value at the center up to $O_H(\Delta^2 E_x)$: the constant-density first moment on a centered cell vanishes, and the marginal density is bounded below and Lipschitz here. Thus an adjacent difference is the signed first derivative times $\Delta$ up to $O_H(\Delta^2 E_x)$. The two opposite directions cancel to first order in their **weighted** sum because $w$ is Lipschitz. At every affected cell,
$$
|(p_x K_t-p_x)_b|=
t\Delta^{d-2}\left|\sum_{b'\sim b} w((y_b+y_{b'})/2)\big(r_x(b')-r_x(b)\big)\right|
\le C_H t\Delta^d E_x .
$$
Meanwhile $p_x(b)\ge c_H'\Delta^d\exp(-|x|^2/s-C_H|x|)$. Sum squared differences divided by these probabilities over $O_H(\Delta^{-d})$ cells. The remaining polynomial times $\exp(-|x|^2/s+C_H'|x|)$ is bounded uniformly. Since $\log z\le z-1$ bounds KL above by this sum, (12g) follows.

**Second: destroying predictive information at controlled scale.** Generate $B'_i$ independently given the original labels by $L_t$. Put $U_i=(W,B'_{-i})$, and let $U=(J,U_J)$. These variables are for the proof. The conditional density ratio $r_U(y)=p(Y_J=y|U)/\phi(y)$, understood as the ratio of densities, is a mixture of $\phi_x/\phi$ because target receiver noise is independent of $U$ given $X_J$. Its first two derivatives and value are bounded uniformly on the enlarged cube by the preceding bound. Denote its cell averages by $r_U(b)$. Then
$$
E\int_{[-H,H]^d}\phi(y)\|\nabla r_U(y)\|^2\,dy
\le C_H\left(\ell/t+\Delta^2\right). \tag{12h}
$$

To prove this, telescope $I(W;B^n)-I(W;{B'}^n)$ by degrading one row at a time. Each loss is $I(W,\text{other current labels}; B_i|B'_i)$ because the other labels are unconditionally independent of the pair $(B_i,B'_i)$. Degrading all other labels to their final versions can only lower this conditional information (split the chain rule after adjoining the independent channels). Thus
$$
n\ell\ \ge\ \sum_i I(U_i;B_i|B'_i)=\sum_i [ I(U_i;B_i)-I(U_i;B'_i)] .
$$
By reversibility, the new predictive ratio at $b$ is $\sum_{b'} L_t(b,b')r_{U_i}(b')$. With $F(z)=z\log z$, the loss on the right per coordinate is therefore the expected sum with weights $\pi_b$ of the Jensen gaps for $F$ in these averages. All inputs to nontrivial averages are bounded by $M_H<\infty$; the gap is at least the variance divided by $2M_H$, since $F(z)-z^2/(2M_H)$ is convex there, including at zero by continuity. The variance is half the mean squared difference of two independent draws. Keep terms with one endpoint $b$ using $L_t(b,b)\ge1/2$. On all cells touching the original cube and their immediate forward neighbors the weight $w$ for those edges is one at sufficiently small $\Delta$. We obtain
$$
\ell\ge c_H' t\, E\sum_{b\ {\mathrm{touching}}}\Delta^d
\sum_{j=1}^d
\left|\frac{r_U(b+e_j)-r_U(b)}{\Delta}\right|^2,
$$
where $b+e_j$ denotes the next cell in direction $j$. Every displayed difference quotient differs from $\partial_j r_U(y)$ anywhere in $b$ by $O_H(\Delta)$, by the same centered-cell estimate and bounded second derivatives. Squaring, summing and using the marginal density upper bound proves (12h).

The consequence for estimation is as follows. For every fixed $\zeta>0$, by taking $H$ large, $\Delta$ small and $\ell/t$ sufficiently small (in this order up to choices of fixed constants),
$$
\inf_{f} E|X_J-f(U,B_J)|^2\ge v-\zeta . \tag{12i}
$$
Indeed give the reader the stronger analog $Y_J$. Differentiation of the mixture gives the real score difference
$$
\nabla\log r_U(y)=\frac{2}{s}\,u\left(E[X_J|U,Y_J=y]-E[X_J|Y_J=y]\right),
$$
where the vector on the right is identified with its real and imaginary parts. The identity follows by differentiating the Gaussian kernel; its derivatives on compacts are uniformly bounded in the mixing variable. The difference of the two risks is the mean squared mean difference by orthogonality. Where $y$ is in the cube and $r_U(y)\ge\rho>0$, this is bounded in integral by $s^2/(4\rho)$ times the left side of (12h), because the actual density weight is $\phi r_U$. Elsewhere the probability is at most $P(Y\notin[-H,H]^d)+\rho$ by integration. Both conditional means have fourth moments bounded by $E|X|^4$ under the actual joint law, so this contribution is at most a constant times the square root of that probability. First choose $H$ and small $\rho$, then apply (12h). This proves (12i).

#### Q4d. An enhanced common observation and the adaptive converse

Take $g_0=v-b-\tau_0>0$ and $\zeta=g_0/8$. Choose constants as in (12i), and $t=C_3 h$ with $C_3$ sufficiently large for (12e) to imply (12i) at large lengths. This choice is legal for $h\le c_H\Delta^2/C_3$. In the complementary regime $h>c_H\Delta^2/C_3$, (9) gives $d_\Delta^*\le C h$. The analog W lower bound by simulation already gives (12b): the smaller absolute excess is $h+d_\Delta^*\le(1+C)h$, the local one $c_0+d_\Delta^*\le(1+C)c_0$ and is bounded away from $v-b$ for small meshes. The logarithms are comparable for small $c_0$, and bounded above and below by positive constants otherwise. Thus it remains to work in the legal regime of (12g).

For a single question $J$, independently mark each **other** row with probability $1/2$, writing $\Lambda$ for this set. Give a proof-only observer
$$
\mathcal V=(J,W,\Lambda,A_\Lambda,B_{\Lambda^c}),
\qquad G=E[X_J|\mathcal V].
$$
In particular $B_J$ is included. Compare two experiments with the same background $(X^n,W,J,\Lambda,B_{\Lambda^c})$. In the first, complete the marked rows with independent labels of laws $p_{X_i}$; in the second use $p_{X_i} K_t$. The actual tree sees neither the marks nor the extra variables. Its available data in the second experiment have just the law of $(U,B_J)$ in (12i), by averaging the independent marks. Expose a whole marked row in the KL calculation on its **first** visit only, even if the algorithm requests only one chip. At most $k$ such rows are visited. By the same conditional path factorization as W2 and (12g), the KL from the second transcript to the first, including the common background and hence $G$, is at most
$$
C_H k t^2 . \tag{12j}
$$
This is a per-question comparison. The new experiment need not be a single degraded word shared by all questions.

At base, $G$ is also the conditional mean given $\mathcal V$ and the remaining labels: marked-row receiver labels are conditionally independent of the target once their source labels and the unmarked observations are given. To see this directly, first condition on $A^n$; the tape and message use no within-cell values, and the within-cell sources and their receiver channels are independent across rows. The laws of the marked labels then depend only on $A_\Lambda$, so integration over the unknown unmarked source labels gives the assertion. Thus $E|X_J-G|^2\le D_\Delta(R)+h+o(1)$ under both laws by equality of the background.

We claim that at base $G$ is close to $m_J=E[X_J|J,W,B^n]$. The chain rule in a uniformly random ordering of source labels gives
$$
\Gamma/n=\int_0^1 E_{J,S_p}\, I(A_J;A_{S_p}|W,B^n)\,dp,
$$
where for fixed $J$ each other coordinate belongs to $S_p$ independently with probability $p$. Indeed assign iid uniform priorities; conditional on the priority of $J$ being $p$, exactly these are its predecessors. Each integrand is nondecreasing by nested coupling and the chain rule. The value at $p=1/2$ is at most $2\Gamma/n$. Also $I(X_J;A_{S_p}|W,B^n)=I(A_J;A_{S_p}|W,B^n)$ for a fixed question and subset since $A_J$ is a function of $X_J$ and the remaining within-cell law uses only its own two labels. Consequently, conditioning also on the independent $J,\Lambda$, the expected conditional KL between the enhanced and ordinary target posteriors is at most $2\Gamma/n$.

For any two target laws $P,Q$ with finite second moments,
$$
|E_P X-E_Q X|^2\le 2\,{\mathrm{TV}}(P,Q)\left(E_P|X|^2+E_Q|X|^2\right)
$$
by Cauchy–Schwarz against the absolute difference measure. Use W3's binary KL bound, Cauchy–Schwarz in the backgrounds and the unconditional fourth moment to conclude
$$
E_{\mathrm{base}}|G-m_J|^2\le C\sqrt{\Gamma/n}.
$$
For a local rule $f$ attaining the cap, $E_{\mathrm{base}}|m_J-f|^2\le c_0+o(1)$ by (12c)–(12d) and projection. Hence $E_{\mathrm{base}}|G-f|^2\le C\sqrt{c_0}+o(1)$ by (12e). This argument avoids a pointwise bound on the magnitude of a rare quantized label.

Finish as follows. Shrink $\Delta_0$ so $d_\Delta^*< g_0/8$. For $c_0$ bounded below, clip the decision and truncate the loss as in W3, losing less than $g_0/4$ in the comparison. A base risk $\le b+d_\Delta^*+c_0+o(1)$ and second risk at least $v-\zeta$ force a fixed total variation gap and hence $k t^2\ge c>0$. For small $c_0$, the event $|G-f|>a$ at fixed $a>0$ has base probability $\le C\sqrt{c_0}/a^2+o(1)$. Under the second law its probability $p$ is bounded below: for the decision clipped to radius $L$,
$$
\sqrt{v-\zeta}
\le \sqrt{D_\Delta(R)+h+o(1)}
+\|(|X_J|-L)_+\|_2+a+2L\sqrt p .
$$
Compare the clipped decision to the clipped $G$ just as in W3. Choose $L$ large and $a$ small by the fixed gap, then take $h$ small. Thus binary KL in (12j) is at least $c\log(1/c_0)-O(1)$ after taking the length limit. Combining the two ranges proves the lower bound in (12b). $\square$

#### Q4e. All six limits when feasibility is restored

Let $F^{\mathrm{cen}}_{k,\Delta}(a_0)=F_{k,\Delta}(a_0+d_\Delta^*)$; measured risk itself is **not** shifted. With operations performed left to right, the three orders with $k\uparrow\infty$ before $a_0\downarrow0$ all give $b$; the three with $a_0\downarrow0$ before $k\uparrow\infty$ all give $v$. There is no infinite entry. Thus the relative order of mesh refinement alone does not create the genuine locality gap in this experiment.

**Proof.** At fixed $a_0>0$, fixed $k$, mesh refinement gives the analog $F_{k,0}(a_0)$. The upper bound is Q2. For the lower bound use simulation with slack $a_0+d_\Delta^*$ and right continuity of the analog value at positive slack: mix in a fraction tending to zero of a code with full excess below $a_0/2$ and the same local depth, using a zero local decision on its questions if needed. This absorbs the vanishing extra slack at vanishing local cost. At fixed small mesh and positive slack the infinite-depth limit is $D_\Delta(R)$ by repetition in Q2. This settles all orders except those starting with $a_0\downarrow0$. That first limit exists by monotonicity and feasibility, and at $k\ge P$ is at most $E|X-E[X|B]|^2\to v$ by ignoring the index, using the centroid approximation to $Y$. For any fixed $\eta\in(0,v-b)$, apply (12b) with $\tau_0=v-b-\eta$. At every sufficiently small mesh **each finite $k$**, after $a_0\downarrow0$, has limiting risk at least $D_\Delta(R)+v-b-\eta\ge v-\eta$. The allowed mesh threshold does not depend on $k$. This lower bound therefore survives either order of the last two operations (the depth limit exists by monotonicity). Send $\eta\downarrow0$. $\square$

<!-- source: stages/M1_edge_fixed.md -->

### W7. The sharp bounded-depth edge in the analog one-chip channel

The power exponent in W6 does not decide whether a small but vanishing advantage can still be obtained with **one** read. The answer contains a logarithm, even though the fixed-gap cost in W has no logarithm in the archive slack.

Return to analog W with one chip $Y=X+\sqrt s Z$ and $R,s>0$ fixed. Let $G_k(\varepsilon)=v-F_{k,0}(\varepsilon)$ for $k\ge1$, the best improvement over reading the requested side sample alone. There exist positive constants $c,C,c_1$ depending on $s,R$ such that for all sufficiently small $\varepsilon>0$,
$$
 c\,\varepsilon\log(e/\varepsilon)
 \ \le\ G_1(\varepsilon)\le G_k(\varepsilon)
 \ \le\ C(k+1)\varepsilon\log\!\frac{e}{(k+1)\varepsilon}
 \quad\text{if }(k+1)\varepsilon\le c_1 . \tag{12k}
$$
In particular the order is exact at **each fixed positive depth**. For improvement $\eta\le c\varepsilon\log(e/\varepsilon)$ one read suffices and is necessary for small slack. For $\eta/(\varepsilon\log(e/\varepsilon))\to\infty$ the required depth diverges. These conclusions concern a local target near $v$, not near $b$. We will need a scalar smoothing inequality.

#### From small information to small scalar posterior improvement

Let $X_0$ be a nondegenerate centered real Gaussian of fixed variance and $Y_0=X_0+N$, with independent real noise $N\sim\mathcal N(0,a)$ of fixed positive variance $a$. Let $U-X_0-Y_0$ be a Markov chain with arbitrary auxiliary $U$ admitting conditional distributions. Write $I=I(U;Y_0)$ in this proof. For all sufficiently small $I$,
$$
E|E[X_0|U,Y_0]-E[X_0|Y_0]|^2 \le C I\log(e/I) , \tag{12l}
$$
with the continuous convention at zero. The following proof keeps the Gaussian tail cost to one logarithm.

Write $\phi$ for the centered Gaussian density of $Y_0$. At a fixed value of $U$, write $p$ for its conditional density (a variance-$a$ Gaussian mixture), $r=p/\phi$, and $\delta=\int p\log r$. The average of $\delta$ is $I$. We first work at $0<\delta<\delta_0$ for a sufficiently small constant $\delta_0$. The case $\delta=0$ gives identical smooth densities by nonnegativity and strictness of KL. The squared Hellinger integral $\int(\sqrt p-\sqrt\phi)^2\le\delta$, by $-\log t\ge1-t$ applied to $\sqrt{\phi/p}$.

**Central region.** Choose a fixed large constant $K$, and $T\ge4$ satisfying $\phi(T)/T=K\delta$ (decrease $\delta_0$ after choosing $K$). The ratio on the left decreases to zero and $T^2\le C\log(e/\delta)$. Then
$$
1/2\le r(y)\le2\quad(|y|\le T). \tag{12m}
$$
To see this, $w=(p+\phi)/2$ is a mixture of the same variance-$a$ kernels. At $y$, write $b_X=(2\pi a)^{-1/2}\exp[-(y-X)^2/(2a)]$ for such a kernel with random center. With $b_*=(2\pi a)^{-1/2}$, differentiation, Cauchy–Schwarz and concavity of $t\log(b_*/t)$ give
$$
|w'|^2\le (2/a) w E[b_X\log(b_*/b_X)]
\le(2/a)w^2\log(b_*/w).
$$
Since $w\ge\phi/2$, $|\partial_y\log(w/\phi)|\le C T$ on the interval. If (12m) failed, $|\log(w/\phi)|$ would be separated from zero by an absolute constant at that point, hence also by half that constant on an adjacent inner interval of length $c/T$. There $(\sqrt p-\sqrt\phi)^2\ge c'\phi(T)$. Integration contradicts the Hellinger bound for $K$ large enough; none of these derivative constants depend on $K$. This proves (12m).

**Interior derivative estimate.** Define $f=(p-\phi)/\sqrt{\phi}$, using the entire Gaussian square root in complex arguments. On $[-T,T]$, $\int |f|^2\le C\delta$ by (12m) and Hellinger. Both the mixture and $f$ are entire: on each bounded complex disk the kernel and every fixed derivative are dominated uniformly in the center by a polynomial times a decaying real Gaussian. Alternatively expand around any real center, where absolute power sums on a fixed disk are dominated by $C\exp[-(y-X)^2/(2a)+C|y-X|]$. For $z=y+\mathrm{i}t$ and $|y|\le T$,
$$
|f(z)|\le C\sqrt{\phi(y)}\,e^{C t^2}
$$
because $|p(z)|\le p(y)e^{t^2/(2a)}$, the marginal Gaussian has the analogous bound, and $|\sqrt{\phi(z)}|\ge\sqrt{\phi(y)}$.

We show that
$$
\int_{|y|\le T-1/T}|f'(y)|^2\,dy\le C T^2\delta . \tag{12n}
$$
Cover the positive half by the intervals $[T-2d,T-d]$ for $d=T/2,T/4,T/8,\ldots$ down to the first $d\le1/T$, and reflect for the negative half. Thus $Td>1/2$ except possibly equality, which is harmless. In an interval with midpoint $c$ use the larger real interval $I_d$ of radius $3d/4$ and the complex circle of radius $d$ about $c$. These lie within the central real strip, with $T-|\operatorname{Re}z|\le 5d/2$ there. Thus the circle bound is
$$
\sup_{|z-c|=d}|f(z)|\le C\sqrt{\delta T}\,\exp(C T d).
$$
This follows from $\phi(T)=K\delta T$ by expanding the Gaussian exponent and using $d\le T/2$. Truncate the Taylor series at degree $m=\lceil C_1 T d\rceil$. On $I_d$ its remainder $f-P$ and $d(f'-P')$ are bounded in magnitude by $C\sqrt{\delta T}\,e^{-T d}$ for a fixed sufficiently large $C_1$. Indeed the circle bound times $d^{-j}$ bounds the coefficient of degree $j$ by integrating against the opposite harmonic. Sum the geometric tails with ratio $3/4$, including the factor $j$ for the derivative; $C_1$ absorbs the growth and polynomial prefactor.

For a polynomial of degree $m$ on $[-1,1]$,
$$
\int_{-1}^1(1-x^2)|P'|^2\,dx\le m(m+1)\int_{-1}^1|P|^2\,dx .
$$
The operator $-((1-x^2)P')'$ is symmetric by integration by parts with zero boundary weight, preserves each degree filtration and has leading multiplier $j(j+1)$ on degree $j$. Orthogonalizing $1,x,\ldots,x^m$ therefore gives eigenpolynomials with just these multipliers: the image is orthogonal to all lower degrees. Expand $P$ in this basis. Rescaling shows that on the original interval of radius $d/2$, the integral of $|P'|^2$ is at most $C T^2\int_{I_d}|P|^2$, because the rescaled weight is bounded below and $m/d\le C T$. Incorporating the two Taylor errors bounds the integral of $|f'|^2$ there by
$$
C T^2\left(\int_{I_d}|f|^2 +\delta T d\, e^{-2 T d}\right).
$$
Here $1/d\le2T$ was used for the derivative remainder. The enlarged intervals have bounded overlap: distance from their corresponding outer endpoint $\pm T$ is between $3d/4$ and $9d/4$. The sum of $T d\,e^{-2Td}$ along either geometric list is bounded by an absolute constant (read from the smallest $d$ upwards). Summing proves (12n).

**Conclusion of (12l).** The mean difference at $y$ is $a\,\partial_y\log r(y)$ by differentiating the two real Gaussian convolutions. On $|y|\le T-1/T$, (12m) gives
$$
\int p\,|\partial_y\log r|^2
\le C\int\left(|f'|^2+T^2|f|^2\right)
\le C\delta\log(e/\delta)
$$
with the first two integrals restricted to this inner interval, using $r=1+f/\sqrt\phi$. Its complement has conditional probability $\le C\delta$: use $p\le2(\sqrt p-\sqrt\phi)^2+2\phi$ and the Gaussian tail bound $C\phi(T-1/T)/(T-1/T)\le C'\phi(T)/T$, obtained by integrating the derivative of the Gaussian. If $\delta\ge\delta_0$ put the entire conditional law into this exceptional set. The total exceptional probability is $O(I)$. Under the actual joint law both conditional means have a bounded exponential moment of their squares by Jensen and the Gaussian marginal. Thus on any event of probability $p_0$ their squared difference costs at most $C p_0\log(e/p_0)$ in expectation: condition the exponential bound on the event and use Jensen again. Finally average the central bound by concavity of $t\log(e/t)$ on $[0,1]$, using $\delta 1_{\{\delta<\delta_0\}}$ with mean at most $I$. This proves (12l). $\square$

For the normalized proper complex additive Gaussian channel of W (first apply J0 for a general correlated pair) the same result holds, with possibly larger constants. For the real part use the auxiliary $(U,\operatorname{Im}Y)$ against $\operatorname{Re}Y$, and conversely for the imaginary part. The extra measurement is independent of that component measurement before seeing $U$. The conditional Markov property holds here since the real and imaginary receiver noises are independent of each other, $X$ and $U$. Each information is bounded by $I(U;Y)$ by the chain rule. The conditional mean without $U$ uses only its own axis. Sum the two inequalities.

#### Adaptive lower bound on the number of reads

As in W1 the full cap implies $\ell=I(W;Y^n)/n\le\varepsilon/b+o(1)$. For each uniform question $J$ independently reveal to an enhanced decoder the sample $Y_J$ and a subset $S_p$ of the remaining samples with iid inclusion probability $p=k/(k+1)$. The chain rule in uniform random order gives
$$
\ell=\int_0^1 E_{J,S_t} I(W,Y_{S_t};Y_J)\,dt .
$$
The identity is the predecessor argument of Q4d using marginal independence of the $Y_i$; the information inside is for fixed indices. The integrand is nondecreasing. Hence $U=(W,S_p,Y_{S_p},J)$ has $I(U;Y_J)\le(k+1)\ell$, since the subset and index themselves are independent of $Y_J$. Also $U-X_J-Y_J$ by the noise law. Apply (12l) and its complex extension. The improvement available with these data is at most $C(k+1)\ell\log(e/((k+1)\ell))$ in the indicated small range.

Pad each original adaptive path to touch exactly $k$ distinct **nontarget** rows, using deterministic unused addresses after the original calls if necessary ($n>k$). The enhanced observer attempts to follow the path, using $Y_J$ directly when needed and checking the mask at each new nontarget address. If any check fails, including a padding check, return $Y_J/(1+s)$; otherwise return the original local decision. Given the entire original data and tape, the event of success is that a fixed set of $k$ addresses is present, hence has probability $p^k\ge e^{-1}$. Thus the original improvement times $p^k$ is achieved in this experiment; no conditioning bias from adaptive success remains. Take the length limit and choose $c_1$ small. This proves the last inequality of (12k).

#### One read attains the logarithmic improvement

A high-frequency test of an auxiliary, made locally decodable without side reads, is more efficient in this regime than simple time sharing. Take $a=c_2\varepsilon$ with small fixed $c_2>0$, $R'=R-2a>0$ and
$$
V=X+N',\quad N'\sim\mathcal{CN}(0,r),\quad
r=\frac{v}{e^{R'}-1},\qquad
M=Y/(1+s).
$$
Take the added noise independent. Given $V$, draw a sign $T$ independently of everything else with conditional mean $\cos(\omega\operatorname{Re} V)$, where
$$
\omega^2=\frac{2\log(1/a)}{v+r},\qquad A=e^{-(v+r)\omega^2/4}=\sqrt a .
$$
The full conditional risk from $Y,V$ is $v e^{-R'}$ by completing the square, at most $b+\varepsilon/2$ for small $c_2,\varepsilon$. Also $I(X;V)-I(Y;V)=\log((v+r)/r)=R'$. Conditional on $Y$, $X-M$ is independent centered proper Gaussian of variance $v$. Integration of the Gaussian characteristic function gives
$$
E[T|Y]=A\cos(\omega\operatorname{Re} M),\qquad
E[(X-M)T|Y]=-\tfrac{v\omega}{2} A\sin(\omega\operatorname{Re}M).
$$
For example the characteristic function of a real variance-$b_1$ Gaussian has derivative $-b_1 t$ times itself by integrating by parts and initial value one; the second identity uses that derivative on the real part of $X-M$. Comparing the sign conditional law to a fair sign and using KL bounded by chi-square as in (12g) gives $I(Y;T)\le A^2=a$. The conditional regression of $X-M$ on $T-E[T|Y]$ is exact since the sign is binary. Its squared norm is
$$
E\frac{|E[(X-M)T|Y]|^2}{1-E[T|Y]^2}
\ \ge\ \frac{v^2\omega^2 a}{8}
\big(1-e^{-\omega^2/(1+s)}\big)
\ \ge\ c\,\varepsilon\log(e/\varepsilon)
$$
for small $\varepsilon$, since $\operatorname{Re}M$ has variance $1/[2(1+s)]$. This is the desired improvement if $T$ is available from the index and $V$ is decoded only at full read.

**Operational justification.** We give the details, since sending an iid sign word literally would generally violate the rate. Temporarily use finite partitions $A_0,B_0,V_0$ of $X,Y,V$, and the auxiliary law
$$
P(X,A_0,B_0)\,P(T,V_0|A_0).
$$
The same symbols $X,A_0,B_0$ in this display have their original joint law. Given $A_0^n$, select $T^n$ with the exponential clocks of Q4b on its conditional product kernel; send its **rank** in clock order relative to the marginal product law $P_T^n$, up to a cap of $\lceil e^{n(I(A_0;T)+\xi)}\rceil$, with one overflow flag. This is a function of the encoder data and public table alone; the decoder can unrank without side information. With independent clocks conditional on that selected word, choose $V_0^n$ from the product kernel given $A_0^n,T^n$ and bin for decoding with $T^n,B_0^n$ at rate $I(A_0;V_0|B_0,T)+2\xi$. Use the second comparator $P(V_0|B_0,T)$ under this **resampled finite auxiliary law**. Analyze both races with the true selected first word, even on a first overflow, averaging over independent clocks, not conditioning on first success; union-bound the two failures. Both failure probabilities vanish: in the first rank formula use the information density $\log[p(T|A_0)/p_T]$, in the second use $\log[p(V_0|A_0,T)/p(V_0|B_0,T)]$. The iid sums divided by $n$ converge in probability to their means by finite variance at fixed partitions. The expected-rank bound conditional on a typical winner and Markov give the first overflow bound and a high-probability rank below $e^{n(I(A_0;V_0|B_0,T)+\xi)}$ for the second; first matching bin then succeeds except for the union bound $e^{-n\xi}$ and atypical events. Words of zero probability can be left out of their clock races. Use bounded decisions and defaults so vanishing failures cost $o(1)$ in risk. The local reader uses only the first rank and the requested side sample. Before the arbitrarily small rate margins the sum rate equals
$$
I(A_0;T,V_0)-I(B_0;V_0|T)
\le I(X;V)-I(B_0;V_0)+I(B_0;T)
$$
by the Markov structure, data processing on the original $(A_0,T,V_0)$ marginal, and the chain rule.

For fixed side and auxiliary partitions, refining $A_0$ makes the displayed finite auxiliary law agree in the limit with the original joint law on the needed variables. Indeed resample $X'$ independently given $A_0$. Then $E|X-X'|^2\to0$ by approximation with bounded rectangular representatives. Couple $V'=X'+N'$ with $V$ using identical fresh noise and the signs by identical uniform draws. Label mismatches vanish since Gaussian rectangular boundaries have probability zero and the conditional sign probability is continuous. This gives convergence of all finite mutual informations on the right and of bounded-decision risks by Cauchy–Schwarz. Now refine the $B_0,V_0$ rectangles. On the original law $I(B_0;T)\le I(Y;T)$ and $I(B_0;V_0)\to I(Y;V)$. For the latter, split Gaussian density versus product density into rectangles. On each growing compact the likelihood ratios are bounded and continuous; cell averages thus recover the integral of the ratio times its log on fixed compact boxes with aligned edges. The remaining contribution is bounded **below** by minus the product-law tail mass divided by $e$, since $x\log x\ge-1/e$. Data processing gives the other direction. Gaussian log ratios are integrable under the joint law. The two conditional predictors above can be approximated by bounded decisions on these refined partitions: clip and restrict to large compacts, where the Gaussian linear predictor and sign regression are continuous with the sign variance at least $1-a$. Choose the fine side and auxiliary partitions first, then the source partition and the coding margins.

The limiting rate is at most $R'+I(Y;T)\le R-a$. Using the available strict rate and full-risk margins and retaining, say, half the sign improvement proves the first inequality of (12k). The zero-read impossibility for any improvement near $v$ follows from W1. This proves W7. The frequency parameter here defines a mathematical coding test, not an extra physical carrier observation. $\square$

<!-- source: stages/M1_edge_list.md -->

### W8. A shorter code for small improvements at growing depth

We next improve the upper estimate in (8a) by a logarithmic factor in its growing-depth regime. Still in analog one-chip W, take $0<\eta\le\eta_0<v-b$, local cap $v-\eta$ and $L_\eta=\log(e/\eta)$. For sufficiently small $\varepsilon>0$,
$$
K^*\le C\left(1+\frac{\eta^2}{\varepsilon^2 L_\eta}\right). \tag{12p}
$$
This combines a list code with W7. This is an achievability bound; the distinction between a block-local design and an arbitrary adaptive decision tree matters for a converse.

**A list auxiliary.** Choose $R'=R-c\varepsilon\ge R/2$ with $c>0$ small so that $v e^{-R'}\le b+\varepsilon/2$. Use the Gaussian auxiliary $V$ of W7 with this $R'$. Take blocks of $m$ iid rows, abbreviating the words by $X,Y,V$. Plant $V$ in an ordered list $T$ of length $N_0$ at a uniform hidden position. Fill all other positions with independent words from its marginal law $P_V$, independent of the planted triple. The local reader is to get $T$ from the message and use the $m$ entries of $Y$; the full reader also recovers $V$.

For these ideal predictions the required rate per block is at most
$$
mR'+I(Y;T)
$$
up to arbitrarily small margins. This is the same operational argument as W7, with the sign replaced by a list: first quantize $T$ itself to finitely many rectangles in its finite block dimension. On the original joint law, $X-V-T$ and $I(Y;Q T)\le I(Y;T)$. With finite side and refinement partitions the W7 inequality therefore bounds the sum rate by $I(X;V)-I(QY;QV)+I(Y;T)$ in the limit of source refinement. The first two terms tend in difference to $mR'$ by the same Gaussian rectangular argument. For the resampling coupling keep the planted position and filling words, use the same $N'$ on the resampled source, and note that all cell boundaries have zero probability. Local and full conditional means are approximable in squared mean by bounded rectangular functions of their inputs: for the full one use linear regression; locally average the regressions at list members with weights proportional to the strictly positive Gaussian likelihood ratios below, by Bayes' formula. This function is continuous on compacts and square integrable by conditional Jensen. This proves the stated rates with small risk margins via two clock races across many independent blocks. Operationally the two recoveries concern **finite labels** with arbitrarily small approximation error, not exact real values. The singularity of $(V,T)$ would make $I(V;T)$ infinite; neither race uses it. The block count tends to infinity with $m,N_0$ and partitions fixed. The planted position is **not** given to the local decoder. The list may be exponentially long.

Write $i(y,z)=\log(dP_{Y,V}/d(P_Y P_V))(y,z)$. The density ratio of $(Y,T)$ to its product law is
$N_0^{-1}\sum_j e^{i(Y,T_j)}$
because the planted position is uniform. Conditional on the planted pair, the other ratios have mean one. Jensen gives
$$
I(Y;T)\le E\log(1+\exp(i(Y,V))/N_0). \tag{12q}
$$
Let $J=-\log(1-\rho^2)$, $\rho=1/\sqrt{(1+r)(1+s)}$ and $r=v/(e^{R'}-1)$. The information density under the planted joint law is $mJ+Z$ with
$$
Z=\rho\sum_{j=1}^m(E_j-F_j),\qquad E_j,F_j\ \text{independent mean-one exponentials}.
$$
Indeed after normalizing both variables, the sum and difference axes divided by $\sqrt{2}$ have independent proper variances $1+\rho,1-\rho$. The Gaussian log density ratio is the determinant term plus $\rho$ times the difference of the standardized squared magnitudes on these axes. Here $\rho$ lies in a fixed compact subinterval of $(0,1)$.

**Quantile estimate.** For $0<p\le1/4$, put $B=\log(e/p)$ and take $m\ge C_0 B$. Let $\Psi(x)=P(Z\ge x)$ and choose $t>0$ with $\Psi(t)=p$. We claim
$$
E\log(1+2 e^{Z-t})\le C p\sqrt{m/B}. \tag{12r}
$$
Here is a proof with constants uniform on the stated compact range of $\rho$; $C_0$ need not stay bounded as $\rho\downarrow0$. The density of each difference after scaling is $e^{-|x|/\rho}/(2\rho)$ by integration. It is positive and log concave; so are its convolutions. For clarity, a positive continuous log concave $f$ has nonnegative two-by-two minors of $f(x-y)$ on increasing pairs of row and column indices: the two diagonal arguments are between the off-diagonal extremes with the same sum. The converse follows by taking equal gaps to get midpoint concavity of the log and then iterating and using continuity. The minors for a convolution kernel are integrals over $z_1<z_2$ of the products of the corresponding two minors for $f(x-z)$ and $g(z-y)$, by expanding the determinant and exchanging integration variables on half the plane. This proves the convolution assertion. For a positive log concave density $f$, $f(x+u)/f(x)$ decreases in $x$ for $u\ge0$ by the same inequality. Integrating over $u\ge0$ shows $\Psi(x)/f(x)$ is nonincreasing, so $(\log\Psi)'=-f/\Psi$ is nonincreasing. The tail is log concave too.

The moment generating function $(1-\rho^2 z^2)^{-m}$ has log at most $C m z^2$ for small real $z$. Markov with $z$ proportional to $\sqrt{B/m}$ gives $t\le C\sqrt{m B}$. Concavity of $\log\Psi$ and $\Psi(0)=1/2$ imply
$$
\Psi(t+u)\le p\,e^{-u\log(1/(2p))/t},\qquad u\ge0.
$$
Hence $E(Z-t)_+\le C p\sqrt{m/B}$.

We also need an **upper** hazard bound up to $t$. Choose small fixed $a>0$ and change just the $E_j$ to exponential means $1+2a/\rho$. The altered sum has mean $2am$ and variance $\le C m$. Its probability of $Z\ge am$ is at least $1/2$ for large $m$ by Chebyshev. The divergence from the old law is $m(2a/\rho-\log(1+2a/\rho))\le C a^2 m$ by direct integration. Applying the binary KL comparison of W3 shows $-\log\Psi(am)\le 2C a^2m+2\log2\le am/4$ for small enough fixed $a$ and large $m$. Enlarge $C_0$ so $t\le am/2$. For $x\le t$, convexity of $-\log\Psi$ bounds its derivative by the secant to $am$, hence by $1/2$. Thus $\Psi(t-u)\le p e^{u/2}$ for $u\ge0$. In particular
$$
E[e^{Z-t}1_{\{Z<t\}}]\le\int_0^\infty e^{-u}\Psi(t-u)\,du\le 2p .
$$
The first inequality follows by writing the exponential as an integral from $t-Z$ to infinity on this event. Above $t$ the logarithm in (12r) is at most $\log 3+Z-t$, and below it at most $2e^{Z-t}$. This proves (12r).

**Local gain.** Set $N_0=\lfloor e^{mJ+t}\rfloor$. By (12q)–(12r), the extra rate per coordinate is at most $C p/\sqrt{m B}$. Put
$$
U(y,z)=E[X|Y=y,V=z]-E[X|Y=y],\qquad
D(y,z)=U(y,z)\,1_{\{i(y,z)\ge mJ+t\}}.
$$
Here $U(Y,V)$ is a centered proper Gaussian word of component variance $g=v(1-e^{-R'})$ by linear regression and the difference of risks. With $D_* = E\|D(Y,V)\|^2$, one has $D_*\ge mg p/4$: the probability of $\|U\|^2<mg/2$ is at most $(e^{1/2}/2)^m$ by Markov on the exponential of minus the standardized energy. Choose $C_0$ so this is at most $p/2$. No independence from the information density is used.

To see that the local reader actually benefits from the rare event, take the list statistic
$$
H(Y,T)=\sum_{j=1}^{N_0}D(Y,T_j)-
(N_0-1)\int D(Y,z)\,dP_V(z).
$$
Conditionally on the planted pair and position the centered filling terms have mean zero and are independent. Hence $E\operatorname{Re}\langle U(Y,V),H(Y,T)\rangle=D_*$. Their total squared norm in expectation is at most
$$
(N_0-1) E_{P_Y P_V}\|D(Y,V)\|^2
\le (N_0-1)e^{-mJ-t} D_*\le D_*
$$
by the density-ratio threshold. Therefore $E\|H\|^2\le 2D_*$. The improvement over $E[X|Y]$ from adding $H/2$ to this estimator is at least $D_*/(2m)$ per coordinate, since its cross term with $X-E[X|Y]$ equals the one with $U$. The conditional mean given the list is at least as good. There is no requirement that the reader correctly identify the planted position on all other events.

Take $p=16\eta/[v(1-e^{-R/2})]$ for small enough $\eta$ that $p\le1/4$. Then the ideal local gain is at least $2\eta$. Since $B$ and $L_\eta$ are comparable, choosing $m$ the ceiling of a large constant times $L_\eta+\eta^2/(\varepsilon^2 L_\eta)$ both meets $m\ge C_0 B$ and makes the extra rate less than $c\varepsilon/2$. The strict margins absorb finite partitions and coding errors. For larger $\eta$ up to $\eta_0$, use W4 with a fixed positive local excess bounded below by $v-b-\eta_0$. Finally if $\eta/\varepsilon\le c' L_\eta$, one read suffices by W7 for small enough $c'$: either $\eta\le\varepsilon$ or $L_\eta\le\log(e/\varepsilon)$. Otherwise $L_\eta\le (c')^{-2}\eta^2/(\varepsilon^2 L_\eta)$, so the first term of the list depth can be absorbed. This proves (12p). $\square$

<!-- source: stages/M1_packets.md -->

### W9. A dimension-sensitive reverse smoothing bound and a sharp packet law

For streaming archives it is natural that a contiguous or otherwise designated packet of side samples is the unit of local computation. Here we can match W8 also in the logarithm. The proof needs a stronger estimate than applying a one-dimensional bound separately in every coordinate.

**Packet experiment.** Use analog one-chip W. Consider ordinary local trees of depth at most $k$ for which all the output coordinates admit the following *additional description*. Given $W$, visit disjoint nonempty packets of at most $k$ fresh rows until every row has been visited. Choose the next packet from the history **before** its fresh values arrive. The outputs at its rows must be determined by then or upon reading that packet, with no future data. Past values may be used in this description, for free; this is a relaxation for the lower bound, not an extra way of answering the original local questions. A fixed partition with arbitrary adaptive computation inside each packet suffices. So do some cross-packet dependencies, including heavily reused earlier rows. General per-question trees with cyclic dependencies need not admit this description. Let $K_{\mathrm{pkt}}$ impose both the usual hard local cap and the packet description.

**Packet law.** Under the W6 restrictions there is a constant $C$ such that for small $\varepsilon$,
$$
\eta\le C\varepsilon\big(L_\eta+\sqrt{K_{\mathrm{pkt}} L_\eta}\big).
\tag{12s}
$$
In particular for $\eta\ge C_1\varepsilon L_\eta$ with a sufficiently large fixed $C_1$,
$$
K_{\mathrm{pkt}}\asymp \eta^2/(\varepsilon^2 L_\eta).
$$
For $\eta\le c_1\varepsilon L_\eta$ with sufficiently small fixed $c_1$ a single read suffices. Equivalently the best improvement at packet size $k$ is of order
$\varepsilon[\log(e/\varepsilon)+\sqrt{k\log(e/(\varepsilon\sqrt k))}]$
when $k\ge1$ and $\varepsilon\sqrt{k}$ is sufficiently small. No assertion of the optimal constants at the crossover is needed. W7 and W8 use fixed packets, including when the refinement index is global. We first give the analytic estimate for the converse.

#### A reverse estimate at positive Gaussian smoothing time

Write $\gamma$ for standard real Gaussian measure on $\mathbb R^d$, $d\ge1$, and set
$$
Y_t=\rho X+\beta Z,\quad \rho=e^{-t},\quad \beta=\sqrt{1-\rho^2},\quad Z\sim\gamma
$$
with $Z$ independent of **any** finite-second-moment input $X$. At fixed $t_0>0$ put $r=dP_{Y_{t_0}}/d\gamma$, $D=\int r\log r\,d\gamma$, $J=\int |\nabla\log r|^2r\,d\gamma$. For every $L\ge1$, with a constant depending only on $t_0$,
$$
J\le C\left[(\sqrt{dL}+L)D+d e^{-L}\right].
\tag{12t}
$$
In particular the dimension factor for a fixed non-negligible **per-coordinate** improvement is of order $\sqrt d$, not $d$. The error $d e^{-L}$ is part of the estimate. We prove (12t) without a log-concavity or bounded-likelihood hypothesis on the input.

**Removing large inputs.** Let $N=d+L$, and use $Y=Y_{t_0}$ here. For a sufficiently large constant $K$,
$$
E[|Y|^2 1_{\{|Y|^2>KN\}}]\le C D+C e^{-6N}.
$$
Indeed for a real function $f$ one has $E f(Y)\le D+\log\int e^f d\gamma$ by comparing to the probability proportional to $e^f d\gamma$. Use $f=|y|^2 1_{\{|y|^2>KN\}}/8$; the excess of the exponential integral over one is at most $e^{-KN/8}\int e^{|y|^2/4}d\gamma=e^{-KN/8}2^{d/2}$. All integrals are legitimate by the second moment and Gaussian smoothing (the density is bounded, and bounded below by a Gaussian envelope using positive input mass in a fixed ball).

Take $B=\{|X|^2>K'N\}$ with $K'$ sufficiently large depending on $t_0,K$. Given $X$ in $B$, with probability at least $1/2$ one has $|\beta Z|\le\rho |X|/2$ by Markov on $|Z|^2$, giving $|Y|\ge\rho|X|/2>\sqrt{KN}$. Thus with $p=P(B)$,
$$
E[|X|^2 1_B]+Np\le C D+C e^{-6N}.
$$
For any input distribution the score relative to $\gamma$ is the conditional expectation of $Y-Z/\beta$ given $Y$, by differentiating the Gaussian convolution. Relative Fisher information $J$ is convex in mixtures: apply conditional Jensen after including the mixture label. Hence the bad part contributes at most $C E[|X|^2 1_B]+Cdp$ to the upper bound. If $p<1$, the remaining part has divergence $D_g$ with
$(1-p)D_g\le D+H_{\mathrm{bin}}(p)$
by the KL chain rule for the mixture. The binary entropy is at most $6Np+e^{-6N}$ by comparison to a Bernoulli law with odds $e^{-6N}$. We may therefore prove (12t) for laws supported on $|X|^2\le K'N$, with the same $d,L$, and average back: the extra terms $(\sqrt{dL}+L)e^{-6N}$ are absorbed in $C d e^{-L}$. The case $p=1$ needs only the bad part.

**Two derivative controls.** For the remaining proof let $r=r_t$ vary on $t_0/2\le t\le t_0$, $\mathcal L=\nabla^2-y\cdot\nabla$ where $\nabla^2$ denotes the Laplacian. Define $V=\mathcal L r/r$ and $Q=\nabla\log r$. Differentiating the conditional Gaussian density divided by the standard one gives
$$
\begin{split}
\partial_t r&=\mathcal L r,\\
V(Y_t)&=E\left[\frac{\rho^2}{\beta^2}(|Z|^2-d)-\frac{\rho}{\beta}X\cdot Z\ \middle|\ Y_t\right],\\
Q(Y_t)&=E[Y_t-Z/\beta\mid Y_t].
\end{split}\tag{12u}
$$
Indeed the mean has derivative $-\rho X$ and variance derivative $2\rho^2$; taking the spatial derivatives of the kernel gives the same generator. All following integrations by parts use
$\int a\mathcal L b\,d\gamma=-\int\nabla a\cdot\nabla b\,d\gamma$
by differentiating the Gaussian density. Bounded input support and $\rho,\beta$ bounded away from zero ensure Gaussian tails (times polynomials) for the likelihood ratio and its required derivatives at infinity for each fixed $d,L$, uniformly on the time interval: its quadratic coefficient in the exponent is $-\rho^2/(2\beta^2)$ and the linear coefficient is bounded. Thus differentiation and the boundary terms below are justified. Bounded piecewise smooth Lipschitz truncations in this identity can be replaced by smooth approximations, or integrated along each coordinate: the derivative of a smooth scalar function vanishes almost everywhere on a level set, since a nonzero partial derivative makes that level isolated on the corresponding line.

Write $P_t=r_t\gamma$. Uniformly in this interval, for $u\ge1$ and a sufficiently large constant $C_0$,
$$
P_t\{|V|>C_0(\sqrt{Nu}+u)\}+P_t\{|Q|^2>C_0(N+u)\}\le 4e^{-u}.
\tag{12v}
$$
For $V$ use conditional Jensen on exponentials, then Cauchy–Schwarz on the two terms in (12u). The centered square norm has log moment generating function $-dz-\tfrac d2\log(1-2z)\le C d z^2$ for small real $|z|$. The linear term conditional on $X$ is centered Gaussian with variance at most $C N$. Thus $\log E_{P_t} e^{zV}\le C N z^2$ for small $|z|$. Apply exponential Markov to both signs with $|z|$ a sufficiently small multiple of $\min(1,\sqrt{u/N})$. For $Q$ use conditional Jensen on $e^{c|\cdot|^2}$ and the bound $|Y_t-Z/\beta|^2\le C(N+|Z|^2)$, yielding (12v) for small $c>0$. Integration of (12v) gives
$$
\|V\|_{L^4(P_t)}\le C\sqrt N,\qquad
\||Q|^2\|_{L^4(P_t)}\le C N .
$$
For example partition the tails into integer levels $u=j$ and sum the fourth powers of the next thresholds times $4e^{-j}$.

**The part away from ratio one.** Work at $t=t_0$, set $A=C_2(\sqrt{dL}+L)$ with a large constant, and put $\Phi(r)=r\log r-r+1$. Then
$$
\int_{\{r<1/2\ {\mathrm{or}}\ r>2\}} |Q|^2\,dP_t
\le C A D+C d e^{-L}. \tag{12w}
$$
To prove it, take $\psi(r)$ equal to $\log(2r)$ below $1/2$, zero on $[1/2,2]$ and $\log(r/2)$ above 2, clipped to $[-A,A]$. Then $r|\psi(r)|\le C\Phi(r)$, by the limits at zero and infinity and continuity elsewhere off the zero interval. On the two unclipped open pieces $\psi'=1/r$, so the Fisher integral there is
$$
-\int \psi(r)\mathcal L r\,d\gamma=-E_{P_t}\psi(r)V
\le C A D + A E_{P_t}[|V|1_{\{|V|>A\}}].
$$
Use (12v) at $u=16L$ and Cauchy–Schwarz. With large enough $C_2$, the last term is at most $C A\sqrt N e^{-8L}\le C d e^{-L}$, since $N\le d(1+L)$.

On the low clipped set $P_t(r\le e^{-A}/2)\le e^{-A}/2$; on the high one $P_t(r\ge2e^A)\le C D/A$ since $\Phi(r)\ge c A r$ there. Use $|Q|^2\le C N$ except on a set with integral of $|Q|^2$ at most $C N e^{-8L}$, by the same tail argument. Since $N\le C A^2$, the total clipped contribution also satisfies (12w).

**The central part: a truncated energy with a backward growth test.** A direct bound on $\int|V|$ loses the small factor $D$. Instead take a smooth convex $f$ equal to $(r-1)^2$ on $[0,2]$ and affine above 3, with $f''$ decreasing from 2 to 0 on $[2,3]$ and bounded $f'''$. Such a taper is obtained by integrating a nonnegative smooth bump of total mass two and then integrating twice with the prescribed value and first derivative at 2. We have $0\le f\le C\Phi$, $f\le C(1+r)$ and $f\ge c r$ on $r>2$, by the Taylor expansion at one and the linear growth at infinity. Put
$$
\begin{split}
M&=L+\log d,\quad a=C_3(\sqrt{dM}+M),\quad \delta=e^{-2M},\\
H(t)&=\delta+\int f(r_t)d\gamma,\qquad
B(t)=\delta+\int_{r_t>2} f(r_t)d\gamma .
\end{split}
$$
Here $\delta\le B\le H\le C$ uniformly since $\int r_t d\gamma=1$. We show
$$
-H'(t_0)\le C a H(t_0). \tag{12x}
$$
The extra $\log d$ is harmless on the central part only, as checked below.

Differentiation, (12u) and two integrations by parts give
$$
\begin{split}
H'&=\int f'(r)\mathcal Lr\,d\gamma=-\int f''(r)|\nabla r|^2d\gamma,\\
H''&=2\int f''(r)(\mathcal L r)^2 d\gamma+
 \int f'''(r)|\nabla r|^2\mathcal Lr\,d\gamma .
\end{split}
$$
For the second equality for $H''$, move $\mathcal L$ in $\int f'(r)\mathcal L^2 r$ to $f'$ and use $\mathcal L f'(r)= f''(r)\mathcal Lr+ f'''(r)|\nabla r|^2$.

By (12v) with $u=32M$, taking $C_3$ large enough, the probability of $|V|>a$ under $P_t$ is at most $4e^{-32M}$. Hence
$$
E_{P_t}|V|1_{\{r>2\}}\le C a B,\qquad
E_{P_t}|Q|^2|V|1_{\{|V|>a\}}\le C a^2 B .
$$
For the first use $P_t(r>2)\le C B$, and Cauchy–Schwarz on the tail, costing $C\sqrt N e^{-16M}$. For the second use Hölder with exponents $4,4,2$, costing $C N^{3/2} e^{-16M}$. Both remainders are absorbed using $N=d+L\le 2e^M$ and $B\ge e^{-2M}$. Thus the $r>2$ contribution to $H'$ has magnitude at most $C a B$ by bounded $f'$. Moreover,
$$
\int_{2<r<3}|\nabla r|^2d\gamma=-\int \min(1,(r-2)_+)\,\mathcal Lr\,d\gamma\le C a B .
$$
On this strip $|\mathcal L r|=r|V|\le3a$ unless $|V|>a$, where the second tail estimate bounds the integrated remainder, since $|\nabla r|=r|Q|$. This shows that the entire $f'''$ term has magnitude at most $C a^2 B$.

Let $U=2\int_{r\le2}(r-1)\mathcal Lr\,d\gamma$ and $W_2=4\int_{r\le2}(\mathcal Lr)^2d\gamma$. It follows that
$$
|H'-U|\le C a B,\qquad
U^2\le (H-B) W_2,\qquad H''\ge W_2-C a^2 B .
$$
The middle inequality is Cauchy–Schwarz. Put $E=-H'/H\ge0$. Whenever $E>C_4 a$ for a sufficiently large constant $C_4$, we have $H>B$ and $|U|\ge E H-C a B\ge E(H-B/4)$. Consequently
$$
H''\ge E^2(H-B/4)^2/(H-B)-C a^2 B\ge E^2 H
$$
because $(H-B/4)^2\ge(H-B)(H+B/2)$ and $C_4$ can be enlarged. Thus $E'=E^2-H''/H\le0$ throughout the open set $E>C_4 a$. If $E(t_0)>C_4 a$, it was at least as large on the whole interval back to $t_0/2$ by continuity (its component cannot have a left endpoint with value $C_4a$). Hence
$$
(t_0/2)E(t_0)\le\log H(t_0/2)-\log H(t_0)\le C+2M\le C'a .
$$
The other case needs no integration. This proves (12x).

On $1/2\le r\le2$, $|\nabla r|^2/r\le 2|\nabla r|^2$, so (12x) bounds this remaining Fisher integral by $Ca[\delta+\min(1,D)]$. The $\delta$ term is at most $C d e^{-L}$. If $\log d\le4L$ then $a\le C A$. Otherwise $a\le C d^{3/4}\le C d e^{-L}$ by $\log d\le C\sqrt d$ and $d>e^{4L}$. This is why the uniform ceiling on the **central** energy mattered. Combining with (12w) and restoring the truncated inputs completes the proof of (12t). $\square$

#### Application under adaptive packet ordering

Use real coordinates $\sqrt2(\operatorname{Re}X_i,\operatorname{Im}X_i)$ and correspondingly scale $Y_i$ by $\sqrt{2/(1+s)}$. Thus the unconditioned real measurements are standard Gaussian, and (12u) applies at $\rho=1/\sqrt{1+s}$. Condition on $W$ and the revealed history immediately before the next packet. Its index set is now fixed; its hidden inputs need not have a Gaussian conditional law. Its **fresh noise** is independent standard after normalization, because none of those indices has been visited and the decision rules use no future observations. Equivalently the history likelihood conditional on the source uses only the already read noises. The single-packet conditional improvement summed over its complex coordinates, compared to $Y_i/(1+s)$, is at most
$$
\frac{\beta^4}{2\rho^2}\,J .
$$
Indeed (12u) gives $Q(y)=(\rho/\beta^2)(E[X_{\mathrm{real}}|y,\mathrm{history}]-\rho y)$ in the packet law. Projection onto that conditional mean improves on the usual estimate by the squared difference, with the factor $1/2$ for returning to complex units. This argument compares **actual risks averaged over histories**; it does not assume a constant conditional risk of the baseline inside every packet.

The conditional divergences in (12t), summed over packets in expectation, equal $I(W;Y^n)$ exactly. Compare the joint law to its product of the $W$ marginal and the independent Gaussian word. The adaptive transcript of the entire visit is invertible given $W$, since it visits every row exactly once. Under the product law each packet given the past has the fresh standard Gaussian law. The log likelihood splits into the sum of packet log likelihoods (pad by empty terminal steps through $n$). Thus $d\le 2k$, $\sum d=2n$, and W1 gives for every $L\ge1$
$$
\eta\le C[(\sqrt{kL}+L)\varepsilon+ e^{-L}]
$$
after the length limit. Take $L=\log(C'/\eta)$ with a sufficiently large fixed $C'$ and absorb the final term into $\eta/2$. This proves (12s) and hence the depth comparison by W8. One read at small improvement follows from W7 as in the last step of W8; zero reads are excluded by W1.

For the improvement formulation let $x=\varepsilon\sqrt k$, $J_x=\log(e/x)$, $J_\varepsilon=\log(e/\varepsilon)$. In the last upper estimate take $L=J_x$ to get $C(\varepsilon J_\varepsilon+x\sqrt{J_x})$. It holds also for the optimal improvement (the analytic estimate itself did not require an improvement cap). W7 supplies the first term in order. For large enough $k$ take $\eta=c x\sqrt{J_x}$ with $c$ small. Then $L_\eta\ge J_x/2$ for small $x$ and W8 gives a depth at most $C(1+2c^2 k)\le k$ after choosing $c$ and the lower cutoff on $k$. For bounded $k$ the first term already suffices. The larger of the two gains is at least half their sum. This proves the claimed equivalence. $\square$

**Sharp dimension factor.** For example fix a positive local improvement strictly below $v-b$. In W4 take $k$-row blocks with $k$ of order $\varepsilon^{-2}$; every packet for the local rule is one such block. With $d=2k$, the packet proof gives, averaging over all packet histories and a uniform block, $E J\ge c d$ and $E D\le C d\varepsilon$ for sufficiently long multiples. Thus some conditional law has $J-c' D/\varepsilon\ge c d/2$ for a sufficiently small fixed $c'>0$. Its $D$ cannot be zero by equality of the smooth densities at zero divergence. This witnesses $J/D\gtrsim\sqrt d$ with $J/d$ bounded below, even among the conditional packet experiments. The dimension dependence in (12t) cannot generally be replaced by a fixed constant at a fixed large $L$.

This argument uses a chain rule for **disjoint fresh** visits, not for a collection of overlapping per-question transcripts. Summing the entropies of such transcripts without an overlap argument would double-count the same evidence. The general adaptive result of W6 therefore remains separate.

<!-- source: stages/M1_gauge.md -->

### G2. Unknown continuous gain, phase, delay and carrier with noisy calibration

In G2 and G3 the quantifiers are **one** nuisance-blind encoder and one nuisance-blind decoder for each budget, then the supremum of each expected risk over nuisance values, then optimization over those common maps. This is not the supremum of pointwise infima. Public randomness remains independent of both the signals and the nuisance.

Here is a second, fixed-clock realization. In contrast to a coordinate change, **add noise after the unknown gain**. This theorem uses an explicit pilot resource. It is not synchronization on arbitrary anonymous input.

At successive distinct integer ticks $j$ transmit disjoint pulses with complex coefficients $u_{ip}X_i$ in the W experiment, in consecutive groups of $P$ ticks. The known shape at tick $j$ equals $\exp(i\kappa_j t)$ at local time $|t|\le U$, vanishes for $|t|\ge1/2$, with $U<1/2$, $|\kappa_j|\le K_0$; any bounded continuation between suffices. Under G1, for $|u|\le U$ (delay, distinct from the chip vector $u_i$), the fixed-clock observed samples are exactly
$$
C_{ip}=g e^{i(\phi+\omega j-\kappa_j u)}u_{ip}X_i+Z_{ip},\qquad
1\le g\le g_{\max},\quad \omega,\phi\in\mathbb R.
$$
The ideal encoder sees the pre-channel Gaussian $X$ only. The target is $X_J$. Require both risks uniformly over these nuisance parameters. The lower gain normalizes the worst SNR. The group action itself is not restricted to a compact group; the **uniform performance assertion** has the stated gain and timing restrictions.

Specify the calibration port as follows. Known, independently noisy training replicas at requested integer ticks have means $g e^{i(\phi+\omega j)}$. A timing mark yields two magnitude-bearing means $g e^{i\phi}e^{-u^2}$ and $g e^{i(\phi+\omega)}e^{-(1-u)^2}$, from a Gaussian pulse on a separate track. Noises are independent proper variance $s$ as in W. Every independent complex replica inspected costs a read; there is no free rereading for a second noise draw. One can stock $n$ replicas at each required anchor for length $n$ (this growing stock is the version assumed below; local inspection still has a hard finite budget). This is *extra acquisition*, not an inference that a single over-the-air sequence supplies the bank. Only data symbols count in $nR$ and only inspected samples count toward the query budget; full read has access to the stocked bank. An unmarked slip beyond the guard is not covered.

**Theorem G2.** Under these assumptions the analog order for $K^*$ in W (not the fixed-depth W5 curve) holds uniformly for flat chips, with constants also depending on the fixed hardware bounds. In particular a global CFO over long records does not by itself shift the exponent.

**Proof.** Give the nuisance to the reader and restrict to $g=1$, zero offsets. The independent training cannot improve W3, which permits independent coins. This gives necessity. For sufficiency use the same block length $m$ and code as W4, with a sufficiently large constant. A local reader needs a phase prediction over one block of $D=mP$ consecutive ticks, not extrapolation from the beginning of the entire archive. The following calibration bounds are explicit in aperture.

An average of $q$ replicas misses its complex mean by more than $a$ with probability $e^{-qa^2/s}$ by integrating the circular Gaussian density. For a modulus at least $b_0>0$, an error $a\le b_0/2$ changes its log magnitude by at most $2a/b_0$ (integrate $1/t$) and its argument modulo the circle by at most $\pi a/b_0$ (unit normalization changes the chord by $\le2a/b_0$ and the smaller arc is at most $\pi/2$ times the chord). The log magnitude ratio of the two marks is $2u-1$; their moduli are at least $e^{-(1+U)^2}$. Thus delay, log gain and phase at the block origin $j_0$ are estimated to errors $O(a)$ with $O(a^{-2}\log(e/p))$ reads at failure probability $O(p)$. Clip the gain to its allowed interval.

For frequency use differences to $j_0$ at baselines $2^j,\ 0\le j\le L$ on the pilot track (also stocked at the last required tick even if beyond the data record), $L=\lceil\log_2(\max(1,D))\rceil$. Obtain each wrapped difference within $\pi/8$ using $O(\log((L+2)/p))$ reads per scale, and the last one within $a<\pi/8$ using $O(a^{-2}\log(e/p))$ reads. Use the union bound with the reference phase measured to both tolerances. At the first level choose any lift, defining the representative of $\omega$ up to $2\pi$; at the next level lift the measured angle nearest twice the previous lift. The correct continuation is within $2\pi/8+\pi/8<\pi$ and all other lifts are farther. Induction gives a frequency error at most $a/2^L$ modulo $2\pi$. Hence the phase error throughout the block, including the known pulse slope times the delay error, is $O((1+K_0)a)$ independent of the absolute time. The cost is
$$
O\big(a^{-2}\log(e/p)+(1+\log D)\log((2+\log D)/p)\big). \tag{13}
$$
All counts are preassigned, not average stopping times. The phase lifts are used only at integer ticks.

Derotate by the estimates, divide by $\hat g\ge1$, and add independent synthetic proper noise of variance $s(1-\hat g^{-2})$ per chip. Conditioned on the pilots the total noise remains iid proper variance $s$. After the matched sum the side symbols equal $q_i X_i+Z_i$, with $|q_i-1|\le C a$ on success, and $|q_i|\le g_{\max}$ always. Indeed $q_i$ is a convex combination with weights $|u_{ip}|^2$ of the gain ratios times residual unit phases. Synthetic randomness may be a separate independent part of the reader's tape. Compare to the same-noise ideal $B=X+Z$ in W4. On $\|X\|/\sqrt m\le2$ the normalized side-vector discrepancy is at most $2Ca$. Off this norm bound the probability is exponentially small in $m$ by W4 step 1. On the additional event $\|B\|/\sqrt m\ge\sqrt{1+s}/2$, the change of **every** cosine with a candidate is at most $8Ca/\sqrt{1+s}$ by normalization. Thus in step 4 the lower threshold for the ideal winning cosine and the count threshold for competing ideal cosines need together be lowered by only $O(a)$. Choose $a$ a sufficiently small fixed multiple of $z$ so the loss in cap exponent is still smaller than half the available rate gap (apply (8)'s proof at $y=z/2$ with smaller $\kappa$). The same exponential bound on local bin collision follows. On good calibration the recovered linear prediction changes in normalized $L^2$ by $O(a)$, by its bounded coefficient on $B$. On bad calibration conditional second moments of target and predictions, averaged over a uniform position in the block using one block calibration and decoding rule, are uniformly bounded since the nuisance estimates are clipped, pilots are independent of the data and all codewords have fixed norm. Thus the additional expected risk is $O(a+p)$ besides the collision term. Choose $p$ a small multiple of $\tau$ and shrink the constant in $a$ appropriately. Formula (13) is $O(mP)$: $\log(e/\tau)\le C m$, $1+\log D\le C\sqrt D$, and $(1+\log D)\log(2+\log D)\le C D$; more directly $(1+\log D)\log(e/\tau)\le C D$ since $\log(e/\tau)\le C(1+\log m)$ from $m\ge c\tau^{-2}$. This proves the local budget.

For the **full** decoder repeat the calibration at each block with all available replicas, using a deterministic number tending to infinity; the unwrapping error probability and mean coefficient error tend uniformly to zero for each fixed $m,P$. One must not assume that every block succeeds simultaneously. Conditional on the pilot estimates the blocks have independent data, codebooks and first labels. The expected within-bin log rank differs from its ideal expectation by $o_n(1)$ per block uniformly: couple with the same noise as above, use bounded $\log L_{\mathrm{code}}$ (log codebook size) for fixed $m$, and note that all ranking ties between the finitely many distinct random candidates have probability zero under a nonsingular Gaussian side vector. More explicitly the probability of any ideal pairwise score gap below $\xi$ tends to zero as $\xi\downarrow0$ by a finite union, while the vector perturbation exceeds $\xi$ with uniformly vanishing probability for fixed $\xi$. Average these bounds over pilots. Conditional variance of the block average is $O_m(1/q)$ for $q$ blocks; the conditional mean's absolute deviation from its ideal value tends to zero in expectation by the same coupling applied conditionally and then averaged. The one-unit margin in W4's rank budget therefore still works. The linear-risk change tends to zero by the uniform moment bound and the vanishing gain and phase errors. This proves both caps with the same index. $\square$

### G2s. A single interleaved pilot stream, including raw finite ADC

The replica bank is unnecessary for this explicit pulse design. In each of $D$ consecutive groups use **three different ticks**, with two known training symbols followed by one W chip. The thermal noises of all ticks are independent of each other and the source, proper variance $s$. In global group $j$ the three noiseless means are
$$
p_j=g e^{i(\phi+3j\omega)},\qquad e^{u+i\omega}p_j,\qquad
e^{2i\omega-i\kappa_j u}p_j u_{ip}X_i. \tag{13a}
$$
These are realizable by the same disjoint pulses as G2 with local shapes $1,e^{-t},e^{i\kappa_j t}$ on the guard. There are exactly $3nP$ observations, not an arbitrarily replicated oracle. The pilot energy and time overhead are real resources. Addressing is by known integer tick, not blind packet detection. The nuisance, encoder, target and minimax quantifiers are as in G2.

Use either analog samples or the following finite ADC. The encoder observes $Q_\Delta X$ as in Q1; the reader sees separately quantized **raw ticks before calibration**, not de-rotated analog ticks. Use the same square step and enlarge the squared cutoff to $100(1+s+g_{\max}^2 e^{2U})\log(1/\Delta)$ for all coordinates. Use $d_q=\Delta^2/6$ with zero for analog.

**Theorem G2s.** In the analog experiment the order for $K^*$ in W (not W5 or W6) holds for flat chips, uniformly in $P$ with the fixed guard and hardware bounds. For fixed $P$ and fixed chip vector, the minimax full endpoint has expansion (9) as $\Delta\to0$ (not an assertion of equality to (12) for each mesh), and both strict relative margin assertions of Q1 apply (the matching read lower bound is for flat chips). This is a risk statement for a noisy acquisition design, **not** an exact permutation action on ADC labels.

**Proof, calibration.** Replace each raw label by its midpoint, or by the last boundary on an overflowing axis. For a real normal observation with mean in a fixed compact and variance bounded above and away from zero, let $r$ be the resulting rounding error (rounded minus input). In these applications
$$
E r=o(d_q),\qquad E[r T]=o(d_q),\qquad E r^2=d_q/2+o(d_q)
$$
uniformly, where $T$ is the unrounded real input. Indeed, for the density or density times the argument, say $f$, integration of $-(t-c)f(t)$ over each interval centered at $c$ gives $-\Delta^3 f'(c)/12$ with total remainder $O(\Delta^3)$, by Taylor's theorem and the summable Gaussian envelope of second derivatives ($\Delta$ times the sum of cell suprema is bounded). The derivative Riemann sum times $\Delta$ tends uniformly to the integral zero, by the same envelope and uniform continuity on compacts. The second moment follows by integrating $(t-c)^2 f(t)$ for the density. Gaussian tails outside the cutoff are negligible even after division by $\Delta^2$ by the Q1 argument, also for the bounded pilot means. Other jointly Gaussian coordinates have $o(d_q)$ cross moments with $r$ by affine regression. For the data, different real-axis errors have cross moments $o(d_q)$ among themselves and with source centroid errors by the joint cube calculation of Q1; the real covariance is uniformly nonsingular for fixed $P$ by the independent positive noise and compact parameter set. Include also the source centroid remainder $|E|A|^2-(1-d_q)|$ of Q1. Denote a common bound on all such remainders by $r_\Delta=o(d_q)$, zero in the analog case.

Write $P_i',Q_i'$ for the two received pilots (rounded if applicable), now indexed **locally** $0\le i<D$ starting at $j_0$. Estimate $g^2$ by the average of $|P_i'|^2-s-d_q$, clipped to $[1,g_{\max}^2]$. Estimate $e^{u+i\omega}$ by the average of $Q_i'\overline{P_i'}$ divided by this estimate. Take the log modulus clipped to the guard and normalize to a unit phasor. At zero or a singular numerical choice use any allowed default. The unclipped averages have means within $O(r_\Delta)$ of $g^2,g^2e^{u+i\omega}$ by independence and the cell estimates.

For $\Omega=3\omega$ use the arguments of
$$
(D-l)^{-1}\sum_{i=0}^{D-l-1} P_{i+l}'\overline{P_i'},\qquad
l=1,2,4,\ldots,2^{\lfloor\log_2(D/2)\rfloor},\qquad D\ge4.
$$
The means are $g^2 e^{il\Omega}+O(r_\Delta)$. Each empirical average here, and each of the preceding ones, deviates from its mean by more than $0<\xi<\xi_0$ with probability at most $C e^{-cD\xi^2}$. For the lag products split the edges of step $l$ by the parity of $\lfloor i/l\rfloor$. Within each color the endpoints are disjoint. The real and imaginary parts have uniform exponential moments since products are bounded by sums of squared moduli and rounding increases modulus by at most $2\Delta$. The centered moment argument of W4 step 1 in each color bounds deviations of the **sum** by more than $(D-l)\xi/2$ with that tail, since $D-l\ge D/2$ and each color has at most $D$ terms. Apply a union bound. No independence across lag estimates is needed.

Use a fixed sufficiently small tolerance at all but the last lag to get angular error below $\pi/8$, and tolerance $\xi$ on the last lag and the first two averages. For small $\Delta,\xi$, the lift of G2 gives
$$
D\,\operatorname{dist}_{2\pi}(\widehat\Omega,\Omega)
+|\hat g-g|+|\hat u-u|+|e^{i\widehat\omega}-e^{i\omega}|
\le C(\xi+r_\Delta)
$$
outside probability $C e^{-cD\xi^2}$. Here $\operatorname{dist}_{2\pi}$ is distance modulo $2\pi$, the last lag exceeds $D/4$, and $(1+\log D)e^{-c'D}$ is absorbed by changing constants. Use the second pilot's phasor for the within-group shift, **not** a chosen cube root. To estimate the phase of $p_{j_0}$, normalize the average of $P_i'e^{-\mathrm{i}\,i\widehat\Omega}$ (upright $\mathrm{i}$ denotes the imaginary unit). With the true ramp the average has the same concentration and $O(r_\Delta)$ bias by the same proofs. Replacing the ramp changes it by at most $C(\xi+r_\Delta)$ times the average pilot modulus, bounded on the unclipped gain-average concentration event by Cauchy–Schwarz. Thus the phase error at every tick in this span is at most $C(\xi+r_\Delta)$ in radians modulo $2\pi$. This argument never treats fitted phases as independent of the pilots.

**Proof, coding.** Condition on these pilots. Derotate the data by the estimates, divide by $\hat g$, and add independent proper Gaussian noise of variance $(s+d_q)(1-\hat g^{-2})$ per chip, then take the matched sum $B$. Let $A$ be the source centroid. On calibration success, W4's six real moments differ by at most $C(\xi+r_\Delta)$ from the nominal tuple
$$
(x,a,d,e,f,c)=(1,1-d_q,1+s+d_q,1-d_q,1,1-d_q).
$$
Indeed each raw rounding error contributes $d_q$ to its chip power with negligible linear and cross terms by the cell estimates. The matched weights have squared sum one. The raw noise plus rounding power divided by $\hat g^2$ is restored by the added variance, while the signal coefficient differs from one by at most $C(\xi+r_\Delta)$ by the convex-weight argument of G2. Regression against $A$ gives the signal cross moment $1-d_q+O(r_\Delta)$. All moments have the required exponential bound uniformly, even on failure, by clipping the gain, the bounded chip count for ADC and conditional Jensen. In the analog case the same conclusion uniformly in $P$ follows directly from Gaussian noise and the convex-weight bound. For the nominal tuple put $V=1-1/(1+s+d_q)$. In (6) the fraction equals
$$
\frac{(1-d_q)V^2}{1-(1-d_q)/(1+s+d_q)}=V-d_q+\frac{d_q^2}{s+2d_q}.
$$
Hence (6) has precisely expansion (9) at $R'=R$.

Use W4 with the nominal tuple. To see why iid calibration errors are not needed, condition on the pilot vector. The rows are independent, though not identically distributed. The empirical moments in step 1 concentrate around their averages by the same proof. Steps 2–3 use only the independent sphere and these moments; thus recovered risk has an extra $O(\xi+r_\Delta)$ error, and (8) holds for $y\ge C'(\xi+r_\Delta)$ by reserving half the cosine tolerance for the mean shift. Consequently the local collision estimate still holds for $z/2\ge C'(\xi+r_\Delta)$. For the full reader it even suffices to integrate the rank tail **above $R'+z$**: writing the candidate ranks as $\mathcal R,\mathcal R'$, on this same event $E\log \mathcal R'\le\log 2+E(\log \mathcal R-m(R'+z))_+\le C\sqrt m$ conditional on the pilots, by W4. Given pilots the blocks and first labels are independent and bounded in log rank for fixed $m$, so the tuple repair works with this uniform bound.

Specifically, use a local span $D=mP$ for the requested block and one full span $D=nP$ for the full reader. The two readers can use different estimates and independent degradation noises with the **same** codebooks, labels and tuple archive. Choose $R'=R-2z$. In the strict-margin regime take $z$ a small fixed multiple of the remaining margin $\eta h_*$, $\xi$ a sufficiently small multiple of $z$, and $m$ as in W4 with enlarged constant. Then $r_\Delta=o(h_*)$, and calibration failures cost $O(e^{-cmP\xi^2})$ locally and $o_n(1)$ globally in average risk by the uniform conditional moment bounds and fixed codeword norms. The label and repair rates and both caps follow as in W4. There are $3mP$ local reads. For the full endpoint alone send $m\to\infty$ after the length limit for each $m$ at fixed small $\Delta$ with $z$ dominating $r_\Delta$ but $o(d_q)$ and $\xi$ smaller still (e.g. $z=\sqrt{d_q(r_\Delta+d_q^2)}$); take $R'=R-2z$. This gives (9) from above. Necessity in both cases restricts to unit gain and zero offsets, where the pilots are independent auxiliary randomness and Q1 or W applies, with the same cutoff estimates. $\square$

### G3. A genuine alias tax and an impossible experiment

Take the W experiment on integer ticks, and let $\omega$ be either $0$ or $2\pi$, with the same unit gain, phase and timing. Change the target to $e^{i\omega/2}X_J$, an intersample extrapolation. The encoder again sees only $X^n$. These two hypotheses have identical integer data **jointly with the archive**. Additional independent pilot reads at a fixed fractional time $d$ have means $1,e^{2\pi i d}$ and proper noise variance $s$. Put $D=2|\sin\pi d|$. Supply enough pilots for a full reader to have a growing number as $n\to\infty$. Require risk uniformly over the two hypotheses.

**Theorem G3.** If $D=0$ even unlimited reads have minimax risk one; no positive improvement is possible. For $D>0$ and sufficiently small $\tau$ the sharp order is
$$
K^*\asymp P h_*^{-2}\log(e/\tau)+\frac{s}{D^2}\log(e/\tau)
$$
for flat chips, with constants uniform as $D\downarrow0$ at fixed $s,R$.

**Proof.** At $D=0$ averaging the two squared losses cancels the cross term, giving at least one; zero attains it. At $D>0$ the likelihood for $q$ pilots uses a real projection along the mean difference. Its two means are $\sqrt qD$ apart and real noise variance is $s/2$. Choosing the nearer mean minimizes equal-prior error by pointwise maximization of the two densities, and equal conditional errors give minimax risk
$p_q=\Phi(-D\sqrt{q/(2s)})$ for the sign. For $x\ge0$, $P(N(0,1)\ge x)\le e^{-x^2/2}$ by the exponential moment; integrating over $[x,x+1]$ lower bounds it by $(2\pi)^{-1/2}e^{-(x+1)^2/2}$. These yield the stated logarithmic read scale.

For the lower bound reveal the entire surviving chip array, $W$, and $k$ pilots (not the latent $X$), enough to simulate any adaptive interleaving. Under the fair branch prior the posterior factorizes into the sign posterior and the data posterior. If $m$ is the sign posterior mean then $1-m^2\ge1-|m|$, with expectation at least $2p_k$. By conditional projection the enhanced risk is $1-E[m^2](1-d(s))\ge b+2(1-b)p_k-o(1)$. Also revealing the branch outright gives W3. The maximum of two costs is at least half their sum. Conversely use W4 with half local tolerance and independently sign its prediction by the branch test. The wrong-sign loss is uniformly bounded in expectation since the prediction has bounded second moment by its correct-sign risk. Choose $p_q$ a sufficiently small multiple of $\tau$; full read uses more pilots, with vanishing error, and the same archive. $\square$

For example $D\asymp\varepsilon^\alpha$ gives a competing power $2\alpha$ at fixed small $\tau$; $P\asymp\varepsilon^{-\beta}$ gives the multiplicative power $2+\beta$ at fixed $\tau$. A carrier ramp does not change a unit chip's modulus. The chip factor in W2 is a bound on *how much of a direction a read can see*, not an attribution of the factor to a Lie dimension. G3's branch is a physical alias, not an extra independent label included in the compressed message.

### G4. Why unrestricted gauge fixing has no single scaling law

A continuous precision requirement is different from a branch-confidence requirement. With $q$ independent unit phasor observations plus proper noise of variance $s$, the minimax squared chord error for the phasor is $\asymp\min(1,s/q)$ for $q\ge1$. Indeed normalize the sample mean (any unit choice at zero); its chord error is at most twice the mean's complex error and at most two. Conversely take two phasors at distance $d=\min(1,\sqrt{s/q})$. A nearest-hypothesis error forces chord loss at least $d^2/4$; the projection calculation of G3 gives error at least $\Phi(-1/\sqrt2)$. This proves the order, which is **not** logarithmic in inverse MSE. For means $g$ times the two phasors with a fixed post-gain noise floor, the same test has error tending to $1/2$ for every finite $q$ as $g\downarrow0$. For unbounded delay a compactly supported burst can also fall entirely outside a finite record, giving identical observations for distinct payloads. No finite minimax locking cost on that domain follows from $d_G$.

Taken together J, W, Q and G2–G4 answer the dimension question by separation of experiments. A joint archive, a decoder-only side word, a spread read direction and an unidentifiable branch are not alternative proofs about one unspecified $K^*_G$. The sharp laws above are for explicit, observable quantities. Neither limiting $\Delta$ nor increasing a recurrence depth can invert an observation collision.

<!-- source: stages/M1_blind.md -->

### G5. No pilot port: sparse internal anchors and an exact finite-depth transition

It is possible to go further than serial pilots, at the price of the *length-first* convention and a specific waveform class. This experiment has no extra training ticks or measured references. It also detects a trap in declaring pilot dimensions to be a tax: a vanishing-rate part of the **source-only index** can tell the reader where the source itself is informative.

Use the G2 flat-on-the-guard pulse magnitude, with known phase slopes $\kappa_{\ell p}$ periodic in the **row** with fixed period $L_0\ge1$. Take one fixed chip vector $u_p$ of length $P$, with $p=0,\ldots,P-1$, all entries nonzero and $\sum_p|u_p|^2=1$. The single data stream has exactly $nP$ samples
$$
C_{ip}=G_{ip}u_p X_i+Z_{ip},\qquad
G_{ip}=g\exp\{\mathrm{i}[\phi+\omega(iP+p)-\kappa_{i\bmod L_0,p}u]\}.
\tag{13b}
$$
Here $u$ without a subscript is the continuous delay. The timing guard, post-gain noise, nuisance quantifiers, pre-channel encoder and target are as in G2. Row registration and the chip design are known, not the absolute delay, phase, gain or carrier. At $P=1$ take $u_0=1$, absorbing its known phase before ADC in the unrestricted phase offset. The phase-only version at $P=1$ takes $g=1,u=\omega=0$. For raw ADC use the G2s cells, including source cells. Let $F^{\mathrm{blind}}$ denote the minimax local risk under a minimax full cap; as before $n\to\infty$ **first** at each fixed choice of the other parameters.

**Theorem G5.** Denote W's analog least depth for the same design by $K_W$. In the analog experiment
$$
K_W\le K_{\mathrm{blind}}\le K_W+2L_0 P+1 . \tag{13c}
$$
Thus flat chips have the W order, uniformly in $P$ at fixed $L_0$ in W's regime after taking the length limit (not uniform finite-length convergence as chip amplitudes shrink). The phase-only case needs at most one extra read. For $P=1$ the entire fixed-depth, vanishing-slack limit is
$$
\lim_{\varepsilon\downarrow0}F^{\mathrm{blind}}_{k,0}(\varepsilon)=
\begin{cases}
1,& k\le d,\\
v,& k\ge d+1,
\end{cases}
\qquad
d=1\ \text{(phase only)},\quad d=2\ \text{(full (13b))}. \tag{13d}
$$
This counts the number of Haar-random phases that can mask distinct sample locations in the lower-bound subexperiment, **not** the dimension of a group. Even though the timing parameter can affect different residue classes differently, the target uses a sample at a registered row. In the ADC experiment with fixed $P,L_0,u_p$ the minimax full endpoint has expansion (9), and the strict-margin read conclusions of Q1 apply for flat chips, with constants now allowed to depend on that design. The six limits in Q2 hold also in this unmarked data experiment.

**Sparse geometry for all three constructions.** Divide the source into $q$ blocks of $m$ rows with $m$ a multiple of $L_0$. Fix $m$ before sending $q$ to infinity. For all large $q$ there is a deterministic set of $O(q^{7/8})$ reserved blocks such that every block $b_0$ has at least $\lfloor\sqrt q\rfloor$ disjoint triples of reserved blocks of the form
$$
b_0+j,\quad b_0+2j,\quad b_0+3j,\qquad j\ne0 . \tag{13e}
$$
Disjointness is only required for a single $b_0$. Set $t=6\lceil q^{1/8}/24\rceil$, and $m_1=t,m_2=t+1,m_3=2t+1$. Reserve block numbers divisible by at least one of these integers (number from zero); their number is at most $3+q\sum_a 1/m_a\le 3+10q^{7/8}$. The moduli are pairwise coprime and $\gcd(a,m_a)=1$. The congruences $b_0+a j=0\bmod m_a$, $a=1,2,3$, specify one residue class modulo $M=m_1m_2m_3$. Indeed the Euclidean algorithm by back substitution gives an integer inverse for each coprime pair; solve the first congruence and substitute $j=j_1+m_1 k$ into the next, then use the same argument with step $m_1m_2$. In the longer direction from $b_0$ test positive or negative steps up to $\lfloor(q-1)/6\rfloor$. At least $\lfloor\lfloor(q-1)/6\rfloor/M\rfloor$ qualify, of order $q^{5/8}$. Greedily retain disjoint triples: each chosen step forbids at most nine steps by equating a pair of locations. This proves the claim. Fix this layout publicly, independently of all source realizations. On reserved questions use zero prediction, at expected cost $o_q(1)$; all reference symbols written into the index below **count** against its cardinality. All ordinary blocks use disjoint sources and side noise from the reserved ones. Sharing references across ordinary blocks is permitted; caching their measured values across local questions is not.

**Analog proof of (13c).** The lower bound restricts to unit gain and zero nuisance. For the upper bound first fix a finite W code on $m$ rows, repeating a shorter code if needed to arrange $m\ge2L_0$ divisible by $L_0$. On every reserved row store a flag for
$$
\sqrt{\log q}\le |X_i|^2\le 2\sqrt{\log q}
$$
and, when flagged, store its value to real and imaginary mesh $1/q$ in $[-q,q]^2$. This uses $O(m q^{7/8}\log q)=o(n)$ nats even in the worst case, $n=mq$. At an ordinary block select from (13e) a pair of first and second reference blocks, both flagged on relative rows $0,\ldots,L_0-1$, and the first flagged also on row $L_0$. The single flag probability is $e^{-\sqrt{\log q}}-e^{-2\sqrt{\log q}}$ by the proper Gaussian radial density. Hence the probability of no such pair is at most
$$
\left[1-(e^{-\sqrt{\log q}}-e^{-2\sqrt{\log q}})^{2L_0+1}\right]^{\lfloor\sqrt q\rfloor}\longrightarrow0.
$$
Use a default on failure. One can also select pairs separately for each residue, requiring three flags at residue zero (including its extra row) and two elsewhere. By a union bound the failure probability is then at most $(1-p^3)^{\lfloor\sqrt q\rfloor}+(L_0-1)(1-p^2)^{\lfloor\sqrt q\rfloor}$ for the single flag probability $p$, at the same read cost. The search uses the charged archive, not the side stream.

At each of the first $L_0$ rows of both blocks read all chips, dividing by the stored source times $u_p$. Read one chip on the additional row in the first block. For fixed $P$, the resulting estimates of the corresponding $G$ converge in probability uniformly in nuisance by the growing denominator and vanishing mesh error (selection is independent of receiver noises). Normalize to phases and clip the gain estimate to the known interval. At relative row $\ell$ and chip $p$ the square of the first reference phasor times the conjugate of the second gives the phasor at the ordinary block's row $\ell$: the ramp coefficients satisfy $2j-2j=0$ and the pulse slopes agree. The extra reading divided in phase by its row-zero counterpart gives the unit step $e^{i\omega L_0P}$ for successive rows of the same residue class. Integer powers now recover all phasors of the **fixed** block with errors tending to zero. No error in a frequency estimate is multiplied by the distance to the reserved blocks. Only $2L_0P+1$ probes were used. In the phase-only experiment use just one flagged sample.

Correct the ordinary readings as in G2, using fixed independent synthetic noises for each address if requested. The W rule sees only corrected readings; integrate out the new independent synthesis coins, using the same value on repeats. Conditional on the references and the ordinary source this restores the variance exactly and leaves only a vanishing relative mean perturbation on the finite block. The joint law of the corrected block, source, W tape and index, converges in total variation uniformly: Gaussian KL with the same covariance is the sum of squared mean differences divided by $s$; the gain ratios are bounded, so convergence in probability and boundedness imply convergence of their squared expectations. The ordinary source is independent of the references, with unit second moments. Apply the W3 total variation bound before running any tree. Decisions can first be clipped and losses truncated as in W3, so this argument covers arbitrary measurable codes. Use the same W index in both decoders. Take the block repetition limit, then choose growing W block codes and diagonalize. The worst-path local cost adds only the indicated probes and the rates agree in closure. This proves (13c), also at boundary infima by the closed-region convention. For an empty W feasible set the lower bound suffices. $\square$

**Proof of the upper part of (13d).** Use the preceding full decoder and archive. On a local question at $P=1$, take two high references at precisely the same relative row as the proposed target in (13e), selected by the corresponding flags. They need not be the references used by the full decoder. Their phasor extrapolation and one gain estimate suffice for the one target chip. In the phase-only case one high reference suffices. The failure probability tends to zero by the same disjointness argument. After correction the one-chip linear predictor has limiting risk $v$; W5 prohibits a smaller limit. Zero decision gives the upper bound of one at smaller depths.

**Proof of the lower part of (13d).** Use the subexperiment $g=1,u=0$ and a uniform phase, also an independent uniform carrier modulo $2\pi$ in (13b). A worst-case risk dominates this average. At two distinct integer ticks the two phases in (13b) are independent uniform: after the first phase is fixed, the difference is a nonzero integer multiple of a uniform angle. This remains a valid **transcript simulation** under adaptation. Given the unmodulated noisy word $Y^t=X+\sqrt t\,Z$, rotate the queried values by the nuisance phases (circular noise gives the correct law). Conditional on that word, $X,W$ and the independent coins, the first address is fixed; conditional on its phase the next distinct address is fixed and its phase is uniform. In the phase-only case use just the first assertion. Thus at these budgets an observer given $W$ and all magnitudes $R_i=|Y^t_i|$ can simulate the transcript with fresh independent uniform phases, without seeing the true angles.

As in W1 choose $t=s+O_\zeta(\varepsilon)$ with $v_t-d(t)\le\zeta$, now using the analog full cap at **known zero** offsets to bound the unmodulated channel. Write $U_i=Y_i^t/R_i$ with arbitrary convention at zero. These phasors are independent uniform conditional on $R^n$. Consequently
$$
\sum_i I(W;U_i\mid R^n)\le I(W;U^n\mid R^n)\le L(t)\le L(s).
$$
The first inequality follows by the chain rule and conditional independence before seeing $W$; the last is (2). The squared conditional phasor mean is at most twice its conditional KL to uniform: changing a unit-bounded integrand from its uniform mean costs at most twice total variation, then use W3. Thus for any $H>0$
$$
E|E[Y_J^t|W,R^n,J]|^2
\le 2H^2 L(s)/n+E[R_J^2 1_{\{R_J>H\}}].
$$
Send the length to infinity, then $\varepsilon$ to zero, then $H\to\infty$ (the tails are uniform for $t\le2s$). The full noisy posterior mean of $X_J$ differs in $L^2$ from $Y_J^t/(1+t)$ by at most $\sqrt\zeta$ by W1 and projection. Project again onto $W,R^n,J$; its mean-square norm is at most $(\sqrt\zeta+o(1))^2$ in these limits. Hence even the enhanced observer has limiting risk at least $1-\zeta$. Compare the actual fixed-depth rule from $s$ to $t$ by W2 with the phases included in the calculation background and W3 clipping. The difference vanishes for each fixed $\zeta$. Let $\zeta\downarrow0$. This proves the sharp threshold (13d). $\square$


**Raw ADC proof.** The extreme-value trick does *not* have uniform validity at fixed finite precision. Use (13e) again, now storing all **source labels** of reserved rows. For each fixed $\Delta$ this costs $o(n)$ nats. Let $A_i$ be the source centroid, $b_i=\Pi(A_i)$ the unit-disk clip, $\zeta_\Delta=E[\bar b_i A_i]$, and let $M_\Delta$ be the raw midpoint rule of G2s. Form on reserved rows the observable
$$
V_{ip}=\frac{\bar b_i M_\Delta(C_{ip})}{u_p\zeta_\Delta}.
$$
The constant $\zeta_\Delta=E[|A_i|\min(1,|A_i|)]$ tends to its positive analog value by $L^2$ convergence of centroids and Cauchy–Schwarz. The variables have uniformly bounded exponential moments of squared modulus for small $\Delta$, with constants depending on the fixed chip vector. Their means equal $G_{ip}+o(d_\Delta)$ uniformly in nuisance and row, with $d_\Delta=\Delta^2/6$. For the unrounded part this follows by conditioning on the label. For the cross term with rounding error, the multiplier $\bar b_i$ is bounded even though the source is unbounded. On the unbounded regular grid the conditional expectation of the rounding error given $X_i$ is $O(\Delta^3)$ uniformly in the shifted Gaussian mean. Indeed in G2s's Taylor sum for the density alone the integral of its derivative is zero, with Riemann sum error at most $\Delta\int |f''|$, invariant under translation. The sum of local second-derivative suprema times $\Delta$ is uniformly bounded by splitting the translated Gaussian envelope at its finitely many monotonicity intervals. The change to the saturating rule has unconditional $L^1$ cost $o(d_\Delta)$ by the Gaussian marginal tail. Thus **any** unit-bounded multiplier measurable in $X_i$ gives the asserted negligible cross term directly. This does not assume independent quantization errors.

For the local question take two reserved blocks from a fixed triple. Inside each block for each chip and each residue separately, the $m/L_0$ variables $V_{ip}$ are independent across successive rows of that residue, with means within $r_\Delta=o(d_\Delta)$ of a common-amplitude phasor of step $e^{i\omega L_0P}$. Use G2s's lag averages, dyadic lift and final demodulated average on this subsequence. The same proof applies verbatim to the concentration step: disjoint time pairs have independent factors with uniform squared exponential moments, and their expectations multiply. Here require $D=m/L_0\ge4$. For the fitted-ramp comparison impose $D^{-1}\sum |V_i|^2\le C$ on each sequence; its failure has probability $O(e^{-cD})$ by the uniform exponential moments. Take the modulus of a demodulated average for gain and clip to $[1,g_{\max}]$. Use the two estimated starting phases as in (13c) and the first block's ramp. A finite union bound gives uniform coefficient errors $C(\xi+r_\Delta)$ on the queried block except with probability $C\exp(-cm\xi^2)$, using $2mP$ reference reads. Enlarge $r_\Delta$ to include all G2s cell remainders for the fixed design.

For the full decoder a fixed nonzero failure probability per block is not enough. For **each relative row and chip**, average $V_1 V_2\overline{V_3}$ over the disjoint triples of (13e), where the subscripts specify the corresponding three reserved blocks. The factors are independent within a triple and across these triples for this target block. Their product mean is $g^2 G_{ip}+O(r_\Delta)$ by $j+2j-3j=0$, and the second moment is bounded. Chebyshev and a finite union bound for each fixed $m$ give errors $O(\xi+r_\Delta)$ after normalizing and taking a cube root of the modulus for gain, except with probability $o_q(1)$ uniformly per block. Use clipped estimates and defaults as in G2s; restore the noise power separately per chip when estimates vary. No assumption of independent calibration errors **between** target blocks is needed.

Apply W4 to nonreserved blocks with exactly the G2s nominal moments and restored noise power. At fixed nuisance, condition on **both** all reserved source labels and all reserved side observations, not the ordinary messages or tuple hash. The collections of ordinary data, codebooks, first-label assignments and synthesis coins are then independent **across ordinary blocks**. The expected fraction of full-reader bad blocks is $O_{m,P}(1/(\xi^2\sqrt q))$, hence the fraction tends to zero in probability by Markov. A good block has conditional expected within-label log rank $\le C\sqrt m$ by G2s, a bad one at most $O(m)$. For fixed $m$ the conditional expectation of the average thus meets the repair budget with probability tending to one; conditional variance about it vanishes by independence and bounded log ranks. Bad blocks have bounded average conditional risk by clipping of gain and the W4 norm bounds. All constants for the ADC result may depend on $P,L_0,u_p$. Choose the same $z,\xi,m$ as G2s (round $m$ up to a multiple of $L_0$). This proves the full expansion and strict-margin upper bound, now with $3mP$ ordinary-plus-reference reads and no pilot ticks. The lower bounds at known unit gain and zero offsets are Q1 and W. $\square$

**Six limits.** For clarity, define $\mathcal D_\Delta^{\mathrm{blind}}$ as the minimax full endpoint without a local cap. Any fixed mesh has a strictly positive gap above $b$ by the zero-offset subexperiment of Q1. For strict feasibility $\lim_{k\to\infty}F_{k,\Delta}^{\mathrm{blind}}=\mathcal D_\Delta^{\mathrm{blind}}$: repeat a finite near-endpoint full code (mixing in an arbitrarily small silent fraction for rate as in Q2) and read the corresponding entire block. Blocks of lengths divisible by $L_0$ can be used without restriction, since at most $L_0-1$ unused rows can be padded at negligible average loss before repetition. A block origin changes only the unknown phase, so all worst-case guarantees survive repetition and time sharing. For the phase-only case the phase is unchanged.

At fixed $\varepsilon>0,k$ the ADC-to-analog convergence of Q2 also holds uniformly for the minimax objective. Create strict rate and full slack as there using (13c) for analog full feasibility. For a fixed block, all unquantized laws of $(X^m,C)$ admit a common integrable multiple of a Gaussian envelope, because the triangular transformation from $(X^m,Z)$ has determinant one and bounded operator norm for bounded gain. Equivalently, $\|X\|^2+\|C-G u X\|^2/s$ bounds a positive constant times $\|X\|^2+\|C\|^2$ below by the triangle inequality. Apply the rectangular approximation argument in Q2 under the normalized envelope times the common public tape measure: allow measurable tape sets times input rectangles as the generating algebra, leaving tape coordinates unquantized. The unconditional bound for each path then holds uniformly over nuisance parameters, with bounded decisions and the same fourth-moment truncations. No finite net of arbitrary decoding functions is assumed. Finally the fixed-depth limit eventually tends to $v$ as depth increases: W5 gives the lower bound for $k\ge P$, and for the upper bound use high-pair references at the target row for every chip ($2P$ extra reads), followed by the matched row estimate. Combine as in Q2. This proves the same table with $F^{\mathrm{blind}}$. $\square$

The advantage of (13c) depends on unbounded Gaussian amplitudes, a linear receiver at those amplitudes, unrestricted address search in the index, and vanishing rate overhead **before** the limit in slack. It is not a finite-record synchronization guarantee. The ADC construction makes a different trade using many typical reserved values. Neither argument handles unregistered burst loss or claims that the individual clock parameters themselves are uniquely identifiable.

<!-- source: stages/M1_orbit.md -->

### O1. A global orbit loss is not the same as a registered row loss

G1 and G2–G5 register the target. We now **also quotient the loss** by a common phase or a sampled carrier ramp. This is potentially easier. Giving the minimizing orientation to each row tree would change the information structure.

Use W with $P$ chips per row. At a given budget let $f=(f_i)_{0\le i<n}$ be the word obtained by invoking the prescribed row rules from scratch on the same index and observation with a public tape including any per-row independent coins. Each invocation sees at most $k$ raw samples and no other row outputs. The evaluation loss is
$$
d_{\mathcal H}(X,f)^2=\min_{H\in\mathcal H}\frac1n\sum_i |X_i-H_i f_i|^2,\qquad
H_i=e^{\mathrm{i}(\phi+\omega i)}, \tag{13f}
$$
with either $\omega=0$ (phase quotient) or both angles arbitrary (ramp quotient). Take expectation **after** this minimization. The full decoder has its own minimizing orientation. This is not an independent phase choice per row. Time registration and gain units are fixed by the experiment: a time tag and a positive amplitude reference can remove them in G1; in G5 use the registered pre-channel target in its source units without any supplied references.

**Theorem O.** In W with either quotient the endpoint is $b$, the sharp order for flat chips is exactly that of W for $0<\tau\le\tau_0<v-b$ and small $h_*$, and at fixed $k\ge P$ the vanishing-slack limit is $v$ (at zero reads, one). The same endpoint and read order hold for the quotient version of G5 by the known-offset subexperiment and the absolute-loss upper bound. For fixed $P$ and a fixed chip vector (nonzero entries in G5), the ADC expansion (9) and its two strict-margin implications still hold for both quotient versions. This is word-consistent loss, not online recovery of the minimizing phase.

**Preliminaries.** Write $\|z\|_n=\|z\|_2/\sqrt n$. Bounded expected loss implies bounded $E\|f\|_n^2$ by the triangle inequality. A phase grid of spacing at most $1/n$ and a frequency grid of spacing at most $1/n^2$ need only $O(n^3)$ combinations. Every allowed orientation is then within $2/n$ in sup norm of a grid member (use a reduced grid for phase only). A best grid orientation $H_B$ increases expected loss by $o(1)$ by the $L^2$ triangle inequality. Conditioning additionally on the measurable grid selector $B$ costs $H(B)=O(\log n)$ nats. It need not be independent of the source or observations. In particular W1 implies
$$
h(X^n|W,C^s,B)\ge n\log(\pi e v)-nR+L(s)-o(n).
$$
Comparing to the Gaussian centered at $H_B f$ proves (1) for the posterior with $B$ included. Apply separately to full and local decisions. This gives the full lower bound and $L(s)/n\le h_*/b+o(1)$, so the W1 degradation still applies to the **original** Markov index. For zero reads, $B$ is a function of $W,X^n$ alone. Hence $I(W,B;Y_s)\le L(s)+O(\log n)$, and the W1 conditional mean bound with $(W,B)$ gives the zero-read limit. Absolute-loss achievability suffices throughout.

**Three comparison tools.**

1. **Validation with an independent noisy copy.** Choose $t_0=s+\delta_0$ in W1 with $d(t_0)\ge v-\zeta$ and $\delta_0=O_\zeta(h_*)$, and put $t=t_0+h_*$ at fixed positive tolerances in the length limit. All choices of comparison channel, including the precision in O2, are deterministic for each code and length, made after averaging over all random variables. Auxiliary Gaussian draws are fresh and independent of the original code, tapes and noises. A full observer at $t_0$ can simulate $C^t$ and an extra $Y'=X^n+\sqrt{t'} Z'$ with independent noises given $X^n$, $t'=t t_0/(t-t_0)$. Indeed add $\sqrt{t-t_0}\,Z$ to the matched observation and subtract $t_0 Z/\sqrt{t-t_0}$ from it for the second copy. The Gaussian noises have zero cross covariance. Keep the transverse chips with the first copy. For any rule $f(W,C^t)$ bounded by $M$ per coordinate, choose the grid orientation minimizing its distance to $Y'$. Excess loss against the source over the oracle grid optimum is at most
$$
4\max_B |n^{-1}\operatorname{Re}[(Y'-X^n)^* H_B f]|,
$$
where $H_B$ acts by diagonal multiplication and the real part is of the full scalar product. Conditional on the source, index and first copy, the real terms inside the absolute values are centered Gaussian with variance at most $t'M^2/(2n)$. The expected maximum tends to zero: for $l$ centered Gaussians of variance $\le a^2$ the positive exponential moment of the maximum absolute value is at most $2l e^{u^2a^2/2}$ at $u>0$ by summing both signs. Apply log and Jensen and minimize in $u$ to get $a\sqrt{2\log(2l)}$ for the mean. Here $t'$ is bounded at fixed $h_*$; the validation error is $O(M\sqrt{\log n/(n h_*)})$, which uses the length-first convention. Grid approximation and the full-observer risk therefore give
$$
E d_{\mathcal H}(X,f(W,C^t))^2\ge v-\zeta-o(1). \tag{13g}
$$

2. **Fixed-query approximation of orbit distance.** For $|x_i|,|y_i|\le M$ let $a_i=\bar x_i y_i$, $A(\omega)=n^{-1}\sum_i a_i e^{\mathrm{i}\omega i}$. Write $B_*=\max|A(\omega)|$ over the allowed frequencies. The squared orbit distance is $\|x\|_n^2+\|y\|_n^2-2B_*$ by optimizing the constant phase. In ramp scoring for an integer $l\ge2$ put
$$
J_l(a)=l\cdot n\int_0^{2\pi}|A(\omega)|^{2l}\frac{d\omega}{2\pi},\qquad
B_*^{2l}\le J_l(a)\le l M^4 B_*^{2l-2}. \tag{13h}
$$
The polynomial $A^l$ has at most $l\cdot n$ coefficients. Apply Cauchy–Schwarz to the sum with phase factors and integrate the square by harmonic orthogonality. The upper bound uses $\int |A|^2\,d\omega/(2\pi)=n^{-2}\sum |a_i|^2$. Thus $J_l^{1/(2l)}$ approximates $B_*$ uniformly in length. Indeed after dividing by $M^2>0$ the upper estimate is $l^{1/(2l)}b_1^{1-1/l}$ for $b_1=B_*/M^2\in[0,1]$. Uniform convergence follows first away from zero and then by $b_1^{1-1/l}\le\sqrt{b_1}$. For phase-only scoring use $J_l=|A(0)|^{2l}$.

Sample $i_1,\ldots,i_l,j_1,\ldots,j_{l-1}$ independently and uniformly and set $j_l=\sum i_h-\sum_{h<l}j_h$. Return zero if out of range, otherwise $l$ times the real part of $\prod_h a_{i_h}\bar a_{j_h}$. The expectation equals $J_l$ by expanding the integral, and each index has point probabilities at most $1/n$ counting only valid samples (condition on all but one summand for the computed index). For phase only take $2l$ independent indices and omit the prefactor $l$. Each result is bounded by $lM^{4l}$. Average $q$ independent repetitions conditional on the word, replace negative averages by zero, then take the $2l$th root. Expected absolute error from $J_l^{1/(2l)}$ is at most $(l^2 M^{8l}/q)^{1/(4l)}$ by the variance bound and $|x^\alpha-y^\alpha|\le|x-y|^\alpha$ for nonnegative inputs and $0<\alpha\le1$ (integrate the decreasing derivative). Norm squares are estimated by uniform rows with error at most $M^2/\sqrt q$. A bounded statistic therefore approximates expected squared orbit distance to arbitrary fixed precision with a constant number of row evaluations independent of $n$.

3. **Nonnegative discrepancy for rare-event transfer.** Use the same index configuration as in tool 2. On valid configurations put $P(x)=\prod_h x_{i_h}\bar x_{j_h}$ and output $l|P(x)-P(y)|^2$, zero on invalid configurations; again omit the prefactor for phase only. Its conditional expectation is
$$
J_l(|x|^2)+J_l(|y|^2)-2 J_l(\bar x y). \tag{13i}
$$
Products in the arguments are coordinatewise. The statistic is bounded by $4l M^{4l}$ and invariant under independent allowed orientations of each vector. Telescoping the products after optimal alignment, Cauchy–Schwarz on the $2l$ terms and the marginal index bound give an upper bound $4l^3 M^{4l-2}d_{\mathcal H}(x,y)^2$ on (13i). Conversely if $d_{\mathcal H}(x,y)^2\ge c_0$ for $0<c_0\le2M^2$, put $H=\max(\|x\|_n^2,\|y\|_n^2)$. Then $H\ge c_0/2$ and the cross maximum is at most $H-c_0/2$. The self terms sum to at least $H^{2l}$ by frequency zero. The subtracted term divided by $H^{2l}$ is at most
$$
2l M^4(2/c_0)^2(1-c_0/(2M^2))^{2l-2}.
$$
Use the same looser estimate for phase only. For fixed $M,c_0$ take $l$ large enough to make this at most $1/2$. Then (13i) is at least $(c_0/2)^{2l}/2$ on that separated set. This avoids searching a growing grid in the local test.


**Constant-gap lower bound.** Take $\zeta$ a small fixed fraction of $v-b-\tau_0$. Clip $f$ coordinatewise to a large disk and call it $f^M$. Disk clipping commutes with both orientations. As in W3, clipping raises the root expected loss at $s$ by at most $\|(|X_J|-M)_+\|_2$. In comparing the two experiments also clip $X$ to the same disk; this changes either root expected loss by at most the same amount by triangle inequality. Equation (13g) at $t$ therefore leaves a fixed positive gap between expected clipped losses for large fixed $M$. Use tool 2 with smaller fixed approximation error than one fourth of this gap. All row evaluations together need at most a constant times $k$ probes; they share the same tape. With $X,W$ and all coins in the calculation background, W2 and bounded-statistic comparison as in W3 force $\mu k h_*^2\ge c>0$. This also proves the stated fixed-depth limit using the absolute-risk upper bound. To resolve the small-$\tau$ logarithm a fixed additive comparison error is not enough.

### O2. Rare failure under an unobserved continuous alignment

Return to the **unclipped** local decision $f$ and let $B$ be its best grid orientation at $s$. Conditioning the posterior on $B$ costs few nats but might change its mean sharply at one noise level. The following smoothing step deals with this dependence.

Given $D=(W,C^s)$ add an independent observation $U_\lambda=X^n+Z/\sqrt\lambda$. For $1/s\le\lambda\le3/s$,
$$
\int_{1/s}^{3/s} E\|E[X^n|D,B,U_\lambda]-E[X^n|D,U_\lambda]\|_2^2\,d\lambda
\le H(B). \tag{13j}
$$
Indeed apply the convolution differentiation in W1 at each fixed $D$ to $I(B;U_\lambda|D)$ and change variables from noise variance $t'=1/\lambda$ to precision. The unconditional prior at this step need not be Gaussian: its smoothed score is still the conditional average of the scores given $B$, and the squared mean gap gives the derivative. Conditional on a tape and the original $C^s$, the input law before the two finite labels is a product posterior Gaussian with a finite translated center. Conditioning further on positive-probability labels preserves the domination argument in W1. Integrate the nonnegative derivative over $D$ and bound the information increase by $H(B)$.

Choose a precision in this interval giving squared mean gap $O(\log n)$, and put $r=(1/s+\lambda)^{-1}\in[s/4,s/2]$. Conditional on $D$, $U_\lambda$ is equivalent to the matched statistic
$Y^r=r(Y^s/s+\lambda U_\lambda)$.
Its noise variance is $r$ and its noise covariance with $Y^s$ is $r$. Add the transverse part of $C^r$ by the Gaussian bridge in W3: on each transverse coordinate take $r/s$ times its value at $s$ plus independent variance $r(1-r/s)$ noise. This gives the W3 joint law, with $C^s$ conditionally degraded from $C^r$, and adds no information in (13j). Write
$$
g=E[X^n|W,C^r],\qquad g_B=E[X^n|W,C^s,C^r,B].
$$
Thus $E\|g_B-g\|_n^2=o(1)$. Here $B$ may depend on the *whole* local output word. The refinement kernel $P(C^r|X^n,D,B)$ still equals $P(C^r|X^n,C^s)$, since $B$ is determined by $X^n,D$.

Use W3 with the constants there evaluated at this $r$; denote its regression coefficients by $A_r,B_r$ to distinguish the label. They and $A_r^{-1}$ are bounded uniformly on the interval. The posterior comparison with reference mean $H_B f$ now yields (4) with $g_B$ in place of $g$ and $H_B f$ in place of $f$. Replacing $g_B$ by $g$ costs $o(1)$ in root mean square. With
$$
T_z=A_r^{-1}\left[g-B_r(Y^r-(r/s)Y^z)\right],\qquad z=s,t,
$$
this proves $E\|T_s-H_B f(W,C^s)\|_n^2\le C\tau+o(1)$. **Only $g$, not $g_B$, is used for the probe comparison.** Couple the increased channel by adding independent variance $t-s$ noise in each matched direction. Then
$$
(E\|X^n-T_t\|_n^2)^{1/2}\le
\sqrt{b+\tau+o(1)}+C\sqrt\tau+C\sqrt{t-s}+o(1).
$$

Clip $T_z,f(W,C^z)$ to radius $M$, obtaining $T_z^M,f_z^M$. At $s$ the expected squared orbit discrepancy is $\le C\tau+o(1)$ by nonexpansion. At $t$, $f_t^M$ is subject to (13g) because the coupled observation has the right marginal. Clipping $T_t$ increases its root error against $X$ by at most the Gaussian tail norm used above. Hence by the triangle inequality
$$
(E d_{\mathcal H}(T_t^M,f_t^M)^2)^{1/2}
\ge \sqrt{v-\zeta-o(1)}-(E\|X^n-T_t^M\|_n^2)^{1/2}.
$$
Take fixed large $M$, then small enough $\tau,h_*$. The right side is bounded below by a positive constant since $v-\zeta>b$. As the squared distance is bounded by $4M^2$, it exceeds some fixed $c_0>0$ with probability bounded below by a positive constant.

Run tool 3 for this $c_0,M$ and divide the statistic by $4lM^{4l}$ to obtain a number in $[0,1]$. Accept if an independent uniform number is below it. Acceptance probability is $O(\tau)+o(1)$ at $s$ and bounded below at $t$. W2 applies to added noise with common background $C^r,W,X^n$ and the tapes. The test uses at most $2l$ local calls and the $2l$ matched rows of the comparison vectors, at total squared chip weight at most $2l(\mu k+1)$. The validation and refinement couplings need only agree on the marginal $(X,W,C^t)$ and $h_*$ is taken small enough that $t-s\le s-r$. The weight bound is also valid for overlapping paths by taking the union of queried addresses. Thus as in (5) and the binary event bound of W3,
$$
C h_*^2(\mu k+1)\ge c\log(1/\tau)-O(1)
$$
after the length limit. This proves the required order. A drawn grid selector depending on every answer was **never** supplied as common background to W2.

**ADC endpoint.** At fixed mesh in W, a best orientation for a full word of outputs can be replaced, at $o_n(1)$ expected loss cost, by a selector using only all source and side **labels** and the tape. To see this, replace $X_i$ in choosing the grid optimum by its conditional mean given those labels. The residuals are independent centered given the labels; at fixed mesh they have uniformly bounded fourth moments over the finitely many label combinations. Write the centered residuals as $R_i$. Conditional on both label sets and the tape the outputs are fixed and
$$
E\left|\frac1n\sum_i \bar R_i H_i f_i\right|^8
\le C_\Delta n^{-8}\left(\sum_i |f_i|^2\right)^4
=C_\Delta n^{-4}\|f\|_n^8
$$
for each fixed grid orientation. Indeed the conditional eighth moments are bounded at fixed mesh. In the expansion, a singleton index contributes zero. For any remaining pattern of index multiplicities $a_j\ge2$ summing to eight, the absolute coefficient sum is at most $\prod_j\sum_i |f_i|^{a_j}\le(\sum_i |f_i|^2)^4$ by normalizing the squared magnitudes to sum to one. Sum over the bounded number of multiplicity patterns. Taking the maximum over the $O(n^3)$ grid members by summing eighth moments and taking eighth roots **conditionally**, the expected maximum absolute residual correlation is $O_\Delta(n^{-1/8})E\|f\|_n=o_n(1)$. The selector's excess is at most four times this maximum since all orientations have equal norm. The selector costs only $O(\log n)$ nats and, unlike a phase chosen from analog values inside a cell, it preserves the original product law inside the cells given both sets of labels. Therefore (11) and its within-cell score argument apply with $B$ included in the posterior, costing $o_n(1)$ extra per symbol. Use the resulting conditional mean if that lowers the aligned risk. This gives the same ADC lower coefficient. Q1 or G5 gives the upper coefficient and the strict-margin upper cost; the analog quotient lower bound applies by simulation. This proves O. $\square$

O concerns the change to a **common phase/ramp orbit score**. It does not apply a per-row phase genie, a per-word unbounded attenuation of the target, or a cost-free rescheduling of arbitrary erasure addresses. The proof above does not by itself establish the exact finite ADC variational formula (12) for this changed scoring rule. The next section resolves that point in W, not in unknown-calibration G5. G5's masked absolute-risk threshold should not be transferred to a quotient score.

<!-- source: stages/M1_pinning.md -->

### O3. Exact equivalence of the registered and globally aligned frontiers in W

This section strengthens O1–O2 in **known-channel W**. It uses the allowed $o(n)$ additional index length and a simulation *at the encoder*. It neither sends a survivor-dependent grid selector nor assumes that each side sample influences few questions.

**Theorem O3 (pinning).** Use W, analog or at any **fixed** finite ADC of Q1. For a fixed finite depth $k$, the closed upper region of rate and the two expected-risk caps (local and full) is identical for registered loss and for loss (13f). In particular the entire $F_{k,\Delta}$ agrees, not only its limiting order. This holds separately for either choice of $\mathcal H$ in O1. It also holds for any fixed finite collection of local depths and one full cap on the same index. Thus (12), Q2, Q4 (including inside the ADC boundary layer) and W5 transfer to the orbit score in W. This is a statement about **optima after recoding**, not about inferring the oracle alignment of an arbitrary received word from $k$ probes.

**Setup.** One inclusion uses the identity orientation. For the other, start with a sequence of orbit codes. Include the random choices for all separate calls in the original public tape. In analog W the encoder observes $A_i=X_i$; at finite ADC use $A_i=Q_\Delta X_i$. Write $B_i$ for the entire available side row (all chips or all their labels). Conditional on $A^n$ and the original tape, the pairs $(X_i,B_i)$ are independent across $i$ with a known law depending only on $A_i$. This remains true on including the original index. We are not assuming that unconditionally $X_i,B_i$ are independent within a row.

First project every output coordinate and the target onto a fixed disk of radius $M$. Write $x_i$ for this bounded target. Projection commutes with the phase action, so the clipped problem costs no more than the original under the same orientations. In transferring any resulting registered estimate back to unbounded targets the increase in root expected loss is at most $\|(|X_J|-M)_+\|_2$. Use the polynomial grid of O1; the loss gap is $O(M^2/n)$ for bounded inputs. The only orientation-dependent term is minus twice the maximum of the real correlations
$$
C_H=\frac1n\sum_i {\mathrm{Re}}(\bar x_i H_i f_i),\qquad H\in\mathcal G_n,\qquad |\mathcal G_n|=O(n^3).
\tag{13m}
$$
Each term has magnitude at most $M^2$. Choosing an orientation by maximizing approximations with maximum absolute error $e$ costs at most $4e$ in loss, by applying the error bound at both maximizers. The encoder can integrate bounded functions against the known conditional law; there is no computation-time constraint on encoding. Choices among finite sets use fixed tie breaking.

**The full decoder.** Keep the *original* full rule $f$ on the real side word. Add an independent public uniform sample of $\lceil\sqrt n\rceil$ positions with replacement and include their encoder observations in the index. At ADC give the labels; for analog, send both axes of $x_i$ on a $1/n$ mesh on the bounded disk's enclosing square. This costs $O_{\Delta,M}(\sqrt n\log n)$ nats. At a sampled position use $m_i=E[x_i|A_i,B_i]$, or the quantized clipped target in analog. The full decoder can compute these. The sampled estimates of (13m) agree with all true correlations to expected maximum error $o(1)$:

* Given all encoder and side values and tape of the original code, $f$ is fixed. The residuals $x_i-m_i$ at ADC are independent and centered. For each fixed orientation the correlation error of the full mean is a bounded independent average.
* Given those data, sampling from the list with $m_i$ in place of $x_i$ gives another bounded independent average. Analog target rounding adds $O(M/n)$.

Here and below a list of $q$ bounded independent summands of magnitudes $\le 2M^2$ has deviation tail at most $2e^{-c_M q z^2}$ for its average, for $0<z<z_M$, by the exponential argument of W4 step 1. For any polynomial number of such averages with $q$ growing as a positive power of $n$, a union bound at fixed $z$ and then $z\downarrow0$ gives expected maximum deviation $o(1)$ by boundedness. Mutual independence among the averages is unnecessary. This proves the full-cap assertion.

**Why the local decoder needs a different construction.** It cannot read the validation positions and evaluate all their rules at no cost. Also a single popular side symbol can make the *entire* fitted phase random even at depth one. We will replace a short, adaptively selected list of popular side rows by fresh synthetic rows generated from encoder information. The encoder can then predict a good alignment **before** seeing the actual side record.

For analysis attach to each invocation the formal read of its own pair $(X_i,B_i)$ for evaluating (13m); this is never a decoder read. Count a whole row as touched in the analysis if any of its chips is visited, or if it is the formal target row. One invocation touches at most $k+1$ rows. Treat the original calls as fixed functions of a complete array of independent pairs conditional on $A^n$ and tape. Given already exposed rows and their values, define the load at any unexposed row $j$ as
$$
\lambda_j=\sum_i P(\text{call }i\text{ touches row }j\mid
 A^n,\text{original tape, exposed list and values}).
$$
The probabilities are over independent completions at unexposed rows. This prescription gives measurable rules: integrate path indicators under the product kernels, choose the smallest maximizing index, and iterate. An exposure is decided from existing information, not by peeking at any unexposed value.

**Exposure bound.** While a load exceeds $\sqrt n$, expose one such row. For the moment use the ideal conditional law. After each step, the unexposed pairs still have the product conditional law, by induction using the rule above. If we complete the array at the end, its conditional law given the encoder inputs and original tape, *averaging over the exposures*, is the original law; this is also the procedure of sampling the array first and revealing selected rows. At the time of selection the expected number of final touches of the chosen row is its load. Summing these conditional expectations for at most $n$ steps, the final total among selected rows cannot exceed $n(k+1)$ since no row is selected twice. Hence the expected count of exposures is at most $(k+1)\sqrt n$. Stop with a default on reaching $\lceil n^{3/4}\rceil$ exposures; this occurs with probability $O_k(n^{-1/4})$. On other stops every remaining load is at most $\sqrt n$. This bound is recomputed after each exposure; an initial nonadaptive list need not work.

**A concentration lemma for adaptive calls.** Condition now on any successful exposed state. For the completed array write $\mu_H=E[C_H|\text{state}]$, where the state also includes $A^n$ and the original tape. Uniformly in that state,
$$
E\max_{H\in\mathcal G_n}|C_H-\mu_H|=o(1).
\tag{13n}
$$
To prove it, draw $q=\lceil n^{1/8}\rceil$ independent uniform question indices. The empirical correlation on those indices in the *same* completed array approximates $C_H$ simultaneously in expected maximum error $o(1)$ by conditioning on that array and using the bounded-average bound. If instead we use **independent completions** for each of these $q$ calls, the empirical correlations approximate $\mu_H$ to the same accuracy, by independence given the exposed state. The two samples can be coupled to agree except on an event of probability at most
$$
\binom q2\sum_{j\ {\mathrm{unexposed}}}(\lambda_j/n)^2
\le \binom q2(k+1)/\sqrt n=o(1).
$$
Indeed in the independent experiments a particular pair touches row $j$ twice across the calls with probability $(\lambda_j/n)^2$. In the common experiment assign the first value drawn for each new row to the common array; reuse it on subsequent visits, continuing the common simulation with the proper fresh independent conditional draws if the paths diverge. The common and separate calls agree until the first overlap on an unexposed row. This works for adaptive paths because the next unexposed value is drawn *after* choosing the address and is independent of the history. Exposed values are already shared. The bounded range and the triangle inequality now prove (13n). For example the bounded-average errors are $O_M(n^{-1/16}\sqrt{\log n})$ by taking $z$ a sufficiently large multiple of $\sqrt{(\log n)/q}$; the coupling costs $O_{M,k}(n^{-1/4})$. No tail inequality for an arbitrary high-load decision forest is being assumed.

**Implementing the exposures.** Use new public randomness independent of the original code and actual observations, indexed by **exposure number** and unused until that step. Under the ideal law generate each exposed pair independently given its own encoder value. At finite ADC, send the address and $A_j$ and simulate the pair conditionally on that label: draw a truncated Gaussian in the source cell, then generate the Gaussian side and label it. Independent real components can be generated by the inverse of the restricted scalar distribution function on each interval. Both endpoints can generate the same pair. At analog the encoder already knows $X_j$ exactly; the decoder only needs the synthetic **side** row. Implementation of this case with a finite index is addressed below.

The encoder chooses a maximizer of $\mu_H$ on success, storing its grid number in $O(\log n)$ nats. The actual local decoder runs the original call, answering any exposed requests by the synthetic values from the index and public tape, all other requests from the true side, then applies the stored orientation at its target. Original calls ignore the new information except for this substitution. There are at most $k$ actual probes, with no cache between calls. The encoder has not used a true survivor sample. At success the completed array formed from the synthetic exposed pairs and true remaining pairs has the conditional product completion law in (13n). Its registered expected loss on **these** targets is within $o(1)$ of the original clipped orbit risk by (13m)–(13n), averaging over exposure states; an abort contributes at most $4 M^2$ times its probability. The true targets can differ from the completed targets only on the exposed rows, costing at most $4M^2\lceil n^{3/4}\rceil/n$ in average loss.

At analog send the selected addresses and each selected $X_j$ to axis mesh $n^{-3}$ on $[-n,n]^2$, with a default on any source overflow. The latter event has probability at most $n e^{-n^2}$. Feed the simulated side row with the rounded mean to **both** the encoder's selection procedure and the decoder; the encoder uses the true source for all other purposes, including the conditional completion law on remaining rows. Comparing this sequential simulation with the ideal one, at any matching history the conditional proper Gaussian laws of the next exposed side row have KL at most $2 n^{-6}/s$ by unit chip energy. Their total variation is $O_s(n^{-3})$. The total discrepancy probability through the cap is $o(1)$: at each step couple the common part of the two densities by their pointwise minimum and draw the residual parts separately. All choices depend on these simulated values, not on their generating random numbers. Thus identical simulated values give identical subsequent choices at matching histories. This argument does not require continuity of an original decision tree or small rounding errors in its **outputs**. Subsequent true unexposed pairs can be identical on matching histories. Bounded losses justify the replacement.

The complete extra index, including the validation sample, abort flags, addresses and grid number, costs $O_{\Delta,M,k}(n^{3/4}\log n)=o(n)$ nats in **worst-case cardinality**. Use separate such records and independent additional tapes for any fixed finite set of local depths. All decoders receive the same enlarged index; the full decoder ignores the synthetic records. Send $n\to\infty$, then $M\to\infty$ diagonally, using the risk and rate closures of G1. This proves the reverse inclusion and the theorem. $\square$

Neither the conditional-generation step nor the full-validation argument licenses an encoder to simulate a waveform through an **unknown** device. O1–O2 remain a direct comparison proof which does not need this encoder recoding. In G5 the known-unit subexperiment and its O3 lower bounds remain available, but identifying that experiment's entire finite-mesh optimum with the blind optimum would require more.

<!-- source: stages/M1_noncompact.md -->

### G6. The unrestricted gain experiment and a saturation discontinuity

The bounded calibration results should not be extrapolated to the noncompact nuisance by compact exhaustion inside every limit. Here are exact alternatives for the **post-gain** noise model. Take (13b) with the same source-only encoder, registered row question and absolute MSE. Write $d_R=e^{-R}$ and allow the full decoder to ignore the measured word. For ADC in this section both the raw source and receiver use the square mesh and signed overflow rule of Q1. Choose their finite, mesh-aligned cutoffs $L_\Delta\ge\sqrt{100(1+s)\log(1/\Delta)}$ independently of record length, realized gain and tested gain range. **Finite at each step does not mean bounded through refinement.** Tail loss cannot simply be deleted if the range stays bounded. The same nuisance-blind code must work throughout the tested set, taking the supremum at each length.

**Theorem G6, low gain.** With $g$ ranging over **all** positive reals the minimax endpoint equals $d_R$ for analog at every read budget including zero. Relative to that benchmark the optimal depth is zero. Relative to $b=v d_R$ any full or local tolerance below $d_R-b$ is infeasible. At fixed mesh the minimax endpoint at every budget equals the source-only quantized rate-distortion value
$$
D_{\mathrm{src}}(\Delta)=
\min_{T\leftarrow Q_\Delta X,\ I(Q_\Delta X;T)\le R}
E|X-E[X|T]|^2
=d_R+(1-d_R)\Delta^2/6+o(\Delta^2). \tag{13k}
$$
The arrow denotes a stochastic kernel with no extra source information. The cardinality cap of (12) suffices. For each fixed finite mesh and $R>0$ the strict inequality $D_{\mathrm{src}}(\Delta)>d_R$ holds. In particular, for the minimax benchmark $d_R$ the two orders of the read and slack limits **commute** at analog precision. Among the six left-to-right orders of Q2, exactly those with mesh refinement before the slack limit now give $d_R$; the other three are infeasible. The depth does not affect this table.

**Proof.** At zero phase and delays with gain given to the reader, match and divide by $g$. The conditional Gaussian variance is $v_g=s/(s+g^2)$. Conditional entropy as in W1 lower bounds full risk by $v_g e^{-R-o(1)}$. Let $g\downarrow0$. Conversely ignore the receiver and use the unbinned sphere construction of J0 on $X$, giving $d_R$.

At any fixed length one can couple $C(g)=g u X+Z$ to $C(0)=Z$ at those offsets. Almost surely every side label is eventually unchanged as $g\downarrow0$, since Gaussian noise hits no cell boundary. For the common nuisance-blind rule all adaptive observations and outputs then agree with the zero-signal ones, with the same independent coins. Nonnegativity of loss and Fatou's inequality lower bound the supremum of expected risks by the zero-signal expected risk, at each length. At zero signal the ancillary noise is independent of the index and source and can be simulated by independent coins. The matching upper bound simply ignores it. This equality is not interchanging a pointwise limit with an infimum over gain-specific decision rules. The finite variational formula follows by the argument for (12) with the side label constant. Equality to $d_R$ would force $P_{X|T}$ to be Gaussian of variance $d_R$ for almost every output by the cross-entropy comparison. Inside a positive-probability cell and at any compatible output the density is proportional to the **unit** Gaussian, impossible for another variance on an open square (compare quadratic coefficients of their log densities). Compact attainment in (12) makes this strict.

For the expansion, repeat the within-cell lower argument of (11) with $v=1$, prior score $-X$, and no side-information term. For near-endpoint risk tending to $d_R$ the limiting squared score difference is $1/d_R-1$ by orthogonality, giving excess at least $(1-d_R)\Delta^2/6+o(\Delta^2)$ in the liminf sense. For the upper bound select an unbinned sphere word of cosine approaching $l=\sqrt{1-e^{-R}}$ with the source centroid $A$. Predict by $l\sqrt{E|A|^2}$ times the selected word. W4 steps 1–3 and $E[X\bar A]=E|A|^2$ give limiting distortion $1-l^2 E|A|^2$, with $E|A|^2=1-\Delta^2/6+o(\Delta^2)$ by Q1. These formulas imply the table. In an alternative compactly supported pulse experiment **outside the timing guard** in (13b), if an allowable delay can move the entire burst out of each finite aperture, the noise-only case gives this same zero-read endpoint. This does not follow by extending the phase factors of (13b) to arbitrary delays. $\square$

**Theorem G6, high gain.** Keep the lower gain one but drop the upper bound. For analog observations (13c) and the W order remain valid. For one chip per row and $s<1/3$, a gain-independent, finite-range ADC at each mesh applied **before** any gain correction has a strict minimax obstruction. With $D^{[1,G]}_\Delta$ the full minimax risk on the indicated gain interval and the same guard as above,
$$
\lim_{G\to\infty}\lim_{\Delta\downarrow0}D^{[1,G]}_\Delta=b,\qquad
\liminf_{\Delta\downarrow0}\lim_{G\to\infty}D^{[1,G]}_\Delta
\ \ge\ d_R/4>b . \tag{13l}
$$
In particular no choice of vanishing step alone restores the unit-gain frontier uniformly over $g\ge1$ in this regime.

**Proof.** For the analog construction of G5 estimate gain by an anchor magnitude clipped only from below at one. Divide the errors of the complex reference estimates by $g$. Relative errors from discretizing the stored high source value are $o(1)$, and the noise error divided by gain is stochastically bounded by its unit-gain counterpart. Thus the estimates of relative gain and phasors converge in probability uniformly even without an upper gain bound, for fixed block and chip design. Restore Gaussian noise as in G5. On the event of small relative errors the same corrected-mean KL bound applies. On the exceptional event bound total variation by one, **not** by a uniform bound on the untruncated gain ratio. Clip the original finite-block estimates before transferring risks; on this event even a poor gain estimate cannot make their output unbounded. Send the clipping radius up after the length limit. This gives (13c); the unit-gain converse is unchanged.

For each fixed $G<\infty$ analog data-processing gives the lower bound $b$. To see convergence from above with the stated growing cutoff rule it suffices to approximate a fixed analog code with strict slack by the uniform rectangular argument of G5; the cutoff tends to infinity, and no uniform-in-$G$ second-order remainder is required. For the other order, at fixed $\Delta$ and a fixed gain $g=G$ with zero offsets, the per-complex-sample label entropy tends to $\log4$ as $G\to\infty$. Indeed the two component labels converge almost surely to the two signed overflow labels determined by the real and imaginary signs of $X$, equiprobable and independent, and entropy is continuous on this fixed finite alphabet. Even furnishing all the labels, total information about the source is at most $nR+o(n)+nH(Q_\Delta C_1)$ by the entropy bound, conditional on the tape. The Gaussian MSE comparison gives the lower bound $e^{-R-H(Q_\Delta C_1)}$ in closure. The full minimax value is monotone and bounded in $G$ for this fixed ADC; take $G\to\infty$ and use $s/(1+s)<1/4$. This proves (13l). There is no assertion of sharpness of the factor $1/4$ or of the cutoff in $s$. $\square$

<!-- source: stages/M1_mixing.md -->

### G7. Coherent mixing between different source coordinates

Spreading one symbol over repeated chips is different from hiding it in a square unitary mixture of **other** source symbols. Here is a lower bound that sees the latter effect. It will yield a physical example where changing just the fractional timing offset changes the read exponent even though the full-read risk is unchanged.

**Known mixing experiment.** Use analog W, one complex measurement per source coordinate, but let $C=U X+Z$ for a deterministic unitary $n$-by-$n$ matrix $U=U_n$. The source is the iid standard proper word, $Z$ is independent iid proper noise of variance $s$, and the encoder sees only the source. The target is still $X_J$, not $(U X)_J$. A read returns one **raw** entry of $C$; the full matched record is $U^*C$. The known experiment also bounds a harder one in which the decoder does not know $U$. Write
$$
w_i(k)=\max_{|S|\le k}\sum_{j\in S}|U_{ji}|^2,\qquad
\bar w_n(k)=\frac1n\sum_i w_i(k).
$$

**Theorem G7.** For any adaptive tree with probed set $S_J$ and any archive as in W,
$$
D_k-b\ \ge\ \frac{b^2}{(\sqrt b+\sqrt s)^2}
E\sum_{j\notin S_J}|U_{jJ}|^2-o(1)
\ \ge\ \frac{b^2}{(\sqrt b+\sqrt s)^2}(1-\bar w_n(k))-o(1).
\tag{13o}
$$
Here $D_k$ in the first inequality is the attained risk of the specified rule. No near-full-risk assumption is required. Moreover, at **any** such unitary sequence the other, W3 lower bound $K^*\ge c h_*^{-2}\log(e/\tau)$ remains valid in W's regime. Also for **fixed** $k$ in the known mixing experiment, if the mean mass has limit $w(k)$ along the lengths used,
$$
\lim_{\varepsilon\downarrow0}F_{k,0}(\varepsilon)=1-\frac{w(k)}{1+s}.
\tag{13p}
$$
If arbitrary unbounded subsequences are permitted and there is no limit, use the limsup of the mass in this optimum statement. The result is independent of the locations of the large coefficients and allows decision-dependent overlaps among the trees.

#### Proof of the unread-energy bound

Take $r=x s$ with $0<x<1$ and couple $C^r=U X+Z_r$, $C^s=C^r+E$ with independent proper noises of variances $r,s-r$. On applying $U^*$ to the full records this is exactly the W3 enhanced experiment. The KL comparison (4) was valid for **any** vector of local predictions $f$ from the entire base data, so with $Y^r=U^*C^r$, $Y^s=U^*C^s$ and $g=E[X|W,C^r]$,
$$
E|g_J-A f_J-B(Y^r_J-(r/s)Y^s_J)|^2
\le A(D_k-b)+o(1),
\quad A=\frac{xs}{(1-x)b+xs},\quad B=\frac{b}{(1-x)b+xs}.
$$
The letter $E$ on the left denotes expectation. Condition on $W,J,C^r$, the coins and the actual raw read transcript. It reveals the extra noises at the visited addresses. On any path all remaining noises are still independent with their original laws: the decisions used only the background and the previous queried coordinates. Thus the conditional variance of the residual is exactly
$$
B^2(r/s)^2(s-r)\sum_{j\notin S_J}|U_{jJ}|^2.
$$
Bound the second moment below by this expected conditional variance and divide by $A$. This gives coefficient
$$
\frac{b^2x(1-x)}{(1-x)b+xs}
=\frac{b^2}{b/x+s/(1-x)}\le\frac{b^2}{(\sqrt b+\sqrt s)^2}.
$$
Choose $x=\sqrt b/(\sqrt b+\sqrt s)$, which makes this last Cauchy–Schwarz inequality an equality and proves (13o). Predicting the unvisited **signal** perfectly would not predict these independent added noises. This is a lower bound without an implicit restriction on address loads. $\square$

#### Why the other W lower bound also survives

At increased variance $t=s+\delta$ from W1, the full observer still sees matched iid variance-$t$ noise after multiplication by $U^*$. Given $X,W,J$ the raw fresh-noise KL for a depth-$k$ tree is at most $k(\delta/s)^2/2$, since the increased-to-base single-sample divergence is $\delta/s-\log(1+\delta/s)$. This suffices for W3's constant-gap comparison. For its rare-failure argument use the coupling above with $r=s/2$, changing the variance of the extra noises from $s-r$ to $t-r$. Append just the scalar $Y^t_J=(U^* C^t)_J$ to the comparison experiment; this is a proof device, not a free probe. Given the enhanced background $C^r,X,W,J$ and the actual raw path, the seen terms are fixed, and the unseen part has common mean and proper variance
$$
(t-r)\sum_{j\notin S_J}|U_{jJ}|^2
$$
versus the same expression with $s$ at base. The conditional means agree because the unseen extra noises are centered and still independent. If the mass vanishes this costs zero KL; otherwise it costs at most $(\delta/(s-r))^2/2$. Thus W3's (5) is replaced by $(k+1)(\delta/(s-r))^2/2$. In the forward coupling the change in the matched scalar still has second moment $\delta$ by unitarity. The failure event, its two probabilities and clipping argument in W3 apply without any other change. This proves the second lower bound. $\square$

#### Proof of the fixed-depth formula

The full observer can invert $U$ before decoding, so its frontier remains $b$. The W4 full codes can be used along any favorable lengths by leaving fewer than the fixed inner size $m$ rows unencoded, then increasing $m$ diagonally. For the local upper bound ignore the index and read the strongest entries in the requested column; $U X$ has independent standard proper entries, so its coordinate regressions give risk $1-\bar w_n(k)/(1+s)$.

For the converse take the worse noise $t=s+\delta$ of W1 with $v_t-d(t)\le\zeta$, $\delta\le C_\zeta\varepsilon$ at large lengths, for fixed $\zeta>0$. This works after the unitary change of coordinates in the full record. For now evaluate the same adaptive addresses at $t$, and put
$$
V=U X,\qquad
d_j=E[V_j|W,C^t]-C_j^t/(1+t),\qquad
E\|d\|^2/n\le\zeta .
$$
Use one collection of coins for all the per-question trees independent of the data, included in $W$. For any sets $S_i$ of size at most $k$, even sets chosen from the data, there is the pointwise bound
$$
\sum_i\left|\sum_{j\in S_i}\bar U_{ji}d_j\right|^2
\le k\sum_i\sum_{j\in S_i}|U_{ji}|^2|d_j|^2\le k\|d\|^2.
\tag{13q}
$$
Orthogonality gives $\|U^*d\|=\|d\|$ for the unmasked sum. This is the step that prevents shared addresses from amplifying a small global error arbitrarily.

Let $\mathcal T$ include $J,W$ and the transcript for this question. Write $S=S_J$ and $H=\sum_{j\in S}\bar U_{jJ} C_j^t$. For an unvisited coordinate the expectation of $1_{\{j\notin S\}}(C_j^t-V_j)$ conditional on the transcript is zero: condition first on the hidden word and use independence of unvisited noises. Thus the conditional means of the unread sums of $C^t$ and $V$ agree. Projecting the definition of $d$ on the transcript shows
$$
E[X_J|\mathcal T]-\frac{H}{1+t}
=E\left[\sum_{j\in S}\bar U_{jJ}d_j+
\frac{1+t}{t}\sum_{j\notin S}\bar U_{jJ}d_j\,\middle|\,\mathcal T\right].
$$
By (13q), subtraction from the unmasked sum and conditional Jensen its $L^2$ norm is at most $C_{s,k}\sqrt\zeta$.

We must still control the energy of $H$: selected entries under a source-dependent archive are **not** automatically independent centered Gaussians. Visit each fresh address once, and denote the accumulated sum before a new visit by $H^-$. The diagonal terms in $E|H|^2$ are sums of $E 1_{\{j\in S\}} |U_{jJ}|^2 |C_j^t|^2$. The event of visiting $j$ does not depend on its own measurement noise, conditionally on the hidden word, other noises and initial randomness. Hence inside these expectations $|C_j^t|^2$ may be replaced, in real part, by $\bar C_j^t V_j+t$ by averaging that noise. Conditioning on the whole record then replaces $V_j$ by $C_j^t/(1+t)+d_j$. Solving for the diagonal sum gives
$$
(1+t)E\sum_{j\in S}|U_{jJ}|^2+
\frac{1+t}{t} E\operatorname{Re}\sum_{j\in S}|U_{jJ}|^2\bar C_j^t d_j .
$$
The last expectation is $O_s(\sqrt\zeta)$ by Cauchy–Schwarz after summing absolute values over **all** rows and addresses and using $\sum_i|U_{ji}|^2=1$.

In each cross term $E\overline{H^-}\bar U_{jJ} C_j^t$ at a specified fresh visit (including its indicator), the prefactor is determined before that measurement noise. Replace $C_j^t$ by $V_j$, then by $C_j^t/(1+t)+d_j$ exactly as above. The term is therefore $(1+t)/t$ times the corresponding one with $d_j$. For any visit number,
$E|H^-|^2\le k(1+t)$
by (13q) applied to $C^t$ and the earlier visits; the new selected product $\bar U_{jJ}d_j$ with its indicator has squared norm in expectation at most $\zeta$ by (13q) at size one. Thus all cross terms together are $O_{s,k}(\sqrt\zeta)$, padded by zero for stopped paths. We have proved
$$
E|H|^2\le(1+t)\bar w_n(k)+O_{s,k}(\sqrt\zeta).
$$
Projection now bounds the risk below by $1-\bar w_n(k)/(1+t)-O_{s,k}(\sqrt\zeta)$.

Finally transfer the original rule by truncation and clipping as in W3. Conditional on the source and initial variables the raw noises are independent and every fresh sample changes variance by $\delta$. The transcript KL is at most $k(\delta/s)^2/2$ by summing the Gaussian comparison in W2, regardless of the means. For fixed $k$ the bounded-loss error vanishes as $\varepsilon\to0$. Send the clipping and truncation errors to zero, then $\zeta\downarrow0$. This proves (13p). $\square$

For a flat unitary DFT on the **entire** record, $w_i(k)=\min(1,k/n)$. Thus every fixed depth tends to risk one as the full slack vanishes, and (13o) can force a positive fraction of the entire observation even at fixed local tolerance. This is not an infinite cost caused by counting the real values in each read.

<!-- source: stages/M1_alias_packets.md -->

### G8. A time-shift alias that changes the exponent

Here the unknown shift **actually mixes distinct source symbols**, with no change in the noise energy per matched degree of freedom. In particular the effect does not require varying the group dimension, adding independent pilot sensors, or spreading one symbol over $P$ otherwise unused chips.

#### Physical interpolation and signed aliases

Use $n=4q$ ticks, with unit clock spacing. At positions $4i,4i+1$ put a two-symbol packet for every $0\le i<q$. Partition the remaining positions $4i+2,4i+3$ in their natural order into packets of lengths $P=2^l,\ l\ge1$. Every tick carries an iid standard proper **source** symbol. The packet layout is public. The first two positions per four will be called the short lane. This is a designed waveform family, not an assertion about an unidentified protocol in an arbitrary crop.

In a packet let $\widehat X=F_P X$ be its unitary DFT in packet order. Choose bits $b_k\in\{0,1\}$ known to everyone and frequencies
$$
f_k=2\pi(k/P+2b_k),\qquad 0\le k<P .
$$
Within a guard of radius $1/4$ about the physical tick $a$ with packet index $j$, define
$$
x(a+t)=P^{-1/2}\sum_{k=0}^{P-1}\widehat X_k e^{i f_k(j+t)} .
$$
This is a genuine continuous-time waveform: extend the expression in each tick with a common smooth window equal to one throughout the guard and zero for $|t|\ge 1/2$. For instance integrate a positive smooth bump supported between $1/4$ and $1/2$, normalize the integral to fall from one to zero there, and reflect at zero. The separate terms join with zero derivatives. No assertion of ideal band limitation is made. The pulse windows allow nonconsecutive packet positions; $j$ is the packet index, not an unrecorded alteration of the physical clock.

A common delay $u\in[-1/4,1/4]$ induces the packet unitary
$$
U_P(u)=F_P^*\operatorname{diag}(e^{-if_k u})F_P.
\tag{13r}
$$
Indeed $e^{i4\pi b_k j}=1$ at integer packet indices. Thus $U_P(0)=I$ for **every** bit pattern, and $\|U_P(u)-U_P(u')\|\le6\pi|u-u'|$ by the exponential chord bound. The received tick is
$$
C_a=g e^{i(\phi+\omega a)} x(a-u)+Z_a ,
$$
with unknown $1\le g\le g_{\max}$, arbitrary phase and angular frequency, and iid proper post-gain noise of variance $s>0$. There is no separate pilot word. The source-only encoder sees the registered $X$ but none of the four nuisance parameters. The absolute target is $X_J$ as in G5. Require the same full and local caps uniformly and take the length limit first. All these statements concern **analog** observations.

At length two take $b_k=0$, so the vectors $(1,1)$ and $(1,-1)$ are eigenvectors with eigenvalues $1,e^{-i\pi u}$. For each larger $P=2^l$ use the signs of the first polynomial in the recursion
$$
A_0(z)=B_0(z)=1,\qquad
A_{l+1}(z)=A_l(z)+z^{2^l}B_l(z),\qquad
B_{l+1}(z)=A_l(z)-z^{2^l}B_l(z).
$$
That is, the coefficient of $z^k$ in $A_l$ is $(-1)^{b_k}$. The two halves do not overlap. For every $|z|=1$,
$|A_l(z)|^2+|B_l(z)|^2=2P$
by adding the two squares at each step. At $u=1/4$ the diagonal phases in (13r) are $(-1)^{b_k}e^{-2\pi i k/(4P)}$. Every matrix entry is therefore $A_l$ at a unit phasor divided by $P$, of squared modulus at most $2/P$ (the same bound is trivial at two). The exact alias at zero delay has become a dense **intersymbol** rotation. Both cases have unit singular values. This construction exploits a lack of a Nyquist restriction on the pulse shape, not an exact finite-dimensional continuous Weyl representation.

#### A fixed law of packet sizes

Fix $\alpha>0$. Of the $2q$ positions outside the short lane let the limiting **row fractions**, not packet fractions, be
$$
\pi_l=(1-2^{-\alpha})2^{-\alpha(l-1)},\qquad l=1,2,\ldots .
$$
One deterministic layout takes $\lfloor 2q\,\pi_l/2^l\rfloor$ packets of each length $2^l$ through $l=\lfloor(\log_2 q)/2\rfloor$ and fills the remaining even length with pairs. The rounding loss is $O(\sqrt q)$ rows before filling and the omitted limiting tail tends to zero by the geometric series. Thus for each fixed $L\ge2$ the limiting fraction of **all** rows in packets larger than $L$ is $\tfrac12 2^{-\alpha\lfloor\log_2 L\rfloor}$, between constant multiples of $L^{-\alpha}$.

**Theorem G8.** Write $h_*=\min(\varepsilon,\tau)$. For fixed $s,R,\alpha,g_{\max}$ and $0<\tau\le\tau_0<v-b$, sufficiently small $h_*>0$, the optimal worst-path read budget in this one-stream experiment satisfies
$$
\boxed{\displaystyle
K^*_{\mathrm{mix}}\asymp h_*^{-2}\log(e/\tau)+\tau^{-1/\alpha}.}
\tag{13s}
$$
With delay restricted to zero the second term is not needed. With a single common payload size $P=2^l$ instead of this tail (take $P\mid2q$ or fill fewer than $P$ terminal rows with pairs), the analog order for sufficiently small $\tau$ is $h_*^{-2}\log(e/\tau)+P$, uniformly in $P$ after the length limit. The full-read endpoint in all these cases is $b$.

At $\varepsilon=\tau\downarrow0$ there is a genuine **power change at $\alpha=1/2$**: the first term dominates for $\alpha\ge1/2$ including the logarithm at equality, and the second for $\alpha<1/2$. At fixed positive $\tau$ the first dominates. The register, ticks, variances and **ambient** action are the same with and without delay, but fixing the delay does remove one unknown. There are also comparisons with identical nuisance domains: replace the payload by flat guard pulses while keeping the short lane, or compare the two fixed shifts zero and $1/4$. It is the aperture needed to capture the column energy under a permitted shift that causes the extra cost. It would be incorrect to ascribe the exponent to a dimension of the gauge group.

**Lower bound.** At unit gain, zero phase and offsets we have W exactly, giving the first term and the full lower bound. At unit gain, zero carrier and phase and $u=1/4$ apply (13o) to the direct sum of (13r) placed at the known packet addresses. In every packet with $P>4k$ even the best $k$ raw probes see at most half of each column's energy. The limiting average unread energy is therefore at least $c_\alpha k^{-\alpha}$ for $k\ge1$. This forces the second term. For a single common $P$ the same argument gives a constant lower bound on excess when $k<P/4$, since half the ticks are payload. The maximum of the two costs bounds half their sum. By G7 the first term is necessary even at the fixed shift $1/4$ alone, as are the aperture cost and full lower bound. No estimation of $u$ is needed in this converse.


#### Proof of the matching upper bound

**Four reference probes in the short lane.** Apply (13e) to the $q$ groups of four ticks. Reserve **only the short pairs** of the selected groups as references. Use zero predictions at these $o(n)$ positions; the payload of those groups still carries ordinary data. On each reserved pair send a three-valued flag for the source vector lying within Euclidean distance one of $a_q(1,1)$, within one of $a_q(1,-1)$, or neither, where $a_q=(\log q)^{1/4}$. The balls are disjoint for large $q$. Each nontrivial flag has probability at least $\exp(-C\sqrt{\log q})$ by integrating the density over its ball of fixed volume. These flags cost $o(n)$ nats *in the worst case*. For every group $i$ use the first of its disjoint triples in (13e) with flags $+,+,-$, in that order. The probability that even one group fails is bounded by
$$
q\exp\{-\lfloor\sqrt q\rfloor\exp(-3C\sqrt{\log q})\}=o(1).
$$
Use clipped defaults on failure.

Read the first tick of each such pair and the second tick of the first pair. Write $A,B,C'$ for the phasors of the three first ticks and $A'$ for that of the additional tick (use unit fallback at zero). The four estimators are
$$
A^2\bar B,\qquad A'\bar A,\qquad C'A\bar B^2,\qquad
\Pi_{[1,g_{\max}]}\bigl(|C_{4(i+j)}|/a_q\bigr)
$$
for $e^{i(\phi+4i\omega)}, e^{i\omega}, e^{-i\pi u}, g$, respectively. Indeed the first two plus packets have no extra eigenphase and the minus packet has eigenphase $e^{-i\pi u}$. In the first product the offsets cancel by $2j-2j=0$; in the third they cancel by $3j+j-4j=0$. Thus the first two estimates raised only to powers at most three and multiplied give the ordinary phasors within the group. To recover the delay take a nearest point on the closed arc for $u\in[-1/4,1/4]$, breaking ties deterministically. The inverse is uniformly continuous there by the chord formula.

All errors tend to zero in probability uniformly over the nuisance and the **choice of group**. Conditional on the selected flags and reserved source, the departure of each reference from its stated noiseless model is bounded by $g_{\max}$ plus the modulus of its fresh noise, by unitarity on pairs. Each denominator scales at least as $a_q$ in the ideal model. Selection inspects no noises. We use convergence jointly on any bounded number of groups by a union bound, not a bound on the maximum noise of all $q$ groups.

**Converting a whole packet.** For an ordinary packet of length $P$ read its $P$ raw entries and at most $4P$ reference entries. Use the gain and phase estimates of the corresponding group for each tick. Divide out those estimated coefficients, and add fresh independent proper Gaussian noise of variance $s(1-\widehat g^{-2})$ at each tick. Apply $U_P(\widehat u)^*$ with a single estimate of delay for the packet, say that of its first tick. Use the same reference choices and simulated noises on repeats within a decoding operation. Conditional on all reserved symbols and their observations and the whole ordinary source, the recovered packet has exact noise covariance $sI$ and is proper Gaussian, with noises independent across disjoint ordinary packets. Its mean is
$$
U_P(\widehat u)^* D U_P(u) X^{(P)}
$$
where $D$ is diagonal with actual-to-estimated coefficient ratios. The deviation of this linear map from the identity in operator norm is at most $\|D-I\|+6\pi|\widehat u-u|$. This is bounded and tends to zero in probability uniformly for each fixed cap on $P$.

Consequently for any collection of such packets at public addresses with a fixed bound on their total row count, the joint law including the ordinary source, **W4 coding tape** and message is $o_q(1)$ in total variation from that using independent variance-$s$ observations of the ordinary symbols, uniformly over the nuisance. The private synthesis coins must be integrated out, not returned as extra variables of the comparison. Count the missing-triple event separately by its vanishing probability. Otherwise condition as above: the Gaussian KL is the squared mean discrepancy divided by $s$, and in expectation it tends to zero by independence of ordinary sources from references and their bounded second moments. Apply W3, average and discard unused coordinates. This comparison is **local to each finite code**, not to the entire growing record.

**Two cutoffs and packing.** Fix the two tolerances first. Choose a dyadic $L\asymp_{\alpha} \max(2,\tau^{-1/\alpha})$ so the limiting fraction with $P>L$ is less than $\tau/8$. Choose a finite dyadic $H\ge L$ so the fraction with $P>H$ is less than $h_*/8$. In the single-size case take $H=L=P$. Form two public lists of ordinary positions: packets of size $\le L$, and packets with $L<P\le H$. Keep each packet together in its list, which need not be physically consecutive. Ignore all larger packets. All ignored rows get the zero decision.

Take a finite W4 code with one chip per symbol, using tolerances $\varepsilon/4,\tau/4$, inner size $m=\lceil C h_*^{-2}\log(e/\tau)\rceil$ and sufficiently large **fixed** outer length $n_0$ divisible by $m$. The rate can be made strictly less than $R$ and the risks below $b+\varepsilon/2,b+\tau/2$ by the margins in (7), increasing $C$ if needed. Clip the decisions at a fixed sufficiently large level, using those margins. Repeat this code on consecutive $n_0$-row pieces in each list, discarding at most $2n_0$ terminal rows. No packet is split between lists. A packet can straddle codewords or contain discarded rows; include its **whole** observations when converting it. All indices and flags are charged, and both readers use this one archive.

For the full reader every finite codeword involves only a bounded number of packets of size at most $H$; the preceding comparison and W3 loss truncation therefore transfer its two average risks uniformly. Averaging needs no independence between copies of the code. Use the local rule only on the first list. On the other list and all discarded or reserved rows its zero decisions cost at most the corresponding fractions in expectation, since these positions are fixed independently of the ordinary data and the reference set itself is deterministic. The full and local caps follow for sufficiently large lengths. In a local question the $m$ inner rows are consecutive **in the list**, hence the complete packets intersecting them have at most $m+2L$ rows in total. The cost on every path is at most $5(m+2L)$ including references; the larger cutoff $H$ does not enter. With $u=0$ known, use the same references and singleton ordinary rows without any packet cutoff, since all signal maps are the identity. With flat payload guard pulses $x(a+t)=X_a$ for $|t|\le1/4$ and the original short lane, use singleton payloads and the original pair conversions on the short lane; the same bound without aperture then holds on the entire nuisance domain. This proves (13s). Sending both tolerances to zero proves the full endpoint. $\square$

This result uses no hypothesis of independent archival information across physically adjacent rows. It **does** use registered tick guards, unbounded Gaussian amplitudes and a length-first limit allowing an arbitrarily large but fixed full code before repetition. Smooth interpolation alone does not enforce a uniform physical bandwidth or locality of the fractional-delay kernel. An ordinary Nyquist receiver may exclude this particular obstruction; (13o) tests its actual sampling geometry rather than presupposing such an exclusion.

<!-- source: stages/M1_raw_rotation.md -->

### Q5. Leading raw-ADC loss for arbitrary growing unitary mixing

Even a dense mixing matrix with no bounded packet description permits an aperture-independent *full* quantization theorem. It is not permissible just to quantize the matched outputs of a unitary inverse when the ADC actually precedes the inverse.

Use G7 with known unitary $U=U_n$ and measurements $C=UX+Z$ with post-channel variance $s>0$. Observe the labels $A_0=Q_\Delta X$ at the encoder and $B_0=Q_\Delta C$ at the decoder, using Q1's symmetric grid, including saturation (or its larger G2s cutoff). Here $X,C,A_0,B_0$ denote entire words; the target is still analog. Rates, tape and full risk are as in W.

**Theorem Q5.** For **any sequence of square unitaries**, the full endpoint is
$$
\mathcal D_{\Delta,U}(R)=b+C_Q\Delta^2+o(\Delta^2)
\tag{13t}
$$
with (9)'s coefficient and remainder uniform in the sequence. Every fixed finite mesh has a strictly positive gap above $b$. Neither a uniform local cost nor a single-letter formula at nonzero mesh is asserted here. The proof gives quantitative tools for a blind, packet-local result next.

#### Converse: put the analog record back inside the source cells

Write $A=E[X|A_0]$ and $m=E[X|W,B_0]$, where $W$ is the index with its coding tape. The entropy comparison of (11) holds with first information term $I(X;C|B_0)/n$. That term is exactly the scalar Q1 quantity: $U X$ is iid standard proper and the noise and ADC act independently on its coordinates. In particular the fixed-mesh assertion follows. The second, posterior KL in (11) is subtler. At nonzero mesh the posterior need **not** factor after conditioning on all source labels. Split the KL on $A_0$ and discard the nonnegative label term. For the remaining expected conditional KL, let $G_{A_0,m}$ denote the law of $\mathcal{CN}(m,bI)$ restricted and renormalized in the specified product cell. Then
$$
\begin{split}
E\,{\mathrm{KL}}(P_{X|A_0,W,B_0}\|G_{A_0,m})
={}& E\,{\mathrm{KL}}(P_{X|A_0,C}\|G_{A_0,m})\\
&-I(X;C|A_0,B_0).
\end{split}\tag{13u}
$$
To see this, insert $C$ in the true conditioning and split the log ratio at the old posterior. Given source labels the tape and message are independent of $X,C$; $B_0$ is a function of $C$. The Gaussian reference **has not changed** and retains the original $m$.

The information penalty in (13u) is $O(n\Delta^4)$ uniformly. Compare $P_{C|X,B_0}$ to the independent, cell-restricted variance-$s$ Gaussian noise channel with mean $U A$ at the specified $A_0,B_0$. Expected KL to any such reference dominates the information by the chain rule. In one real cell $I$ of a variance-$a=s/2$ Gaussian, restricted densities with means $z,z'$ have
$$
{\mathrm{KL}}(p_{z,I}\|p_{z',I})
\le\frac{(z-z')^2}{2a^2}\sup_{\theta}\operatorname{Var}_{\theta,I}(T)
\le\frac{(z-z')^2}{2a^2}\begin{cases}
\Delta^2,& I\text{ ordinary},\\
a,& I\text{ overflow}.
\end{cases}
\tag{13v}
$$
Indeed the log normalizer of the weights $e^{\theta t-t^2/(2a)}$ on $I$ has first derivative the mean and second derivative the variance by differentiation; expand to second order from $\theta=z/a$ to $z'/a$. For the last bound let $m_I$ be the restricted mean. Integration of $-(t-m_I)p'(t)$ gives $\operatorname{Var}(T)/a=1-[(t-m_I)p(t)]_{\partial I}\le1$, since the two endpoints straddle the mean and infinite boundary terms vanish.

Now $E\|U(X-A)\|^2=n(d_\Delta+o(d_\Delta))$ by Q1, $d_\Delta=\Delta^2/6$. Every real component of $U(X-A)$ has bounded fourth moment uniformly: $UA=E[UX|A_0]$ and apply Jensen to the Gaussian coordinate. On each overflowing axis of $C$, Cauchy–Schwarz and the individual tail $O(\Delta^{100})$ make the expectation in (13v) at most $O(\Delta^{50})$. Sum over axes, without bounding the probability that **some** axis anywhere saturates. This proves the penalty bound.

The true distribution in the first term on the right of (13u) is now a product of variance-$v$ Gaussians with means $(U^* C)_i/(1+s)$ restricted to the source cells, because the analog inverse restores the independent channel. The reference also factors. Use (10) on a uniform coordinate with $X_i,(U^* C)_i,m_i$ in fixed compacts and discard all other nonnegative terms. The squared complex score difference averaged over all coordinates tends to $1/b-1/v$ along any codes with risks tending to $b$: exactly as in (11) the cross moment is the risk up to $O(\Delta)$, since
$$
E\|U^*(C-E[C|B_0])\|^2/n=O(\Delta^2)
$$
and the residual $X-m$ is orthogonal to functions of $W,B_0$. All fourth moments at the uniform coordinate are bounded, so the compact restriction can then be removed. This uses no dimension-dependent Taylor estimate. With (13u), and making the rate and length errors $o(\Delta^2)$ along a putative violating sequence as in Q1, we recover the same two lower contributions as in (9). The argument works with the matrix sequence itself varying with $\Delta$.

#### A projected-moment lemma for raw samples

We give a more general upper bound than needed for (13t). Allow the actual channel to be
$$
C=g V X+Z,\qquad 1\le g\le g_{\max},
$$
where $V$ is any square unitary, including any diagonal carrier rotation. Use the larger symmetric cutoff of G2s to cover variance $g_{\max}^2+s$ (Q1's cutoff suffices for $g_{\max}=1$). Let $M_\Delta$ be the G2s real midpoint rule applied on every axis. Let $P$ here select **any** $m_0$ distinct source coordinates as rows, and $T$ be a complex $m_0$-by-$n$ matrix satisfying
$$
TT^*\le I,\qquad \|gTV-P\|\le \xi .
$$
Both matrices are deterministic or fixed by conditioning on calibration that is independent of **all** ordinary source symbols, their labels, receiver noises and synthesis draws. They are not chosen by inspecting the ordinary observations or their archive. Put
$$
X'=PX,\quad A'=PA,\quad
B=T M_\Delta(C)+\sqrt{s+d_\Delta}\,(I-TT^*)^{1/2}Z',
\tag{13w}
$$
where $Z'$ is independent standard proper Gaussian; a positive semidefinite square root is defined by unitary diagonalization. Other Gaussian syntheses with this same covariance suffice.

There is $r_\Delta=o(d_\Delta)$, independent of all sizes and matrices, with the following property. Each of the six empirical moments in W4 on $(X',A',B)$, in W4 order, differs from the corresponding nominal value
$$
(1,\ 1-d_\Delta,\ 1+s+d_\Delta,\ 1-d_\Delta,\ 1,\ 1-d_\Delta)
\tag{13x}
$$
by at most $C(\xi+r_\Delta)+y$ except with probability at most $C e^{-c m_0 y^2}$ for $0<y<y_0$. Normalized squared norms have uniformly bounded second moments even without the bound on $\xi$. Constants depend only on the fixed variance and gain bound. The six moments **need not be formed from independent rows**.

We prove this directly. All real coordinates in $M_\Delta(C)$ are independent, centered, have a common second moment $(g^2+s+d_\Delta)/2+o(d_\Delta)$ and a uniform exponential moment of their squares. These follow from iid proper Gaussian marginals, symmetry, G2s's scalar rounding calculation and $|M_\Delta(t)|\le |t|+\Delta$. In particular all statements here are marginal over the ordinary source. The source-only moments concentrate by W4 step 1, with means from orthogonality and Q1. Three elementary concentration arguments handle the rest.

**1. Quadratic forms.** If $L$ is a real matrix with at most $2m_0$ rows and bounded operator norm, and $D$ has independent centered coordinates with a uniform exponential moment of their squares, then
$$
P\big(\big|\|L D\|^2-E\|L D\|^2\big|>m_0 y\big)\le C e^{-c m_0 y^2},\qquad 0<y<y_0 .
$$
Here and in the next steps constants multiplying $y$ can be absorbed by changing $c,y_0$. A centered scalar with this moment has $E e^{zD_j}\le e^{Cz^2}$ for every real $z$: for small $z$ use W4 step 1, otherwise absorb $|zD_j|\le c D_j^2+C_c z^2$. Write $H=L^\top L$; its norm is bounded and $\sum H_{ij}^2=\operatorname{tr}(H^2)\le C m_0$. The centered diagonal sum has log moment generating function at most $C z^2\sum H_{ii}^2$ for $|z|\le z_0$ by W4's same Taylor estimate on $D_i^2-E D_i^2$.

For the off-diagonal sum, choose an independent fair random subset $S$ of indices by independent coins. The sum equals four times the conditional average of $D_S^\top H_{S,S^c}D_{S^c}$ given $D$, by counting the two endpoint events in each ordered pair. Jensen and conditional integration of $D_{S^c}$ bound the exponential moment by the average over $S$ of $E\exp(C z^2\|H_{S^c,S}D_S\|^2)$. With $M=H_{S^c,S}$ introduce an independent standard real Gaussian vector $G$. This last expectation is
$$
E\exp(\sqrt{2C}\,zG^\top M D_S)
\le E\exp(C'z^2\|M^\top G\|^2)
\le e^{C'' z^2 m_0}
$$
for small fixed $|z|$. Indeed in the singular-value coordinates the Gaussian integral is the product of $(1-2C'z^2\sigma_i(M)^2)^{-1/2}$, with bounded largest squared singular value and sum $O(m_0)$. Markov on both signs for each part proves the tail. The argument also gives variance $O(m_0)$ by the moment generating function at zero, or by expanding the centered square.

Apply this to the real representation of the two concatenated linear maps in (13w) and their independent entries. Its norm is uniformly bounded. The normalized expected squared norm of $B$ is
$$
s+d_\Delta+g^2\operatorname{tr}(TT^*)/m_0+o(d_\Delta)
=1+s+d_\Delta+O(\xi)+o(d_\Delta),
$$
since $PP^*=I$ and $\|g^2TT^*-I\|\le (g_{\max}+1)\xi$. This gives the side energy estimate and the stated bounded moments.

**2. The conditional rounding bias.** Define the vector function
$$
h(VX)= E[M_\Delta(C)|X]-g V X .
$$
It is uniformly Lipschitz as a function of the real vector $VX$. In one axis differentiate the variance-$a$ Gaussian kernel in its mean $\mu$. For scalar noise $N$ the derivative of the smoothed midpoint is
$$
E[(M_\Delta(\mu+N)-M_\Delta(\mu))N]/a .
$$
Its magnitude is uniformly bounded, because clipping is nonexpansive and midpoint rounding differs from clipping to the outer boundary by at most $\Delta$. Subtract the linear term and include $g\le g_{\max}$. Derivatives and Gaussian integration are justified by at most linear growth.

Each axis of $h$ is centered by symmetry, independent of the other axes and has root second moment $o(d_\Delta)$. On the unbounded midpoint lattice the uniform mean error given $X$ is $O(\Delta^3)$: Taylor expand the shifted Gaussian density in each cell and sum as in G2s, using that its first derivative integrates to zero and the sum of the suprema of the second derivative times $\Delta$ is bounded independently of the translation (bound each supremum by its cell average plus the integral of the absolute next derivative). Saturation changes the conditional expectation by a term of root second moment $O(\Delta^{25})$ by conditional Jensen, the unconditional fourth moment and the single-axis tail. Thus $E\|T h(VX)\|\le\sqrt{m_0}\,o(d_\Delta)$ by the trace bound.

For completeness, if $F$ is a differentiable real function of standard Gaussian $G$ with $\|\nabla F\|\le K$, then
$$
E e^{z(F(G)-E F(G))}\le e^{\pi^2 z^2 K^2/8}.
$$
Use Jensen with an independent copy $G'$ in place of the mean. Along $G'\cos\theta+G\sin\theta$ from $0$ to $\pi/2$, write the difference as the integral of the derivative. Apply Jensen to the uniform angle. For each angle the rotated vector and its derivative are independent standard Gaussians, so the derivative of $F$ has conditional exponential moment bounded by that of a centered Gaussian of variance $K^2$. This gives the formula with the factor $\pi/2$ in the exponent argument. Here it suffices to use smooth functions with bounded gradients. Apply it to the norm of $Th(VX)$, first using $(\|\cdot\|^2+\delta)^{1/2}$ and then sending $\delta\downarrow0$; the real standardization changes constants only. Thus $\|Th(VX)\|/\sqrt{m_0}\le o(d_\Delta)+y$ with the claimed probability. Likewise
$\|(gTV-P)X\|/\sqrt{m_0}\le C\xi$
except with probability $C e^{-c m_0}$ by the same argument and the expected squared norm bound $m_0\xi^2$ (trivial for $\xi=0$).

**3. Cross moments.** Conditionally on $X$, each centered raw output $M_\Delta(C)-E[M_\Delta(C)|X]$ has independent real axes with uniformly bounded exponential moments of their squares, by subtracting $M_\Delta(gVX)$ before centering and the same clipping bound. Include the independent synthetic Gaussian variables. The linear-form bound in step 1 therefore gives for either $Q=X'$ or $A'$
$$
P\{|\operatorname{Re} Q^*(B-E[B|X])|>m_0 y\mid X\}
\le 2\exp(-c m_0^2 y^2/\|Q\|^2)
$$
with the natural zero convention. Outside an event of probability $C e^{-c m_0}$ the denominator is at most $C m_0$ by the source moments. Step 2 and Cauchy–Schwarz allow replacing $E[B|X]$ here in the empirical cross moment by $X'$ at cost $C(\xi+o(d_\Delta)+y)$. The remaining two moments are source-only. Taking the finite union and enlarging $r_\Delta$ proves (13x)'s assertion. In particular no factor $\sqrt{n/m_0}$ is incurred by projecting a large packet onto a small block. $\square$

#### Attainment of (13t)

Take $m_0=n,\ T=U^*$ and $g=1,V=U$. Use W4 with the nominal moments (13x) and **one** inner code, with no tuple repair needed at full read. More explicitly set $R'=R-2z$ with $z=o(d_\Delta)$ positive but dominating $r_\Delta$ as in G2s. For fixed small $\Delta$ let $n\to\infty$. W4 steps 2–4 require only the empirical moments above and independence of the original sphere from the data: the winning cosine and inner products meet the same estimates outside width $C r_\Delta$, the expected recovered risk differs from (6) by $O(r_\Delta+n^{-1/2})$ by integration and the norm bounds, and the chance of a wrong label match at rate $R'+z$ tends to zero. The latter changes the prediction only through a bounded normalized codeword difference. The cost at (13x) has the expansion (9) by the computation in G2s. Rates are strictly feasible and the constants were independent of $U,n$. This proves (13t). $\square$

The exact single-letter Q4 analysis used additional product structure at fixed mesh. Equation (13t) is a uniform leading full-risk expansion despite a possible **absence** of that structure, not a claim of product structure after raw rounding.

<!-- source: stages/M1_alias_adc.md -->

### G9. The raw-ADC threshold survives the fractional-delay transition

We now quantize **before** undoing the carrier, gain or fractional mixing of G8. There are still no calibrated pilots. The length limit is still first. Two complications are that a finite ADC cannot exploit diverging amplitudes and that the matched samples within a large physical packet are no longer independent. Counting each whole large packet as one independent sample in a concentration estimate would change the claimed power.

Use the deterministic G8 layout with payload packets in order of nondecreasing length (including the filler pairs). Use the G2s cutoff on the registered source and all raw side ticks. The side alphabet returned by one probe is a single complex cell label. The source-only encoder sees only its own labels. Keep the absolute analog target and minimax quantifiers of G8.

**Theorem G9.** The minimax full endpoint has expansion (9). In the regime of G8, for every fixed $\eta\in(0,1)$:

* If $C_Q\Delta^2\le(1-\eta)h_*$, the two-sided order **(13s)** holds for sufficiently small $h_*$. This includes G8's single-size comparison and is uniform in that size after the length limit.
* If $C_Q\Delta^2\ge(1+\eta)h_*$ as $\Delta,h_*\to0$, even unlimited reading cannot meet the two caps.
* These statements hold as well for the fixed delay $1/4$, and with the aperture term removed at fixed zero delay or with the flat payload control. The leading ADC coefficient does not detect the power change.

No exact formula at a fixed mesh or uniformity as $\eta\downarrow0$ is claimed. For the converses, every cell probe can be simulated from one analog probe. Use G7–G8 and restrict to unit gain, giving the offsets to the decoder; even at the fixed mixed shift Q5 applies. The minimum of the two excess tolerances is necessary at full read since that reader can simulate the local tree. We prove the matching assertions for $\Delta>0$.

#### Two visible eigenmodes from ordinary reserved data

Fix integers $m,L,H$ with $2\le L\le H$, to be chosen below. They are the inner code size and the two packet cutoffs. Divide the $q$ groups of four into $Q=\lfloor q/D\rfloor$ consecutive blocks of
$$
D=\max(4,m+2L)
$$
groups. Omit the incomplete terminal block, including any payload packet crossing its edge (at most $H$ additional rows among the packets we retain). With all parameters fixed this has vanishing cost. Apply (13e) on the $Q$ whole blocks, reserving **only the short lane** of each reserved block. The $o(q)$ short-lane reference positions are deterministic, independent of the source, and zero decisions are used on those positions. Store **all their source-cell labels** in the archive. This costs $o(q)$ nats because the alphabet is fixed in the length limit. Nothing inside a cell is reported. No search for extreme inputs is needed.

In a reserved pair at group $i$ write $X_0,X_1$ for its ordinary independent hidden symbols and $A_0',A_1'$ for their individual complex cell centroids. Let $\Pi$ denote unit-disk projection. For $h=\pm1$ use
$$
X_h^{\mathrm{mode}}=(X_0+hX_1)/2,\qquad
B_h=(\Pi(A_0')+h\Pi(A_1'))/2,\qquad
\zeta=\tfrac12 E[\overline{\Pi(A_0')}A_0'] .
$$
Then $|B_h|\le1$ and $E[\bar B_h X_k^{\mathrm{mode}}]=\zeta 1_{\{h=k\}}$ for $h,k\in\{1,-1\}$ by conditioning on the labels and independence and symmetry of the two entries. The scalar $\zeta$ is known from the source distribution and grid. It is bounded below for small meshes by $L^2$ convergence of the centroids, the 1-Lipschitz projection and positivity of its analog limit.

At each of the two physical ticks $a=0,1$ form the observable
$$
V_{i,a,h}=h^a\bar B_h M_\Delta(C_{4i+a})/\zeta,\qquad
E V_{i,a,h}=g e^{i(\phi+(4i+a)\omega)}\lambda_h+O(r_\Delta),
\quad \lambda_+=1,\quad\lambda_-=e^{-i\pi u}.
\tag{13y}
$$
Indeed the delayed signal on tick $a$ is $\sum_{k=\pm1}k^a\lambda_k X_k^{\mathrm{mode}}$, so the cross moment holds exactly before rounding. Since the multiplier is bounded, the conditional midpoint bias argument of Q5 step 2 gives the uniform remainder with $r_\Delta=o(d_\Delta)$ enlarged if necessary. The four statistics have uniform exponential moments of squared modulus and are independent **across groups**, not necessarily within a pair. These facts are marginal over the reserve symbols and noises. We do not condition on their labels in the pilot concentration calculation.

**Local fit.** For each target block use one of its fixed triples in (13e). In each of the three reference blocks estimate the ramp $\Omega=4\omega$ from the $D$ tick-zero plus-mode values by the lag-product and dyadic lift of G2s. Products at positive lags use independent pairs at their two ends. For the starting phase at each tick and mode, demodulate that sequence by the same fitted ramp and average. The true-ramp averages concentrate by W4 step 1, and the change to the fitted ramp is bounded by $D\operatorname{dist}_{2\pi}(\widehat\Omega,\Omega)$ times the average modulus, bounded by a constant outside an event of probability $C e^{-cD}$. This works even with the within-pair dependence. Use a demodulated modulus for gain clipped to $[1,g_{\max}]$. As in G2s, for any small $\xi>0$ the gain errors, starting phase errors and full span error $D\operatorname{dist}_{2\pi}(\widehat\Omega,\Omega)$ are at most $C(\xi+r_\Delta)$ except with probability $C e^{-cD\xi^2}$.

At either tick and every relative group, multiply the two normalized fitted phasors from the first and second reference blocks by the conjugate of the third. The offsets cancel because $j+2j-3j=0$. The result estimates the target carrier phasor times $\lambda_h$. Take the plus result for the carrier and compare minus to plus for the delay using G8's closed arc. A finite union over the three block fits suffices for **all** $D$ relative groups. This costs at most $6D$ reference reads per target block. It never selects a particular fourth root of the ramp.

**Full fit.** Instead average over the $\lfloor\sqrt Q\rfloor$ disjoint triples, separately at each relative group, mode and tick, multiplying the first two statistics in (13y) by the conjugate of the third. Their means as products equal $g^3$ times the corresponding target phasor times $\lambda_h$ up to $O(r_\Delta)$ by independence and (13y). Their second moments are bounded. The averages differ from these ideal values by at most $C(\xi+r_\Delta)$ except with probability $O_D(1/(\xi^2\sqrt Q))$ per target block, using Chebyshev and a union bound. Recover gain by a clipped cube root of the modulus, carrier by normalization of the plus average, and delay by comparing the phases on the same arc. All estimates use allowed defaults at singularities. At fixed $m,L,H,D,\xi,\Delta$, this full fit fails with probability $o_Q(1)$ for each block, uniformly in its location and in the nuisance. Both fits work even if the target is itself a reserved block, since the payload is independent of its short pairs.

**Payload ticks for either fit.** If $p_0,p_1$ are the normalized plus-mode fits at the two short-lane ticks of a group, use $p_1^a\bar p_0^{a-1}$ for the payload phasor at $a=2,3$. This is exact at the true phases by the linear carrier ramp. Telescoping the unit-modulus factors bounds the error by $(2a-1)$ times the larger of the two input errors. This uses no further observations and no fourth-root choice.

#### Coding despite dependent matched observations

Set aside reserved and omitted rows. Use the ordinary short pairs and the two payload lists $P\le L$ and $L<P\le H$ separately. Concatenate payload rows in the given physical packet order within their lists; for the short pairs use each maximal run of nonreserved blocks. Take consecutive inner codewords of $m$ rows in these lists and runs. Discard final incomplete words with zero predictions. There are $o(q)$ such discarded rows for fixed parameters because the number of runs is at most one plus the number of reserved blocks. A packet may straddle codewords; read the whole packet when converting any of its rows, even when some of its rows were discarded. Every locally decoded word in the first list or short lane thus requires at most $m+2L$ ordinary ticks located in at most two adjacent $D$-group blocks. This uses the sorted order and the separate treatment of gaps on the short lane. The hard read cap including calibration is at most
$$
m+2L+12D=O(m+L).
$$
The other list is decoded only at full read. Unused local targets receive zero.

Condition on all reserved short-lane sources and raw observations. This fixes the reference statistics and fits. Do **not** condition on the ordinary archive. For each ordinary packet derotate and divide by the estimated gain at each physical tick, add independent proper Gaussian noise of variance $(s+d_\Delta)(1-\widehat g^{-2})$, and invert the packet with one fitted delay as in G8. The full reader makes one consistent conversion per packet. The local reader can simulate the requisite converted rows using just their complete packets and its local fits. Use identical values for repeats in a decoding operation.

Take the union of the complete packets touching one inner word. Its true unitary $V$ in Q5 includes the carrier phases. For the $m$ selected rows the map $T$ on midpoints is row selection after estimated packet inversion, derotation and inverse gain scaling. Thus $\|T\|\le1$. On good fits, $\|gTV-P_{\mathrm{sel}}\|\le C(\xi+r_\Delta)$ by G8's operator bound on the **direct sum** (the maximum, not the sum, of the block errors). The noise added before estimated packet inversion has exactly the covariance in (13w) after inversion and row selection. On this word apply the projected-moment lemma, averaging over ordinary sources, ordinary raw noise and private synthesis as required. Even on failed fits the norm moment bounds in Q5 apply.

Use one W4 spherical code and independent first labels per inner word, with the nominal tuple (13x), and one tuple repair across all ordinary inner words. With $R'=R-2z$ and $C(\xi+r_\Delta)$ small enough compared to $z$, a word with good fits has:

* expected recovered normalized risk at most (6) plus $C(m^{-1/2}+\xi+r_\Delta)$;
* local wrong-index probability at most $C e^{-c m z^2}$;
* expected within-label log rank at most $C\sqrt m$ for full reading.

Indeed use the Q5 tail in W4 steps 2–4 exactly at and above the excess rate $z/2$ as in G2s; integrate the rank tail only above $R'+z$. The selected codeword has fixed norm even if the data are dependent. Failed fits cost $O(1)$ in conditional average risk and $O(m)$ in log rank. Constants in the good-word bounds and failure costs are independent of packet sizes and $L,H,D$. The probability of a failed local fit per locally decoded word is at most $C e^{-c D\xi^2}+o_Q(1)$, since at most two target blocks are involved. Full fit failures have expected word fraction $o_Q(1)$ by a union bound for each fixed $m,H,D$. This does not require simultaneous successful fits.

For the tuple repair, conditional on the reserved data, log ranks of words sharing no packet are independent: they use disjoint ordinary sources and receiver noises, independent private synthesis draws and independent first-stage tables. The further tuple hash is not used in these ranks. Each inner word shares packets with at most $m H$ other words. Thus for $N_w$ such words the conditional variance of their average log rank is at most
$$
C m^2(1+mH)/N_w
$$
by bounding each possible covariance by the product of the $O(m)$ bounds. Here $N_w\to\infty$ with fixed parameters, since even the short pairs have positive limiting fraction. Markov on the fraction of failed full fits and Chebyshev about the conditional mean give W4's log-rank budget with probability tending to one after enlarging the fixed constant. The same tuple repair rate and loss argument follows. This is why packet independence **between entire inner words** is unnecessary, while treating consecutive inverse outputs as iid without proof would not be valid.

Finally take the strict-margin regime and choose dyadic cutoffs as in G8 but with limiting ignored fractions below $\eta\tau/16$ and $\eta h_*/16$ respectively. This keeps $L=O_\eta(\tau^{-1/\alpha})$ for the fixed tail exponent. For a single size use $L=H=P$. Set $z$ a small multiple of $\eta h_*$ and $\xi$ a smaller multiple of $z$. Take $m$ as in G8 with a sufficiently large constant depending also on $\eta$. Then $r_\Delta=o(h_*)$, (6) at (13x) equals $b+C_Q\Delta^2+O(z)+o(d_\Delta)$, and $m^{-1/2}$, the rates $O(m^{-1/2})$ for repair, and the two local exponentials have the respective margins of W4 and G2s. Explicitly the rate remainder can be made below $z/2$, the nonexponential distortion remainders below $\eta h_*/4$, and both exponential loss remainders together below $\eta\tau/4$ by first shrinking the multipliers in $z,\xi$, then increasing the multiplier in $m$. The single archive therefore meets both caps including the lost fractions. At zero delay or with flat payloads treat those payload rows as singletons, with $L=H=2$, and keep the short-pair construction. With known zero delay its fitting step may simply return zero.

For the full expansion alone at each small $\Delta$ take $z=o(d_\Delta)$ dominating $r_\Delta$, $\xi$ a sufficiently small multiple of $z$, and choose $m$ so large that $m^{-1/2}=o(z)$. Increase $H$ so the limiting ignored fraction is $o(d_\Delta)$; one may take $L=H$. All these choices precede the length limit, and are finite at fixed mesh. This yields (9) from above and completes the proof. $\square$

**Why use cross moments rather than flagging whole runs?** As a comparison, one could flag blocks in which every short pair has cell centroids $(z_\Delta,h z_\Delta)$ for one prescribed sign and nonzero $z_\Delta$ near $1+i$. Dividing by those centroids gives (13y)'s means conditionally up to the same rounding bias because each conditional pair mean is an eigenvector. But the probability is the label-pair probability to the power $D$. For $\Delta=0.22$, the positive real and imaginary cell $[0.88,1.10)$ on both symbols and $D=32768$, its base-ten logarithm is approximately $-174344$ by the scalar Gaussian CDF. The comparison in `check_rotation.py` draws directly **conditional** on such labels; it does not claim to have found a typical occurrence. The actual G9 proof uses ordinary data and both modes of the **same** reserved pairs, not those rare flags. The geometric reservation and exponential archive search can still be impractical. This remains a length-first statement.

<!-- source: stages/M1_nyquist.md -->

### G10. Unmarked ideal Nyquist pulses: a dense fractional delay without a change of power

The example in G8 folds different spectral copies into one sampled band. Does a fractional delay on the *entire* ideal Nyquist band by itself have that effect? Consider three observation conventions. Time is in sample spacings, $X_0,\ldots,X_{n-1}$ are iid standard proper Gaussians, the analog target is $X_J$, and
$$
 C_a=g e^{i(\phi+\omega a)}x(a-u)+Z_a,\qquad 0\le a<n,\quad
 1\le g\le g_{\max},\quad |u|\le U,\qquad Z_a\sim\mathcal{CN}(0,s)
 \tag{13z}
$$
with iid independent noise. The offsets, including arbitrary phase and carrier, are common, unknown to both ends and fixed before the data and tape; the caps are uniform over them. There are **no pilot samples**. Write $\operatorname{sinc}(t)=\sin(\pi t)/(\pi t)$ with value one at zero.

* **Zero exterior:** $x(t)=\sum_{j=0}^{n-1}X_j\operatorname{sinc}(t-j)$. The integer samples outside the register vanish, not the waveform.
* **Independent exterior:** sum the same series over the integers with independent iid exterior symbols, in mean square at the specified times. Neither terminal receives the exterior symbols.
* **Periodic interpolation:** sum over the register with $\operatorname{sinc}$ replaced by
$$
 p_n(t)=\frac1n\sum_{\ell=-\lfloor n/2\rfloor}^{\lceil n/2\rceil-1}e^{2\pi i\ell t/n}.
$$
The *carrier* is applied at the actual sample addresses, not inside a circular shift of already modulated samples.

Use W's source-only encoder, registered loss, rate and local probe rules. At ADC use Q1 on **both** the source register and the raw ticks with mesh boundaries at integer multiples of $\Delta$ and last positive boundary $T_\Delta$ the first one at or above
$\sqrt{100(1+s+g_{\max}^2)\log(1/\Delta)}$.
Reading a tick gives only its two axis labels. Write $M_\Delta$ for midpoints with boundary values on overflow, $M_0$ for the identity and $d_\Delta=\Delta^2/6$. Let
$$
 m_* = h_*^{-2}\log(e/\tau),\qquad h_*=\min(\varepsilon,\tau).
$$

**Theorem G10.** For $U=1$, all three conventions have full endpoint $b$ in analog and expansion (9) at ADC. For fixed $0<\tau_0<v-b$, $0<\eta<1$, $0<\tau\le\tau_0$ and small $h_*$,
$$
 K^*\asymp m_* \qquad\text{if}\quad C_Q\Delta^2\le(1-\eta)h_* . \tag{13aa}
$$
The opposite strict-margin impossibility in Q1 holds too. Constants may depend on $s,R,g_{\max},\eta,\tau_0$. The same upper bound holds on smaller known ranges; zero offsets already give the lower bounds. G11–G12 will lift the one-tick bound on the **unknown** delay and distinguish a large fixed range from a range growing with the record.

We prove a little more for that use. Suppose $U=U_n=o(n)$ and an initial procedure, not using the question or the coding tables, returns a **common integer** $d$, $|d|\le\lceil U\rceil+1$. It may look at extra source information within the archive rules and at common raw receiver samples. Its reads must be repeated and counted on *every* question. If
$$
 \sup P(|u-d|>1)\le h_*^8+o_n(1),
$$
the upper bound needs only $O(m_*)$ **additional** reads and $o(n)$ auxiliary nats beyond W4. In G10 take $d=0$. Uniformity includes arrays of admissible meshes, with $h_*,\tau$ fixed in the length limit. The offset selection need not be independent of the subsequent observations.

#### Interpolation and interior comparisons

Let $U_n(w)$ here denote the square matrix $[p_n(a-j-w)]_{aj}$, not the range. It is unitary since the $n$ discrete Fourier vectors are orthonormal by a geometric sum. Its Fourier multipliers give $\|U_n(w)-U_n(w')\|\le\pi|w-w'|$. For real $t$, let $\|t\|_n$ denote distance to $n\mathbb Z$. The geometric sum and $|\sin(\pi t/n)|\ge 2\|t\|_n/n$ give
$$
 |p_n(t)|\le \min(1,1/(2\|t\|_n)).
$$
An infinite upper bound at a zero denominator is allowed. On compacts $p_n(t)\to\operatorname{sinc}(t)$ by the Riemann integral over $[-\pi,\pi]$ divided by $2\pi$. Indeed the absolute Riemann error is $O((1+|t|)/n)$, by the integrand derivative and the at most one mesh shift of the endpoints. For bounded $a,b$,
$$
 \sum_{j\in\mathbb Z}\operatorname{sinc}(a-j)\operatorname{sinc}(b-j)
 =\operatorname{sinc}(a-b).
$$
For the proof first sum $p_n(a-j)\overline{p_n(b-j)}$ over one centered period, obtaining $p_n(a-b)$ by Fourier orthogonality. Outside $|j|\le H$ the absolute tail is $O(1/H)$ for large $H$ uniformly for $n>2H$, by the preceding bound and Cauchy–Schwarz. Pass to the limit. This also proves the required square summability.

For each *deterministic* correct $d$, consider the virtual samples at address $a$ given by the actual $C_{a+d}$. They have residual delay $w=u-d$, $|w|\le1$, and phase intercept $\phi'=\phi+\omega d$. Use consecutive full inner blocks of an even size $m$ in the source register after omitting at least $\lceil\sqrt n\rceil+\lceil U\rceil+4m+10$ positions at both ends (omit just enough more for whole blocks). Predict zero on omissions. All samples and source lags below fit in the available registers, and any used virtual time or source position is at least $\sqrt n$ from the ends. Extend the *periodic virtual model* to all $n$ virtual ticks with independent noise for analysis.

Any fixed-size collection of interior source symbols and virtual samples has law within $o_n(1)$ total variation of that periodic model, uniformly in locations, correct $d$ and nuisance values. Discard duplicate variables first. In source-to-output covariance the entries agree to $o_n(1)$: on $|t|\le n-\sqrt n$ use compact convergence on each fixed compact and the two tail bounds elsewhere. Output-to-output covariance agrees exactly with periodic for independent exterior by the identity just proved; for zero exterior each missing row tail has squared norm $O(n^{-1/2})$, so the covariance error is $O(n^{-1/2})$ entrywise. All these centered proper Gaussian covariances have eigenvalues between positive constants. Indeed the noiseless map has norm at most $g_{\max}$ by orthonormal rows on the full line or period followed possibly by restriction, and a linear functional with coefficients $(z,y)$ on the selected sources and measurements has variance
$\|P^*z+V^*y\|^2+s\|y\|^2$
for the source selector $P$ and noiseless measurement map $V$. Use $\|z\|\le\|P^*z+V^*y\|+g_{\max}\|y\|$. Whiten by one covariance and diagonalize: for relative eigenvalues $\lambda_i$ the Gaussian KL is $\sum_i(\lambda_i-1-\log\lambda_i)$ by integrating the densities. Thus vanishing Frobenius error implies vanishing total variation by W3. This comparison precedes ADC, table lookups and all decisions. Normalized energies used below have bounded second moments in all three models by Gaussian fourth moments, $|M_\Delta(t)|\le |t|+\Delta$ per real axis and the contraction bounds. Hence truncation transfers the expectations too.

#### Sparse internal phase and delay measurements

Number the interior blocks consecutively. On each reserved block in (13e) and its two source neighbors on either side (two **symbols** suffice), add the complex source quadrant labels to the archive. These labels are known even at ADC. Their total cost is $o(n)$ for fixed $m$. Here **every** interior block, reserved or not, is also coded by W4. For each target block choose one of its $\lfloor\sqrt q\rfloor$ disjoint reference triples uniformly with independent public randomness, $q$ the number of whole blocks. Use the same choices on full read. Estimates need not be independent between blocks or independent of the target.

At reference block start $a_0$ put $t=a_0+j$, $0\le j<m$. Write $A_i^\circ$ for the conditional mean of $X_i$ in its quadrant and $\zeta=E|A_i^\circ|^2>0$. For $r=-1,0,1,2$ use
$$
 V_{j,r}=\overline{A^\circ_{t-r}}\,M_\Delta(C_{t+d})/\zeta .
$$
For any fixed deterministic weights $|\gamma_j|\le1$, in the periodic virtual model
$$
 \left|\frac1m\sum_j\gamma_j
 \left(V_{j,r}-g e^{i(\phi'+\omega t)}p_n(r-w)\right)\right|
 \le C(r_\Delta+y)
 \tag{13ab}
$$
except with probability $Ce^{-cmy^2}$, $0<y<y_0$. Throughout this argument $r_\Delta=o(d_\Delta)$ collects Q5 remainders and is zero at analog. We may replace $p_n$ here by $\operatorname{sinc}$ up to $o_n(1)$. Also $m^{-1}\sum|V_{j,r}|\le C$ outside probability $Ce^{-cm}$ by the raw energy bound.

For (13ab) first replace the raw samples by their conditional means given $X$ **before rounding**. The stated subtrahend is then the expectation by quadrant orthogonality. The unnormalized scalar sum is a bilinear form between the quadrant sequence and $X$ with matrix norm $O(1)$ and squared Frobenius norm $O(m)$ by the two row selectors and unitarity. The two sequences are dependent. For each real or imaginary part, group the two axes of each source site together. The centered same-site terms are independent with small-argument log moment generating function bounded by $Cz^2$ times the sum of squared diagonal block norms, by W4 step 1. Split different-site terms by the fair subset of Q5 step 1, now a coin **per site**. Conditional on the quadrant values on one side, the source entries on the other are independent centered Gaussians. Integrating those, then using the auxiliary Gaussian calculation of Q5 for the remaining independent bounded quadrant axes, gives the same $Cmz^2$ bound for small $z$. For the actual raw values add the conditional rounding bias and the centered conditional residual exactly as in Q5 steps 2–3, with the raw row selector in place of $T$ and the bounded weighted quadrant vector of norm $O(\sqrt m)$. Markov's inequality gives (13ab). The proof also works for any fixed integer lag within the source register in the periodic model and any interval of comparable length. No white rounding-error hypothesis has been used.

Here is an explicit two-resolution fit. Distances of carrier frequencies are circular modulo $2\pi$.

1. Maximize the modulus of the average demodulated by $e^{-i\theta j}$ over $r=-1,0,1$ and a circular grid of spacing at most $c_0/m$ and at least $c_0/(2m)$. The nearest lag has sinc at least $2/\pi$, whereas $|r-w|\ge3/4$ gives magnitude at most $4/(3\pi)$. Also the modulus of $m^{-1}\sum_j e^{i\delta j}$ is uniformly below one for $|\delta|\ge1/(4m)$ on the circle, for all large $m$. For $m|\delta|$ in a compact subinterval of $(0,\infty)$ this follows by uniform Riemann convergence to $\left|\int_0^1 e^{i m\delta t}dt\right|<1$; above a large constant use $\pi/(m|\delta|)$. Compare with the *best* lag at a closest frequency, where the modulus is at least $1-c_0$. Choose $c_0$ small, then a fixed small tolerance in (13ab) and small enough mesh. A union over $O(m)$ weights costs $Ce^{-cm}$. Except there the chosen lag has $|r-w|<3/4$ and the frequency error is below $1/(4m)$.
2. At the chosen frequency demodulate the first and second halves separately. In the ideal sinc formula the two half means are bounded away from zero and their phase quotient is $e^{i(\omega-\theta)m/2}$. Use the principal phase difference divided by $m/2$ to correct $\theta$. Apply (13ab) to all coarse candidates in the good window, only a **constant** number, using both half masks. The corrected slope has error at most $C(y+r_\Delta+o_n(1))/m$ outside probability $Ce^{-cmy^2}$, since the true phase difference has magnitude at most $1/8$. This is where searching the whole grid at *fine* stochastic accuracy could have inserted a false logarithm.
3. Take the whole demodulated averages at this refined slope for the chosen lag and the next one. Compare to demodulation at the true slope using the bound on $m^{-1}\sum |V_{j,r}|$ and $|e^{ix}-1|\le |x|$, then apply (13ab) at that true slope. The ideal ratio next/current, for $z=r-w$, is
$$
 \frac{\operatorname{sinc}(z+1)}{\operatorname{sinc}(z)}
 =-\frac z{1+z},\qquad z=-\frac{\text{ratio}}{1+\text{ratio}}.
$$
Use its real part for inversion of noisy data. Both denominators are bounded away from zero on the good interval at small error. Recover the gain from the current modulus divided by the positive sinc at the estimated argument, and the starting phasor by normalization. Clip $w,g$ to the allowed ranges, use bounded defaults on singular computations, and keep phasors unit. The maps on a fixed small tube of the good interval are Lipschitz by the displayed formulas. Errors in all three estimates are $O(y+r_\Delta+o_n(1))$ with the same tails.

Take the first two start phasors times the conjugate of the third. Equation (13e) extrapolates the phase to the target start exactly at truth, since $j+2j-3j=0$ in **block** steps. Use just the first fitted slope across the target and an $m$-tick halo on each side, and its gain and delay. The fitted phase diagonal $\widehat D$ on this halo-inclusive interval differs in norm from the true one by at most $C(y+r_\Delta+o_n(1))$ with the stated tails. No slope error is multiplied by the distance to the reference triple.

#### Inverting only the local halo

Let $P$ select the target $m$ rows and $S$ be the diagonal mask of those rows and the two halos. Let $D$ denote the virtual carrier diagonal and $C'$ the virtual observations. Decode with
$$
 B=\widehat g^{-1} P U_n(\widehat w)^* S\widehat D^* M_\Delta(C').
 \tag{13ac}
$$
Only the $3m$ masked observations are required besides the $3m$ reference probes. This same **periodic** inverse is used for all three conventions. There is no restoration noise in (13ac).

First work at true parameters in the periodic model and remove $S$. With $A=E[X|Q_\Delta X]$ or $A=X$ in analog, W4's six moments on $PX,PA,B$ meet (13x) to $O(r_\Delta+y)$ with the Q5 tails, except that the side energy needs only the **upper** bound. Indeed $T=g^{-1}P U_n(w)^*D^*$ has $gTDU_n(w)=P$. Removing synthesis in Q5 changes none of the cross-moment arguments. The side energy expectation is
$1+(s+d_\Delta)/g^2+o(d_\Delta)\le1+s+d_\Delta+o(d_\Delta)$
with the same concentration. For the omitted part,
$$
 \|P U_n(w)^*(I-S)\|_F^2\le C m\sum_{j\ge m-1}(1+j)^{-2}\le C'
$$
by the circular tail bound. Thus with the same tails its applied norm divided by $\sqrt m$ is at most $C(m^{-1/2}+y)$. To see this, the independent centered raw midpoints obey the linear subgaussian bound of Q5. The auxiliary Gaussian integral there gives $E\exp(c\|L M_\Delta(C')\|^2)\le C$ for this omitted map including the phase and gain, because its squared singular values sum to $O(1)$ and its norm is bounded. Finally restoring the mask and using fitted rather than true parameters costs $C(r_\Delta+y+o_n(1))$ in normalized norm, by the $\pi$ Lipschitz bound, the gain floor, the phase estimate and the $O(\sqrt m)$ raw halo norm outside probability $Ce^{-cm}$. No operator acting on a data-dependent vector of length $n$ has been bounded by a fixed-entry rounding estimate.

By Cauchy–Schwarz the six moments thus meet the one-sided specification to width $C(m^{-1/2}+r_\Delta+y+o_n(1))$. At all parameter defaults, normalized squared norms still have bounded second moments by the halo bound. For the other observation conventions transfer the conclusions for the **masked** algorithm by the finite interior comparison. The hypothetical full-period vector was only a proof device.

#### Spherical coding and repair despite shared supports

Use W4 with nominal moments (13x), spherical tables and random labels independent of every calibration tape and observation. Only a lower bound on the selected cosine with $B$ is needed: its numerator has the nominal positive limit to the indicated precision by W4 steps 2–3, and we have the required upper bound on the denominator. The actual norm of $B$ is also bounded below on the good event by its cross moment with $PX$. In the recovered quadratic risk the coefficient of the side energy is $(f/d_{\mathrm{W4}}-\lambda\theta)^2\ge0$, where $d_{\mathrm{W4}}$ denotes W4's nominal side energy. Thus its upper bound suffices there too. In particular, writing $D_*$ for (6) at the nominal moments and $R'$, and $L_b$ for the normalized squared loss on one block **if the selected codeword is returned**, we have
$$
 E(L_b-D_*)_+\le C(m^{-1/2}+r_\Delta)+o_n(1).
$$
This follows by integrating the moment and sphere tails, using the bounded second moments on the large-deviation event. Equation (8) holds above a shift $C(m^{-1/2}+r_\Delta)+o_n(1)$ in its per-row threshold, with an additional $o_n(1)$ in probability allowed from the interior comparison. For label rate $R'+z$, take $z$ greater than four times this width. Then the local label error is at most $Ce^{-cmz^2}+o_n(1)$. Moreover the expected **within-label log rank** is $\le C\sqrt m+o_n(1)$, not $m$ times a fixed tolerance: use W4's conditional Jensen bound $\log2+E(\log D_{\mathrm{rank}}-m(R'+z))_+$ and integrate the shifted (8), with the deterministic $O(m)$ truncation. The constants in the length errors may depend on $m$.

For full repair we justify concentration of the mean log rank. Fix a correct integer $d$ before looking at any data. A block log rank uses its own spherical and first-label tables, its independently chosen triple, and a footprint of $O(m)$ source and virtual observations in four bounded neighborhoods. It does **not** use the tuple hash. For two independent uniform block numbers the probability that any two neighborhoods across footprints are within wrapped distance $H$ is $O_m((1+H)/\sqrt q)$. For two targets this follows by uniformity; for a triple versus any given neighborhood condition on the other footprint's layout and use that its own $\lfloor\sqrt q\rfloor$ possible triples are disjoint, so at most $O_m(1+H)$ choices approach that neighborhood. Include the event of equal targets. For separated footprints in the periodic model the cross covariance is entrywise $O(1/H)$ by the kernel bound and independence of each separate input or output sequence. Both single-footprint covariances have the lower eigenvalue bound already shown. The same Gaussian KL argument compares the joint law to the product within $o_{H\to\infty}(1)$ at fixed $m$; use the two-footprint interior comparison for the other models. Conditional here means given only the **layouts**, never the reference labels. The layouts and private block tables of distinct blocks are independent. Since log ranks are bounded by $O(m)$, the second moment of their average differs from the square of its expectation by $o(1)$, first $n\to\infty$, then $H\to\infty$. This argument allows arbitrarily many uses of a single measured tick across questions. W4's deterministic rank-list count and independent tuple hash now give full recovery except with probability $o_n(1)$.

Use $z$ a sufficiently small fixed multiple of $\eta h_*$ and $R'=R-2z$, and let $m$ be an even rounding up of a sufficiently large fixed multiple of $m_*$. The nominal risk is $b+C_Q\Delta^2+O(z)+o(d_\Delta)$ by G2s. The width, repair rate and recovered excess bounds can be made smaller than any prescribed small multiple of $\eta h_*$ as needed; the local label failure contributes $Ce^{-cmz^2}+o_n(1)$ to expected risk by Cauchy–Schwarz with a possibly smaller $c$.

If an initial selector is used, there are at most **three** correct integers for a given $u$. Apply all estimates to each of their deterministic virtual problems, with the same archive, and sum only the **positive excesses** and failure probabilities. In particular the recovered baseline $D_*$ is paid once. On the event of an incorrect selector the mean loss over *all questions* is bounded by a constant times
$$
 1+\|X\|^2/n+\|M_\Delta(C)\|^2/n .
$$
Indeed each codeword norm is bounded in normalized units even on default, and each raw tick occurs in at most three translated target-plus-halo intervals for a common $d$; reference values enter only through clipped parameters. This bound has bounded second moment uniformly, so the extra risk is $O(h_*^4)+o_n(1)$. Choose the constants above with room for these factors. The two caps and the rate now follow. This proof did not condition on the selector's correctness.

At zero nuisance the channel is exactly W with one chip, and Q1 applies at the enlarged cutoff. These give both lower bounds. At full read take both tolerances equal, first just above the asserted ADC cost by an arbitrary fixed relative margin, then send the margin to zero; analog uses arbitrarily small tolerances. This proves G10 and the stated selector extension. $\square$

<!-- source: stages/M1_delay_range.md -->

### G11. Delay uncertainty: a converse for searching with an informative archive

An unknown integer part of delay is not just another coordinate in a small smooth group chart. At analog precision, does unbounded sample amplitude make its acquisition free? The answer depends on the order of the *record length* and *delay range* limits. We give a matching order also for the crossover.

Use (13z) with any of the three exteriors, $0\le U=U_n=o(n)$, and write
$$
 D=1+\lfloor U\rfloor,\quad L=\log n,\quad
 B_\Delta=1+\log(1+\log(1/\Delta)),\quad B_0=+\infty .
$$
Use $\log^+ t=\max(0,\log t)$, and define
$$
 \mathcal A_n=
 1+\log^+(D/L)
 +\log\left(1+\frac{\log D}{1+\log^+(L/D)}\right)
 +\frac{\log D}{B_\Delta}. \tag{13ab1}
$$
The mesh may vary with length. As in G10 fix tolerances **before** taking length large. Allow a worst-path budget $k_n$ on each length, not an average query cost. The rate and risks have the same $o_n(1)$ convention as in W.

**Theorem G11 (lower bound).** In W's regime, every sequence achieving the two caps satisfies, eventually along its achieving lengths,
$$
 k_n\ge c(m_*+\mathcal A_n).
 \tag{13ab2}
$$
Constants here depend only on $R,s,\tau_0$; either ADC or analog is allowed. G12 supplies the matching upper bound with G10's strict margin and gain hypotheses.

The term $m_*$ follows by the zero-offset restriction and W. If it failed infinitely often at fixed tolerances the bounded depths on that subsequence would contradict the W lower bound in closure. One might hope to get the remaining terms by saying a good estimator must identify the delay. This is **not assumed**. For very small local excess there is a shortcut: use (13o) at an integer delay to force a hit on the measurement of the requested symbol (simulate missing boundary symbols separately). But its coefficient can be smaller than the desired range of excesses. We instead average a signed, noisy simulation over possible delays. It works even when the decoder inspects the entire compressed index before searching and never explicitly reports a delay.

#### A signed Gaussian simulation with a controlled second moment

Use a uniform random $d$ from $0,\ldots,D-1$ as the true delay, $g=1,\phi=\omega=0$. It is independent of the source, index and tape. At address $a$ the true signal is the symbol at $a-d$ with periodic reduction, zero exterior, or independent exterior, respectively. Write $X^{\mathrm{ext}}$ for this source array, with each period represented once. In the calculation below condition on this array, the tape, index and question. Pad any tree to exactly $k=k_n$ distinct visits by discarding repeats and adding unused probes after stopping. We need only consider $1\le k<n$, since W excludes zero in this regime and the claimed lower bound is $o(n)$ for fixed tolerances.

Put $g_0=v-b-\tau_0>0$. Under the zero-offset full cap, W1 implies that for small $h_*$ and large $n$ the best risk with the same archive and the **entire** matched record $Y^{2s}=X+N$ with independent variance-$2s$ noise is at least $v-g_0/8$. Indeed W1 gives this at some $s+\delta\le 2s$ and adding independent noise cannot improve it. The argument uses $h_*$ because a full reader can simulate the local one. Even giving the independent exterior and extra independent noises for it cannot improve this risk.

We construct estimates from this worse record. For every candidate $d$ simulate the same tree at its physical addresses, returning the shifted $Y^{2s}$ (for exterior, the appropriate signal plus independent variance-$2s$ noise), plus a fresh independent perturbation of variance $s$ per visit, with the actual ADC applied **last** if present. The $2s$ noises are common by underlying source position across all candidates, including the zero exterior if used. The extra perturbations are integrated out separately for each tree. Given the conditioning background, along one path the $k$ pairs of noises $(N_i,E_i)$ are iid with respective variances $2s,s$. This follows by induction on fresh visits; although the means depend on the path, the next pair is unexposed. Set $w=3s$. We will weight the output by a real polynomial of the $E_i$ so that the innovation law of $(N_i+E_i)$ effectively has variance $s$ rather than $w$.

Here are the details, including the conditioning cost of this inversion. For $Z$ standard proper in $\mathbb C^k$ use
$$
 F_z(Z)=(1-z)^{-k}\exp\{-z\|Z\|^2/(1-z)\}
 =\sum_{j\ge0} P_j(Z) z^j
$$
near zero. This is the density ratio of variance $1-z$ to one for $0\le z<1$. Direct Gaussian integration gives
$$
 E F_z(Z)F_{z'}(Z)=(1-zz')^{-k},\qquad
 E P_j(Z)P_\ell(Z)=1_{\{j=\ell\}}\binom{k+j-1}{j}.
$$
The coefficient identities follow by differentiating at zero, allowed by Gaussian integrability with a slightly reduced exponent. For any fixed $0<a<1$, $E F_a P_j=\binom{k+j-1}{j}a^j$ by the same argument, and $E F_a^2=(1-a^2)^{-k}$. Thus the squared residual from the first $m+1$ terms at $a$ equals $\sum_{j>m}\binom{k+j-1}{j}a^{2j}$ by expanding the geometric series in $k$ factors. Furthermore
$$
 E[F_z(E/\sqrt s)\mid (N+E)/\sqrt w=Z]=F_{sz/w}(Z)
$$
by changing the variance of $E$ under the weight and adding $N$. Equating coefficients in expectation against arbitrary bounded test functions proves the corresponding conditional identities for $P_j$.

Take $a=1-s/w=2/3$, $m=\lceil C_0 k\rceil$, and use the signed weight
$$
 K(E)=\sum_{j=0}^m (aw/s)^j P_j(E/\sqrt s).
 \tag{13ab3}
$$
For any fixed $a<a'<1$ the conditional weight's squared error from $F_a(Z)$ is at most $(a/a')^{2m}(1-a'^2)^{-k}$. Make its square root at most $\delta_0 e^{-k}$ for any required fixed $\delta_0>0$ by increasing $C_0$. Also $E K^2\le e^{C_1 k}$ by the orthogonality formula, bounding the binomials by $2^{k+j}$. $C_1$ can depend on $\delta_0$. The construction involves finite polynomials, not a positive kernel claiming a reversal of data processing.

Clip the original prediction to a fixed disk of radius $M$ by W3, with increase in base MSE at most $g_0/8$ up to $o_n(1)$. For candidate $d$ let $f_d$ denote that prediction on the simulated trajectory. For fixed background the trajectory is a function of the innovation vector, so
$$
 Z_*=\frac1D\sum_{d=0}^{D-1} E_E[K(E) f_d\mid Y^{2s},W,J,\text{exterior data}]
$$
is an available statistic. In this formula $E_E$ means integrate over the extra perturbations only, and the exterior data include the exterior $2s$ noises. Its conditional mean given the background (averaging the common noises too) differs by at most $M\delta_0 e^{-k}$ from the mean of the **clipped true prediction** averaged over delay and true noise. This uses the preceding $L^2$ error and the innovation representation, not a nonadaptive path likelihood. Jensen makes that latter mean at least as good in mean squared error as the randomized prediction, conditional on the background. We next control the conditional variance of $Z_*$.

#### A collision test

For two independent proposal simulations using independent uniform delays and **independent** noise arrays, let $p$ be the conditional probability that the two shifted address sets intersect, in the underlying array. Then
$$
 \operatorname{Var}(Z_* \mid \text{background})\le 2M^2 e^{C_1 k}\sqrt p.
 \tag{13ab4}
$$
Here variance of a complex scalar uses squared modulus. To see this expand the conditional second moment with shared $2s$ noises and subtract the same expansion with independent copies. Draw the first simulation and assign its visited noises to the common array. Run the second with independent noises at fresh positions, substituting shared noises on overlap. The two versions agree until a hit. This gives the required coupling since the first path leaves the other coordinates fresh. The independent perturbation vectors $E,E'$ (one each per path) may be kept fixed across the coupling. Their weights have product second moment at most $e^{2C_1 k}$. Cauchy–Schwarz on the hit event proves (13ab4).

Consequently there is a sufficiently large fixed $A$ such that $p\le e^{-Ak}$ on a background event of probability $1-o_n(1)$ is impossible for an achieving sequence. Indeed clip $Z_*$ itself to the same disk. Its $L^2$ distance to the conditional mean of the clipped true prediction is at most
$$
 M\delta_0 + \sqrt{2}M e^{(C_1/2-A/4)k}+o_n(1)
$$
by nonexpansion and boundedness on exceptional backgrounds. Choose $\delta_0$ small, **then** $A$ large. By the root MSE triangle inequality this would give risk strictly below $v-g_0/8$ on the degraded record. No variance bound on a rare exceptional background is needed.

For the following estimates fix the first shifted set of at most $k$ positions. In the independent second simulation each possible path of raw returned values specifies an ordered unshifted address list *without knowing $d$*. At most $k^2$ of the $D$ candidate delays can translate this list to hit the first set, since a pair of positions specifies at most one delay (also modulo $n$ for $D<n$). This applies even with arbitrary source-dependent index information in the fixed background. Densities of the unrounded innovation proposals along any such path are products of variance-$w$ Gaussian factors with the appropriate means. We bound the mass of these paths in three ways. The constants below may depend on $A,w$.

**1. ADC envelope.** For a complex label $b'$ take the supremum $q(b')$ of its probability over all Gaussian means with variance $w$. Then $\sum q(b')\le (2+2T_\Delta/\sqrt{\pi w})^2$: sum the density bound times each ordinary interval length on each axis, with one for each overflow. Thus
$$
 p\le k^2 e^{C k B_\Delta}/D.
$$
This forces $k\ge c\log D/B_\Delta$ by (13ab4), with small bounded terms already covered by $k\ge1$. The cutoff, not the logarithm of the cell count, controls this cost.

**2. Adaptive analog amplitude.** This and the next bound also apply to rounded paths by using analog values in the path calculation and rounding inside the rule. With probability $1-o(1)$, for **every** physical address $a$,
$$
 \sum_{d=0}^{D-1}|X^{\mathrm{ext}}_{a-d}|^2\le C(D+L).
$$
Indeed the terms for one address are independent exponentials of mean one or zero constants. Their moment generating functions at $1/2$ are at most two; take a union over $n$ addresses. On this event, for the next fresh proposal at any fixed physical address, the sum over delays of its second moments is at most $C_w(D+L)$. Use this for each possible prefix, before integrating the prefix density. Let $V_0=1$, take thresholds
$$
 T_i^2=C_w' e^{(A+5)k}(1+L/D)V_{i-1},\qquad V_i=V_{i-1} T_i^2/w,
 \quad 1\le i\le k .
$$
The probability of first leaving the disks $|y_i|\le T_i$ at step $i$ is at most $e^{-(A+5)k}$: bound the prefix density by $(\pi w)^{-(i-1)}$, integrate over the product of prefix disks, use the second-moment bound and sum over the uniform delays. Inside all disks the hit count gives $k^2 V_k/D$. In particular
$$
 p\le k e^{-(A+5)k}+k^2 V_k/D,\qquad
 \log V_k\le C_A 2^k(k+1+\log^+(L/D)).
$$
The last bound follows by iterating the affine recursion in $\log V_i$. For the collision requirement not to be violated, necessarily
$\log D\le C_A' 2^k(k+1+\log^+(L/D))$.
Divide by $1+\log^+(L/D)$ and use $1+k\le 2^k$ to obtain the third term in (13ab1). This estimate explicitly permits successive adaptive readings to target ever rarer, higher amplitudes.

**3. A range larger than the available rare stretches.** Suppose $D>L$ and $k\le c_*\log(D/L)$ with $c_*$ small. We show the forbidden small collision probability. For any ordered list of $k$ distinct physical addresses call a delay bad if the corresponding sum of $k$ shifted squared signal magnitudes exceeds $Hk$. For fixed list and delay the probability is at most $\exp[-(H/2-\log 2)k]$. Two delays use independent source entries if their shifted lists are disjoint. The conflict graph on delays has degree at most $k^2$, since each coincidence specifies a difference. If there are at least $r$ bad delays, greedily retaining a vertex and removing its neighbors yields at least $\lceil r/(1+k^2)\rceil$ mutually disjoint bad delays. Equivalently, to bound the chance of many bad delays it suffices to exclude any independent subset of size
$$
 j=\left\lceil D e^{-Hk/8}+C L\right\rceil .
$$
For $j\le D$ a union bound over those subsets costs at most
$$
 (eD/j)^j e^{-(H/2-\log 2)kj}\le e^{-Hkj/4}
$$
for sufficiently large $H$ (use $\log(j!)\ge j\log j-j$ from the integral). For $j>D$ exclusion is automatic. Union over at most $n^k$ lists proves that, except on a source event of probability $o(1)$, **every list** has at most $(1+k^2)j$ bad delays. The same bound holds for every shorter distinct prefix at the same threshold $Hk$, by completing it to length $k$.

Along a proposal trajectory the probability that the *noise* energy exceeds $Hk$ is at most $2^k e^{-Hk/(2w)}$ by independence of the fresh innovations. Before a first crossing of signal energy $Hk$, the observed prefix therefore has squared norm at most $4Hk$ unless there is this noise exception. For a prefix of length $i-1$, the next address is determined by that prefix. At most $(1+k^2)j$ delays can cause a signal crossing at the next observation. The volume of the complex $l$-ball of squared radius $4Hk$ times the density bound $(\pi w)^{-l}$ is
$(4Hk/w)^l/l!\le(C_w H)^k$ for $0\le l\le k$, by integrating the Gaussian in radial coordinates or by repeated disk integration, and $l!\ge(l/e)^l$. Thus the probability of a first signal crossing, summed over the steps, is at most $k(C_w H)^k(1+k^2)j/D$ plus the noise exception. With no crossing and no noise exception the final hit count applies in that same ball. Hence
$$
 p\le 2^k e^{-Hk/(2w)}
 +(C_w H)^k\left[k(1+k^2)\big(e^{-Hk/8}+(CL+1)/D\big)+k^2/D\right].
$$
First choose $H$ sufficiently large relative to $A,w$ (the volume grows only as a power of $H$ per visit). Then choose $c_*$ sufficiently small so $D/L\ge e^{k/c_*}$ absorbs the remaining terms including the polynomials in $k$. This gives $p\le e^{-Ak}$ on the high probability source event, a contradiction. This proves the second term in (13ab1).

All these inequalities are uniform in the decision rules. If any required lower bound failed along a subsequence, the clipped simulation on that subsequence would contradict W1. Taking the maximum, equivalently the sum up to a constant, proves (13ab2). $\square$

<!-- source: stages/M1_delay_growth.md -->

### G12. Matching adaptive acquisition across the whole sublinear delay range

**Theorem G12.** For (13z), $0\le U_n=o(n)$, and any of the three interpolation conventions, assume W's regime and $C_Q\Delta^2\le(1-\eta)h_*$ with a fixed $0<\eta<1$, including analog. For small enough $h_*$ there are archives and rules with
$$
 k_n\le C(m_*+\mathcal A_n), \tag{13ab5}
$$
and the required full and local caps up to $o_n(1)$. The same length-first interpretation and constants as G10 apply, independent of the range or mesh sequence. Together with G11 this gives a two-sided order. In particular the full endpoint at fixed mesh still has expansion (9) on refinement, and Q1's opposite strict margin is infeasible. The range can be chosen as a function of the tolerances before taking length large.

Here are some consequences. They count **accesses**, not computation or finite-length encoder storage constants.

* For any fixed finite $U$ the order is $m_*$ at analog, and $m_*+\log(2+U)/B_\Delta$ at ADC. The analog comparison constants are independent of $U$ but the length required need not be. The ADC denominator grows only like the log of the log of the inverse mesh.
* With $D\asymp\log n$, acquisition in analog costs order $1+\log\log\log n$ for large $n$, in addition to the ordinary local budget up to constant factors. For $D\le(\log n)^\alpha$ with fixed $0<\alpha<1$ it is bounded. For $D\ge(\log n)^{1+\gamma}$ with fixed $\gamma>0$ it costs order $\log D$. A fixed sufficiently fine **nonzero** mesh already forces order $\log D$ for unbounded $D$, even when the analog addition is bounded.
* The additive crossover is not a count of phase, clock or delay parameters. In particular taking length first at each delay range is not equivalent to letting the range grow proportionally to a fixed positive power of length less than one. None of these estimates concerns unknown offsets that remove a nonvanishing fraction of the word from the aperture.

**Proof strategy.** It suffices by G10 to return one common integer $d$ with $|u-d|\le1$ except with probability $h_*^8+o_n(1)$. We will use an ordinary cross-correlation search down to a *list* of about $\log n$ plausible delays. A shorter list permits larger source amplitudes **simultaneously over the remaining possibilities**. We exploit this successively, with a different decision once the ADC ceiling binds. This is where both variable-precision and variable-length terms enter. Let
$$
 \mathcal S_0=\{-\lceil U\rceil,\ldots,\lceil U\rceil\}.
$$
It has size at most $2D+1$. The sets below consist of integers in $\mathcal S_0$; they represent possible continuous delays by closed radius-one intervals.

#### First screen with ordinary amplitudes

At a block of $M$ consecutive receiver ticks near $n/2$ use (13ab) without any virtual shift, with $r$ ranging over $\mathcal S_0$. Store the needed source quadrants in at most $O(D+M)$ nats. Compute for each lag the maximum of the same modulus scores over the coarse frequency grid of step comparable to $c_0/M$. In the periodic calculation the response factor is $p_n(r-u)$, since the physical delay here is $u$ itself. The proof of (13ab) is unchanged: the shift matrix is unitary even far from zero. The nearest lag has response magnitude at least $2/\pi-o_n(1)$ and every $|r-u|>1$ gives at most $1/2$ by $D=o(n)$ and the kernel bound. Hence for all large $M$ and sufficiently small mesh the nearest score exceeds $0.56g$ except with probability $C e^{-c M}$; each lag farther than one exceeds or equals $0.56g$ with probability at most $C e^{-cM}$. Here we used a union over $O(M)$ carriers at a fixed small accuracy. Knowledge of $g$ is not required to rank the scores.

For $M=O_{h_*}(\log n)$ this calculation transfers **simultaneously** over the lags to the other models, with $o_n(1)$ added to the resulting failure bound. Couple the whole source register and include the independent exterior if necessary. Conditional on that input the $M$ analog measurements have the same noise covariance in the two models. Their squared mean differences in expectation are $O(Mn^{-1/3})$: at each centered observation the two interpolation rows differ by $O(n^{-2/3})$ per entry within $n^{1/3}$ of the shifted location by the Riemann bound, and the sum of either squared tail is $O(n^{-1/3})$ since the location stays in the middle half for all large $n$. Divide by $s$ for Gaussian KL and use W3. The lags use this same raw block and the same now coupled source.

If $D>L^2$, just take the highest score, with $M$ a sufficiently large multiple of $\log(eD)+\log(e/h_*)$. The bound follows by a union bound, since $\log D\le2\log(D/L)$ here. Return the resulting integer. Otherwise $D\le L^2$. Choose a fixed $a_0\in(0,1)$ and put
$$
 A_{\mathrm{in}}=C_{\mathrm{in}}\log(e/h_*),\qquad
 H_0=\left\lfloor L(a_0/A_{\mathrm{in}})^4\right\rfloor .
$$
This tends to infinity at fixed tolerances. If $|\mathcal S_0|\le H_0$, keep that whole set without any screening. Otherwise keep the $H_0$ highest scores, breaking ties by address, using
$$
 M=\left\lceil C\big(\log(e/h_*)+\log^+(D/L)\big)\right\rceil .
$$
The chance the retained set has no integer within one of $u$ is $\le C(1+D/H_0)e^{-cM}+o_n(1)$: if the nearest score is good, this failure requires at least $H_0$ bad far scores; use their expected count. For fixed sufficiently large $C_{\mathrm{in}}$ and then $C$, the bound in both screen cases is $\le h_*^8/4+o_n(1)$, since $\log A_{\mathrm{in}}=O(\log(e/h_*))$. In all cases $M=O(m_*+\mathcal A_n)$.

#### Synthesizing rare reference patterns from the *source*, not from a pilot port

Suppose the current list $\mathcal S$ has size $1\le H\le H_0$. Define
$$
 A(H)=a_0(L/H)^{1/4},\qquad A_{\max}=T_\Delta/(8g_{\max}),\qquad
 A=\min(A(H),A_{\max})
 \tag{13ab6}
$$
with $A_{\max}=\infty$ in analog. Thus $A(H)\ge A_{\mathrm{in}}$ and the ADC ceiling, if present, is also larger than any required **fixed** constant by taking $h_*$ sufficiently small. We allow $A_{\max}<A_{\mathrm{in}}$. The previous screen uses typical symbols; the new observations will be exceptional. The receiver knows their addresses by looking only at charged source information and the common tape.

For any chosen $\nu\in[-\pi/2,\pi/2]$, we want three separate addresses with signal magnitudes, before gain and carrier,
$$
 A,\qquad A(2+\cos(\nu u)),\qquad A(2+\sin(\nu u))
 \tag{13ab7}
$$
to within fluctuations of bounded scale for **every true $u$ represented by the list**. It is important not to prescribe a large-amplitude pattern over the full *diameter* of a scattered list. We give the construction.

**Interpolation window.** There is a nonnegative function $K_0(t)=c\,\operatorname{sinc}(t/16)^4$ such that $\sum_{j\in\mathbb Z}K_0(t-j)=1$, with $K_0(t)\le C(1+|t|)^{-4}$. Also each $K_0(t-j)e^{i\nu t}$ is recovered exactly from its integer samples by sinc interpolation. To prove both assertions, write $\operatorname{sinc}(t/16)$ as the integral of $e^{i t\theta}$ under a uniform probability density on $[-\pi/16,\pi/16]$. The fourth power therefore has a continuous density on $[-\pi/4,\pi/4]$ in this integral representation, positive near zero, by fourfold convolution (the first two give a triangular density). Write the integral with $d\theta/(2\pi)$ and choose $c$ so the resulting multiplier equals one at zero. Translation and modulation multiply it by a character and shift its band, respectively, leaving the support inside $(-\pi,\pi)$. For any of these functions $F$, its multiplier has Fourier coefficients $F(l)$ in the expansion with $e^{-i l\theta}$. They are absolutely summable by the fourth-power decay. The series equals the multiplier: the averages of its partial sums through order $m-1$ are convolution with $m^{-1}|\sum_{j=0}^{m-1} e^{ij\theta}|^2$ under normalized angular measure. This kernel integrates to one by orthogonality and tends uniformly to zero away from zero by the geometric sum. Uniform continuity thus gives convergence to the multiplier, as well as to the absolutely convergent series. Integrate the series against $e^{i t\theta}$ to get sinc interpolation. For the partition identity, apply the same coefficient calculation to $K_0(t-l)$ as a function of the integer $l$ (reflect and translate the kernel), and evaluate its multiplier at zero. This proves the assertions.

Let $B=\lceil A\rceil+3$, let $\Lambda$ be the union of integer intervals of radius $B$ around the **negatives** of the retained integers, and let $W_0(t)=\sum_{j\in\Lambda}K_0(t-j)$. Then $0\le W_0\le1$, $|\Lambda|\le C H A$, and $1-W_0(-u)\le C B^{-3}$ for a represented $u$. For the three addresses use target means on local integer offsets $l$ given by the samples of
$$
 A W_0(t),\quad A(2+\cos(\nu t))W_0(t),\quad
 A(2-\sin(\nu t))W_0(t),
$$
respectively. The sign in the last expression uses the evaluation time $-u$. Denote one such sequence by $\mu_l$. It is real and nonnegative, and
$$
 \sum_l (|\mu_l|+|\mu_l|^2)\le C H A^3 ,
 \tag{13ab8}
$$
since $\sum_l W_0(l)=|\Lambda|$ and $\sup|\mu_l|\le3A$. Prescribe only the offsets $|l|\le\lceil 4L^2+20\rceil$. The ignored absolute tail is $O(A|\Lambda| L^{-6})=o_n(1)$ uniformly, because $D\le L^2$, $A\le a_0 L^{1/4}$ and $H\le H_0$. Thus sinc evaluation gives (13ab7) to deterministic error $O(1)$ by exact interpolation and the window bound, not a sum of uncontrolled sidelobes.

**Producing a mean by flags.** One trial at a candidate center uses just coarsened source labels and independent public coins. On a real Gaussian axis of variance $1/2$, for any required $\mu\in[0,3A]$ one can flag with probability at least $\exp[-C(\mu+\mu^2)]$ so the conditional mean is $\mu$ and the centered conditional value has a uniform exponential moment of its square. For small $\mu$ accept the positive sign always and the negative with probability $1-p$, where $p=2\mu/(E|X_{\mathrm{axis}}|+\mu)$. Symmetry gives mean $p E|X_{\mathrm{axis}}|/(2-p)=\mu$, and the probability cost and moment bound follow. Use this up to half the positive sign mean, including zero. Above it, group bins into intervals of common width between one and two (take $\lceil1/\Delta\rceil$ mesh bins for ADC and width one at analog), with a boundary at zero. The two adjacent conditional centroids bracketing $\mu$ exist since $3A+5<T_\Delta$ for sufficiently small mesh. Their interval probabilities are at least $e^{-C(1+\mu^2)}$ by the Gaussian density. Give them the barycentric weights with mean $\mu$ by accepting in each interval with probability equal to its desired weight times the smaller of the two prior probabilities divided by that interval's prior probability. Other values fail. The centered deviation is bounded by four. The fixed unit in this last exponent is absorbed by $C(\mu+\mu^2)$ on this range. At either precision it suffices to store signs and these grouped labels up to the available whole groups or an axis threshold of order $n$, whichever comes first, merging the rest by sign. This costs $O(\log n)$ nats per position even for arbitrarily fine input. No information within an ADC cell is used.

Flag independently on each site for its desired real mean and leave the imaginary axis untouched. By (13ab8) the probability that all flags pass at one candidate is at least
$$
 \exp(-C H A^3)\ge \exp(-C a_0^4 L/A)\ge n^{-1/16}
$$
on choosing $a_0$ sufficiently small, or the fixed minimum $A$ sufficiently large. Conditional on passing, centered site deviations are independent and uniformly subgaussian by the exponential-square bound and Q5 step 1. The same is true for the unconstrained symbols outside the prescription. The sinc evaluation of their centered sum has a uniform subgaussian bound on each axis by the squared row norm at most one. There is no requirement that all deviations individually be tiny.

**Making the trials independent where needed.** For clarity we describe a deterministic allocation that also validates adaptive changes of the list. Reserve up to $\lceil L^3\rceil$ probe slots, with $\lfloor n^{1/8}\rfloor$ possible trial centers per slot; the read bound below uses fewer slots for large $n$. Put all centers in the interior, and separate them and the screen by at least $n^{1/2}$ ticks, possible since their total span at this spacing is $o(n)$. Store all grouped labels in their prescribed windows, even at unused slots. This costs $O(n^{1/8} L^6)=o(n)$ nats in worst-case cardinality. The separate screen and G10 data also fit the rate. Test one slot at a time, choosing the first passing center for its desired profile. A trial failure at all centers of the slot triggers a default. Only the passing **receiver sample** costs a read, since every flag and all trial searches use the index and independent coins alone.

For this part of the proof only, replace the measurement at every potential center and at the screen by sinc interpolation truncated to the source radius $\lfloor n^{1/3}\rfloor$ around that center, using the screen center for the whole screen. Couple the entire source and any exterior. Each actual raw mean differs in mean square by $O(n^{-1/3})$ uniformly by the same Riemann and tail calculation as for the screen, since $D\le L^2$. The number of potential observations is $O(n^{1/8}L^3+M)$. The joint Gaussian noise KL conditional on the source, averaged over it, is therefore $o(1)$. This gives $o(1)$ total variation before **any** choices, even for the periodic interpolation and after ADC. In this truncated comparison model every slot uses disjoint source and measurement variables from all earlier slots and the screen. The rule ignores future slot labels and coins until their turn. Consequently conditional on the past, for a fixed next desired profile, trials are independent and the all-fail probability is $\le\exp(-c n^{1/16})$. The first passing center has exactly the law conditional on its own flags. Its measured signal has the required conditional mean up to $O(1)$ and a uniform subgaussian fluctuation. Earlier failed trials do not change that law. The scalar post-gain noise and unknown unit phasor preserve the required tail bounds. For ADC the ideal phasor times the desired gain-scaled amplitude lies inside the cutoff by (13ab6), so by nonexpansive clipping and rounding the observed magnitude differs from its ideal by at most the pre-ADC perturbation norm plus $2\Delta$. This step does not assume that actual noisy samples cannot clip.

#### List contraction and the adaptive cost

At one stage choose $r$ frequencies and form an $r$-vector from (13ab7), using three slots per frequency. If $m_{\ell,0},m_{\ell,1},m_{\ell,2}$ are the three observed magnitudes, use
$$
 Y_\ell=m_{\ell,1}-2m_{\ell,0}+i(m_{\ell,2}-2m_{\ell,0}).
$$
When the list still represents $u$, outside slot failures the inequality
$$
 \left\|Y-g A(e^{i\nu_\ell u})_{\ell=1}^r\right\|
 \le \sqrt{Ar}/16 \tag{13ab9}
$$
fails with probability at most $C e^{-cAr}$ for sufficiently large $A$. Indeed each component error has a uniform conditional exponential moment of a small constant times its squared modulus, including the bounded deterministic offset. Multiply these moment bounds over fresh slots at fixed stage design, or condition successively with successful-slot indicators, and use Markov. The bounded term per component is absorbed by taking the minimum $A$ large. This proof concerns the independent truncated model; all subsequent decisions transfer with the single $o_n(1)$ comparison error.

Retain exactly those integers $d$ in the list for which some $u'$ within one of $d$ and some $g'\in[1,g_{\max}]$ fit (13ab9) with those parameters. This is a compact search; any ties in choosing a fit for final use may be broken by least parameter values, with measurability from minimization of continuous functions on compact intervals (equivalently approximate by finite nets). For two fits with difference $z$ of delays,
$$
 \sum_{\ell=1}^r |1-e^{i\nu_\ell z}|^2\le r/(64A).
$$
Indeed $|g e^{ix}-g'e^{iy}|^2=(g-g')^2+gg'|e^{ix}-e^{iy}|^2$.

For a given stage call an ordered pair $d,d'$ bad if the last display is possible for some $z\in[d-d'-2,d-d'+2]$ with $|z|\ge1/4$, including pairs with $d=d'$. We justify two deterministic choices of frequencies. Draw independent uniform frequencies in $[-\pi/2,\pi/2]$ just for the existence proof. At fixed $|z|\ge1/4$ the probability that $|1-e^{i\nu z}|\le C_0/\sqrt A$ is at most $C/\sqrt A$: count periods in the interval of length $\pi|z|$ and use the linear lower bound for sine up to $\pi/2$. A bad pair forces at least half the components to be small also at a point of a mesh of spacing $\le1/(10\sqrt A)$ in the allowed pieces, by the uniform frequency bound. There are at most $C\sqrt A$ such points by choosing a regular mesh including endpoints. A union over subsets therefore bounds the bad-pair probability by
$$
 C\sqrt A\,(C A^{-1/4})^r . \tag{13ab10}
$$
All lists are subsets of a finite set at each length. Satisfactory deterministic frequencies may be fixed separately for each list by the expectation argument below; the tape need not convey source-dependent real numbers.

* **Uncapped stage** ($A=A(H)< A_{\max}$). Use a fixed sufficiently large $r_0$ so (13ab10) is at most $A^{-6}$ for the required large $A$. Choose frequencies with at most $H^2 A^{-6}$ bad ordered pairs, by averaging. If this upper bound is below one, any two fits differ in delay by less than $1/4$. Return the nearest integer to a fitted delay in this case. If continuing, write $H'$ for the new count. Among its ordered pairs at most $5H'$ have integer differences of magnitude at most two. All others must be bad, so
$$
 (H')^2-5H'\le H^2 A^{-6},\qquad
 H'\le 5+H A^{-3}\le 6H A^{-3}
$$
since continuation requires $H\ge A^3$. This is a bound even on a wrong but nonempty list. An empty list triggers a default. At a continuation $\log A(H')\ge (7/4)\log A(H)-(\log6)/4\ge(3/2)\log A(H)$ for sufficiently large initial amplitude. Equivalently the list shrinks by an accelerating factor.
* **Capped stage** ($A=A_{\max}\le A(H)$). Take
$$
 r=\left\lceil C\left(1+\frac{\log(eH)}{\log A}+\log(e/h_*)\right)\right\rceil .
$$
Then (13ab10) times $H^2$ is below one, so choose a design with **no** bad pairs. Finish as in the previous stopping case. The rate of growth of $\log A_{\max}$ is comparable to $B_\Delta$ for sufficiently small mesh, by the prescribed cutoff. This final stage costs at most $C(1+\log D/B_\Delta+\log(e/h_*))$ probes. There is at most one capped stage.

At successful stages the true delay always remains a fit, so the final rounded integer is within $3/4$ of truth. Clip the returned integer to $[-\lceil U\rceil-1,\lceil U\rceil+1]$ in all cases. The increasing uncapped amplitudes make the sum of $C e^{-cAr_0}$ at most $h_*^8/4$ for large enough $C_{\mathrm{in}}$, by a geometric bound starting at $A_{\mathrm{in}}$. The capped failure is at most $h_*^8/4$ by its choice of $r$. Together with the screen, negligible slot failures and joint comparison this is the required selector guarantee.

To count stages let $H_1$ be the first retained list size. If nonempty, $\log A(H_1)\ge c(1+\log^+(L/D))$ using $H_1\le 2D+1$, the fixed $a_0$, and the minimum initial amplitude. During any continuing path $\log A(H)$ increases from this by at most $(\log H_1)/4$. Since each continuation multiplies this logarithm by at least $3/2$, their number is bounded by
$$
 C\left[1+\log\left(1+\frac{\log D}{1+\log^+(L/D)}\right)\right].
$$
Thus the preallocated slots suffice on every path. The selector uses $O(\mathcal A_n+\log(e/h_*))$ actual probes. It is the same on every question and uses no W4 table. G10, charging it afresh each time, proves (13ab5). The full and strict-infeasibility conclusions follow as in G10 since the additional accesses are $o(n)$ at fixed tolerances and the subexperiment with zero offsets is present. $\square$

This construction uses source-only side information in the **index**, no tagged pilots in the receiver. It relies on unbounded Gaussian source support, a linear front end up to the stated ADC, an ideal interpolation law, and length before the tolerance limits. The powers of $\log n$ in the trial allocation are not a recommendation for finding rare patterns in an available laboratory recording. In particular (13ab3) is a converse argument, not a numerically stable decoder.

<!-- source: stages/M2_streaming.md -->

## M2. Eight-layer complex streaming operators

### S1. Definition, exact hold and work

This is an analytic family, **not** a modification of the pretrained host. Take eight layers $\ell=0,\ldots,7$, a fixed bank of time scales $T_j>0$ and a fixed bank of angular carriers $\omega_b$. A branch mixes scales at the same carrier using fixed nonnegative row-stochastic weights $W_{\ell,jk}$. Let $q\in\mathbb C^2$ be unit, $0\le\lambda\le1/8$, and $\Pi$ projection onto the unit disk. A positive input reference $r$ transforms by $r\mapsto gr$. With $r=1$ fixed at both gains the family need not be gain-invariant. Write $z=\Pi(x/r)$, including zero. Suppress carrier subscripts.

Use complex row states $S=S_{\ell j}\in\mathbb C^{1\times2}$ and inputs
$$
v_{0j}=z,\qquad v_{\ell j}=(1-\lambda)z+
\lambda\sum_k W_{\ell,jk}\Pi(S_{\ell-1,k}q)\quad(\ell>0).
$$
For $|v|\le1$ define the unit column, projector, gate and write
$$
k(v)=\frac{(1,|v|^2/4)^\top}{\sqrt{1+|v|^4/16}},\quad
P=kk^*,\quad \eta=\tfrac12+|v|^2/8,\quad M=I+\eta P,\quad H=\eta v k^* .
$$
The continuous comparison equation is
$$
\dot S=i\omega S+T^{-1}(H-SM). \tag{14}
$$
It is a leaky complex delta rule: $H-SM=-S+\eta(v-Sk)k^*$. Successive projectors need not commute. Solve in layer order. For bounded continuous inputs the linear integral equation in each layer has a unique solution on any compact interval: iterating its integral right side gives successive differences bounded by $C B^m t^m/m!$ after $m$ iterations on an interval of duration $t$ with coefficient bound $B$, by repeated integration. Uniform convergence solves the equation; iterating the same difference estimate gives uniqueness. The same proof works for bounded measurable inputs with Lebesgue integrals and absolutely continuous solutions: the integrands remain measurable and bounded on each compact at each iterate, the factorial bound is unchanged, and uniform convergence permits integration of the limit. In that case the differential equations and derivative inequalities are understood almost everywhere, with estimates integrated using absolute continuity. This covers even a bounded normalized signal oscillating near a zero of its normalizer.

**Streaming algorithm.** At step $n$ use the current $z_n$ and already updated lower states at that tick. For a cell hold $v(t)=e^{i\omega(t-t_n)}v_n$ over the preceding interval of length $h$. Define
$$
a=e^{-h/T},\quad b=e^{-(1+\eta)h/T},\quad
d=\eta(1-b)/(1+\eta),\qquad Z=e^{i\omega h}.
$$
With $S^-$ the old state, update by
$$
S^+= Z S^-[a I+(b-a)kk^*]+d v k^* . \tag{15}
$$
This is the **exact** endpoint of that held-input cell, not exact for arbitrary analog $x$. Demodulation by $e^{-i\omega(t-t_n)}$ removes the carrier; the complementary projectors evolve at rates $1/T,(1+\eta)/T$, and integration along $P$ gives $d$. The delayed Hermitian resonant readout is $R_n=\bar z_n Z S^- q$; its instantaneous version is $\bar z_n S^+q$. A soft two-scale Vernier feature is $B_{jk}=\overline{S_jq}\,S_kq$; a fixed stored lag can use a known carrier transport as above. These bilinears avoid hard peak selection; they do not assert that any CFO can be uniquely decoded.

For $J$ scales, $B_f$ carriers and at most $w$ nonzero couplings per row, eight layers require $O(8N J B_f(1+w))$ operations in the fixed-cost elementary-function model. Dynamic state is $2J B_f$ complex words per layer plus fixed scratch, excluding input, emitted outputs, training tape and any downstream attention cache. This count assumes sparse evaluation and a bounded number of readouts per branch. The reference Python implementation stores an additional residual array and a delayed-output buffer and multiplies a dense scale matrix ($O(J^2)$ per carrier and layer); forming every scale pair is also quadratic in $J$. Work is $O(N)$ and state per layer $O(1)$ in $N$ for fixed banks and precision, including $10^3\le N\le10^7$.

### S2. Uniform contraction, Lipschitz constants and covariance

**History convention for S2–S6.** Every reference initial row in a unit-norm, speed or input-perturbation estimate is in the closed unit ball, normally zero or from a compliant history. A two-unit reset bound assumes both histories are so bounded. For perturbed storage use the specific extra allowances of S4. A bound on initial *differences* alone would not control the speed or the forcing from a changed coefficient.

**Theorem S.** In exact arithmetic unit-ball states stay there under (14) and (15). In the following bounds $L=3$ and $\chi=L\lambda\le3/8$. Integer translation and matched modulation are exact on corresponding histories; fractional translation and unmatched parameters have the S3 error envelope.

**Proof.** For a homogeneous difference the squared norm derivative is $-2T^{-1}S M S^*\le-2\|S\|^2/T$, as the imaginary carrier cancels. A forcing of norm $F(t)$ contributes at most $\int_{t_0}^t e^{-(t-u)/T}F(u)\,du$ by superposition of the homogeneous flow (differentiate the integral to verify the inhomogeneous solution). Since $\|H\|\le5/8$ the unit ball is invariant. In the step rule $0<b\le a<1$, $d\le\eta(1-a)$ by integration, so $a+d\le1$. For $A=Z[aI+(b-a)P]$ one has $I-AA^*=(1-a^2)(I-P)+(1-b^2)P$. With $\mathcal P_0=I$, $\mathcal P_{j+1}=\mathcal P_j A_j$, summing differences gives
$$
\sum_{j<m}\mathcal P_j(I-A_jA_j^*)\mathcal P_j^*=I-\mathcal P_m\mathcal P_m^* .
$$
This complex quadratic flux identity uses no commutation or normality of the product.

The map $y\mapsto(1,y)^\top/\sqrt{1+y^2}$ has derivative norm $1/(1+y^2)$ for real $y$. The inequality $||v|^2-|v'|^2|\le2|v-v'|$ gives Lipschitz constants $1/2,1,1/4$ for $k,P,\eta$ (expand the outer products). Hence $M,H$ have constants at most $7/8,19/16$ by the product inequality, with $\|M\|\le13/8$. For a reference state of norm $\le1$ the sum $7/8+19/16<3$ bounds the forcing discrepancy in units of $1/T$. For matched poles this gives
$$
\|S^+-\widetilde S^+\|\le a\|S^--\widetilde S^-\|+(1-a)L|v-\widetilde v|. \tag{16}
$$
In subtracting equations keep the perturbed homogeneous coefficient on the difference and the **reference** bounded state in the forcing; only the latter needs the bound. Disk projection is nonexpansive by W3. Let $E_\ell$ be the maximal state discrepancy over branch and time in a layer, $e=\sup |z-\tilde z|$, $I_\ell$ the corresponding initial discrepancy. Unrolling gives
$$
E_\ell\le I_\ell+L e+\chi E_{\ell-1},\qquad E_{-1}=0.
$$
The same estimate holds for (14) by integration. With matched initial states the input Lipschitz constant is at most $L(1-\chi^{\ell+1})/(1-\chi)$, with $e\le\sup|x-\tilde x|/r$ for a common reference. A reference error alone contributes at most $|\log(r'/r)|$ to $e$, since $a\mapsto\min(1,|x|e^{-a})$ is 1-Lipschitz. For identical data the maximal discrepancy $D_n$ across all layers satisfies
$$
D_n\le Q_hD_{n-1},\qquad Q_h=\max_j\frac{a_j}{1-(1-a_j)\chi}<1 .
$$
Indeed use (16) at a maximizing branch with the current lower-layer difference bounded by $D_n$. This quantifies missing prehistory: insert a bound of two at a reset. In continuous time the maximum decays at least as $e^{-(1-\chi)t/T_{\max}}$: at an active maximizer its upper derivative is at most $-(1-\chi)D/T_j$ by the same energy estimate (at zero use the forcing norm); the right derivative of a finite maximum takes the maximum over active indices. Integrate on compact intervals using absolute continuity.

For $x'(t)=g e^{i(\phi+\nu t)}x(t-u)$ and $r'=gr$, let $\omega'=\omega+\nu$. Then the transformed trajectory is $\widetilde S(t)=e^{i(\phi+\nu t)}S(t-u)$ in the $\omega'$ branch. Substitution into (14) proves it: $M$ is invariant, $H$ acquires the same phase, and differentiation gives the extra $i\nu$. Lower-layer inputs obey the same law by radial projection. In (15) for $u=mh$ the previous phase is transported by $e^{i(\omega+\nu)h}$; cancellation gives the same formula at each tick including the current lower-layer coupling. Carrier labels can be taken modulo $2\pi/h$ in (15). Prehistories, origin phases and masks must correspond. The state is degree zero in gain and degree one in phase, or multiply by $r$ for a degree-one amplitude output. This is a pathwise identity on corresponding inputs, not a coupling of fresh post-gain noises in G2 or a consequence of the pilot estimator. Hermitian readouts are phase/gain invariant at corresponding ticks with carrier **relabeling**, not equality of unrelated fixed bins. Products of two unit-bounded outputs have error at most the sum of factor errors by expanding the difference; an unmatched one-step rotation after accounting for modulation incurs at most the chord of its phase mismatch. $\square$

### S3. Two clocks, spectral roll-off and grid mismatch

**Theorem S3.** Compare each grid to (14) at a specified physical time, with the S2 unit-ball reference history. Suppose $x(t)=\int e^{i\xi t}\,d\mu(\xi)$ with finite complex measure $\mu$ (integrable spectra and tones are included). A bound on the demodulated input modulus of continuity over an interval of length $h$ is
$$
B_\omega(h)=\min\left(2,\frac{1}{r}\int\min(2,h|\xi-\omega|)\,d|\mu|(\xi)\right)
\le \frac{h}{r}\int_{|\xi-\omega|\le\pi/h}|\xi-\omega|d|\mu|+
\frac2r|\mu|\{|\xi-\omega|>\pi/h\}. \tag{17}
$$
Use the largest $B$ over compared reference carriers. Let $T'_j,\omega'$ be deployed counterparts, with matched coupling weights and labels. Put $\rho=\max|\log(T'_j/T_j)|$, $\delta_\omega=\max|\omega'-\omega|$ in the continuous comparison (choose a representative before sampling), $T'_{\max}=\max T'_j$. One valid bound for the state discrepancy at ticks is this recursion:
$$
H_h=B+3h/T_{\min},\qquad
e_{-1}=0,\quad e_\ell=I_\ell+\chi e_{\ell-1}
 +L(H_h+h\delta_\omega)+T'_{\max}\delta_\omega+3(e^\rho-1).
\tag{18}
$$
Here $T_{\min}=\min T_j$ in the reference; $I_\ell$ bounds initial discrepancy. With common $I$, sum the constant forcing including $I$ times $(1-\chi^8)/(1-\chi)$. For a time between ticks, demodulate, hold the preceding sample, and remodulate by $\omega'$; add $3h/T_{\min}+h\delta_\omega$. For two numerical clocks, e.g. $h$ and $h/\lambda_s$ under $f_s\mapsto\lambda_s f_s$, sum the two bounds after mapping both to the same continuous trajectory. For fractional $u$ compare at $t$ and $t-u$ by S2. Include both history errors if the records are cropped. An ADC-response perturbation of normalized samples by $\sigma_z$ adds $L\sigma_z$ in each layer.

**Proof.** Demodulation commutes with clipping, and $|e^{i\xi t}-e^{i\xi t'}|\le\min(2,|\xi||t-t'|)$ gives (17). Out-of-band frequencies folded by multiples of $2\pi/h$ can change the demodulated normalized analog waveform by at most twice that tail mass divided by $r$, since each changed phasor differs by at most two. This uses absolute spectral mass, not power substituted for amplitude. In (14) the demodulated state has speed $\le(13/8+5/8)/T\le3/T$. Thus the reference $v$ in its rotating frame has modulus of continuity bounded by $H_h$ using the convex weights. Over a hold interval the deployed input differs from the reference by at most $\lambda e_{\ell-1}+H_h+h\delta_\omega$ plus any sample error. Subtract the equations keeping the deployed homogeneous term on the difference. The extra forcing due to carrier is at most $\delta_\omega$; due to scale it is at most $3|1/T'-1/T|$ by the reference norm bounds. The integrating contraction has integral at most $T'$. This proves (18) using $|1-T'/T|\le e^\rho-1$. The preceding-sample estimate follows from the demodulated speed. The sum rule is the triangle inequality. $\square$

**Interpretation and limits.** For a uniform log-scale grid of spacing $\xi_T$ and angular grid of spacing $\xi_\omega$, nearest in-range errors satisfy $\rho\le\xi_T/2,\ \delta_\omega\le\xi_\omega/2$ if corresponding coupling stencils match. There is no half-cell bound outside the covered region. For arbitrary CFO on a single clock one may reduce the mismatch modulo $2\pi/h$: compare two (15) recursions directly, adding $\max_j|e^{i(\omega'-\omega)h}-1|/(1-a_j)$ to the S2 layer bound for unmatched branches, by geometric summation. True dilation $x(\lambda_s t)$ is not resampling: the exact poles transform as $T/\lambda_s,\lambda_s\omega$ by the chain rule. For arbitrary finite vectors without a tail hypothesis, analog tones $e^{i\xi(t-t_0)}$ and $e^{i(\xi+2\pi/h)(t-t_0)}$ agree at all ticks $t_0+jh$ and differ by two halfway between. There is no universal vanishing fractional-shift error. For bounded piecewise continuous inputs replace (17) by their actual demodulated modulus or two; length-uniform stability is not a promise of analog recovery.

<!-- source: stages/M2_precision.md -->

### S4. BF16: naive accumulation and a compensated cell

The following are arithmetic models with specified rounding sites. A BF16 cast means nearest, ties to even, one sign bit, eight exponent bits with bias 127, seven stored fraction bits, gradual underflow. For each real component,
$$
|Q(y)-y|\le u|y|+\epsilon_0,\qquad u=2^{-8},\quad\epsilon_0=2^{-134}
$$
without overflow: on $[2^e,2^{e+1})$ the spacing is $2^{e-7}$, and below the normal range it is $2^{-133}$. Negative values follow by reflection. For a row of two complex numbers of norm at most one the Euclidean casting error is $\delta_B=u+2\epsilon_0$. Flush-to-zero needs a larger absolute term (e.g. $2^{-126}$ per subnormal) and is not silently assumed equivalent.

**Direct storage.** Evaluate (15), project the row onto the unit ball, then cast. Use an exact projection here or charge any projection implementation error separately in the per-step budget while enforcing unit pre-cast norm. With the bounded reference history of S2 let $\xi$ bound per-step preprojection work error in row norm, $\epsilon_v$ the discrepancy in the delivered unit-disk $v$ beyond changes in $z$ and preceding states. The ideal update on the reference stays inside the ball. By nonexpansion of projection, (16) and summing the geometric series, the max state error up to $N$ obeys
$$
E_\ell\le I_\ell+L(e+\epsilon_v)+\chi E_{\ell-1}
+(\delta_B+\xi)\max_j\frac{1-a_j^N}{1-a_j} . \tag{19}
$$
Intersect this with $2+\delta_B$ by the norm bound. This estimate is uniform in $N$ for fixed poles but can be poor for slow cells. Rounding $a$ itself to BF16 can give one: the predecessor of one is $1-2^{-8}$, so $a=0.999$ rounds to one. A proof using rounded homogeneous coefficients as if they were strictly contractive would be unsound.

**Transported residual scheme.** Keep a BF16 row $S$ and a higher-precision residual $R_c$, initially both zero. Compute with $A_0=aI+(b-a)P$ and use the stored $S$, not the residual, for interlayer signals:
$$
T^+=Z S^- A_0+d v k^*+Z R_c^-+\epsilon,\qquad
S^+=Q(T^+),\qquad R_c^+=T^+-S^+ . \tag{20}
$$
Here $T$ denotes the pre-cast row, not the time scale. Assume exact subtraction for the residual and $\|\epsilon\|\le\gamma(1-a)$ with
$$
5/8+(13/8)\delta_B+\gamma\le1 .
$$
Then for every number of steps $\|T\|\le1$, $\|S\|\le1+\delta_B$, and the stored-state errors satisfy
$$
E_\ell\le I_\ell+L(e+\epsilon_v)+\chi E_{\ell-1}
+\tfrac{21}8\delta_B+\gamma , \tag{21}
$$
where $I_\ell$ refers to initial pre-cast mismatch. With exact work, matched initialization and inputs this gives at most $(21/8)\delta_B(1-\chi^8)/(1-\chi)<0.01641$ at layer 7, even at $10^7$ ticks. This is a worst-case complex row bound, not a measured BF16 host logit error.

**Proof.** Replace $S^-$ by $T^--R_c^-$ in (20). The extra term relative to the ideal update of $T^-$ is $Z R_c^-(I-A_0)$. Its norm is at most $\delta_B(1-b)\le (13/8)\delta_B(1-a)$ as long as the preceding pre-cast norm is at most one; the inequality follows from $1-x^p\le p(1-x)$ for $0\le x\le1,\ p\ge1$ by integrating the derivative. Now $\|T^+\|\le a+(1-a)(5/8+13\delta_B/8+\gamma)\le1$ by induction. Compare $T$ with the reference using (16), bound $v$ using the **stored** lower-layer errors, sum the geometric series and add the final $\delta_B$. This gives (21). Propagating the residual without its carrier $Z$ would replace $I-A_0$ by $I-ZA_0$, losing this uniform slow-pole guarantee. $\square$

**One explicit work contract.** Suppose the entries of $Z A_0,d v k^*,Z$ are supplied correctly rounded to binary32 at each delivered $v$ and the update is evaluated in binary32 by splitting the complex products into real products and summing in any fixed order. This is an additional interface hypothesis, not a claim about any transcendental library. For $u_f=2^{-24}$, a conservative choice is $\xi=512u_f$ and $\gamma=\xi/\min_j(1-a_j)$ when it meets the displayed condition. Indeed each real output is six signed real products and a bias. The ideal real coefficient magnitudes are $\le1$, the state and residual components $\le2$, so rounding all coefficients contributes at most $26u_f$ per real output using component error $\le2u_f$. Each product magnitude is $<3$ and each rounded product error $\le4u_f$ including subnormals. In at most six additions starting with the rounded bias, intermediate magnitudes stay below $22$ by $1+2u_f+6(3+24u_f)<22$ and the next-round error is $\le24u_f$ there. The sum $26+6\cdot4+6\cdot24<256$ bounds real-component error in units of $u_f$; multiply by $\sqrt4$ for the row. For a finite binary32 pre-cast component in $[-1,1]$ its nearest BF16 and the residual difference are exactly binary32 representable: the cast rounds a multiple of the finer spacing to a multiple of that spacing, dropping at most the low 16 fraction bits (also in the common subnormal range); the signed difference has at most 16 significant bits. Thus the residual subtraction incurs no extra error in this contract. This is **mixed** precision with extra memory, not all-BF16 arithmetic. The long replay uses binary64 work and simulated BF16 storage. A separate short test evaluates the split binary32 arithmetic with coefficients computed in binary64 then rounded; it tests the work model, not correct rounding of real transcendental coefficients. For $h/T=1/801$ the conservative binary32 charge is approximately $0.02446$ before layer propagation. Under any of these bounds compare two transformed finite-precision runs by adding both arithmetic errors to S2–S3. For two rounded bilinear factors with ideal norms at most one use $e_1+e_2+e_1e_2$ per run by expanding the product, plus any readout arithmetic error. In the state comparison, unit-modulus transport preserves norms.

**Large carrier products.** `precision="real"` in the reference program is binary64, not real arithmetic. At $h=1.5,\ \omega=2^{53}+2$ the two inputs are exactly representable but the exact product differs from its binary64 rounding by **one radian**. For a supplied *unit* rotation $Z'$ versus ideal $Z$ the one-step charge on a reference row is at most $|Z'-Z|$, hence at most $\max_j |Z'-Z|/(1-a_j)$ per layer after geometric summation. For a nonunit computed rotation charge its action on all stored factors including the residual to the work-error budget instead. No exact libm promise is implicit.

The initializer first reduces the exact product of the binary64 parameters. Take $M=2^{2304}$. Every finite binary64 number is a multiple of $2^{-1074}$ of magnitude below $2^{1024}$, so the product times $M$ is an integer. Approximate $M\arctan(1/k)$ for $k=5,239$ by the alternating sum of integer parts of $M/[(2j+1)k^{2j+1}]$ up to the first zero. At most 512 terms are nonzero since $5^{1024}>2^{2304}$ by $5^4>2^9$. The alternating remainder is at most one in these units by integrating the finite geometric series for $1/(1+t^2)$ from zero to $1/k$. Thus the total error is at most 513 units. For $a=\arctan(1/5)$, $\tan(2a)=5/12$, $\tan(4a)=120/119$; subtracting $\arctan(1/239)$ gives tangent one at an angle between zero and $\pi/2$. Hence $2\pi=32a-8\arctan(1/239)$. The resulting integer turn divided by $M$ has error below $2^{-2289}$. Reducing the integer product to the nearest turn uses fewer than $2^{2048}$ turns, giving angular error modulo $2\pi$ below $2^{-241}$ **before** conversion to binary64. Round the bounded remainder and evaluate the phasor. This removes early large-product rounding; it cannot restore an inaccurately measured carrier or make adding small offsets to large parameters exact. The code scales components before dividing by the reference for clipping to avoid overflow. Rounding can still take a computed unit-disk boundary value slightly outside the disk (for instance `1+140j` on the tested runtime); compare to its exact projection and include the induced coefficient and drive work errors. The reference bounds the ratio used for the real decays above by 800: all exact exponentials at larger ratios are below $2^{-1075}$ since $1075\log 2<800$, so their nearest binary64 values are zero, and the corresponding `expm1` rounds to $-1$. This avoids overflow forming a faster cell's exponent. Returned stream state is a live read-only view; retaining a history requires copying emitted values.

### S5. Byte-level noninterference is a control-flow theorem

Let the native text call be a deterministic map on its complete state: parameters, text inputs, masks, cache, RNG state, execution mode, layout and dispatch included. Place a pre-existing Boolean modality decision **before** any allocation, mutation, random operation, token insertion or extra arithmetic on that path. Inactive returns exactly the native call with the same arguments and state. The active path may inject $B f_{\mathrm{IQ}}$, for instance $B=(I-UU^*)V$ for protected orthonormal columns $U$, with $U^*B=0$ by multiplication in exact arithmetic.

**Claim and proof.** With equal initial state and identical deterministic dispatch the inactive executions are identical byte for byte by substitution of the same state into the same map, inductively for every call when the resulting states are reused. The contract for finite numeric outputs is `byte_equal=True, max_abs_diff=0.0`. A zero multiplier is insufficient: $0$ times NaN need not be zero and adding positive zero can change a negative zero's bits. Orthogonality in the active branch is not a proof of byte preservation or unchanged later nonlinear readout. The certificate tests an actual bypass with a deliberately unusable side branch and compares serialized results and mutable state on a small surrogate. It does not test or certify a frozen language-model host. $\square$

<!-- source: stages/M2_blind.md -->

### S6. No reference and no carrier grid: a causal invariant front end

A second S1 family removes the amplitude reference and does **not** need a shifted copy of the carrier bank. It changes the observable, rather than trying to recover an absolute carrier from a blind waveform. For a lag $a>0$ put
$$
X_a(t)=(x(t),x(t-a),x(t-2a)),\qquad z=X_a/\|X_a\|_2,\qquad
c=8z_0 z_2\bar z_1^2,\qquad p_j=|z_j|^2 . \tag{21a}
$$
Set $z=0$ at a zero triplet. With the same reference history bounds as S2 use $c$ as input to the S1 stack with reference one and **zero** carrier; emit $(p,c)$, invariant state features and, if desired, the covariant output $z_0 S q$. A second stack can use a power as its input. Choose any fixed number of lags. A delay buffer of $2m$ previous complex numbers suffices for $a=mh$; this is constant in duration at a fixed lag grid, **not** constant as sampling density increases with a fixed physical lag.

**Theorem S6.** In exact arithmetic, with shifted matching histories, these features are gain, phase and CFO invariant up to translation for arbitrary real CFO (also on one clock, for integer translations). The covariant output has phase weight one and gain weight zero. For unit-sample lag on a nonvanishing finite record of length at least three, the sequence of complete-triplet $(p,c)$ is a **complete** invariant of positive gain, phase and carrier ramp at fixed registration. This assertion is about the emitted local invariants, not the final memory.

**Proof.** The normalization cancels gain, and the three remaining phases in $c$ sum with coefficients $(1,-2,1)$ to zero on every affine phase ramp, including on either side of a wrapping cut. Zeros are preserved. Since $|z_0 z_2|\le(1-|z_1|^2)/2$, the modulus of $c$ is at most one. S2 now applies with identical invariant inputs. For completeness, equal powers give all ratios of neighboring magnitudes, so the two records have a common positive gain ratio. Let $d_n$ be the ratio of the unit phasors at tick $n$. Equality of $c$ gives $d_n d_{n-2}=d_{n-1}^2$, hence $d_n/d_{n-1}$ is constant. This is exactly a carrier ramp times an initial phase. Conversely invariance was proved above. Nonvanishing matters: $(1,0,1,0,1)$ and $(1,0,1,0,-1)$ have identical triplet data without a common ramp. $\square$

**Perturbations, clocks and aliasing.** On triplets with reference norm at least $r_*>0$, normalization has error at most $2\|\delta X\|/r_*$ by adding and subtracting the perturbed vector divided by the reference norm and using the reverse triangle inequality. This also holds if the perturbed vector vanishes. Given normalized discrepancy $d$, the errors in a power and in $c$ are at most $2d,32d$ respectively by telescoping products of disk elements. In a common-clock comparison with input sup error $\sigma_x$, S2 therefore applies with
$$
e\le\min(2,64\sqrt3\,\sigma_x/r_*).
$$
For finite work errors insert the same charge for the input quantization and the actual additional front-end arithmetic error before applying S4. Without a lower bound there is no nonconstant globally continuous invariant of positive scaling on a space including zero: apply continuity at zero to $g x$ as $g\downarrow0$. The unit bound is still valid per power, $c$, state row and individual readout, not for the concatenated feature vector. Here $\sigma_x$ and $r_*$ must be in the same gain units: after removing a gain $g$, raw additive error $\sigma$ costs $\sigma/g$. There is no gain-uniform SNR guarantee. Completeness is not robust to underflow: the triplets $(1,10^{-200},1)$ and $(-1,10^{-200},1)$ can have identical binary64 outputs $(p,c)$ even though no exact ramp relates them.

For a continuous reference lag $a$, deployed lag $a'=mh$ and nearest endpoint at distance at most $h$, each pair of corresponding times differs by at most $h+2|a'-a|$. First remove any common affine phase from the reference waveform, and any additional gain, shift of origin and CFO from the other waveform: (21a) is unchanged even though the two lag spacings differ. With the spectral measure of S3 define
$$
B_*(y)=\int\min(2,y|\xi-\omega_*|)\,d|\mu|(\xi)
$$
for any chosen comparison carrier $\omega_*$. The demodulated samples at corresponding times differ by at most $B_*(h+2|a'-a|)$ by (17). In (18) for the **invariant** stack use zero carrier mismatch and replace $B$ by
$$
\min\{2,64\sqrt3\, B_*(h+2|a'-a|)/r_*\}.
$$
This bounds the entire held driving signal on each interval; the lower-layer speed term is unchanged. For a nearest positive lag with $a\ge h/2$ one has $|a'-a|\le h/2$. The same low/high split as (17) bounds $B_*(y)$ by $y$ times the in-band first absolute moment plus twice the tail beyond $\pi/h$. Sum the two clock bounds as before. The continuous lower bound is on compared **reference** triplets, not on each individual sample. For $z_0 S q$ at corresponding ticks add the normalized triplet error and the state error after matching the current phase; unknown off-clock phase is not thereby recoverable. A cropped record must supply the lag history or discard the incomplete windows and include the reset discrepancy of S2. These estimates remain duration-independent; no inverse stability of the reconstruction from many successive second differences is asserted.

<!-- source: stages/M2_gaps.md -->

### S7. A complete streaming orbit code across silent gaps

The failure at zeros in S6 is a limitation of the triplet, not a universal impossibility for a streaming quotient. Work on one registered clock. Keep the entire **emitted sequence**; it is not summarized by a finite final state. In this section the equivalence is
$$
x_n'\ =\ g_0 e^{i\phi} z^n x_n,\qquad g_0>0,\quad |z|=1,
$$
on a finite record of any length, with no assumption on the pattern of zeros. Corresponding shifts of the record and start mask just translate the code. A time warp, or appending a prefix of previously unknown history, is not such a registration. We give a causal companion to S6.

**Algorithm.** Emit the support bit $1_{\{x_n\ne0\}}$ at every tick. The zero record is handled by this alone. At the first nonzero tick $a$, store $x_a$. At every occupied tick emit the magnitude ratio in bounded form
$$
b_n=\frac{|x_n|}{|x_a|+|x_n|}.
$$
Write $m=n-a$ and $v_m=(x_n/|x_n|)\overline{x_a}/|x_a|$. At the second occupied tick initialize
$$
g=m,\quad d=v_m,\quad s=0 .
$$
The integer $g$ is the greatest common divisor of the positive occupied offsets processed so far. The unit number $d$ has phase weight $g$, i.e. transforms by $z^g$. At each later occupied tick put
$$
h=\gcd(g,m),\qquad u=g/h,\quad v=m/h,\qquad
A u+B v=1 .
$$
Use a deterministic integer solution. For $u=1$ take $(A,B)=(1,0)$; otherwise choose $1\le B<u$ solving $Bv=1\bmod u$ and $A=(1-Bv)/u$. Existence follows by successive Euclidean divisions: the greatest common divisor is unchanged by replacing a number by its remainder, and back substitution expresses the final one as an integer combination. Reducing $B$ modulo $u$ gives the stated solution, with $|A|\le v$. Put $l(q)=\lceil\log_2 q\rceil$ for positive integers. Emit
$$
c_n=2^{-s-l(u+v)}\,v_m^{\,u}\overline d^{\,v};
\qquad
d\leftarrow d^{A}v_m^{B},\quad s\leftarrow s+l(|A|+|B|),\quad g\leftarrow h .
\tag{21b}
$$
Here $v_m$ is the phasor and $v$ is an integer. Negative powers use conjugation. Use zero for unspecified emissions. A support bit, magnitude stream and complex stream are three bounded drives for S1 with unit reference and carrier zero. They can be used in parallel with the faster local features in S6. The attenuator in (21b) reserves a **uniform forward error budget**. It is not needed for exact completeness.

**Theorem S7.** In exact arithmetic the above is a complete invariant on every support, with $O(N)$ total work and a constant number of real and index words of live state in the real-arithmetic and word-RAM convention below. In each support stratum the bound on the individual output perturbations given below is independent of $N$.

**Proof of invariance and completeness.** The ratios $v_m$ transform by $z^m$. In (21b) the character has phase weight $mu-gv=0$ and the updated $d$ has weight $Ag+Bm=h$. The scale factor is determined by support only. To prove the converse, for two equal codes compare magnitudes by recovering $|x_n|/|x_a|=b_n/(1-b_n)$ at every occupied tick. For phases, at each update the unattenuated pair (new $d$, character) is obtained from (old $d$, $v_m$) by the integer matrix with rows $(A,B),(-v,u)$. Its determinant is one, so the inverse matrix has integer entries and inverts the transformation on the unit circles without choosing logarithm branches. For records with at least two occupied ticks choose $z$ so the two **final** values of $d$ agree after applying $z^g$ to one; every point of the circle has a $g$th root. The emitted characters still agree. Reverse every update to get equality of all relative phasors after the same ramp. Align the first by $\phi$. With zero or one occupied tick the support and magnitude statement already suffices. The reverse argument is an existence proof, not an online decoding requirement.

**Work.** If $g$ does not decrease then $u=1$: test divisibility by one remainder and use a running power of $d$, multiplying by $d$ at each multiple of $g$ since the anchor, including at zeros. Thus $d^{m/g}$ is ready. If $h<g$, compute (21b) and the **new** running power $d_{\mathrm{new}}^{m/h}$ by binary squaring. Each decrease at least halves $g$, so there are at most $\lfloor\log_2 N\rfloor$ such events. Each needs $O(\log(2N))$ divisions and multiplications: two successive Euclidean remainders at least halve the larger argument, and repeated squaring uses at most twice the exponent bit length. The coefficients can be kept modulo $u$ when computing the modular inverse, with intermediate products of $O(\log(2N))$ bits. Thus the extra $O(\log^2(2N))$ work is $O(N)$; this is amortized, not a worst-case constant latency per tick. Assume unit-cost arithmetic, square root, modulus and power-of-two scaling on real words, and arithmetic, remainder and bit length on integer words of $O(\log(2N))$ bits. There are only constantly many registers; $s\le\lfloor\log_2 N\rfloor\lceil\log_2(2N)\rceil$. There is no claim of exact unbounded-duration analog phase storage in a fixed finite number of **bits**.

**Forward perturbation and arithmetic.** Suppose support is the same, each occupied reference magnitude is $\ge r_*>0$, and, after removing the common gain and phase ramp, the sample discrepancies are at most $\sigma$. Then $|b'_n-b_n|\le 2\sigma/r_*$ by expanding the fraction using $b'_n\in[0,1]$. This compares exact ratios; a stored ratio requires its own arithmetic charge. Single-sample unit phasors differ by at most $2\sigma/r_*$ by the normalization proof of S6, so relative phasors differ by at most $4\sigma/r_*$. For more general accounting let each materialized $v_m$ have chord error at most $\delta$ from its reference, including input and phase extraction errors. Suppose the phasor arithmetic returns unit representatives with local product chord error at most $\gamma$ (conjugation is exact), and use exact integer control. Then
$$
|\widehat c_n-c_n|\le \delta+\gamma+\gamma_{\mathrm{out}},
\tag{21c}
$$
where $\gamma_{\mathrm{out}}$ bounds final attenuation and output errors. One can use unit directions represented by angles for this model; storage off the circle requires including normalization or amplitude errors, not silently treating every floating number as a unit phasor.

In fact if a phasor has chord error $e$, charge $e+\gamma$. A product's charge is at most the sum of the operand charges by the unit-norm triangle inequality. Thus a nonzero integer power costs at most the absolute exponent times the starting charge, even when subexpressions are shared in binary squaring. Omit exponent-zero factors. Initially $d$ costs at most $\delta+\gamma$. By induction at exponent $s$ it costs at most $2^s(\delta+\gamma)$, since a gcd update costs at most $(|A|+|B|)2^s(\delta+\gamma)$. A running power of exponent $v$ costs at most $v$ times this bound by the same argument, including the reset. The unweighted character therefore costs at most $(u+v)2^s(\delta+\gamma)$. Attenuation proves (21c). With exact work apply this directly with $\delta=4\sigma/r_*$. The output discrepancies feed S2 and S4 **without** a factor proportional to stream length. A changed support invalidates the argument. With known erasure masks one may first force masked entries to zero; otherwise thresholding is a separate decision with its own margin. This finishes the proof. $\square$

**Why a large exponent can be necessary.** On the three occupied ticks $\{0,a,b\}$, $0<a<b$, fix all amplitudes. In a polynomial in samples and their conjugates, a phase-dependent monomial has a nonzero integer vector of net powers $k$. After averaging over the global phase and ramp only terms with $\sum k_j=\sum j k_j=0$ survive: integrate the nonzero harmonics to zero. An invariant polynomial equals its own average. These integer solutions are exactly the multiples of
$$
(b-a,-b,a)/\gcd(a,b).
$$
Indeed the last two coordinates solve $a k_a=-b k_b$, and coprimality after dividing the gcd gives the displayed vector. Thus **any invariant** polynomial distinguishing phases on this support requires total degree at least $2b/\gcd(a,b)$; the corresponding monomial attains this degree for the phase/ramp action. On fixed radii (21b) uses the primitive character, not just one of its powers. A fixed degree-four test cannot cover all gapped streams. This statement is about phase and ramp polynomials, not gain-invariant nonconstant polynomials on a cone. High attenuation, underflow, support mistakes and long reverse recursions can lose distinguishability in finite precision. For example, the amplitude ratios for $(1,2^{54})$ and $(1,2^{55})$ both round to one in the last tick in the binary64 implementation, even though the records are inequivalent. The forward bound is not a uniform inverse guarantee.

<!-- source: stages/M2_rms.md -->

### S8. Mean-square clock bounds and the price of a Gaussian fade

A long stationary Gaussian record need not obey an amplitude cap or a positive lower bound on **every** triplet. Here are two alternatives for S1 and S6. All signal transformations and clocks are coupled on a common probability space; separate fresh receiver draws are not the same waveform. We bound a supremum of expectations, **not** the expectation of a sample-path maximum.

**Power spectral version of S3.** Suppose a jointly measurable reference process has finite second moments and
$$
E[x(t)\overline{x(u)}]=\int e^{i\xi(t-u)}dF(\xi)
$$
for a finite positive spectral measure $F$, with a deterministic reference $r>0$. This is an assumption on the second moment, not an invocation of a spectral representation theorem. Write $\|X\|_{(2)}=(E\|X\|^2)^{1/2}$. In the estimates (16)–(18) use the supremum over deterministic branches and times of the $L^2$ errors. For (17) one can now take
$$
B_{\omega,2}(h)=\min\left(2,\frac{1}{r}
\sqrt{\int\min(4,h^2|\xi-\omega|^2)\,dF(\xi)}\right).
\tag{21d}
$$
The expression under the root is bounded by $h^2$ times the in-band second spectral moment about $\omega$ plus **four times the out-of-band power** outside $|\xi-\omega|\le\pi/h$.

**Proof.** Expand the squared $L^2$ difference of two demodulated samples using the assumed correlation. The integral multiplier is $|e^{i(\xi-\omega)(t-u)}-1|^2\le\min(4,h^2|\xi-\omega|^2)$ for $|t-u|\le h$. Use nonexpansion of clipping and its unit range. The homogeneous kernel norm bounds and demodulated state speed of S2–S3 are deterministic on every admissible history. Take $L^2$ norms in the pathwise integral comparisons before taking the supremum; $\|\int Y(t)\,dt\|_{(2)}\le\int\|Y(t)\|_{(2)}dt$ follows by expanding the squared norm of the integral and applying Cauchy–Schwarz to the two-time expectation. Use the triangle inequality in sums over ticks and convex mixtures as well. This proves the same recursions and geometric factors including the two-clock comparison. The resulting bound also controls expected time-averaged squared error by its square. It need not control the maximum on a randomly selected extreme tick. $\square$

**Gaussian triplet without a deterministic floor.** At a pair of corresponding endpoints or hold times let $X\in\mathbb C^3$ be the reference triplet and $X+D$ its perturbed version, after removing the relevant gains and affine phases. Suppose $(X,D)$ is centered jointly proper Gaussian, possibly singular, $\operatorname{rank}(E XX^*)=d\ge1$, every positive eigenvalue of $E XX^*$ is $\ge\lambda_*>0$ and $E\|D\|^2\le\sigma^2$. No independence of $D$ and $X$ is assumed. Put $q=\sigma^2/\lambda_*$ and
$$
J_d(q)=
\begin{cases}
0,&q=0,\\
q(2+\log(1/q)),&d=1,\quad 0<q\le1,\\
1,&d=1,\quad q>1,\\
\min(1,q/(d-1)),&d\ge2,\quad q>0.
\end{cases}
$$
For the normalized vectors of (21a) the squared $L^2$ difference is at most
$$
D_z^2=\min\{4,\,8[q+J_d(q)]\}.
\tag{21e}
$$
Use $2D_z$ for the root-mean-square error of a power and $\min(2,32D_z)$ for the complex drive, then (18) with this input error in place of $B$ for the invariant stack as in S6. For a uniform result use uniform bounds at all the deterministic comparison pairs. For example for clocks as in S6 and a centered proper Gaussian process with the displayed spectrum one may take
$$
\sigma_{\mathrm{clock}}^2=3\int\min(4,(h+2|a'-a|)^2|\xi-\omega_*|^2)\,dF(\xi)
$$
by the same second-moment comparison after demodulation. Independent centered proper Gaussian errors add in squared mean. This requires no floor on a random Rayleigh magnitude along a growing observation.

**Proof.** Write $X=L G$ with $G$ a vector of $d$ independent unit proper Gaussians, $L^*L\ge\lambda_* I$, obtained by normalizing the positive covariance eigen-coordinates. Regress $D=H G+Z$ with $H=E[DG^*]$. The proper joint Gaussian residual $Z$ is independent of $G$ because the cross covariance and cross pseudo-covariance vanish (the real Gaussian characteristic function factors). Thus $\|H\|_F^2+E\|Z\|^2\le\sigma^2$. For $S=\|G\|^2$, the normalization proof of S6 bounds the squared error by
$$
4\min(1,\|D\|^2/\|X\|^2)
\le 8q+8\min(1,\|Z\|^2/(\lambda_* S)).
$$
Given $G$, use concavity of $\min(1,x)$ to replace $\|Z\|^2$ by at most $\sigma^2$. Each $|G_i|^2$ has density $e^{-x}$ for $x>0$ by polar integration. Convolution by induction gives density $s^{d-1}e^{-s}/(d-1)!$ for $S$. Thus $E[1/S]=1/(d-1)$ for $d\ge2$ by integration by parts. At $d=1$ integrate $\min(1,q/s)e^{-s}$ over $(0,q),(q,1),(1,\infty)$ for $q\le1$ to get $q+q\log(1/q)+q$ as an upper bound. The bound one is always available. This proves (21e), and S6's pointwise output bounds pass to $L^2$.

**Sharp change at rank one.** Take $X=(G,G,G)$, $G\sim\mathcal{CN}(0,1)$, and $D=(\sigma W,0,0)$ with an independent standard proper $W$. This is a single-triplet example, e.g. from a constant random tone and a perturbation at the current tick. For $4\sigma\le r=|G|\le1$ require $1\le |W|\le2$ and the angle of $W$ relative to $G$ within $\pi/3$. Given $G$ this has a fixed positive probability. Write $a=|G+\sigma W|^2-r^2\ge r\sigma$, and $a\le4r\sigma+4\sigma^2\le 5r^2/4$. The first normalized power changes by
$$
\frac{r^2+a}{3r^2+a}-\frac13=\frac{2a}{3(3r^2+a)}
\ge c\,\sigma/r .
$$
The density of $r$ is $2r e^{-r^2}$. Integrating the squared change gives a lower bound $c'\sigma^2\log(1/(4\sigma))$. Here $d=1,\lambda_*=3$; (21e) matches the logarithmic order. Thus a linear root-mean-square Lipschitz constant independent of the noise level would be false at rank one in general. This assertion is for a local normalized feature, not an unavoidable downstream risk for every network. $\square$

**Leading coefficient for this example.** Write $R=|W/G|$, $\theta=\arg(W/G)$, and $y=\sigma R$. By conditioning on $|G|^2$, $P(R>r)=1/(1+r^2)$, and $\theta$ is independent uniform by circular symmetry. The power difference is $2a/[3(3+a)]$ with $a=2y\cos\theta+y^2$. For $y\le1$, $3+a\ge2$, so this equals $4y\cos\theta/9+O(y^2)$ uniformly. Its conditional second moment is $8y^2/81+O(y^3)$. The truncated second moment of $R$ through $1/\sigma$ is
$\log(1+\sigma^{-2})+1/(1+\sigma^{-2})-1$
by integrating $2r^3/(1+r^2)^2$. The truncated third moment is $O(1/\sigma)$ since $2r^4/(1+r^2)^2\le2$; the omitted tail probability is $O(\sigma^2)$ and the difference is bounded by one. Thus the mean squared power error is
$$
E[(p'_0-p_0)^2]=\frac{16}{81}\sigma^2\log(1/\sigma)+O(\sigma^2).
\tag{21f}
$$
At ranks two and three use $X=(G,H,G)$ and $X=(G,H,J)$ respectively, with $G,H,J,W$ independent unit proper normals and the same perturbation. Require all moduli in $[1,2]$ and the same relative angle condition. This has fixed positive probability. For $0<\sigma\le1$ the numerator increment is at least $\sigma$, the combined power of the other two slots is at least two, and the old and new total powers are at most 12 and 24 since the perturbed first modulus is at most four. The same fraction subtraction therefore gives absolute change at least $2\sigma/(12\cdot24)$, matching the order of the squared upper bound $O(\sigma^2)$ at these ranks. $\square$

<!-- source: stages/M2_integer.md -->

### S9. Bit-specified IQ-to-state computation, including carrier and coefficient evaluation

S4 gave perturbation budgets and a long synthetic replay. Here we remove the ideal-coefficient and unbounded-work assumptions for **one** implementation. It is an integer reference algorithm, not an instruction-throughput claim. Dynamic state can consist of BF16 words alone for the rows; the additional carrier clock and scratch are integers. We also give a lower example for an uncompensated single-word store.

#### Contract and result

Use eight layers of S1, zero initial state, positive clock step and time scales, any angular carrier, and positive input reference. All scalar parameters and IQ components supplied to this algorithm are finite binary64 numbers interpreted as exact dyadics, including subnormals. The comparison is to (15) at **those same** values in real arithmetic. Use $q=(3,4i)^\top/5$, $\lambda=1/8$ and weights $3/4$ at scale $j$, $1/4$ at the next cyclic scale (add if coincident). The same input normalization is used in every branch, sample times are $nh$ starting at $n=1$, and $N\le10^7$. The scope includes arbitrary gain, clock and carrier parameters within this representation; it does not presume a bound on $\omega h$ or on $T/h$ beyond that.

**Theorem S9.** With the algorithm below the maximum complex row error over ticks, layers and branches, after remodulation, is less than

* **0.00509** using one BF16 and one signed 32-bit residual per real component;
* **0.00527** using four BF16 words per real component, the last three for a residual.

These bounds include clipping, interlayer arithmetic, trigonometric and exponential approximation, row rounding and residual transport. They are worst-case bounds, not simulated maxima. They do **not** describe an all-BF16 arithmetic pipeline. The integer products and divisions use more work precision than BF16. For fixed bank sizes and the stated format limits the cost is $O(N)$ and the dynamic memory per layer is $O(1)$ in duration, with emitted outputs excluded. One may add the appropriate error once per run to any S2–S3 comparison with the corresponding initial conditions.

#### Tighter reference bounds

In fact $R_*=5/13$ is an invariant radius from zero, sharp for the unbounded-duration ideal family. In the rotating frame, at radius $R_*$ the derivative of the squared norm times $T/2$ is at most
$$
-R_*^2+\eta(y-y^2)\le -R_*^2+(5/8)(R_*-R_*^2)=0,
\qquad y=|Sk|\le R_*<1/2 .
$$
For a row outside the ball, compare it with its radial projection using the same drive. The outward radial derivative is no greater than at the projection minus the distance to the ball divided by $T$, since $M\succeq I$. Integrating the positive part of the distance proves invariance and the bound $R_*+a(\|S\|-R_*)_+$ for the next ideal step. Alternatively the latter bound follows from (16) applied to the projection. A constant unit input in the rotating frame in layer zero approaches $(5/13) v k^*$, so the ideal radius is sharp in the infinite-time limit, not necessarily attained in the finite test horizon. The derivation of (16) against such a reference now works with
$$
L_*=19/16+(7/8)R_*=317/208,\qquad \chi_*=L_*/8 .
\tag{21g}
$$

#### Numerical primitives with integer specifications

Use grid denominators $C=2^{64}$ for coefficient and input components, $H=2^{96}$ for scalar recurrences and $D=2^{39}$ for pre-cast row components. Here $H$ is an integer, not the drive of (14). Intermediate rational operations are exact unless a rounding site is specified. Truncation toward zero of a real or complex scalar on a grid is componentwise.

1. **Radial clipping.** To evaluate $\Pi((a+ib)/r)$ take common integer units for the real components and reference. For each numerator $u=a,b$ return the sign times
$$
C^{-1}\left\lfloor \sqrt{\left\lfloor C^2 u^2/\max(r^2,a^2+b^2)\right\rfloor}\right\rfloor .
$$
This is exact truncation towards zero, since an integer square compares identically with a real number or its floor. The result is in the unit disk with error $<2/C$. Setting the reference to zero in this formula for a nonzero pair gives unit-vector normalization with the same error.
2. **Carrier clock.** Accumulate the exact integer step $2^{2304}\omega h$ modulo S4's integer turn. Center the residue and divide by $2^{2304}$. At tick $n$ its angle differs modulo true turns from $n\omega h$ by less than $2^{-216}$: fewer than $2^{2073}$ turns suffice over the whole horizon, using S4's error below $2^{-2289}$ per turn. Truncate the centered angle on the $H$ grid. Evaluate the degree-60 Taylor polynomial for the complex exponential at this imaginary argument by descending Horner steps $u\gets1+i\theta u/j$ from $u=1$, $j=60,\dots,1$. Round each step by componentwise floor on the $H$ grid, then floor on the $C$ grid. The angle magnitude is below four. The Taylor remainder is at most $4^{61}/61!<1/H$ by integrating the unit-modulus derivative along the imaginary segment. Rounding errors accumulate to at most $(2/H)\sum_{j\ge0}4^j/j!<162/H$, since $e<3$ by its series. Thus the complex output $p_n$ approximates $e^{in\omega h}$ within $8/C$, including angle truncation and final rounding.
3. **Real decay.** For $x\ge64$ return zero ($e^{-x}<1/C$). Otherwise put $y=\lfloor Hx/64\rfloor/H$. From $u=1$ use $u\gets1-yu/j$ for $j=32,\ldots,1$, rounding the product divided by $j$ **down** on the $H$ grid before subtraction. Every iterate is in $[0,1]$. The error against $e^{-x/64}$ is at most $34/H$ by $1/33!<1/H$, argument truncation, and at most $32/H$ from rounding since the multipliers have magnitude at most one. Square six times, flooring each result on that grid. On $[0,1]$ a square has Lipschitz constant two, so the error grows to at most $(64\cdot34+63)/H$. Final flooring on the $C$ grid gives total error below $2/C$. Both real decay values stay in $[0,1]$.

The trigonometric and real decay estimates use only the specified integer operations, not accuracy claims for a library implementation. The elementary factorial comparisons above also follow by integer multiplication.

#### Row algorithm and proof

Work independently at each carrier in the frame demodulated by $e^{-in\omega h}$. In this frame the ideal update (15) uses $Z=1$, as all gates depend only on magnitude. Form $z$ by primitive 1, multiply by $\bar p_n$, then use primitive 1 with reference one again. The result $u$ has norm at most one and differs from the ideal demodulated normalized input by at most $12/C$: compare the product using $|z|\le1$ and project by nonexpansion. Produce $\hat v$ in each layer using this $u$ and the **leading stored** lower-layer BF16 rows, truncating the complete weighted sum toward zero on the $C$ grid. Use $u$ itself at layer zero. The lower-layer row norms will be below one so their projections are inactive. Thus $|\hat v|\le1$, and for maximal leading-row error $E_{\ell-1}$ in the demodulated frame,
$$
|\hat v-v|\le 14/C+\lambda E_{\ell-1}.
\tag{21h}
$$

At this $\hat v$, evaluate the magnitude square, $\eta$ and the decay arguments exactly. Use primitive 3 for $\hat a,\hat b$ and primitive 1 for $\hat k$ applied to $(1,|\hat v|^2/4)$ with zero reference. Set $\hat d=\eta(1-\hat b)/(1+\eta)$ exactly. The operator error at fixed drive is at most $6/C$: combining the two decays on the exact orthogonal projectors costs at most $2/C$, and replacing $kk^*$ by $\hat k\hat k^*$ costs at most $4/C$ by $\|\hat k\|\le1$. The write error of $\hat d\hat v\hat k^*$ is at most $4/C$ by the same bounds.

Let $S$ be the leading row, $R$ the retained residual, both initially zero. Form the row
$$
Y^+=\operatorname{round}_D
\big(S^-[\hat a I+(\hat b-\hat a)\hat k\hat k^*]
       +\hat d\,\hat v\,\hat k^*+R^-\big)
\tag{21i}
$$
using nearest, ties even per component after the whole expression. Set $S^+=Q(Y^+)$ by nearest/even BF16. The first format saves $R^+=Y^+-S^+$ exactly in units of $1/D$. The second saves three more BF16 words per component by successively rounding the residual and subtracting the rounded word exactly, using their sum as $R^+$. Discard the final remainder. There is no other persistent copy of $Y$.

Here is the range and error proof, with $B=2/5$, $u_B=2^{-8}$, $\delta=u_B B=1/640$. Assume up to the preceding step that $\|Y\|\le B$. Nonzero components of this row or of each successive remainder on the $D$ grid have magnitude at least $1/D$ and are far above BF16 subnormal values. Rounding to BF16 preserves the grid: where its spacing is finer a grid value is exact, and where coarser the spacing is an integer multiple. Thus each rounding reduces residual norm by a factor at most $u_B$. Leading row norm is at most $B+\delta<1$. The first residual has scaled magnitude at most $D\delta<2^{31}$ per component, and the last lost row has norm bounded by $l=0$ or $l=2^{-36}$, respectively. For the second claim, a component of magnitude strictly below $2^{-j}$ on this grid has BF16 rounding error at most $2^{-j-9}$ by the half-spacing below that power of two. At equality the power itself is represented. Starting below $1/2$, the successive component remainders are therefore at most $2^{-10},2^{-19},2^{-28},2^{-37}$. A row has four real components, giving the claimed lost-row norm. The total work perturbation when comparing (21i) to a transported **exact** residual from the preceding step, at fixed $\hat v$, is at most
$$
\xi=10/C+1/D+l .
$$
Indeed the operator and write have the two bounds above, row-grid rounding contributes $\sqrt4/(2D)$, and replacing the exact residual by the retained one costs at most $l$.

As in S4, replacing the previous leading state by the pre-cast row in the ideal linear term therefore costs at most
$(13/8)\delta(1-a)+\xi$
including all these errors. The exact radius estimate gives inductively
$$
\|Y_n\|\le R_*+(13/8)\delta+n\xi <0.389<B .
$$
This closes the induction in tick and layer order, including the claimed inactivation of lower projections. For the discrepancy, apply (16) with $L_*$ to $Y^-$ and the ideal history, use (21h), sum the geometric terms, and add the final leading cast. Thus
$$
E_\ell\le \chi_* E_{\ell-1}
         +(21/8)\delta+N\xi+14L_*/C .
$$
Output the leading stored row multiplied by $p_n$ as an exact pair of dyadic components. Iterating with $E_{-1}=0$ gives the stated bounds by substitution in
$$
\left((21/8)\delta+N\xi+14L_*/C\right)
 \frac{1-\chi_*^8}{1-\chi_*}+8/C .
\tag{21j}
$$
The last term pays for the computed rotation of a leading row of norm below one. Hermitian and Vernier readouts can use the demodulated factors directly, e.g. $\bar u S^-q$ for the delayed readout and $\overline{S_jq}\,S_kq$ for a scale pair. With exact rational evaluation, their errors are bounded by $12/C+E_\ell$ and $2E_\ell$, respectively, by expanding differences with both factors of norm at most one. Additional conversion of outputs is separate.

All input dyadics have bounded numerator and denominator bits; even a product reduced modulo the integer turn is computed on bounded-length integers. The recurrences have fixed iteration counts. The denominator of every exact work expression is bounded in terms of the fixed grids, the input formats and the fixed rational couplings: each data-dependent quantity is re-rounded before use in the next cell or tick. Integer square roots can use bisection between zero and the next power of two beyond the operand. Thus the integer operation widths and temporary storage are bounded independently of duration; no unbounded past product is retained. This proves the complexity statement. $\square$

#### A single-word rounding floor, not just an upper estimate

In layer zero take the constant input $x_n=r=1$, hence $v=+1$, zero carrier and $h/T=1/8192$. Even with exact coefficients and all work exact before each nearest/even BF16 store, the naive row from zero stays real in $[0,1/32]\times[0,1/128]$. Indeed $k=(4,1)^\top/\sqrt{17}$ and the raw update is $a S+(d-(a-b)Sk)k^*$. The coefficient in parentheses is nonnegative: $d=(5/13)(1-b)$, $a-b\le1-b$ and $Sk\le\sqrt{17}/128<5/13$. Also $d\le 5/(8\cdot8192)$, so the maximal additions to the coordinates are strictly below $1/8192$ and $1/32768$, respectively. These are the upward half-spacings at the two BF16 endpoints. Rounding therefore stays in the same rectangle by induction. Unit-ball projection before storage makes no difference.

At tick $8192$ the ideal norm is $(5/13)(1-e^{-13/8})>4/13$, since summing the first seven Taylor terms of $e^{13/8}$ gives more than five. Thus the error is at least $4/13-\sqrt{17}/128>0.275$ there and at every later tick. This rules out small drift for **this rounding scheme**, not all methods with a particular word budget.

<!-- source: stages/M3_hardware.md -->

## M3. Hardware deconfounding and overlapping sources

### H1. Keep the conjugate image

Use the channel $y=h*(\alpha x+\beta\bar x)+w$, with constant complex $\alpha,\beta$, $|\alpha|>|\beta|$, and independent additive noise. Reverse order of imbalance and filtering is allowed by reversing the factors below. We give two precise population interpretations:

1. A periodic length-$F$ complex record with circular convolution and translation-invariant noise moments through the required order. Its unitary DFT is $X_f=F^{-1/2}\sum_n x_n e^{-ifn}$ at $f=2\pi j/F$; the filter multiplier is the **unnormalized** transform of $h$. Population averages are over aligned independent realizations, not the DFT values of one realization taken as expectations.
2. Jointly measurable continuous-time signal and noise processes with uniformly bounded fourth absolute moments, a filter given by a finite complex Borel measure (including absolutely integrable kernels), and the cyclic lag assumptions below. Frequencies here are radians per second. Frequency cycles in the periodic case are taken modulo $2\pi$.

Use the augmented pair $Z_f=(X_f,\overline{X_{-f}})^\top$, which is the transform of $(x,\bar x)^\top$. At each frequency the transfer is
$$
A_f=D_f M,\quad D_f=\operatorname{diag}(H(f),\overline{H(-f)}),\qquad
M=\begin{pmatrix}\alpha&\beta\\\bar\beta&\bar\alpha\end{pmatrix}. \tag{22}
$$
For the finite model this follows by substitution and periodic index shift. The pair is not two independent physical receivers. Use non-self-mirror representatives for any separation claim requiring two independent complex coordinates.

Let $C_{ac}=E[Z_aZ_c^*]$ after centering. Define the $4$-by-$4$ matrix
$$
K_{ab|cd}[(i,j),(k,l)]={\mathrm{cum}}(Z_{a,i},Z_{b,j},\bar Z_{c,k},\bar Z_{d,l}).
$$
The fourth cumulant of four centered, possibly complex variables is the fourth product moment minus the three products of the two pair moments over all pairings. There is **no automatic conjugation** inside this definition. It is multilinear. Terms involving independent groups vanish: a singleton factors with mean zero, while a two-two split cancels exactly the corresponding pair product. This proves additivity for independent sources, including independent device noise. A jointly Gaussian vector has zero such fourth cumulant: expanding $\exp(t^\top\Sigma t/2)$ to degree four in the real Gaussian moment generating function supplies just those three pairings (the moment formula itself follows by completing the square, with singular cases by a linear image). Complex linearity extends the result.

Use nonzero cycles $a-c\ne0$ for $C$ and $a+b-c-d\ne0$ for $K$, unless noise terms are known and subtracted or, for order four, Gaussian. With translation-invariant moments a time shift by one sample multiplies a noise entry by the unit phasor of the negative cycle, so it is zero if that phase is not one. All stationarity statements here include the augmented moments being used. For instance independent real signs multiplied by $e^{i\theta n}$ have ordinary white covariance but periodic or quasiperiodic pseudo-variance $e^{2i\theta n}$. A PSD alone is insufficient. Colored **second-order** stationarity alone does not eliminate non-Gaussian fourth cycles. In the allowed cases the observed matrices satisfy
$$
\widetilde C_{ac}=A_a C_{ac} A_c^*,\qquad
\widetilde K_{ab|cd}=(A_a\otimes A_b)K_{ab|cd}(A_c\otimes A_d)^*. \tag{23}
$$
The first is a spectral form of cyclic autocorrelation (CAF): expanding the DFT pair and setting the first time equal to the second plus lag gives the lag Fourier transform of the time-harmonic covariance, with cycle $a-c$. The second is the corresponding fourth-order lifted relation.

**Continuous version and proof.** Work directly with $(x(t),\overline{x(t)})^\top$, not random Fourier values of an infinite stationary waveform. For $p=2,4$ let $\epsilon_j=+1$ in unconjugated slots and $-1$ in conjugated slots, and $\xi=\sum\epsilon_j f_j$. Assume existence of the time means over $[-T,T]$, $T\to\infty$, of the corresponding joint cumulants at times $(t+\ell_1,\ldots,t+\ell_{p-1},t)$ multiplied by $e^{-i\xi t}$, for all needed lags, as measurable functions $c^\xi(\ell)$. Assume these are absolutely integrable in the $p-1$ lags componentwise. Define the spectral entry by integrating $c^\xi(\ell)e^{-i\sum_{j<p}\epsilon_j f_j\ell_j}$. For discrete infinite streams use integer time averages and absolutely summable lag sequences instead. Stationary noise cumulants have zero mean at nonzero cycle by integration of the oscillation. In convolution introduce delays $d_j$ in the slots. Shifting $t$ by $d_p$ changes the mean over a bounded interval at its ends by $o(1)$ for each fixed delay and gives $e^{-i\xi d_p}$; the input lags are $\ell_j-d_j+d_p$. Bounded moments and absolutely integrable filters justify taking the time mean through the delay integrals by domination; lag integrability and translation invariance of its integral justify the next interchange. The transformed lag factor combines with the last phase to give $\prod_j e^{-i\epsilon_j f_j d_j}$. Integrating the filters now gives $A_{f_j}$ on positive slots, $\bar A_{f_j}$ on negative ones, exactly (23). This proves the same algebra for the continuous spectra under explicit hypotheses; it does not identify the finite-block periodogram with a consistent estimator. $\square$

### H2. Loop and tensor invariants

**Theorem H.** Assume each needed $A_f$ is invertible and use only the noise-clean matrices just specified. For available edges with the indicated inverses define
$$
L=C_{ab} C_{cb}^{-1} C_{cd} C_{ad}^{-1},\qquad
J=K_{ab|cd}\,(C_{ac}\otimes C_{bd})^{-1}. \tag{24}
$$
Then the characteristic coefficients, in particular normalized traces, of $L$ and $J$ are independent of the imbalance and the filter, with **no slowly varying approximation**. A fourth-only loop is obtained by using four pair-vertices and their $K$ blocks in place of $C$ in $L$ if those denominators are invertible. Inverses need not exist for every signal.

**Proof.** In (23) every adjacent endpoint cancels its inverse. Thus $\widetilde L=A_a L A_a^{-1}$ and $\widetilde J=(A_a\otimes A_b)J(A_a\otimes A_b)^{-1}$. Apply multiplicativity of determinant to the characteristic polynomial; trace invariance also follows by swapping the two factors in a trace. The fourth-only proof substitutes $A_a\otimes A_b$ at each pair-vertex. This accommodates any invertible per-frequency linear change of augmented coordinates, including the reversed order $M D_f$. Phase, gain and a common delay act in this manner too. A CFO generally moves the frequency labels, possibly differently in the image channel; use registered labels. No blind CFO alignment follows. The invariants are nonconstant: for CAF edges proportional to identity, changing just the nonzero scalar on edge $ab$ changes $\operatorname{tr}L$. Such edges are realizable by enlarging the diagonal covariance blocks until positive definite (the realization argument in M3-I below also applies). $\square$

These are **partial invariants**: equal traces need not mean the same protocol. The positive claim is that changes in the stated hardware alone cannot move their population values, not that a black-box classifier cannot use source power, capture provenance or other hardware-correlated inputs. The framework of [spectral correlation](https://www.sciencedirect.com/science/article/pii/0165168486900927) is background; the cancellation and hypotheses used here are given explicitly.

### H3. Conditioning, leakage and impossibility

Let $h_-,h_+$ bound the minimum and maximum magnitudes of both filter legs at the used frequencies, and put
$$
m=h_-(|\alpha|-|\beta|),\qquad M_+=h_+(|\alpha|+|\beta|).
$$
The imbalance singular values are $|\alpha|\pm|\beta|$, by taking eigenvalues of $M^*M$ (diagonal $|\alpha|^2+|\beta|^2$ and off-diagonal modulus $2|\alpha\beta|$). Thus $\sigma_{\min}(A_f)\ge m$ and $\|A_f\|\le M_+$. Transforming an edge multiplies its least singular value by at least $m^2$ and for a square fourth block by at least $m^4$, since $\|Av\|\ge \sigma_{\min}(A)\|v\|$ and Kronecker singular values multiply (tensor the two orthonormal singular bases). There is no assertion of equality when the worst directions differ.

**Explicit error calculus.** Use spectral norm for matrices. Assign to a true input factor its norm bound $b_j$ and error $e_j$. For an inverse with true minimum singular value $s_j>e_j$ use
$$
b'_j=1/s_j,\qquad e'_j=e_j/[s_j(s_j-e_j)].
$$
Indeed the perturbed norm below is at least $s_j-e_j$ on unit vectors, and the difference of inverses is $-A^{-1}(\widehat A-A)\widehat A^{-1}$. A product, including a tensor product, has norm bound $\prod b_j$ and error at most
$$
\prod_j (b_j+e_j)-\prod_j b_j. \tag{25}
$$
Expand by multilinearity, removing the term with no error. For a sum add the bounds. Normalized trace error is at most the resulting operator error since each diagonal element is bounded by the norm. Equations (22)–(25) are an explicit bound even when the signal matrices are nonnormal. If $|H'|\le L_H$ on intervals of bin radius $\delta_f$, holding slots at their central transfer changes each transfer by at most $(|\alpha|+|\beta|)L_H\delta_f$ by integration. For a weighted average of nearby entries with nonnegative weights summing to one and input block norms $\le B$, (25) thus gives transfer-only error
$B[(M_++(|\alpha|+|\beta|)L_H\delta_f)^p-M_+^p]$ for order $p$. This compares to the *same averaged input* with central transfer, not to an arbitrary point spectrum. Window leakage, source variation, and estimated noise subtraction require separate errors.

**Two-sided information boundary.** Invertibility on the measured frequencies is necessary and sufficient for information preservation on **unrestricted pointwise augmented amplitudes** (finite or independently specified spectral nodes) by the noiseless linear front end, not for every individual feature to exist. Sufficiency is matrix inversion. If a leg has a kernel choose two different inputs differing along it; for non-self-mirror frequencies extend the opposite bin by conjugate swapping. For example at $\alpha=\beta=1$ an imaginary-valued waveform vanishes. When $H$ nulls a needed leg $e_j$ with nonsingular $M$, the hidden direction is $M^{-1}e_j$ for $D M$ but $e_j$ for $M D$, where $D$ is the diagonal transfer in (22). For example with $\alpha=1,\beta=1/2,D=\operatorname{diag}(0,1)$, $DM e_1=(0,1/2)^t$, not zero; $MDM^{-1}e_1=(-1/3,-2/3)^t$ is not zero either. Modulate a hidden amplitude by a shared centered scalar also present in a visible bin to change a cyclic covariance with no observed change, or simply vary its law. If $H$ nulls the entire occupied support of the waveform **entering the filter**, including any image support, the whole signal is hidden. Losing a single edge does **not** prove that every other statistic fails.

For contrast, on a continuous $L^2$ frequency band with bounded measurable multiplier the a.e. notion is different. With nonsingular imbalance, injectivity holds exactly when both scalar transfer legs are nonzero almost everywhere: divide pointwise on that set; if one leg vanishes on a set of positive measure, take a finite-measure positive subset, put its indicator in the null leg and apply $M^{-1}$ (swap the order for reversed hardware). One uses a half-band of independent augmented coordinates with the reflected partner defined by conjugate swap. A bounded inverse on the range requires and suffices that the essential infimum of both leg magnitudes be positive. Sufficiency follows from the pointwise bound; if the essential infimum is zero, the same normalized indicator construction on sets where one leg has modulus below $1/j$ gives unit inputs with output norm tending to zero, up to fixed nonsingular constant factors. Isolated zeros alone need not destroy $L^2$ injectivity.

The conditioning loss is necessary, not just an artifact of (25). In an independent variance-$\sigma^2$ proper Gaussian measurement of a deterministic vector compare zero and a unit right singular vector of the weakest transfer. With $q$ replicas the equal-prior Gaussian test error is $\Phi(-\sqrt q\,\sigma_{\min}/(\sqrt2\,\sigma))$ by the projection proof in G3. Thus resolving this contrast at any fixed error strictly between zero and $1/2$ needs and suffices with order $\sigma^2/\sigma_{\min}^2$ as $\sigma_{\min}\to0$. Taking constant $H$ or a scalar attenuator shows the two factors in $m$ can each be sharp. This is not an assertion that every normalized trace has minimax condition number $m^{-4}$.

Even at $m>0$, an arbitrary source cannot be separated from its device as an absolute law: for an invertible smooth response $D$ preserving the admissible source and filter classes (e.g. a nonzero constant or a time shift with admissible inverse), $X'=D X,H'=H/D$ at $\beta=0$ gives identical data. With imbalance, moving an invertible constant widely-linear map between a compatible source class and its front end gives the analogous ambiguity (take one candidate device to be identity). An uncalibrated stationary Gaussian source component can also be reassigned to an unknown colored Gaussian noise floor with the same sum covariance. Thus an absolute protocol label varying within such a fiber has no uniformly correct decoder. These are law-level counterexamples; moment equality alone would not prove that stronger claim. $\square$

<!-- source: stages/M3_identifiability.md -->

### I1. What two unknown emitters can mean

**Obstruction for one unrestricted complex mixture.** Let $Y=S_1+S_2$ with independent centered proper Gaussian vectors of covariances $pK,(1-p)K$, $0<p<1$, $K\ne0$. Every $p$ gives the same law; $p=1/5,2/5$ are not permutations. Moreover $S_1-pY$ has zero cross covariance with $Y$ and covariance $p(1-p)K$, hence is independent by the Gaussian density in a nonsingular subspace. The posterior error is not zero even with known $p$. Take $K$ full rank for complete spectral overlap. Non-Gaussianity and different cycles do not in themselves cure the problem: take three independent, non-Gaussian, spectrally overlapping processes $A,B,C$. Both $(A+B,C)$ and $(A,B+C)$ have independent entries and exactly the same sum. For a concrete cyclic example take independent random real signs per tick times positive periodic square-root envelopes with powers $2+\cos(2\pi j n/11)$ for $j=1,2,3$ respectively. Each has positive variance in every DFT bin over a period and a distinct variance cycle; the partitions have different cyclic signatures and are not permutations. Conditional on a single aggregate one cannot generally assign a shared cycle to the correct source. Identifying a sum of moments is weaker still: the proper random scalar zero with probability $1/2$ and $\sqrt2$ times an independent uniform phasor otherwise has second moment one, fourth absolute moment two and all unbalanced moments zero, as for a proper standard Gaussian through order four, but has an atom. Independent copies give identical low-order arrays and different laws. These examples rule out a universal two-emitter decoder on arbitrary $\mathbb C^N$ even with spectral IoU one.

**Positive model (two views, two sources).** Fix a finite set of $F_0$ frequency vertices. For each iid aligned repeat observe
$$
Y_f=A_f (S_{1f},S_{2f})^\top+W_f,\qquad A_f\in GL(2,\mathbb C). \tag{26}
$$
The two centered source **vectors over all vertices** are independent, with arbitrary within-source dependence and finite fourth moments. Use only a specified list of off-diagonal CAF blocks and/or full fourth cumulant blocks of H1 with clean or known-subtracted noise contributions. Each selected block includes all sensor indices; keep whole conjugate/permutation symmetries. No known diagonal covariance, positivity of cyclic entries, prescribed code dictionary or waveform prior is used. The allowed $A_f$ are arbitrary invertible frequency-dependent mixings. Examples include two receivers, or **one** complex channel carrying two real streams in linearly independent complex directions $c_1,c_2$. At positive, non-self-mirror frequencies the latter has columns $(c_i,\bar c_i)^\top$ for the augmented pair, with determinant $2i\operatorname{Im}(c_1\bar c_2)$. Hardware (22) left-multiplies these columns. Two unrestricted complex streams in one complex scalar channel do not have this property. The unrestricted-matrix converse below does not automatically apply to a smaller known steering family.

The estimand is the ordered pair of column **lines** at each frequency up to a *single global* exchange. Equivalently it is the collection of component projectors $A_f E_{rr}A_f^{-1}$, where $E_{rr}$ extracts coordinate $r$. They deliver the two observed source contributions in the noiseless model, not absolute scalar gains or interfrequency phases of the original transmitters. Scaling each column by a nonzero complex number changes neither projector. A necessary condition for linear demixing of arbitrary two-component samples at a vertex is full rank there, since adding a kernel vector changes the components without changing the sample.

**Moment identities.** In (26) any selected CAF block is $A_f\operatorname{diag}(d_1,d_2)A_g^*$. Each fourth block is
$$
K_{ab|cd}=\sum_{\rho=1}^2 \kappa_\rho
(a_{a\rho}\otimes a_{b\rho})(a_{c\rho}\otimes a_{d\rho})^*, \tag{27}
$$
where $a_{f\rho}$ denotes column $\rho$ at vertex $f$. This follows from the independence cancellation in H1. For every pair consisting of one positive and one negative slot, fix the other two sensor indices at **all** coordinate choices, forming $2$-by-$2$ pair slices. Include these, the CAF blocks and their adjoints in lists $\mathcal L_{fg}$. All members satisfy
$$
L_{fg}=A_f D_L A_g^*,\qquad D_L\text{ diagonal}. \tag{28}
$$
Conversely if all (28) hold in one common labeling, transform all tensor slots by the corresponding inverses. A slice in the new other coordinates is a linear combination of the old ones with the displayed pair transformed. Thus every coefficient with unequal labels in any positive-negative pair vanishes. The complete bipartite relation between the two positive and two negative slots forces all four labels equal, which is precisely (27). This works for repeated frequency indices as well.

**Realizability lemma.** For this selected-moment model, (28) is sufficient for existence of independent source laws; no tacit relaxation to arbitrary tensors is needed. Indeed in recovered coordinates the prescribed fourth entries for each source inherit the swap and adjoint symmetries. Complete absent entries by zero in symmetry orbits. On the symmetric square of $\mathbb C^{F_0}$ these are a Hermitian form. Real linear combinations of $(v\otimes v)(v\otimes v)^*$ span all such forms. Otherwise a nonzero orthogonal Hermitian form would give a polynomial $\sum b_{ij,kl}v_i v_j\bar v_k\bar v_l$ identically zero. The substitution $v=x+iy,\bar v=x-iy$ is invertible over complex polynomial variables, and a polynomial vanishing on all real tuples has every coefficient zero by the one-variable root bound iterated in each variable. Accounting for symmetric multiplicities gives the contradiction. Realize each signed term by an independent vector $vZ$ with scalar proper circular $Z$: constant unit modulus has fourth balanced cumulant $-1$, and modulus $\sqrt3$ with probability $1/3$, zero otherwise, gives $3-2=1$. Scale by the fourth root of the coefficient magnitude. Their sum has the prescribed fourth array. Its off-diagonal covariance may be corrected arbitrarily by adding an independent proper Gaussian vector with those desired **differences** off diagonal and sufficiently large diagonal. In fact the sum of absolute off-diagonal entries in each row plus one on the diagonal makes a positive matrix by $2|xy|\le |x|^2+|y|^2$; a square root applied to standard Gaussian noise realizes it. It adds no fourth cumulant. Repeat independently for the two sources. This proof uses the freedom to leave diagonal covariances **unobserved**. It is not a realizability assertion with additional fixed variances, real-tap constraints, or higher moments. $\square$

### I2. Exact finite identifiability test, including singular cross edges

Use exact population arithmetic under (26). A link between distinct vertices is **strong** if the complex span of $\mathcal L_{fg}$ contains an invertible matrix. Test the listed elements and their pairwise sums: the determinant is quadratic, and if these all vanish, each square and mixed coefficient vanishes. A nonzero link which is not strong has rank-one elements all supported on the **same** diagonal entry in (28); otherwise a sum is invertible. It will be called a weak link. Zero links carry no information. Self edges may be used as blocks, not tree edges.

1. Form components of strong links. In each choose a root and a spanning tree, color by tree depth even/odd, and choose one invertible edge combination $L_{fp}$ from each child $f$ to its parent $p$. Set $B_{\mathrm{root}}=I$ and $B_f=L_{fp}B_p^{-*}$, where $B^{-*}=(B^*)^{-1}$. Normalize blocks inside the component to $N=B_f^{-1} L_{fg} B_g^{-*}$.
2. For each **intercomponent** weak link add, at both endpoints, the artificial self blocks $L L^*$ and $L^* L$ of a nonzero member. Normalize as self blocks. These encode only its two image lines, not observed noise powers.
3. For opposite tree colors orient even-to-odd (take adjoint if needed). Collect these normalized matrices in list $\mathcal M$. For equal colors collect $N$ for even-even and $\operatorname{adj}N$ for odd-odd in list $\mathcal H$; include their adjoints. Here $\operatorname{adj}$ is the classical two-by-two adjugate, also for a singular matrix.
4. A component passes if and only if either
   * some $M\in\mathcal M$ is **not scalar**, or
   * $\dim_{\mathbb C}\operatorname{span}\mathcal H=2$.

**Theorem I.** For compatible data in (26), all column lines are identifiable up to **one** global permutation if and only if every component passes and the graph of nonzero links connecting the components is connected (one component counts as connected). For unordered lines separately within each component the last connectivity test is unnecessary. Failure gives a population ambiguity witness, not a finite-data hypothesis test.

**Proof: normal forms.** Write $C=A_{\mathrm{root}}$. Induction using the tree edges gives
$$
B_f^{-1} A_f=
\begin{cases}
C D_f,& f\ \text{even},\\
C^{-*} D_f,& f\ \text{odd},
\end{cases}
$$
with some invertible diagonal $D_f$. Indeed $B_f=A_fD_L(B_p^{-1}A_p)^*$, so its inverse times $A_f$ is $(B_p^{-1}A_p)^{-*}D_L^{-1}$. Absorb the new diagonal factors into each edge. A weak-link self block has the same single-line form since its other endpoint contributes just the squared norm of one column. Thus
$$
\mathcal M\subset\{C D C^{-1}\},\qquad \mathcal H\subset\{C D C^*\}. \tag{29}
$$
In the odd-odd case use $\operatorname{adj}(C^{-*}D C^{-1})=|\det C|^{-2} C(\operatorname{adj}D) C^*$, verified for nonsingular $D$ by $\operatorname{adj}X=\det(X)X^{-1}$ and for singular $D$ by continuity. The adjugate is an involution in dimension two. All steps reverse, so (29) is exact for internal blocks.

**Proof: uniqueness and construction.** A nonscalar similarity has distinct diagonal entries in its diagonalization and therefore two simple eigenlines, precisely those of the **columns** of $C$. In the second case two independent congruence matrices have independent diagonal vectors, so there is an invertible $H_0$ among them and their sum. Choose $H_1$ in the span not proportional to $H_0$. Then $H_1H_0^{-1}$ is a nonscalar similarity in (29). Recover two columns in those lines, propagate $B_f C$ or $B_f C^{-*}$ according to parity. A rescaling of either column at the root leaves all propagated lines unchanged; an exchange swaps both labels everywhere. At a nonzero weak link the two endpoint lines lie in the respective column spaces of $L,L^*$ and must have the **same label**. Once one component is ordered, this determines the permutation of its neighbor. Along paths it orders every connected component uniquely, with consistent loops by compatibility. If disconnected, independently exchanging one connected part preserves all data and is not a global swap.

**Proof: necessity of the component test.** Suppose all similarities are scalar and $\mathcal H$ has dimension at most one. In the zero-dimensional case vary $C$ by any sufficiently small invertible nondiagonal mixing, since scalar similarities impose no line restriction. If the span is generated by one nonzero block it is closed under adjoint, so rescale the generator to Hermitian: if $H^*=\lambda H$, then $|\lambda|=1$ and multiplying by a unit square root of $\lambda$ works. In the true basis this is a real diagonal congruence. For rank two absorb diagonal magnitudes into the columns and keep the sign matrix. A small real rotation for equal signs, or the matrix with diagonal $\cosh t$ and off-diagonal $\sinh t$ for opposite signs, preserves that sign matrix by congruence while changing both lines. There are no intercomponent weak contacts here because their nonzero rank-one self constraints would contradict the full-rank one-dimensional span. For rank one, keep the forced column and vary the other by adding a small multiple of it. All weak contacts are preserved: at even vertices the self block fixes that root column; at odd vertices the adjugate converts the one dual column constraint to the **opposite** root column constraint. Equivalently in dimension two a dual line is the perpendicular to the other primal line. Thus these changes retain the same labeled image lines at every contact. In all cases (29) and therefore the original pair equations still hold for new diagonal coefficients, including the weak links. By I1 these give actual competing moment laws. The transformations can be arbitrarily small and not monomial. This completes both directions. $\square$

**Consequence for cyclic separation and tensor rank.** For one fourth block with both coefficients in (27) nonzero every column factor pair is independent. Its Kruskal ranks (largest numbers of always-independent columns) are all two. For any positive-negative pair the remaining two slots supply independent coefficient vectors: a linear functional separating one pair of columns isolates a nonzero simple tensor, so the two tensor products are independent. Hence the slices span both diagonal directions, providing a strong link and a passing pencil (or two independent self forms). A single nonzero component can still help: a rank-one CAF or rank-one tensor reveals lines, and the rest of the graph can determine their complements. Distinct isolated cycles and nonzero fourth cumulants are therefore useful but neither is individually necessary. Coincident nonzero kurtoses can be separated by **all slices** even when their trace contraction is scalar. This is a rank-two structured proof, not a general necessary version of a sufficient Kruskal inequality. Compare [non-unitary matrix joint diagonalization](https://arxiv.org/abs/1111.7088) for related uniqueness questions. IoU does not appear in (29); two emitters can occupy every bin and still pass.

**Scope of a negative certificate.** An invertible left change of coordinates replaces $A_f$ by $G_f A_f$, a bijection of the model, so identifiability itself survives arbitrary nonsingular hardware in (22). If a prescribed signal family forbids some changes used in the necessity proof, a failure means ambiguity in the stated larger model, not necessarily inside that narrower prior. Incompatible observations must be rejected as model mismatch, not returned as a proof of non-identifiability. This distinction also applies to finite precision.

<!-- source: stages/M3_separator.md -->

### I3. A locally differentiable separator and an explicit basin

I2 gives an algebraic initialization. This section handles two issues that an eigenvalue recipe alone misses: rank-one links can change rank under perturbation, and eigenvector phase or permutation choices can be discontinuous. The operator is real differentiable on local charts of complex data; conjugation is not holomorphic.

**Initialization and charts.** On exact data use the passing witnesses in I2. A nonscalar two-by-two diagonalizable $M$ has distinct eigenvalues $(\operatorname{tr}M\pm\sqrt{(\operatorname{tr}M)^2-4\det M})/2$. Take a local square-root branch and one nonzero column of $M-\lambda_{\mathrm{other}}I$ for each line. Propagate columns as in I2, aligning weak contacts. The finite choices of tree, witnesses, nonzero pivots, local eigenvalue ordering and link orientation can be fixed in a neighborhood of a compatible passing point. Evaluating that same formula on perturbed data gives invertible initial bases $B_f^0$ near the true lines by continuity. In particular the formula may continue using $L L^*$ at a formerly weak edge; it is an initializer only, not an exact diagonalization of the perturbed data. Alternatively freeze nearby reference bases. If an error certificate is needed for a chosen initializer, (25) propagates norms through products and inverses; for a simple discriminant $z$ perturbed by $e$ with $|e|\le |z|/2$, take the root nearer the old one. The difference of roots is $\le |e|/\sqrt{|z|}$ by factoring their squares and using the nonnegative real inner product of the two roots. This bounds eigenvalue and column changes as well.

**Equations.** For the actual refinement use **all original** CAF and pair slices, not the artificial self blocks, and both real and imaginary parts. Absorb $B_f^0$ into blocks $D_{fg}=(B_f^0)^{-1}L_{fg}(B_g^0)^{-*}$ (here $D_{fg}$ need not be diagonal). Let $X_f$ denote an off-diagonal complex two-by-two matrix, stack its real parameters in $x$ with $\|x\|^2=\sum_f\|X_f\|_F^2$, and use
$$
\mathcal F_D(x)=\left[\operatorname{offdiag}\big((I+X_f)D_{fg}(I+X_g)^*\big)\right]_{L\in\mathcal L}. \tag{30}
$$
The demixer at $f$ is $(I+X_f)(B_f^0)^{-1}$. A nearby true demixer can be scaled to this form: normalize the two nonzero diagonal entries of its product with $B_f^0$ to one. Write $x_*$ for the corresponding solution. Rows of (30) have derivatives obtained by replacing one of the two factors in turn by the off-diagonal increment or its adjoint.

**Full rank lemma.** At an I2 passing point the real derivative in (30) is injective at $x_*$. Work in the true recovered coordinates. An infinitesimal change is left multiplication of the demixer by $I+U_f$ with $U_f=\delta X_f(I+X_{*f})^{-1}$. A kernel direction satisfies
$$
\operatorname{offdiag}(U_f D + D U_g^*)=0
$$
for each true diagonal block $D$. Diagonal parts of $U_f$ do not matter. On a tree edge the two nonzero diagonal entries determine the child's off-diagonal increment uniquely from the parent's. Equivalently use the normalized bases of I2, absorbing their diagonal column scalings into the coordinates: the tree blocks are identities and the increments alternate between $U$ and $-U^*$ off diagonal. A rank-one link supported at label $j$ forces the other row in column $j$ of both increments to be zero, precisely the constraint of the two artificial self blocks. Thus the opposite-color equations at the root reduce to $\operatorname{offdiag}(UD-DU)=0$; equal-color ones reduce to $\operatorname{offdiag}(UD+DU^*)=0$, using the adjugate on odd-odd blocks. Explicitly the odd-odd equation is $-\bar U_{ji}d_j-d_i U_{ij}=0$ for $i\ne j$, which is the negative of the even equation with the two diagonal entries exchanged. A nonscalar similarity kills both free entries, or two independent diagonal vectors in the congruences do so by complex linear combination to the two diagonal coordinate units. This holds at every passing component. Hence each $U_f$ is diagonal. Since $\delta X_f=U_f(I+X_{*f})$ has zero diagonal and $I+X_{*f}$ has unit diagonal, $U_f=0$. This proves injectivity even when some contacts have rank one. $\square$

**Theorem N (local inversion).** Select as many independent real equations as real unknowns; this is possible by the lemma. Keep those rows fixed, calling the resulting map $F_D$. Let $J_*=F_D'(x_*)$ have least singular value $\sigma>0$. Norms on block lists are root sums of squared Frobenius norms, counted with repetitions. Suppose the measured blocks satisfy $\|\widehat D-D\|\le\delta$ in the **same** initial bases. Let $M_D=\|\widehat D\|$, $0<r<1/2$, and assume
$$
\|x_*\|\le r/4,\qquad
2(1+r)\delta+2 M_D r\le \sigma/2,\qquad
e=(1+r)^2\delta\le\sigma r/16 . \tag{31}
$$
Then the selected empirical equations have a unique solution in the radius-$r$ ball about $x_*$, satisfying
$$
\|\hat x-x_*\|\le2e/\sigma,\qquad
\|x_{j+1}-\hat x\|\le (2M_D/\sigma)\|x_j-\hat x\|^2 \tag{32}
$$
for Newton iteration $x_0=0,\ x_{j+1}=x_j-[F'_{\widehat D}(x_j)]^{-1} F_{\widehat D}(x_j)$. With compatible perturbed population data on the same local solution branch the other equations also vanish; at noisy data these unused rows are diagnostics. This is not an assertion of global least-squares optimality.

**Proof.** Submultiplicativity in (30) gives $\|F_{\widehat D}(x_*)\|\le e$ and $\|F'_{\widehat D}(x_*)-J_*\|\le2(1+r)\delta$. For any two arguments, the derivative difference is bounded by $2M_D$ times their distance: each bilinear term in increments $H,K$ has block norm bounded by $\|H\|\|K\|\|\widehat D_{fg}\|_F$, and there are two terms. Row selection is contractive. In the stated ball all Jacobians therefore have least singular value at least $\sigma/2$. The map $x\mapsto x-J_*^{-1}F_{\widehat D}(x)$ moves the center by at most $e/\sigma$, has derivative norm at most $1/2$, and maps the ball into itself. Iterates are Cauchy by summing a geometric series; their limit is a fixed point by continuity, unique by strict contraction. The same series gives the first inequality in (32). Linearizing the quadratic at $x_j$ has remainder norm at most $M_D\|x_j-\hat x\|^2$. The Jacobian inverse bound gives the second inequality. Initially the root distance is at most $3r/8$; since $2M_Dr/\sigma\le1/2$, it decreases, keeping the iteration inside the ball. Real differentiability of the root follows also directly: for nearby data the uniform contraction bounds solution change by $O(\|\Delta D\|)$ (subtract the two fixed point equations); expanding the polynomial and inverting its Jacobian gives derivative $-[F'_{\widehat D}(\hat x)]^{-1}\partial_D F_{\widehat D}(\hat x)$ with quadratic remainder. If the initial bases depend smoothly on the data, compose with that chart. Finite Newton iterates are differentiable on the same open invertibility region. $\square$

**Separation bound.** Return in each bin
$$
\widehat P_{f,j}=B_f^0(I+\widehat X_f)^{-1} E_{jj}(I+\widehat X_f)(B_f^0)^{-1},
\qquad \widehat Y_{f,j}=\widehat P_{f,j}Y_f. \tag{33}
$$
At a finite iteration write $d_x=2e/\sigma+\|x_j-\hat x\|$ (iteration index independent of component index), and take $a<1$ bounding both current and true coordinate norms, e.g. $a=5r/4$. The inverse identity of H3 gives
$$
\|\widehat P_{f,j}-P_{f,j}\|\le \frac{2\operatorname{cond}_2(B_f^0)}{(1-a)^2}d_x,\qquad
\|\widehat P_{f,j}\|\le \operatorname{cond}_2(B_f^0)(1+a)/(1-a).
$$
Indeed the two difference terms cost $1/(1-a)$ and $(1+a)/(1-a)^2$ before conjugation. For the true signal $Y_f^0=Y_f-W_f$ multiply the first bound by $\|Y_f^0\|$ and add the second times $\|W_f\|$. Even at perfect population identification this noise term need not vanish. The projectors always sum to identity in the chart, which by itself would **not** certify correct separation. A unitary inverse DFT preserves the stacked squared error because the sum of $F$ roots of unity is zero at nonzero lags modulo $F$ (multiply the geometric sum by one minus the root).

**Data and cost contract.** One implementation stacks $m$ iid centered aligned frames of length $F$ with a common clock and mixing. The $F_0$ modeled vertices and the tested tuples are fixed, and $N=mF$. Use unitary FFTs, empirical second moments and fourth cumulants (subtract the three products of empirical pair moments), build the pair lists and a chart, solve (30), project and invert the transform. For dyadic $F$, splitting the DFT into even and odd inputs makes two half transforms and $O(F)$ butterflies per level, hence $O(F\log F)$ per frame. For arbitrary $F$ use
$e^{-2\pi i j k/F}=e^{-\pi i j^2/F}e^{-\pi i k^2/F}e^{\pi i(j-k)^2/F}$, a modulated linear convolution. Zero-pad the length-$F$ and length-$(2F-1)$ inputs to the next power of two at least $3F-2$; the DFT of the circular convolution is the pointwise product with the normalization factor by direct substitution. This gives the same order. The tuple scan is $O(m)$ for a fixed list; graph operations, finite witness choices and each Newton solve are constant in $N$ for fixed dimensions. Thus the operator costs $O(N\log(2N))$ at fixed precision; add $O(\log\log(1/\epsilon_{\mathrm{solve}}))$ iterations for high accuracy inside (31) by repeated squaring in (32). It can return full time-domain views when all bins belong to a fixed modeled frame; otherwise it returns the modeled subband only. For fixed $F$ and growing repeats the cost is even linear. No such cost is claimed for blind search over $N^4$ tuples, unbounded graph size, or the acquisition of independent trials. A discrete certificate decision or arbitrary label ordering cannot be globally differentiable; the positive operator is differentiable on its local charts.

**A finite error bridge.** Suppose there are $D_m$ complex raw monomials in the chosen moment list, of degrees two and four, and every observed scalar component has eighth absolute moment at most $B_8$. Each monomial has second moment at most $B_*=\max(1,B_8)$ by Hölder (equivalently apply the arithmetic-geometric mean bound to the squared product). Identically distributed aligned repeats (or identical required moments) and independence across frames give squared mean error at most $B_*/m$. Markov and a union bound give simultaneous error $\le z$ except with probability at most $D_m B_*/(m z^2)$. Each true second moment has modulus $\le\sqrt{B_*}$, so each empirical cumulant error is bounded by $z+3(2\sqrt{B_*}z+z^2)$. Convert entrywise error to Frobenius error by multiplying by the square root of the number of entries with repetitions, and use H3 for the basis changes. This conservative bound needs true centering or known means; an estimated mean needs its own monomials. Neither a single stationary record nor overlapping frames are iid by definition.

**Decisions.** With exact compatible population moments I2 can certify ambiguity, including by producing a family with identical data. With empirical inputs use a stated perturbation model and a separated witness, or return `OVERLAP_UNRESOLVED`. Near-singular estimates and discarded roots do not prove population non-identifiability. Indeed if the sample includes nonsingular additive Gaussian noise, every finite observation law has strictly positive density everywhere (integrate the positive kernel). Any almost-sure binary decision under one such law is then the same almost surely under any other. No finite test can always certify opposite population labels for two such laws. This is why the negative branch of the population theorem cannot be implemented by assigning an exact-zero meaning to a floating tolerance.

<!-- source: stages/M3_scan.md -->

### I4. Searching all cycles without a frequency dictionary

There is a complementary identification theorem for a **flat** two-view channel with one extra reference. It permits a growing number of frequencies, not just the fixed tuple list in I2. The steering must now be constant across the frame.

**Experiment.** Observe iid aligned repeats of $Y_t=A S_t+W_t$, $0\le t<F$, $A\in GL(2,\mathbb C)$, two independent centered source processes with finite fourth moments, independent centered noise. One needs population conjugate signal covariance averaged over $t$, $C_0=A\operatorname{diag}(p_1,p_2)A^*\succ0$, either available directly or obtained by subtracting a known noise covariance. Absorb $\sqrt{p_j}$ into each column so the normalized average powers are one. The extra reference is not assumed in I2. The observable arrays are:

* for a fixed collection of lag pairs, all DFT coefficients in $t$ of $E[Y_{t+\ell_1}Y_{t+\ell_2}^*]$;
* for fixed lag quadruples, all DFT coefficients of the centered fourth cumulants of two positive and two negative sensor slots at those lags, as in H1.

Use a stated wrap convention (periodic frames suffice), or a known zero mask outside the valid times. Use only noise-clean coefficients as in H1 or subtract known terms; whenever using a mask, stationary noise multiplied by a mask need not have zero non-DC coefficients. Circular indexing requires actual periodic moment assumptions: a linear MA(1) covariance with adjacent value $\rho$ and zero wrap has a single missing term in its circular lag-one sequence, hence DFT-average leakage $|\rho|/F$ at every nonzero bin. An unknown stationary non-Gaussian fourth spectrum can instead be avoided by dropping the zero cycle with periodic moments. A common scalar filter may be absorbed into the independent processes; a general image-dependent frequency-selective matrix cannot be called flat. For a single augmented channel with two real sources and fixed complex directions the algebra below also gives sufficiency, not necessarily the same necessity under additional real constraints.

**Theorem A (all-cycle criterion).** In this unrestricted flat-complex moment experiment the two contribution projectors are identifiable up to exchange if and only if at least one available matrix
$$
M=L C_0^{-1}
$$
is nonscalar, where $L$ runs through the CAF coefficients and the two-by-two positive-negative slices of every selected fourth block. Equivalently, some available normalized CAF differs between sources or some selected full fourth coefficient tensor is nonzero. Thus a nonzero difference of time profiles on any sampled window is sufficient if the entire corresponding transform is used, even for off-bin oscillations. This does not identify their analog frequencies.

**Proof.** After the power normalization $C_0=AA^*$. By the moment identities, $M=A D A^{-1}$ for a diagonal $D$. A nonscalar matrix supplies the two lines. If a fourth block has a single active coefficient, some slice is nonzero rank one, hence gives a nonscalar matrix. If both are nonzero the other two slots give independent coefficient products as proved in I2; thus at least one slice is nonscalar. Conversely suppose every matrix is scalar. All fourth blocks in the list are zero. The two normalized source covariance arrays give identical *selected* second-order coefficients. Let $K$ be the mean of their full time-domain covariance matrices. Use independent copies of a proper Gaussian vector of covariance $K$ for the two source processes; the PSD square root exists by orthogonal diagonalization, or by taking the original covariance factors in a direct sum and dividing by $\sqrt2$. Their average powers are still one. Replace $A$ by $AU$ for any nondiagonal unitary mixing not a permutation times scales. All selected second moments are unchanged since $AUU^*A^*=C_0$, and all fourth cumulants still vanish. This gives two source models with different lines and the same entire observation list. Finally the finite DFT has inverse by the geometric sum, so a nonzero sequence cannot have all bins zero. No assumption of frequencies on the DFT grid was used for this last assertion. $\square$

**Exact formula and perturbation bound.** Set $D=M-\operatorname{tr}(M)I/2$, $z=\operatorname{tr}(D^2)/2$, and $\gamma=\sqrt z$ on a fixed local branch. Direct multiplication of a traceless two-by-two matrix gives $D^2=zI$; in the nonscalar diagonalizable case $z\ne0$. Return $P_\pm=(I\pm D/\gamma)/2$. These are the two (possibly oblique) projectors of I2 in closed form. If H3 gives $\|\widehat M-M\|\le e_M$, put $b_D=2e_M$ and $e_z=2\|D\|b_D+b_D^2$. Then
$$
|\hat z-z|\le e_z,\qquad
\|\widehat P_\pm-P_\pm\|\le
\frac{1}{2\sqrt{|z|-e_z}}\left(b_D+\frac{\|D\|e_z}{|z|}\right)
\quad(e_z<|z|).
$$
Indeed normalized trace has norm at most one, so $\|\widehat D-D\|\le b_D$ and expanding the square gives the first inequality. Choose the nearer square root, use $|\hat\gamma+\gamma|\ge|\gamma|$ and factor the square difference. Dividing the two traceless matrices by their roots and adding the two errors gives the second inequality. A finite implementation can select the largest estimated $|z|$; a strictly separated choice gives a local real-differentiable map, or freeze any passing bin. For **ordered** differentiable output also freeze a reference root $\gamma_0\ne0$ and use $\gamma_0\sqrt{z/\gamma_0^2}$ with the principal root only on $\operatorname{Re}(z/\gamma_0^2)>0$. Without this chart an ordinary principal root can swap labels across the negative real axis even at a unique best bin; only the unordered pair is intrinsic. One can verify a population witness from measured data if an **external** error bound gives $|\hat z|>e_z$ (use $\|\widehat D\|+b_D$ for an unknown $\|D\|$). Otherwise return unresolved rather than declaring equality from floating noise.

Form the required product moments per time from $m$ aligned repeats, subtract the three pair products **before** transforming fourth cumulants, and FFT the fixed number of time arrays. With $N=mF$ complex sample pairs this takes $O(N+F\log(2F))$ by I3, including all-bin two-by-two tests and application to all samples; memory is $O(F)$ plus output if frames are read in a second pass. For weighted DFT averages with factor $1/F$ the entrywise error bound in I3 passes through unchanged by triangle inequality, using the simultaneous monomial count across the frame. One noisy realization is not an ensemble of aligned repeats. Combined with (33), these results separate discovery of a moment contrast, determination of column lines, and residual waveform noise.

<!-- source: stages/M3_sparse.md -->

### I5. Growing frequency graphs: sparse inversion without a dense Jacobian

The fixed-size qualification of I3 can be removed for a **sparse observed list**, without flat steering or extra power measurements and even when every contact has rank one. Choose equations in *complex pairs*, not arbitrary rows of a real QR.

**Theorem I5.** In I1–I3 let $F_0\le F$ grow, let $M$ count the supplied CAF and pair slices, and take $m$ frames as in I3, $N=mF$. For compatible population data there is an $O((F_0+M)\log(2+F_0+M))$ arithmetic graph decision and initialization. At any passing point, a locally fixed chart with $O(F_0+M)$ storage gives one refinement or implicit derivative solve in $O(F_0+M)$ arithmetic operations. The explicit convergence and separation bounds (31)–(33) apply with the selected singular value. Thus when $M=O(F)$ the full operator on the specified statistics is $O(N\log(2N))$ for any fixed number of iterations. For high accuracy add the iteration count of I3 times $O(F_0+M)$. This counts real arithmetic including fixed-size algebraic operations. It does not bound the bit lengths of rational witnesses or give a uniform noise radius as graphs grow.

**Initialization proof.** Sort blocks by unordered pair with adjoints as needed; recursive merge of sorted halves takes at most a constant times the list length per level. Each pair span has dimension at most two by (28). Keep its first nonzero block and, if available, one independent of it. An invertible member is then found among these or their sum if the span contains one by the determinant test. The tree and ordering graph require one visit per endpoint or incidence. For the normalized lists keep one nonscalar witness or two independent congruences, testing independence in four complex coordinates. All this costs linear work after sorting. The search is discrete, then freeze the choices for a differentiable chart as in I3.

**Lifted equations.** Write $u_f=X_{f,12}$ and $w_f=\overline{X_{f,21}}$. For every normalized $D=D_{fg}$ of (30) take the $(1,2)$ entry and the conjugate $(2,1)$ entry. These are exactly the following equation and its copy with $f,g$ interchanged and $D$ replaced by $D^*$:
$$
G_{fg}=D_{12}+D_{22}u_f+D_{11}w_g+D_{21}u_f w_g=0 . \tag{34}
$$
This is a real isometry on both the input and output coordinates. In the new $2F_0$ complex variables the map is polynomial without conjugating a variable. Each complex Jacobian row touches only two distinct potential nodes $u_f,w_g$, even when $f=g$. Its coefficients are $D_{22}+D_{21}w_g,\ D_{11}+D_{21}u_f$. The full rank lemma implies complex column rank $2F_0$, since a complex kernel vector would give a real one. Each selected complex row means two real equations; singular values are unchanged except for repetition under realification (split real and imaginary parts of a unitary singular basis).

**One-pass selection.** At a reference point of full rank, consider the homogeneous Jacobian system. Draw an edge for each row with two nonzero coefficients. In every connected component choose a spanning tree, using isolated nodes too. Tree equations express all node values as known nonzero multiples of a root value by one division per child. A row with one nonzero coefficient is assigned to that node's component. A row with two nonzero coefficients has both nodes in the same component. Substitute the multiples into all rows. Some additional row in each component must have a nonzero coefficient on the root, or a nonzero kernel vector supported on that component survives. Keep one such row and the tree rows. This selects exactly one row per variable **in count**, with trivial kernel. The algorithm takes linear work. It detects column-rank failure as well. Select at a passing reference with exact bases (or any nearby full-rank point, imposing (31) on the resulting selection). Freeze the selected rows; small nonzero coefficients that appeared zero in the selection step must not be discarded in a subsequent solve.

**Linear sparse solve.** For the selected square matrix draw an undirected edge for **both potential nodes of every row regardless of zeros**. The vertices are the $2F_0$ complex variables; there are no loops, but parallel edges are allowed. Each connected component has at least as many rows as columns by injectivity; equality follows in every component since the total matrix is square. Thus each component is a tree plus one edge: a spanning tree on $v$ nodes uses $v-1$ edges. Peel vertices of degree one and store their incident equations. Their single pivot must be nonzero by nonsingularity; expansion down that column shows the reduced determinant is nonzero. What remains has all degrees at least two and exactly twice as many edge ends as vertices, so every degree is two. It is a union of cycles, including parallel-edge cycles of length two.

On a cycle order nodes $t_j$ with one row $a_j t_j+b_j t_{j+1}=r_j$ per edge, indices modulo the cycle length. The only determinant terms are the two cyclic choices: once a row chooses an endpoint, the next incident row is forced to choose the other one, including for two parallel edges. Thus one orientation has all $b_j\ne0$. Express $t_{j+1}=r_j/b_j-(a_j/b_j)t_j$. Composing gives $t_0=c+d t_0$, with $d\ne1$ by nonsingularity; solve and substitute forward, then restore all peeled variables in reverse order. Every edge is visited a bounded number of times. One can reverse orientation if needed; wherever both choices work they evaluate the same smooth inverse. Inexact arithmetic may require scaling or rejection. The reference solver checks the linear residual against a rowwise backward error budget; a small residual alone is not a forward-accuracy bound. No dense Jacobian, matrix inverse of growing size, or iterative linear-solve approximation is required.

**Bounds and scope.** The selected Jacobian is precisely an isometric re-expression of a row restriction of (30). I3 therefore proves the same local Newton bound, coordinate derivative, projectors and residual-noise term; forming the directional right side of (34) also costs linear work. Forming all moments takes $O(mM)$ given the transforms, and the transforms, projection and inverse transforms take $O(mF\log(2F))$. This proves the theorem. The sparse inverse is also valid for denser lists, but reading those moments still costs work. Near a singular chart a tolerance failure is an abstention, not a negative certificate. $\square$

**Numerical choice and counterexample.** A good full Jacobian need not give a good **selected** Jacobian. With identity bases, $C_{01}=C_{12}=\operatorname{diag}(1,10^{-8})$ and then three self powers $3I$, form (34) in the listed order followed by the reversed orientations. In `check_sparse.py` the full linearization has least singular value about $0.702$, but rows $0,1,2,3,6,5$ (zero-based) have about $7.07\cdot10^{-9}$. Perturb just $(C_{12})_{21}$ by $10^{-8}$. The latter selection can have order-one projector error and an all-equation relative residual above $0.55$. The program first proposes a selection treating very unbalanced rows as one-sided anchors at relative threshold $\sqrt{\text{tol}}$, retrying at $\text{tol}$ if that plan or its pivots fail. Among equally transverse closing rows it prefers the larger effective coefficient scale; otherwise a tiny anchor could be favored merely because it arrived first. It always solves with the actual two coefficients. This fixes the fixture, not all conditioning problems. An unscreened `separate_sparse` return is a **candidate**, not a certification. An optional externally chosen all-row residual gate screens fit only; for quantitative control use (31) with the selected system or the independent I6 method.

<!-- source: stages/M3_certificate.md -->

### I6. One linear certificate, including a measured-data error bar

I3's basin condition uses true but possibly unknown parameters. Here is an alternative that can be checked from **measured blocks and an external error budget**. It also yields a short independent population criterion. No ground-truth demixer, minimum column angle or initialized error radius enters the test.

For all the pair blocks of I1 (one orientation per supplied equation is enough), on tuples of traceless two-by-two complex matrices define the real-linear operator
$$
\mathcal A_L(T)=(T_f L_{fg}-L_{fg}T_g^*)_{L_{fg}}. \tag{35}
$$
Use real Frobenius geometry on both direct sums, $\langle U,V\rangle=\operatorname{Re}\operatorname{tr}(U^*V)$. Let $\sigma_1\le\cdots\le\sigma_{6F_0}$ denote singular values in **increasing** order, including null directions even for a short-wide operator. Include self edges in deciding bipartiteness: they are odd cycles.

**Theorem I6.** In the compatible I1 population model the projectors are identifiable up to one exchange if and only if the nonzero-link graph is connected and
$$
\dim_{\mathbb R}\ker\mathcal A_L\le 2,\qquad\text{equivalently}\qquad \sigma_3>0. \tag{36}
$$
In the identifiable case the nullity is two for a bipartite graph, one otherwise. The criterion also holds if **all** noise-corrected positive definite signal powers $C_{ff}$ are included as self blocks, with the same unrestricted complex model. In that case every vertex has a nonzero self block.

**Proof without counting group dimensions.** Change coordinates by $T_f=A_f U_f A_f^{-1}$ using (28). The equation becomes $U_fD_L=D_LU_g^*$. Write the diagonal of $U_f$ as $(p_f,-p_f)$. Every nonzero link imposes $p_f=\bar p_g$, including self links. On a connected graph choose a root: on even tree levels the value is $p$, on odd levels $\bar p$. An edge within one parity forces $p$ real; otherwise the graph is bipartite and $p$ is any complex number. Such an assignment diagonal in recovered coordinates always solves the equations.

The off-diagonal equations are independent of the diagonal ones. With $q_f=U_{f,12}$ and $r_f=-\bar U_{f,21}$ they are precisely $d_2 q_f+d_1 r_g=0$ and $\bar d_2 q_g+\bar d_1 r_f=0$ for $D_L=\operatorname{diag}(d_1,d_2)$. They form a **complex** linear system, hence any nonzero solution adds at least two real dimensions. At a passing point its kernel vanishes by the full rank lemma or (34) with true bases. At a failing component I2 constructs a differentiable curve of distinct factorizations with nonzero first-order line variation: choose a shear, rotation or hyperbolic rotation with nonzero derivative at zero. The corresponding traceless involutions $A_f(t)\operatorname{diag}(1,-1)A_f(t)^{-1}$ all solve (35), and their derivative has a nonzero off-diagonal in true coordinates (the commutator with the diagonal has off-diagonals equal to signed twice the mixing increments). This proves (36) on a connected graph. If disconnected one can exchange labels independently as in I2.

For the extra-power version, include the self blocks in I2. No change is needed to sufficiency or to the algebra. For necessity the free-diagonal construction of I1 cannot simply be invoked. In a failing component $\mathcal H$ now contains a positive definite matrix (at the root), so every congruence there is a multiple of the same full-rank form; hence there are no weak contacts to other components. No nonzero fourth tensor involving it is possible: a rank-two tensor would give a passing pair, and a single nonzero source gives a rank-one pair slice, impossible as either a scalar similarity, a multiple of this full form, or an external contact. Thus in the connected failing case all selected fourth arrays vanish. A rotation after absorbing the two diagonal magnitudes as in I2 preserves every observed pair form, including the powers. Realize the rotated models by independent proper Gaussian sources with their prescribed covariances: take the original full signal covariance and apply the new blockwise inverse by congruence. Its two principal submatrices for the two recovered source indices are positive semidefinite and supply every required diagonal coordinate of the transformed blocks. Drop unobserved cross-source entries by taking independent copies. If disconnected, take the original source marginals separately within each connected part and independent copies across parts, exchanging labels within a chosen part. No nonzero selected fourth array crosses parts by (27) and the all-pair slicing rule; zero cross cumulants and covariances are preserved by independence. This proves the necessity statements with the additional powers. $\square$

**A posteriori test.** Let $\widehat L$ have certified stacked error $\|\widehat L-L\|\le\delta$ with the same patterns and multiplicities. Then $\|\mathcal A_{\widehat L}-\mathcal A_L\|\le 2\delta=:\epsilon$ since each $\|T_f\|$ is bounded by the stacked norm. Consequently $|\hat\sigma_j-\sigma_j|\le\epsilon$: the $j$th increasing singular value is the minimum over $j$-dimensional subspaces of the maximum output norm on unit vectors there. In a right singular basis the first $j$ columns attain this bound and every such subspace intersects the span of columns $j$ through the last nontrivially, proving the formula. Apply the triangle inequality in both directions. In particular a spanning tree of measured blocks with Frobenius norms $>\delta$, together with $\hat\sigma_3>\epsilon$, **certifies population identifiability** given compatibility. It is not necessary to know whether a weak link is exactly rank one. For one vertex the tree is empty.

There is also a global order and error check for *any* candidate pair of complementary rank-one projectors $\widehat P_f,I-\widehat P_f$, e.g. from I5. Let $\widehat S_f=2\widehat P_f-I$ so $\widehat S_f^2=I$ and $\operatorname{tr}\widehat S_f=0$. Use $d=1$ if $\hat\sigma_2>\epsilon$, or $d=2$ if the **entire permitted list** is bipartite and $\hat\sigma_3>\epsilon$. In both cases require the spanning tree above. These tests ensure the true nullity is $d$ by (36) and the lower bound from the diagonal solutions. Define
$$
q=\frac{\|\mathcal A_{\widehat L}(\widehat S)\|+\epsilon\|\widehat S\|}{\hat\sigma_{d+1}-\epsilon},\qquad
e=2\|\widehat S_o\|_2 q+q^2
$$
at a root $o$, where $\|\cdot\|_2$ at a single vertex denotes operator norm. If $e<1$, **after one global exchange if necessary**,
$$
\|\widehat P_f-P_f\|_2
\le \frac{q+\|\widehat S_f\|_2\,e}{2\sqrt{1-e}}
\quad\text{at every vertex}. \tag{37}
$$
For the contribution error multiply by the noise-free vector norm and add $\|\widehat P_f\|_2\|W_f\|$, as in (33). No small-initialization assumption is needed for this certificate.

**Proof.** Orthogonally project $\widehat S$ to $T\in\ker\mathcal A_L$. On its perpendicular complement the true operator has gain at least $\hat\sigma_{d+1}-\epsilon$, so $\|T-\widehat S\|\le q$. By the nullspace description $T_f=p_f(2P_f-I)$. At the root, normalized trace of $T_o^2$ gives $p^2$, within $e$ of one by (25). Thus $|p|\ge\sqrt{1-e}$. Choose the global exchange so $\operatorname{Re}p\ge0$, whence $|p-1|\le e$ by factoring $p^2-1$ and $|p+1|\ge1$. The values $p_f$ or their conjugates have the same bound. Compare $\widehat S_f$ with $T_f/p_f$ by adding and subtracting $\widehat S_f/p_f$ to get (37). $\square$

**Nonideal projector inputs.** Numerical tolerance is not exact idempotence. For arbitrary proposed matrices $\widehat P_f$ with proposed complements $I-\widehat P_f$, let $\widehat S_f=2\widehat P_f-I$, $m_f=\operatorname{tr}(\widehat S_f)/2$, $R_f=\widehat S_f-m_f I$. Use $R$ in place of $\widehat S$ in $q$, and take
$$
e=\min_o\left\{\left|\operatorname{tr}(R_o^2)/2-1\right|+2\|R_o\|_2 q+q^2\right\}.
$$
If $e<1$ the bound at $f$ is $|m_f|/2+(q+\|R_f\|_2 e)/(2\sqrt{1-e})$. Indeed project the traceless $R$, and use the extra term inside the minimum in comparing $p^2$ to one. The last step is the triangle inequality from $(I+R_f)/2$ to $\widehat P_f$. This detects even a pure scaling error invisible to a homogeneous linear residual.

With all four pairs of positive and negative slots included once per fourth tensor, one may take $\delta^2=\sum e_C^2+4\sum e_K^2$ from Frobenius error bounds on the original blocks: every tensor entry appears exactly once per pairing. Count any additional adjoint copies separately. Compatibility also requires $\hat\sigma_1\le\epsilon$, and $\hat\sigma_2\le\epsilon$ if the entire list is bipartite, by the diagonal kernel dimensions. Violation means **model or budget mismatch**. Passing these necessary tests alone cannot establish compatibility.

If the parity is uncertain, (36) can be certified even when this particular error check abstains. Vanishing estimated null directions with no separation or an unverified model do not constitute a negative result. Dense SVD for (35) is an optional diagnostic on moderate graphs, **not** a subroutine in I5's near-linear separator. Singular-value arithmetic error must be included for a rigorous numerical interval certificate; ordinary floating spectra are diagnostic only. The rational postcheck below verifies positive gates and candidate bounds for materialized inputs separately.

<!-- source: stages/M3_dyadic.md -->

### I6e. A rational positive certificate for recorded inputs

Floating evaluation of a valid error formula need not itself be an upper bound. For example, a product difference below unit roundoff can be lost and still matter after division by a small singular value. Here is a finite **verification** method for (36)–(37), used after a floating proposal. It works on small to moderate graphs. It is not part of the near-linear work count.

**Inputs and claim.** Regard every real and imaginary part of each **recorded** $\widehat L$ and of a proposed $\widehat P$ as an exact finite binary64 number. Take an exact nonnegative binary64 budget $\delta$, chosen so that the stacked distance to the true compatible population list is at most $\delta$. This includes input conversion, moment estimation, model and centering error; the verifier cannot check that premise. The method can verify the strict singular thresholds and sufficient connectivity in I6 exactly. When it returns error bars, they bound the errors of the recorded candidates as matrices in exact arithmetic, up to one global exchange. The budget and suggested threshold interfaces reject complex and non-scalar inputs, rationals outside the scalar contract and integers not exactly representable, rather than silently rounding a budget down. A converted candidate is assessed as its materialized complex128 matrix. No claim about rounding of a later FFT or matrix-vector product is included.

**Counting small singular values without a rounded SVD.** Use the integer real basis
$$
E_{11}-E_{22},\quad E_{12},\quad E_{21}
$$
and their multiples by $\mathrm{i}$ at each vertex. Its coordinate metric is the diagonal $J$ repeating $(2,1,1,2,1,1)$. Multiply all measured blocks by a common power of two $D$ clearing every denominator. Build the integer real matrix $B$ of (35) on those blocks in this input basis, splitting output entries into real and imaginary parts. Equivalently sum the integer outer products of its rows to obtain $A=B^\top B$. For any rational $t\ge0$, the count of measured singular values at most $t$ equals the number of nonpositive squares in a real diagonalization by congruence of
$$
A-D^2 t^2 J . \tag{37a}
$$
Indeed scale coordinates by $J^{-1/2}$ on both sides of this form. The transformed matrix is the Gram matrix of the orthonormal-coordinate operator times $D^2$, minus $D^2t^2 I$. In its singular basis the diagonal entries are $D^2(\hat\sigma_j^2-t^2)$. The number of positive squares is unchanged by invertible congruence: it is the maximum dimension of a subspace on which the form is positive definite, since any larger subspace intersects the nonpositive coordinate subspace. The same reasoning applies to negative squares; the remaining count is the nullity. This proves (37a), including exact ties.

Clear the denominator in (37a) by positive scaling. If a diagonal pivot $a\ne0$ is available, reorder, record its sign, and replace the remaining block $C$ by
$$
{\mathrm{sign}}(a)(aC-vv^\top)
$$
for the incident column $v$. Completing the square $a x^2+2x v^\top y+y^\top C y=a(x+v^\top y/a)^2+y^\top(C-vv^\top/a)y$ proves this step: the replacement is the Schur complement times $|a|$. A common positive integer divisor can be canceled. If all diagonals vanish but entry $ij$ is nonzero, replace basis vector $i$ by the sum of basis vectors $i$ and $j$, making its diagonal twice that entry. An all-zero remainder supplies only zeros. Each pivot reduces the order; these operations are integer exact and require no choice of a numerical rank tolerance.

Compare block **squared** norms exactly to $\delta^2$ and test the spanning tree. Determine bipartiteness of the entire permitted pattern separately. At $t=2\delta$ require the count in (37a) to be at most two and at least one (at least two for a bipartite list). Rejecting a list by this check is not in general a negative identifiability result. As in I6, count one permits $d=1$, count two with a bipartite list permits $d=2$; otherwise this error-bar method abstains even though the identification gate can pass. For a bound, verify a proposed binary64 $\gamma>2\delta$ by requiring the count at $\gamma$ to be at most $d$. This proves $\hat\sigma_{d+1}>\gamma$. A floating SVD is useful only to **propose** $\gamma$ or to decline an ill-resolved case. A wrong proposal cannot pass the exact inequality.

**Error arithmetic.** Form $R_f,m_f$ of I6 exactly. If $r$ is the integer vector of the coefficients of $R$ with common denominator $E$, then
$$
\|\mathcal A_{\widehat L}(R)\|^2=\frac{r^\top A r}{D^2 E^2},
\qquad \|R\|^2=\frac{r^\top J r}{E^2}.
$$
Use the smaller denominator $\gamma-2\delta$ in $q$. For a single traceless $R_f$ put $a_f=\operatorname{tr}(R_f^2)/2$ and $s_f=\|R_f\|_F^2$. Then $R_f^2=a_f I$, $\det R_f=-a_f$ by direct multiplication, and
$$
\|R_f\|_2^2=(s_f+\sqrt{s_f^2-4|a_f|^2})/2
$$
by the quadratic for the two singular squares. All radicands before the first square roots are rational. For $v=p/q\ge0$, compute
$u=\lfloor\sqrt{\lfloor 2^{2k}p/q\rfloor}\rfloor$ by integer square root. The endpoints $u2^{-k},(u+1)2^{-k}$ enclose $\sqrt v$ by squaring, with coincident endpoints allowed for an exact root. Increasing $k$ makes the relative width arbitrarily small for positive $v$. Propagate upper endpoints in the nonnegative sums and products defining $q,e$, using the **minimum** of the upper bounds for the root charges. When that upper $e<1$, use the lower endpoint of $\sqrt{1-e}$ in the denominator, requiring positivity. These choices enlarge (37) and its nonideal extension by monotonicity. Convert each final nonnegative rational upper bound to binary64, increasing to the next representable number if needed and verifying the inequality by exact comparison after conversion. Reject overflow or an inconclusive comparison. This proves the claimed one-sided certificate. $\square$

**Stress case.** Set $x=2^{-24}$, $h=2^{-33}$, $y=1-x^2$, $G=\operatorname{diag}(1,y)$ and $J_0=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. Use $C_{00}=C_{11}=G,\ C_{01}=G/2+hJ_0$. After whitening, the cross matrix is $I/2+hJ_0/\sqrt y$, with distinct eigenvalues of modulus below one, so this is realizable by two independent Gaussian source pairs. The true first projector is $(I+G^{1/2}J_0 G^{-1/2})/2$. At both vertices propose $(I+R)/2$ for
$R=\left(\begin{smallmatrix}x&1\\y&-x\end{smallmatrix}\right)$.
Then $R^2=I$, but the two nonzero entries of the cross residual have magnitudes $2xh$. Direct floating products can erase both, producing a zero bar despite about $2.98\cdot10^{-8}$ projector error. The postcheck retains this residual. The tests also cover subnormal outward conversion, equality at the threshold, an exactly ambiguous list, a budget-sized bridge, and an ill-conditioned proposed threshold. The method uses unbounded integer arithmetic, not a blanket statement that IEEE arithmetic is interval safe.

<!-- source: stages/M3_signature.md -->

### H4. Complete moment signatures after identification, even with singular links

The simple ratios in H2 can be unavailable at precisely the rank-one contacts that I2 can exploit. On the **identifiable** set there is a stronger device quotient. This is completeness for a specified list of second and fourth moments under arbitrary invertible changes of the two views at each frequency. It is not completeness for waveforms, for protocols, or for the smaller orbit of a particular device.

**Construction.** Choose either global order of the two sources. For each projector $P_{fj}$ choose a nonzero row $\lambda_{fj}$ of it. This row annihilates the other source line and is nonzero on its own line since its row space is spanned by row $j$ of $A_f^{-1}$. Thus the two rows form an invertible demixer at each vertex. For each source separately recover one scalar $d_l$ for every selected original CAF or fourth block by applying the rows in its positive slots and their conjugates in its negative slots. Do **not** treat arbitrary pair slices as independent fourth coefficients. Record the ordered zero support, then work with the nonzero entries. For them form integer matrices with rows indexed by blocks and columns by vertices:
$$
B_{lf}=\#\{\text{all slots of }l\text{ at }f\},\qquad
C_{lf}=\#\{\text{positive slots at }f\}-\#\{\text{negative slots at }f\}.
$$
For $D=B,C$ choose unimodular integer matrices $U_D,V_D$ such that $U_D D V_D$ has nonzero diagonal entries first and otherwise zeros. For the zero rows of these reduced matrices record respectively
$$
\sum_l (U_B)_{il}\log |d_l|,\qquad
\prod_l (d_l/|d_l|)^{(U_C)_{il}}. \tag{38}
$$
Return the two source signatures modulo a **single** exchange, using the same deterministic block order and integer reduction rule. Empty nonzero lists have no continuous coordinates.

**Theorem H4.** Equal signatures are necessary and sufficient for equivalence of the measured, compatible, passing lists under a family $G_f\in GL(2,\mathbb C)$ acting as in (23), including arbitrary invertible hardware of H1 as a special case.

**Proof.** After an invertible change the lines are the images of the old lines by uniqueness. The new row times $G_f$ is the old row times a nonzero complex scalar $r_f e^{i\theta_f}$ for each source (omit the source subscript). Consequently the log magnitudes translate by $B\log r$ and the phases modulo $2\pi$ by $C\theta$. The support and (38) are unchanged. Reversing the argument requires an *integer* reduction for the phase torus, not an arbitrary real nullspace basis.

For clarity, integer row and column swaps, sign changes and additions of integer multiples all have integer inverses. Move a nonzero entry to the top left and make it positive. Divide first-column entries by it, subtracting multiples of the first row. If a remainder is nonzero, swap it into the pivot and repeat; the positive pivot strictly decreases. Use the same procedure on the first row by column operations, returning to the column when a smaller pivot appears. When the pivot divides the column and row, clear them off the pivot. Clearing the row by adding multiples of the cleared first column does not disturb that column. A decreasing positive integer cannot decrease indefinitely, so the pivot is isolated; repeat on the remaining submatrix. This proves the asserted reduction; divisibility between successive pivots is unnecessary.

The transforms $U_D,V_D$ are bijective both on real vectors and on the corresponding tori. An arbitrary nonzero integer multiplier is onto the circle (divide a representative angle), and is onto the reals. Thus equality of the recorded coordinates is **exactly** the condition that the differences of log magnitudes and of phases belong to the two images above. Choose radii and phasors realizing them, separately for each source. With $\Lambda_f,\Lambda'_f$ the two invertible demixers in compatible order, let $G_f=(\Lambda'_f)^{-1}\operatorname{diag}(r_{fj}e^{i\theta_{fj}})\Lambda_f$. On applying the new demixers to the transformed original data, the diagonal coefficients of every block now match the second list. All other coefficients vanish by the all-pair argument of I1. Invert the new demixers to obtain equality of the whole lists. $\square$

For example, with two parallel fourth/second relations giving phase incidence rows $2c$ and $c$, a primitive phase contrast uses coefficients $(1,-2)$; recording only its square would identify opposite phases incorrectly. In general a sublattice of the integer kernel need not suffice.

**Stability and cost.** In a fixed chart keep the chosen rows, support and ordering fixed. Bounds (33) or (37) give row errors at most the projector errors. Contracting a slot is multiplication by a row or its conjugate, so (25) bounds the coefficient error $e_l$ using the block norm, row norms and their errors. If $e_l<|d_l|$, the log error is at most $e_l/(|d_l|-e_l)$ by integrating $1/t$, and the unit-phasor chord error is at most $2e_l/|d_l|$ by normalization. Multiply the corresponding bounds by the **absolute** integer coefficients in (38) and sum over $l$, by telescoping the unit factors (negative powers conjugate). Vanishing coefficients and unverified zeros require a separate support assumption, not a threshold presented as equality. In particular a floating complex power via a principal logarithm can corrupt even $(-1)^{2^{53}}$. The reference evaluator uses integer squaring and multiplication, exact axis phases, and a conservative coefficient sensitivity screen on nontrivial powers. This is an abstention heuristic, not a certified rounding bound. Integer reduction is an optional population descriptor; large integer exponents can amplify errors. Neither its bit complexity nor a dense signature output is charged to the I5 separator.

<!-- source: stages/M3_band.md -->

### I7. Smooth bands: when geometry can register disconnected components

I2 and I6 deliberately did not constrain the frequency variation of the mixing. Smooth hardware motivates a separate test: can geometry eliminate the remaining **permutation** ambiguity? The answer need not be the connectivity answer for unrestricted views.

**General interpolation bound.** On a compact real interval suppose the noiseless demixing model is pointwise, $A(f)\in GL(2,\mathbb C)$ with
$$
\|A(f)\|\le M,\quad \sigma_{\min}(A(f))\ge m>0,\qquad
\|A(f)-A(g)\|\le L|f-g|.
$$
Use genuine frequency-indexed amplitudes, for instance continuous random spectra of aligned finite-energy pulses with the needed moments at all measured nodes. Alternatively take the following extension as a deterministic statement about projector fields once the measured-node theorem has been applied. Point evaluations of arbitrary $L^2$ equivalence classes are not observations. If $A(f)$ is (22) times a steering matrix $B(f)$, the product rule gives $L\le (|\alpha|+|\beta|)L_H\sup\|B\|+M_+L_B$ when the individual Lipschitz constants are $L_H,L_B$; use the product of the two lower singular bounds for $m$.

For either $P_j(f)=A(f)E_{jj}A(f)^{-1}$, expansion and the inverse identity in H3 give
$$
\|P_j(f)-P_j(g)\|\le L_P|f-g|,\qquad L_P=L(1/m+M/m^2).
\tag{39}
$$
Suppose there are unordered node estimates with operator errors $\le e$ in some ordering at each node. For adjacent sorted nodes separated by $h$, continuing the correct order costs at most $L_Ph+2e$, but switching costs at least $1-L_Ph-2e$: $2P-I$ acts as the identity on the first line, hence its norm is at least one. Thus $L_Ph+2e<1/2$ on every consecutive interval suffices to continue one order by nearest neighbor, even for oblique projectors. This constant is a sufficient bound, not sharp for every geometry. Given a common ordering, nearest-node extension to fill distance $\rho=\sup_f\min_i |f-f_i|$ has uniform error at most $e+L_P\rho$. For deterministic $L^2$ data $Y=Y^0+W$ the corresponding contribution error is at most
$$
(e+L_P\rho)\|Y^0\|_{L^2}+(M/m+e)\|W\|_{L^2}.
$$
Apply the pointwise norm bounds and the triangle inequality. A convex interpolation between the bracketing projectors satisfies the analogous bound with the larger endpoint distance, although the interpolant itself need not be a projector.

Exact values on a dense, globally registered set determine a continuous field by taking limits. In contrast, if an open interval contains no measured nodes, smoothness alone does not force uniqueness there. Start with identity steering and rotate its two real columns by a nonzero smooth angle supported inside the gap, identically zero at all measured nodes. One such angle on $(a,b)$ is a small multiple of $\exp[-1/((f-a)(b-f))]$ extended by zero; its derivatives vanish at the ends since every derivative there is bounded by the exponential times a polynomial in the inverse distances. This preserves all measured arrays and changes the projector on a set of positive measure. The change can obey any positive speed limit by decreasing its amplitude. This is a counterexample for the class, not a claim about a uniquely specified physical response in the gap.

**Exact speed criterion, different prior.** Assume each connected part of the nonzero moment graph already passes the component tests in I2, so the only residual freedom is one exchange per part. Use the I1 model, or the all-powers version of I6. Suppose that in given coordinates at every vertex the two recovered lines are orthogonal. One possible coordinate system uses **known** noise-corrected $C_{ff}\succ0$ and premultiplication by $C_{ff}^{-1/2}$: the columns of $C_{ff}^{-1/2} A_f\operatorname{diag}(\sqrt{p_{1f}},\sqrt{p_{2f}})$ form a unitary matrix since its product with its adjoint is the identity. The $p_{jf}$ are the true positive source powers; the transform needs only the measured matrix. Another possibility is an orthogonal steering prior in the original coordinates. No such orthogonality is assumed for arbitrary raw imbalance.

The **only extra prior** here is that in these coordinates the first line extends along the ordered frequency interval with angular Lipschitz constant at most $V$; the second is its perpendicular. No wrap constraint or other interpolation restriction is imposed. For unit representatives write $\theta(u,v)=\arccos|u^*v|\in[0,\pi/2]$. Orthogonal complementation preserves this angle in two complex dimensions and flipping just one line replaces it by $\pi/2-\theta$ by the sum of squared projections. This is a metric on lines: to prove the triangle inequality align the two outer vectors in phase with the middle one, then their real inner product is at least $\cos a\cos b-\sin a\sin b=\cos(a+b)$ by decomposing along the middle line. This suffices if $a+b<\pi/2$, otherwise the inequality is automatic. Orthogonal rank-one projectors are at operator distance $\sin\theta$: in a basis of one line and its perpendicular their difference is traceless Hermitian of determinant $-\sin^2\theta$.

**Theorem I7.** Start with any provisional order consistent within each moment part. For consecutive vertices $i,i+1$ with spacing $h_i>0$, let $\theta_i$ be the angle between their provisional first lines. For the two parts' exchange bits $x,y$ retain the following possibilities:
$$
x\oplus y=0\text{ if }\theta_i\le V h_i,\qquad
x\oplus y=1\text{ if }\pi/2-\theta_i\le V h_i .
\tag{40}
$$
Here $\oplus$ denotes addition modulo two, and vertices of one part use the same bit. An empty choice or inconsistent system means model mismatch. A singleton choice gives a parity constraint between the parts; two choices give none. For compatible data, **the node projectors are identifiable up to one exchange exactly when this graph of forced constraints on parts is connected**. In particular $Vh_i<\pi/4$ everywhere suffices, and the strict universal threshold cannot be increased.

**Proof.** Necessity of each test follows from the angle identities. For sufficiency take any assignment satisfying them. By the independent part exchange argument of I2 and I6, the selected population moments admit that ordering. It remains to verify the extra continuum prior. On one interval align the endpoint representatives so $u^*v=\cos\theta\ge0$. If $\theta=0$ take the constant line. Otherwise $w=(v-u\cos\theta)/\sin\theta$ is a unit perpendicular. At relative position $r\in[0,1]$ use the line of $u\cos(r\theta)+w\sin(r\theta)$. Its angle between positions $r,r'$ is $|r-r'|\theta$ by the cosine difference formula. These paths join in projective space and the triangle inequality gives the speed bound globally. Extend constantly beyond the outermost measured nodes within the interval. No off-grid moment was specified. Thus there are exactly the choices of orders allowed by the bits. Fixing a root bit determines its entire forced component by propagation, and a whole component can be flipped independently. This proves the criterion. At $Vh=\pi/4$ two separately identified vertices whose provisional lines make angle $\pi/4$ allow both continuations. For example known unit powers and a nonzero self fourth cumulant at each node, with zero cross measurements, can identify their two local lines (take independent constant-modulus circular scalars). This realizes sharpness. $\square$

After sorting, the parity propagation takes linear work in the nodes and accumulated constraints. At noisy orthogonal projector estimates with per-node operator error $\le e<1$ the angle error per comparison is at most $2\arcsin e$ by the metric just proved. The error is in the **same orthogonal coordinates** as the angle test. Under known whitening by $W$, a raw error bar $e_0$ becomes at most $\|W\|\|W^{-1}\|e_0$ by similarity; any error in estimating $W$ or projecting an estimate to an orthogonal pair is additional. One may rule out a bit only when its measured angle **minus** this budget exceeds the speed allowance, and requires separately valid local part orders. Such a robust forced graph can certify alignment under its hypotheses. Near the $\pi/4$ tie numerical rounding cannot certify equality. A choice based on these comparisons is discrete; freeze it on a strict chart for the differentiable separator. The theorem concerns the ordering of previously identified node lines, not recovery of a missing line from a speed bound, completeness of continuous spectra from a finite set, or identification of an unknown whitening transform.

<!-- source: stages/M3_trajectory.md -->

### H5. One long record: phase-staggered cyclic spectra without circular wrap

The repeat bridge in I3 is not the only route from data to H2 and I6. Here is a **single-trajectory** result for samples of a periodically correlated process. In particular a linearly filtered record need not be recast as independent circular packets. Fixed alignment, summability and statistical assumptions still matter.

#### What is averaged

Use a discrete two-coordinate record $Y_t$ (possibly $(y_t,\bar y_t)^\top$), with a known integer period $T\ge2$ of all its joint moments through order four: simultaneous translation of all times by $T$ preserves the moments. A multiple of the true period suffices. The origin may be arbitrary but is fixed throughout. Let $p=2$ or $4$, choose one scalar coordinate in each slot, take the positive slots first and conjugate the last $p/2$, using signs $\epsilon_j$ as in H1. Use frequencies $f_j$ with cycle $\xi=\sum_j\epsilon_j f_j\in (2\pi/T)\mathbb Z$ modulo $2\pi$. For a lag tuple $\ell$ set $\ell_p=0$, $d(\ell)=\max_j\ell_j-\min_j\ell_j$. Denote by $\kappa_t(\ell)$ the joint cumulant at times $t+\ell_j$ and put
$$
c^\xi(\ell)=T^{-1}\sum_{t=0}^{T-1}e^{-i\xi t}\kappa_t(\ell),\qquad
S_p=\sum_\ell c^\xi(\ell)e^{-i\sum_j\epsilon_j f_j\ell_j}.
$$
Assume $\sum_\ell|c^\xi(\ell)|<\infty$ at the selected cycles. This is precisely the infinite discrete-stream spectrum in H1, not a product of random infinite Fourier values.

At a window length $b$, form **local-time** Fourier words
$$
Z_{a,f,b}=b^{-1/2}\sum_{u=0}^{b-1}Y_{a+u}e^{-ifu}.
$$
Take the order-$p$ cumulant of the specified components of these words from a common window, with the same conjugations, denoted $K_{p,b}(a)$ at start phase $a\bmod T$. One must subtract products of second moments **within each phase**, even if just one cyclic coefficient is desired. Define
$$
D_{p,b}=b^{p/2-1}\,\frac1T\sum_{a=0}^{T-1}e^{-i\xi a}K_{p,b}(a),\qquad
D_p^\triangle=2D_{p,2B}-D_{p,B}.
$$

**Theorem H5 (flat interior, tapered exterior).** With the same physical frequencies at both scales,
$$
\begin{split}
D_{p,b}&=\sum_\ell (1-d(\ell)/b)_+ c^\xi(\ell)e^{-i\sum_j\epsilon_j f_j\ell_j},\\
|D_p^\triangle-S_p|&\le T_p(B):=\sum_{d(\ell)>B}|c^\xi(\ell)|.
\end{split}\tag{41}
$$
Thus the combination is exact even at finite $B$ if the relevant lag spans are at most $B$. Independent stationary noise through the specified orders, including non-Gaussian colored noise, contributes **exactly zero** at nonzero cycles already in each population $D_{p,b}$, without assuming independence of neighboring samples. The two-scale operation also allows a differentially smooth estimator: linear combinations of sample cumulants are real polynomials in the window data and their conjugates. Median variants below are piecewise smooth.

**Proof.** Expand the cumulant by multilinearity. Set $u=u_p$ and $\ell_j=u_j-u$. The slot phases give $e^{-i\xi u}e^{-i\sum_j\epsilon_j f_j\ell_j}$. Including $e^{-i\xi a}$ and averaging over all start phases gives $c^\xi(\ell)$ since $a+u$ ranges over a complete period. There are exactly $(b-d(\ell))_+$ allowed $u$. This proves the first formula, with one net factor $1/b$ from the normalization. Subtracting the two weights gives one for $d\le B$, $2-d/B$ for $B\le d\le2B$ and zero afterwards. This proves (41) by triangle inequality. For stationary noise the sum over phases of its cumulant is zero after modulation, by the geometric sum. It is enough that the **selected cyclic cumulant** be summable; a stationary contribution that cancels here can still preclude concentration. No lag is evaluated by wrapping the last recorded sample to the first. $\square$

#### A simultaneous finite-sample budget

Take $B$ a multiple of $T$. For $b=B,2B$ use windows starting at $j(b+1)$ for $0\le j<mT$, enough samples being $N\ge mT(2B+1)$. Then $j\bmod T$ gives the actual start phase, with $m$ windows per phase. Windows at different scales may overlap. At each phase form the usual plug-in cumulants, centering each slot by its empirical mean there. Do not pool phases before centering or computing cumulants.

For the proof, subtract the true phase means from all slot variables first; this does not change the sample or population cumulant. Write $M=\sqrt{\max(1,B_8)}$ for a bound from the eighth absolute moments $B_8$ of these **centered normalized Fourier components**. This moment assumption is about the actual window lengths, not the per-tick marginal alone. For each requested scalar cumulant at each scale and phase take the product over every nonempty subset of its centered slots. Denote the number of such scalar moments by $D$ (at most $15$ per fourth cumulant, counting duplicates is safe). For each such product sequence $V_i$ over same-phase windows assume
$$
\max_i\sum_{j=1}^m |E[(V_i-EV_i)\overline{(V_j-EV_j)}]|\le \nu .
$$
Products use fixed slots and fixed frequencies across the $m$ windows. This assumption does not demand independence between the different statistics.

For $0<\delta<1$ put
$$
\begin{split}
z&=\sqrt{\nu D/(m\delta)},\qquad
a_2(z)=z+z^2,\\
a_4(z)&=z+4z(M+z)+3(2Mz+z^2)+12z^2(M+z)+6z^4 .
\end{split}
$$
Then, simultaneously on the measured list, with probability at least $1-\delta$,
$$
|\widehat D_p^\triangle-S_p|
\le T_p(B)+[2(2B)^{p/2-1}+B^{p/2-1}]\,a_p(z).
\tag{42}
$$

**Proof.** The mean of each product has squared estimation error in expectation at most $\nu/m$ by summing covariances. Markov and a union bound give the simultaneous raw bound $z$. True products have means of modulus at most $M$ by Hölder, and singletons have mean zero. For the centered second cumulant subtracting the product of the estimated means costs at most $z^2$. For the fourth, expand the centered product and the three centered pair products. In terms of uncentered sample averages the result is the fourfold average, minus the four singleton-triple and three pair-pair products, plus twice the six products of one pair and two singletons, minus six times the four-singleton product. The same formula holds in the population. Bounding the errors in that order gives exactly $a_4$. This argument analyzes the plug-in bias as well as fluctuation; it does not assume that sample cumulants are unbiased. Sum over phases and both scales and apply (41). $\square$

**Logarithmic list cost with independent groups.** If the $m$ windows of each fixed phase and length are independent, split them into $r$ disjoint equal groups of size $h=\lfloor m/r\rfloor\ge1$ (discard extras). For each cumulant take coordinatewise real and imaginary medians of the $r$ group plug-in cumulants **before** the phase transform. Use odd $r$ with $D2^{-r/2}\le\delta$. Then (42) holds with $a_p(z)$ replaced by $\sqrt2\,a_p(\sqrt{120M^2/h})$. Indeed the second moments of the at most 15 products are bounded by $M^2$ by Hölder. In each group the failure probability in the raw-moment argument is at most $15/120=1/8$. A majority of failed groups has probability at most $2^r(1/8)^{r/2}$ by independence and summing over subsets. A good majority controls both scalar medians; convert the two bounds to Euclidean error and union bound. For example the same-phase windows are independent for a causal finite moving average of independent innovations with maximum delay at most $B$, since their starts are spaced by $T(b+1)$ and $T\ge2$. Independence across phases or lengths is not used.

For either variant multiply an entrywise bound by the square root of the entry count to obtain a Frobenius bound. For a fourth block sliced into four pairings count four copies as in I6. These are probabilistic **input** budgets for (25), (31), (37) or (37a), not assertions that the resulting identifiability or error tests pass. The statistical terms alone do not include numerical error. Even a perfect stationary-noise cancellation in (41) need not produce a small (42).

#### Verifiable assumptions for linear filtering with memory

Here is one sufficient class, covering ordinary I/Q image maps by augmenting the inputs. Suppose the centered observed process is
$$
Y_t-EY_t=\sum_{l\ge0}H_l U_{t-l},
\quad
\sup_t(E\|U_t\|^8)^{1/8}\le A,\qquad h_0=\sum_{l\ge0}\|H_l\|<\infty ,
$$
where the $U_t$ are independent centered vectors with $T$-periodic laws. They can include stationary noise innovations as well as several independent modulated sources. Write $h_q=\sum_{l\ge q}\|H_l\|$ and $M_1=\max(1,8Ah_0)$. Then one may take
$$
B_8=M_1^8,\qquad
\nu=M_1^8+64 A M_1^7\sum_{q\ge1}h_q,\qquad
T_p(B)\le c_p A^p\,p\, h_0^{p-1} h_{B+1},
\quad c_2=1,\quad c_4=4.
\tag{43}
$$
Use the covariance bound when $\sum l\|H_l\|<\infty$; the other two bounds need only absolute summability.

**Proof.** For one fixed tap, expand the eighth absolute moment of a normalized window sum in four ordinary and four conjugated factors. By independence and centering, a contributing time pattern has no singleton, hence at most four distinct times. At most $8^8$ partitions and $b^4$ assignments per partition suffice. Hölder bounds each term by $(A\|H_l\|)^8$ before normalization. The factors $b^4$ cancel. Summing the resulting $L^8$ bounds by triangle gives $M_1$ for a slot and $8Ah_q$ for its tail from lag $q$. Products of at most four slots have $L^2$ norm at most $M_1^4$; replacing every filter by its truncation at delays $<q$ changes such a product by at most $4M_1^3\,8Ah_q$ in $L^2$ by telescoping, since truncated slots have the same uniform bound.

For two windows at start distance $d\ge b$, truncate just the later one at delays $<q=d-b+1$. Its earliest input is strictly after the earlier window. Thus the truncated product is independent of the earlier one. Cauchy–Schwarz on the centered covariance and the last estimate give the summand bound $32 A M_1^7 h_q$. Count each positive $q$ at most twice per row, and add the diagonal. For the lag estimate, a cumulant of the innovations vanishes unless all innovation times coincide by independence. In the surviving terms $\ell_j=l_j-l_p$ for filter delays $l_j$. Each term is bounded by $c_p A^p\prod_j\|H_{l_j}\|$ by Hölder and the pair subtractions. A span above $B$ requires at least one $l_j>B$. Sum over the exceptional slot and all delays, proving (43). Absolute summability justifies all series by finite truncation and the given moment bounds. $\square$

#### Cost, consistency and failure modes

With $O(B)$ selected scalar entries on the $B$-bin grid, use FFTs of length $B,2B$ and the **even bins** of the latter. With $T$ fixed the two scans cost $O(N\log(2B))$ including a fixed number of products per entry per window. Even sorting $r$ group estimates per phase and entry costs $O(T B r\log(2r))$, within $O(N\log(2N))$ if $r\le m$. Fixed off-grid lists admit direct sums in linear time. No such claim is made for a growing arbitrary off-grid list or the entire fourth grid. The ordinary estimator is real differentiable for fixed window choices; medians are locally a choice of one estimate in each real coordinate away from ties.

If $m=\lfloor N/[T(2B+1)]\rfloor$, the moments are uniformly bounded as stated, and lag tails vanish uniformly, (42) tends to zero at fixed confidence for a fixed list as $B\to\infty$ with $B^3/N\to0$ and uniformly bounded $\nu$. In this consistency statement $T$ is fixed. For $O(B)$ entries the corresponding conditions are $B^4/N\to0$ with the covariance bound, or $B^3\log(2B)/N\to0$ under the independent-group hypothesis **taking the smallest admissible odd $r$**, hence $r=O(\log(2D/\delta))$. In general the latter argument requires $B^2/h\to0$; a confidence constraint alone bounds $r$ below, not above. Indeed $r=m$ odd makes $h=1$ and every centered cumulant identically zero. Independent signs with powers $1+\tfrac12(-1)^t$ have a true alternating CAF of $1/2$ nevertheless. The implementation rejects singleton groups and subtracts a common window within each group before transforming, then centers; this algebraically redundant subtraction improves cancellation of large deterministic periodic means. The powers here are sufficient, not minimax lower bounds. The extra factor $B$ for fourth-order *spectral* error must not be dropped. Separating increasingly many lines may also require improving conditioning or smaller **stacked** error than entrywise consistency alone guarantees.

If a common time translation changes the chosen origin by $u$ ticks, $c^\xi$ for the translated record $Y_{t+u}$ gains $e^{i\xi u}$, a product of vertex phases which cancels from H2. The argument fails for drift or a period assignment not containing the true cycles. For example mixing two equally likely phases of a proper centered Gaussian scalar of variances $1\pm a$ gives fourth balanced cumulant $2a^2$, although each individual phase is Gaussian with cumulant zero. Treating those phases as one can create a false contrast. Likewise a random record-wide amplitude multiplying a periodic process may preserve its periodic moments but make the empirical products converge to amplitude-dependent limits: for independent unit signs times a single independent random positive factor, the empirical power equals that factor squared. No amount of window bookkeeping turns this example into independent repetitions.

<!-- source: stages/M3_continuum.md -->

### I8. Exact identifiability for continuous cyclostationary spectra

The graph test in I2 uses finite arrays. A priori, an alternative tensor factorization might not correspond to *any physical process* with the given cyclic spectra. We now remove that concern for an unrestricted two-view filter experiment. This argument is not the replacement of an infinite waveform by a finite periodic DFT.

**Experiment.** Use either continuous time with period $T>0$ or integer time with integer period $T\ge1$. At a finite set of distinct frequencies (modulo $2\pi$ for integer time) measure noise-clean spectra of H1: a list of off-diagonal CAF blocks and full balanced fourth blocks including permutations and adjoints. The signed cycle of every selected tuple belongs to $(2\pi/T)\mathbb Z$, modulo $2\pi$ where appropriate. Others have zero time mean by summing over successive periods. Zero cycles require the corresponding noise assumptions or subtraction. As a second version, include all positive definite zero-cycle signal powers at the vertices. No arbitrary partial diagonal constraints are added.

Let $Y^0=A*S$ be a pair of complex outputs from two independent centered scalar sources, with a linear time-invariant two-by-two matrix of finite-measure filters (absolutely summable in discrete time), $A_f$ invertible at each measured node. Use jointly measurable sources with uniformly bounded fourth moments, $T$-periodic joint moments through order four and absolutely integrable or summable cyclic cumulant lags at the needed cycles. In the version with powers require these lag conditions at all second-order cycles connecting measured frequencies. Independence here is of the two processes, not of their frequency increments. Only this finite list is supplied; an unknown but fixed nonsingular filter is allowed. This is not the narrower two-real-source steering model, nor a claim that an arbitrary complex scalar mixture supplies a second view.

**Theorem I8.** For compatible data, the measured-node contribution projectors $A_f E_{jj}A_f^{-1}$ are identifiable up to one global exchange **if and only if** the graph and component tests of I2 pass, equivalently the connectivity and nullity test (36). This includes the all-powers version. With powers unobserved, even the countermodels can have smooth compactly supported source pulses driven by independent innovations at period multiples, finite dependence range, and causal steering with a finite-delay causal inverse. In continuous time, in this last statement it is the pulse shapes that are smooth functions of time; steering may use point delays. In either time convention its frequency response can be smooth and everywhere invertible.

**Forward algebra.** Applying the delay calculation of H1 componentwise gives (28) and (27), with the diagonal entries the respective scalar cyclic spectra. Independence kills the mixed cumulants. The swap and adjoint symmetries used in I1 hold as well: take the limit of the phase-averaged window cumulants in (41), with sums replaced by integrals in continuous time as justified below. For each finite window they follow by permuting factors and conjugating. Thus sufficiency, the constructive test and the local conditioning proofs apply directly. The linear criterion uses the same algebra, including the extra positive definite self blocks when supplied. The issue for necessity is realizability, treated next.

#### Interpolating a physically admissible countermodel

For each measured frequency $f$ let $z_f=e^{-ifh}$, with $h=1$ in discrete time or a small positive delay in continuous time such that all $z_f$ are distinct. Taking $h$ times the maximum absolute frequency difference less than $2\pi$ suffices in continuous time. Define the polynomials
$$
b_f(z)=\prod_{g\ne f}\frac{z-z_g}{z_f-z_g}.
$$
Then $b_f(z_g)$ is one for $g=f$ and zero otherwise. A polynomial in $z$ represents a sum of delays by nonnegative integer multiples of $h$ with complex tap weights. These are exact interpolation statements with no claim of good coefficient conditioning.

Any desired invertible steering matrices at these nodes can first be made determinant one by scaling their first columns by the reciprocal determinant and undoing that scaling in the first source's node coefficients. This means multiplication by the compensating scalar in each positive slot and its conjugate in each negative slot; projectors do not change. Every determinant-one two-by-two matrix is a product of shears $I+cE_{12}$ and $I+cE_{21}$. Indeed if the first pivot is zero, add the second row to the first. Clear the lower left by a row addition, then clear the upper right. For $a\ne0$ the product
$$
J(a)=(I+aE_{12})(I-a^{-1}E_{21})(I+aE_{12})
=\begin{pmatrix}0&a\\-a^{-1}&0\end{pmatrix}
$$
gives $\operatorname{diag}(a,1/a)=J(a)J(-1)$. Inverses of shears negate their coefficients. For each node replace $c$ in its factors by $c\,b_f(z)$ and multiply all nodes' factors in a fixed order. At any node only that node's product remains. Everywhere the determinant is one, with polynomial inverse by reversing and inverting the shears. Thus the constructed filter and its inverse are causal finite-delay filters. Both are smooth and bounded in frequency, with a positive uniform least singular bound by the bounded inverse.

Next, for each scalar source independently take iid vectors $V_k$ indexed by the periods $k\in\mathbb Z$, with one coordinate per measured frequency. Introduce causal pulses $p_f$ of finite duration and transforms satisfying $P_f(g)=1_{\{f=g\}}$. In discrete time use the taps of $b_f$. In continuous time take a smooth nonnegative bump of integral one supported inside a sufficiently short interval $(0,\epsilon)$; for example normalize the bump in I7. Its transform $B(g)$ is nonzero at every measured node since $|B(g)-1|\le |g|\epsilon$. Filter it with $b_f$ and divide by $B(f)$. Form
$$
S(t)=\sum_{k\in\mathbb Z}\sum_f p_f(t-kT)V_{k,f}.
$$
For centered vectors of finite fourth moments these processes are well defined (uniformly finitely many terms at a time), measurable, have the required periodic moments and have finite dependence range. Their cyclic cumulants have bounded lag support. At each selected tuple their scalar cyclic spectrum is **exactly**
$$
S_p(f_1,\ldots,f_p)=\frac1T
\,{\mathrm{cum}}(V_{0,f_1},\ldots,V_{0,f_{p/2}},
\overline{V_{0,f_{p/2+1}}},\ldots,\overline{V_{0,f_p}}).
\tag{44}
$$
In fact only a single common period index survives in a cumulant by independence. Integrate or sum $t$ over one period. For each common $k$ substitute $u=t-kT$; $e^{-i\xi kT}=1$ and the intervals partition the line. The $p-1$ lag transforms then separate by the substitutions $u_j=u+\ell_j$, with $u_p=u$. The remaining phase on $u$ is $e^{-i\epsilon_p f_p u}$, so the $p$ pulse transforms isolate exactly the specified indices, conjugating the negative slots. The factor $1/T$ is the period average, not a variance power. This proves (44).

With unobserved powers take any alternative lines and recovered diagonal scalar coefficients from the necessity proof of I2, including disconnected exchanges. Handle the column normalization just described and multiply **both** the requested second and fourth arrays by $T$ before using the realizability lemma of I1 to choose the $V_k$ laws. Equation (44) now realizes all selected spectral entries. No contradictory request at an unlisted cycle is imposed. This proves necessity in that case with the promised regularity.

#### Why the power-constrained version also works

For a scalar source, complete the measured-node second-order array by its **actual** spectral entries within the same residue class modulo $2\pi/T$, and zeros between classes. This is a positive semidefinite matrix. Here is a proof avoiding any need for absolute summability of the covariance itself at *every phase*. In a window of length $b$ take the Fourier integrals normalized by $b^{-1/2}$ (sums for discrete time). Multiply the component at $f$ by $e^{-ifa}$ for a start $a$ uniform over one period. Average the uncentered outer products of these centered random integrals over this start. This is positive semidefinite, as is its restriction to each residue class. For a pair in one class the entry is precisely the first formula of (41), with an integral in continuous time: at fixed lag the allowed last-time interval has length $(b-|\ell|)_+$ and phase averaging gives $c^{f-g}(\ell)$. The interchange on finite windows follows from bounded second moments. Dominated convergence using the assumed cyclic lag integrability gives the desired entries as $b\to\infty$. Positive semidefiniteness passes to the limit by testing any vector. Take the direct sum of the resulting class blocks.

In the **connected failing** case the all-powers proof of I6 shows that every selected fourth array vanishes and a nontrivial rotation in true normalized coordinates preserves the required second-order diagonalizations. Form the full two-view positive semidefinite matrix from the actual completed source matrices and steering by blockwise congruence. Apply the alternative inverse steering at the vertices, including the determinant normalization, and retain the two principal submatrices for the two source labels. Their required entries are exactly the desired diagonal coefficients, as in I6. Use proper Gaussian $V_k$ with these matrices multiplied by $T$ as covariances; the fourth cumulants remain zero. The pulse construction proves necessity here too.

In the **disconnected** case take independent copies of the original pair of processes for distinct connected parts. For each new source label add the chosen scalar process from each part after filtering it by $\sum_{f\ \mathrm{in\ part}} b_f$; exchange the choices in just one part. The two new scalar processes are independent because all copies and the two original sources are independent. The filters isolate the correct spectra at measured nodes and preserve the stated lag assumptions by finite translation. Mixed-part entries stay zero: no nonzero selected block crosses parts, by the all-pair rule. At each node choose the original steering with the same exchange. Realize it by the determinant-one construction, multiplying the corresponding source interpolation values by the required compensating factors if necessary. This preserves the powers as well as the higher moments and completes both directions. $\square$

The necessity construction requires neither moment interpolation on a continuum of observed nodes nor a bound on the duration, norm or speed of the unknown filters. Imposing such a bound can remove alternatives, as I7 illustrates. It is not a classification of the laws of the entire processes.

#### Using measured projectors on an actual cropped stream

There is a second boundary to respect: a noncircular FIR or long-tail response does not exactly multiply the DFT of a cropped block. Here is a deterministic error bound for a discrete-time record and all its DFT bins. Assume $Y_t=Y^0_t+W_t$, $Y^0_t=\sum_l A_l S_{t-l}$ on the line and $Y^{(j)}_t=\sum_l A_l E_{jj}S_{t-l}$. Use a summable matrix filter and a bounded source trajectory, or assume convergence of the bounds below. On a length-$N$ crop put $\|x\|_N^2=N^{-1}\sum_{t=0}^{N-1}\|x_t\|^2$ and
$$
R_N=\sum_l\|A_l\|
\left(\frac1N\sum_{t=0}^{N-1}\|S_{t-l}-S_{(t-l)\bmod N}\|^2\right)^{1/2}.
$$
Suppose the true projectors $P_j(f)$ on this grid have norms at most $K$ and the estimates have uniform error $\le e$ in a common order. This premise can come from estimates at fewer frequencies and (39), not from applying the finite-window diagonal model without correction. Apply the estimated projectors binwise to the unitary DFT of $Y$, then invert. The resulting contribution estimate satisfies
$$
\|\widehat Y^{(j)}-Y^{(j)}\|_N
\le e\|Y^0\|_N+(K+e)\|W\|_N+(K+1)R_N.
\tag{45}
$$
Indeed the circular responses to the same crop differ from their actual counterparts by at most $R_N$ in both the sum and the separated term, by the triangle inequality. The exact projector on the circular total gives exactly that circular contribution. Insert and subtract these terms, use the DFT norm identity from I3, and bound the estimated-minus-true action on the **actual** total directly.

For $\sup_t\|S_t\|\le U$, $R_N\le 2U\sum_l\|A_l\|\sqrt{\min(1,|l|/N)}$, since at most $\min(N,|l|)$ indices differ for each tap. This bound holds also for $\|R_N\|_{L^2}$ with $U=\sup_t(E\|S_t\|^2)^{1/2}$ by the $L^2$ triangle inequality. It vanishes by summability and is $O(N^{-1/2})$ for fixed FIR. No independence between estimated projectors and the record is required for (45). With a given order and fixed successful charts, bounded-degree local interpolation and two FFTs preserve the near-linear arithmetic count. The last term is essential even with exact projectors: take $A_0=I,A_1=E_{12}$ with all other taps zero. Use a source that vanishes on the crop, with just the second component equal to one one tick before the crop. Its first observed tick is the first basis vector, entirely due to source two; the bin projectors for this triangular steering assign it entirely to source one. Both contribution errors and $R_N$ equal $N^{-1/2}$. A failure to establish the needed error, frequency coverage or ordering is grounds to abstain, not a license to treat the crop as periodic.

<!-- source: stages/M3_compatibility.md -->

### I9. Decide compatibility, uniqueness **and** ambiguity without a supplied factorization

The statement “if compatible” is significant. A small intertwining nullity alone does not tell whether any two emitters can generate the input. We now remove the need to promise compatibility for exact I1 lists, and construct explicit alternatives for every ambiguity decision. The input here does **not** include known powers. I6 remains the compatible-data theorem if all powers are prescribed.

Take a nonempty finite set of vertices and a specified list of off-diagonal CAF and full balanced fourth blocks as in I1. Test consistency of repeated entries, adjoints and slot symmetries, completing the indicated symmetry orbits. A conflict is model mismatch. Work with all their pair slices $L_{fg}$ as in (28). This chapter also decides simultaneous diagonalization of any list of two-by-two complex pair matrices as an algebraic problem; only on a properly assembled moment list does the realizability conclusion follow. For I8 use a list of allowed cycles, or first check that forbidden blocks are zero and remove them.

**Theorem I9.** There is a three-way test:

1. **Incompatible:** no admissible model realizes these population blocks.
2. **Ambiguous:** exhibit two distinct ordered projector families, not related by the single global exchange, both realizable with the same blocks.
3. **Identifiable:** exhibit the only projector family up to that exchange.

It needs $O(F+B)$ arithmetic operations and words after assembling $B$ pair blocks on $F$ vertices, using exact real arithmetic, comparisons and scalar square roots. With Gaussian-rational entries the decisions use rational arithmetic alone and the output can keep square roots unevaluated. The count is not a complexity guarantee in bits. This does not test whether measured floating values are exact population inputs.

#### The quadratic left after linear elimination

For a traceless matrix $T=\left(\begin{smallmatrix}p&b\\c&-p\end{smallmatrix}\right)$ put
$$
q(T)=-\det T=p^2+bc,\qquad T^2=q(T) I.
$$
For each connected component of the graph of nonzero pair blocks (including self constraints), solve (35) over the reals. A self edge counts against bipartiteness. On every nonzero edge,
$$
T_fL=L T_g^* \quad\Longrightarrow\quad
q(T_f)=\overline{q(T_g)} ,
\tag{46}
$$
by applying the equation twice. There is a simultaneous diagonalization **if and only if** there is a solution with $q(T_f)=1$ everywhere. Indeed from a diagonalization take $T_f=A_f\operatorname{diag}(1,-1)A_f^{-1}$. Conversely at $q=1$, $P_f^\pm=(I\pm T_f)/2$ are complementary idempotents of trace one, and choosing their two image lines as columns gives precisely the two distinct eigenvalues. In these bases $A_f^{-1}L A_g^{-*}$ commutes with $\operatorname{diag}(1,-1)$, so is diagonal. I1 then recovers all fourth blocks and gives actual independent source laws. The same sufficiency applies in I8 without powers: use the steering and pulse construction with the two scalar arrays scaled by $T$ there, the physical period.

Let $o$ be a root and $\mathcal K$ the kernel of (35) on one such connected part.

* If the graph is bipartite, $\mathcal K$ has a complex scalar action $z$ multiplying even levels by $z$ and odd levels by $\bar z$. This is an ordinary complex vector space on writing $T_f$ at even vertices and $T_f^*$ at odd ones. The criterion is that the complex quadratic $q(T_o)$ **not vanish identically** on it. Evaluate on basis elements and sums of two basis elements to recover all square and mixed coefficients. A nonzero value can be scaled to one by the inverse square root at the root, with the conjugate factor on odd levels.
* Otherwise $q(T_o)$ is real on $\mathcal K$ by the odd-cycle relation in (46). It must attain a **strictly positive** value. Test this real form by completing squares, then divide the entire tuple by the positive square root. For the test, a positive diagonal already gives a witness; if all diagonal coefficients vanish but a mixed coefficient is nonzero, a sum or difference gives one. For a negative diagonal write its contributions as a negative multiple of a complete square plus a form in the remaining variables. Positivity is then exactly positivity for that remaining form, setting the square to zero when lifting a witness. A zero form never suffices.

In either successful case the only freedom is overall sign **exactly when** the relevant dimension is one (complex in the first case, real in the second). Indeed in a one-dimensional space scaling to $q=1$ gives exactly the two signs. In higher dimension add a sufficiently small real multiple of an independent direction before normalizing; continuity preserves nonzero or positive value and linear independence excludes the old two signs. For a rational implementation no arbitrarily long search is needed. In the bipartite case a polynomial of degree at most two, nonzero at zero, cannot vanish at all of $1,2,3$. In the real case for $q(t)=a+b t+c t^2$, $a>0$, use $t=a/[2(a+|b|+|c|)]$. A connected empty-edge singleton is bipartite and free, as required. Distinct connected parts admit independent signs. This gives a second proof of the unpowered population criterion (36) **once compatibility is established**.

For example let three off-diagonal blocks be
$$
L_{01}=L_{02}=I,\qquad
L_{12}=\begin{pmatrix}1&i\\ i&-1\end{pmatrix}.
\tag{47}
$$
The first two give $T_1=T_2=T_0^*$. The last implies separately $T_0^* Z=Z T_0$ and $T_0^* X=X T_0$ for $Z=\operatorname{diag}(1,-1)$ and the swap $X$: take the adjoint equation and use both its sum and its difference with the original. The first identity gives real $p$ and $c=-\bar b$, the second purely imaginary $p$ and real $b,c$. Thus $T_0$ is real skew with $q(T_0)=-b^2$. This is connected with **nullity one**, but incompatible. A different obstruction, a nonzero kernel with identically zero quadratic, arises on a four-cycle with three identity edges and a single nondiagonal Jordan block with diagonal one. The identities give $T_0$ or $T_0^*$ on alternating vertices; commuting with the Jordan block at the even end forces $p=c=0$. Neither case certifies two sources.

#### A linear-work solver even when every contact has rank one

The preceding global kernel test alone would allow a dense solve. Here is a sparse implementation. For this algorithm only, build components using **individual invertible blocks** across vertices; sums or span tests are not necessary. Call these pieces. Ignore zero blocks. In each piece choose an invertible-edge tree. Propagate the six real coordinates of a traceless root matrix by
$$
T_f=L_{fp}T_p^* L_{fp}^{-1}
$$
from parent to child, using an adjoint if the supplied orientation is reversed. These are invertible real-linear maps of the root coordinates. Cycles, repeats, self edges and all other **internal** blocks yield linear equations on at most six real unknowns. With no external edge, this is a whole connected part: run the quadratic test above. The real basis can be used even for the bipartite quadratic test, taking dimension two over the reals as the uniqueness case. To obtain an independent direction in that case of nonuniqueness, exclude the real span of the first direction and its parity-dependent multiplication by $i$.

Every external contact has rank one, say $L_{fg}=a b^*$ with both vectors nonzero. Its equation is equivalent to
$$
T_f a=z a,\qquad T_g b=\bar{z}\,b . \tag{48}
$$
for a common $z$: equality of the two outer products forces the lines, including the case both products vanish. One can use any nonzero column of $L$ and any of $L^*$ for these two line tests since scalar rescaling is immaterial. Impose **just preservation** of each incident line in its piece by a zero two-by-two determinant. Choose one incident line of that piece as anchor and require eigenvalue $+1$ on it. This affine condition loses only a common sign: every normalized compatible solution has sign $+1$ or $-1$ there. Conversely every solution of the anchored linear equations automatically has $q=1$ at the anchor and hence throughout the piece by the tree. No quadratic test is needed there.

If the affine system is inconsistent, report mismatch. Otherwise each other incident line has a **fixed** sign over the whole anchored affine family. Its eigenvalue depends real-linearly on the matrix (read any nonzero component of the line) and belongs to $\{1,-1\}$ by $q=1$; on any segment it must be constant. This remains true even if both lines are not determined. Now give each piece one sign variable $s_j\in\{1,-1\}$. If a contact has recorded signs $a_e,b_e$, require $s_j a_e=s_k b_e$. Propagate from an arbitrary first sign in each connected part and check all cycles and parallel constraints. A contradiction rules out **all** solutions, not just the current representatives. Otherwise every chosen anchored family with these sign choices solves (48), so the entire list is realized. Any positive-dimensional anchored solution set gives a second solution by adding one nonzero homogeneous direction, without spoiling any contacts. It cannot be the global negative because the anchored eigenvalue was fixed. If all these dimensions are zero, only the common sign per connected part remains. Together with the isolated-piece quadratic tests, this proves the three-way decision and constructs the witnesses.

Each block requires bounded work to propagate its matrix coefficients, extract a line, or add real equations to a system with at most six unknowns. Keep an echelon basis of at most six pivot rows and check every unused equation for consistency. Each graph traversal uses adjacency lists and visits each incidence a bounded number of times. Outputting both families still costs $O(F+B)$. For a Gaussian-rational quadratic $q\ne0$ at an unanchored root, store the numerator tuple and a *single* choice of $\sqrt q$ with the prescribed conjugations, not unrelated square roots at different vertices. Real and imaginary parts of a complex square root are obtainable by solving $x^2-y^2=\operatorname{Re}q,\ 2xy=\operatorname{Im}q,\ x^2+y^2=|q|$, with the usual sign choice on the negative real axis. All line, pivot, sign and positivity decisions precede square roots. Phase lifts, hard graph changes and branch choices are not differentiable operations across rank strata. For noisy data use the local charts and error bounds in I3–I6, not an equality test on a floating array. $\square$

<!-- source: stages/M3_design.md -->

### I10. Which negative answers survive a positive error radius?

We distinguish three logically different negatives: no such population, nonuniqueness *within* the two-source model, and a measured list too inaccurate to decide. Exact nonuniqueness is not in general stable under arbitrarily small compatible perturbations even when identification at a nearby compatible population can be certified.

#### A sharp design test for ambiguity

Use **unpowered** I1 or unpowered I8, allowing unrestricted steering and free scalar second and fourth entries with their stated symmetries at the selected tuples. Only allowed cycles are retained. By *design* we mean the list of supplied CAF and full fourth slots, **including measured zeros**, not a list of entries required to be nonzero. Different permutation or adjoint presentations of the same block are not separate measurements. Take the possible-contact graph on all vertices: join the endpoints of every supplied off-diagonal CAF, and connect every positive slot to every negative slot of every supplied fourth tuple, keeping only distinct-vertex contacts for connectivity. The CAF-only graph is simple and undirected.

**Theorem I10.** A design can identify a compatible population if and only if

1. the possible-contact graph is connected, and
2. there is a supplied fourth tuple **or** the CAF-only graph contains a cycle.

If either fails, **every compatible population** is ambiguous, for every error radius. This is a structural negative; compatibility is a separate question. If both hold, then in the free scalar coefficient coordinates at **any fixed invertible steering**, identifiable populations are open and dense and the exceptional set has Lebesgue measure zero. In particular any data ball containing a compatible list **strictly inside it** contains an identifiable population. In such a ball a robust declaration of non-identifiability is impossible, even if the exact center is ambiguous. This statement does not rule out mismatch or a ball touching the compatible set only at its boundary.

**Proof.** Disconnection permits an independent exchange. With just CAF and no cycle, a connected possible graph is a tree on $F$ vertices. A nonzero invertible edge in (35) imposes at most six real constraints by the tree propagation. A rank-one pair imposes at most six by (48): one complex line condition on each end and one complex eigenvalue equation. A zero edge imposes none. Adjoints are redundant. Thus $6F$ real variables leave at least six dimensions, ruling out identification by I6. This includes the single-vertex empty design.

Suppose both tests pass. Take both scalar coefficients nonzero on every supplied block. All possible contacts are nonzero by invertibility and all-pair slicing. In particular any fourth block with two nonzero coefficients yields a passing pair as proved after I2, and the involved vertices are joined by strong links (a repeated vertex needs no connection to itself). With all CAF edges also invertible, the full strong graph is connected. I2 proves identification in the fourth-tuple case; real coefficients required by a self-adjoint symmetry may be chosen nonzero. For CAF alone choose a spanning tree with both diagonals one on the tree, and at a nontree edge choose the two diagonals $1,i$ in one orientation. Work in true source bases, where the tree normalizers are identities. Opposite colors give a nonscalar similarity; equal colors give a congruence independent of its adjoint, even after the two-by-two adjugate. This proves identification at a point. Both assignments are realizable by I1 or by (44).

For fixed steering, entries of the real system (35) are real polynomials in the independent real and imaginary scalar coefficients. At the constructed point some $(6F-2)$-rowed square minor is nonzero, by (36). Also choose actual nonzero blocks on a spanning tree there. Multiply the determinant by their squared Frobenius norms. This polynomial is nonzero at that point and its nonvanishing suffices for identification. A nonzero real polynomial has a null set of Lebesgue measure zero: write it in the last variable, discard the zero set of a nonzero coefficient by induction, then each remaining section has only finitely many zeros; integrate on bounded boxes. This also proves density. Openness at *every* identifiable point follows by the same argument using its own tree and nonzero minor. The coefficient-to-data map for fixed steering is continuous. From any strictly feasible compatible list, perturb its scalar coefficients arbitrarily little within the permitted symmetries to obtain identifiable lists. The realizability lemma needs the unobserved powers here; a codebook, fixed zero constraint, power budget or restricted law can change this conclusion. $\square$

#### A measured incompatibility certificate beyond singular values

On the real traceless coordinates in (35), let $G$ be the Frobenius metric matrix and $A$ the real matrix of $\mathcal A_{\widehat L}$ with ordinary real and imaginary output entries. Define real quadratic-form matrices $Q_f$ by $u^\top Q_f u=\operatorname{Re}q(T_f)$, using the coordinates of $u$ for the tuple $T$. For measured pair error at most $\delta$ in the stacked Frobenius norm, a sufficient condition for **no compatible population in the closed ball** is that real weights $w_f$ satisfy
$$
\sum_f w_f\ge0,\qquad
A^\top A-4\delta^2 G-\sum_f w_f Q_f\ \succ 0 .
\tag{49}
$$
Indeed any compatible population has a nonzero exact involution tuple $u$ by (46), so all $u^\top Q_f u=1$ and $\|Au\|\le2\delta\sqrt{u^\top G u}$ by the I6 perturbation bound. This contradicts strict positivity. The test is sufficient only. It remains valid as an obstruction when additional constraints are imposed on a two-view model.

For (47), a positive weight on the root alone, sufficiently small, works at $\delta=0$, hence for some positive $\delta$. To see this without any compactness at infinity, decompose a vector into its component $v$ in $\ker A$ and a perpendicular component $z$. In these fixed finite coordinates $\|Az\|^2\ge a\|z\|^2$ for some $a>0$ by compactness of the unit sphere in the complement. On the kernel $-v^\top Q_o v\ge c\|v\|^2$ for some $c>0$ by the skew description. The absolute cross and remaining terms in $u^\top Q_o u$ are bounded by $(c/2)\|v\|^2+C\|z\|^2$ by the elementary product inequality. Choose $0<w_o<a/(2(C+1))$ and then $\delta$ sufficiently small, proving positivity. The smallest singular value of $A$ alone is zero. A check with rational weights $(1,0,0)$ and radius $1/6$ is in `check_decision.py`. As in I6e, a rigorous measured conclusion still requires the stated input-error budget, including all materialization errors.

These tests concern the **information in the selected observations**, not the existence of distinguishable complete laws if more observables were available. With a single arbitrary mixture the law-level obstruction in I1 remains. With two views and exact moments, I9 constructs the witnesses; with error bars, I6, I10 and (49) have different hypotheses and outputs. Failure of an empirical gate alone is never promoted to an exact ambiguity witness.

<!-- source: stages/M3_one_port.md -->

### H6. The actual one-port, two-real-source IQ manifold

The augmented image pair can sometimes supply **two views from one physical port**. Treating its steering as an arbitrary invertible matrix throws away constraints tying different frequencies to the same front end. We now determine those constraints and solve the resulting smaller model. This is not a method for separating two arbitrary complex streams from one mixture.

**Physical model.** At the input to H1 take
$$
x(t)=c_1 S_1(t)+c_2 S_2(t)
$$
with independent centered **real** processes, unknown complex constants linearly independent over the reals, and constant imbalance $|\alpha|>|\beta|$ **before** the same unknown complex scalar filter on the superposition. The filter response is nonzero at the measured nodes and their mirrors. Noise and selected moments are as in unpowered I1 or I8. Use one representative from each of finitely many distinct non-self-mirror pairs, retaining the two sensor slots $(Y_f,\overline{Y_{-f}})$ there, never adding the conjugate copy as independent data. In discrete time these exclusions are modulo $2\pi$. In the finite-frame version use real periodic source words and circular filtering. In the infinite-process version use the periodicity, lag and allowed-cycle conditions of I8. No other frequency values, powers, equalizer, prescribed phase dictionary, or speed limit on $H$ are supplied.

Write $d_j=\alpha c_j+\beta\bar c_j$. The steering columns at $f$ are exactly
$$
\binom{H(f)d_j}{\overline{H(-f)}\,\bar d_j},\qquad j=1,2.
$$
This follows by taking the positive and conjugated negative frequency slots of the real processes. For continuous spectra it is the same time-domain mixing followed by H1's lag calculation. The map $c\mapsto d$ is invertible real-linear with inverse $(\bar\alpha d-\beta\bar d)/(|\alpha|^2-|\beta|^2)$. Thus $d_1,d_2$ remain independent over the reals. In particular this argument covers any **fixed nonzero** admissible image coefficient and does not turn off imbalance to construct an alternative.

**Theorem H6.** In this model an unpowered symmetry-consistent list is attainable with a proposed ordered pair of complementary contribution projectors if and only if $T_f=P_f^+-P_f^-$ obeys (35) with zero right-hand side, $q(T_f)=1$ and
$$
(T_f)_{11}=i t\quad \text{for one common real } t \text{ at all vertices}.
\tag{50}
$$
Equivalently the entire additional restriction on trace-free involutions is a set of **real linear equations**. The exchange sends $t$ to $-t$.

**Proof.** Every physical column has a finite nonzero slope $z_{fj}$, the second entry divided by the first. The ordered ratio $z_{f1}/z_{f2}$ is independent of $f$, has unit modulus and is not one by real independence. Conversely these conditions are sufficient for the lines. Choose nonzero $d_j$ with phases giving
$(\bar d_1/d_1)/(\bar d_2/d_2)=z_{f1}/z_{f2}$;
this is possible by halving an angle on the circle and the two directions are not collinear. Set $H(f)=1$ and $\overline{H(-f)}=z_{f1}d_1/\bar d_1$. The required amplitudes and phases at the finitely many distinct signed nodes can be assigned by the interpolation polynomials of I8 (or by the finite inverse DFT). A finite sum of delays suffices, with smooth frequency response. We require nonvanishing here only at the specified nodes.

In a basis of the two lines the involution has eigenvalues $+1,-1$ in order. In sensor coordinates write it as
$$
T_f=\begin{pmatrix}p_f&b_f\\c_f'&-p_f\end{pmatrix},
\qquad q(T_f)=p_f^2+b_f c_f'=1 .
$$
The first rows of the two eigenvector relations give $p_f=(z_{f2}+z_{f1})/(z_{f2}-z_{f1})$. This is purely imaginary and common exactly under the stated ratio condition. In the converse direction $p_f=it$ implies $b_f c_f'=1+t^2>0$, so neither off-diagonal entry vanishes and the slopes are $(1-it)/b_f,(-1-it)/b_f$. This proves the equivalence of the line restrictions. Quantities $b_f,c_f'$ are matrix entries, not the transmitter constants.

It remains to verify realizability with the real signals, not just a complex diagonalization. In the physical bases just constructed (35) diagonalizes all specified blocks by I9; all column scalings are absorbed into the scalar coefficients. At the representative frequencies choose independent complex source vectors by I1. For finite periodic words fill in only the required conjugate mirrors and put unused frequencies to zero. The inverse DFT is real, and the selected entries are unchanged. For I8 use (44) with the period factor. Make each interpolation pulse $p_f$ equal in transform to one at $f$, zero at all other representative nodes **and at every negative mirror**, using the union of nodes for the interpolation. Replace the pulse innovation term $p_f(t-kT)V_{k,f}$ by
$$
p_f(t-kT)V_{k,f}+\overline{p_f(t-kT)V_{k,f}} .
$$
The additional pulse has transform zero at each representative because the original pulse vanishes at the opposite nodes. Thus the real signals yield exactly the old selected entries in (44), including all conjugated slots, and have the same bounded-duration and moment properties. Causality and the finite lag support of the construction are preserved. This proves both necessity and sufficiency. $\square$

For a filter **before** the IQ image map, a known noncommuting image map could first be undone on the augmented outputs. With both unknown in that order, condition (50) need not hold. A time-varying mixing direction, differential transmitter filters on the real streams that do not preserve the real-line steering law, or a restriction on the admissible scalar filter can also change the inverse problem. What follows is for the displayed physical order and the stated selected-list experiment.

<!-- source: stages/M3_physical_test.md -->

### I11. Sharp identifiability of the constrained one-port model

In the H6 experiment the overall sign of the projectors still matters, but the hardware can now order lines **between disconnected parts**. A CAF tree can sometimes suffice. The unpowered unrestricted design test of I10 is no longer a necessary condition.

**Theorem I11.** Use exact selected blocks as in H6, with all of I9's assembly and symmetry checks. There is an explicit necessary and sufficient test with three outcomes as in I9. Form the following set of allowed values of $s=t^2$ (local notation unrelated to M1). It is an interval in $[0,\infty)$, allowing empty, singleton and unbounded intervals. The test counts solutions at a fixed $t$, distinguishing one, two, more than two and infinitely many. It needs $O(F+B)$ arithmetic and storage in the exact model of I9. Only real rational and Gaussian-rational decisions and scalar radicals are needed for Gaussian-rational data.

#### The decision rule

On each connected part of the **nonzero** graph take the real linear space of pairs $((T_f),t)$ given by (35), trace zero and (50). Project onto $t$. If the projection is zero allow only $t=0$ in that part; otherwise there is a particular direction with $t=1$ and all linear solutions at $t$ are that direction times $t$ plus the zero-$t$ space. It remains to impose
$$
q(T_o)=1
\tag{51}
$$
at a single root $o$ per part; (46) supplies all other normalizations. The following two elementary reductions give both the feasible interval and the solutions at a chosen $t$.

**Part with an odd cycle.** Here $q$ at the root is real. In real coordinates $y$ on the zero-$t$ space, write
$$
q(T_o)= y^\top H y+2 t \ell^\top y+c t^2
$$
with real symmetric $H$. If $t$ is restricted to zero, use $\ell=0,c=0$. Diagonalize $H$ by a real invertible change of variables: choose any nonzero diagonal as pivot and complete its square, or if all diagonals vanish but an off-diagonal is nonzero use the sum of those coordinate vectors for a nonzero pivot. Shift the nonzero-pivot variables by multiples of $t$ to complete the squares with their linear terms. An invertible change on the nullspace leaves at most one surviving linear coordinate there. The equation becomes
$$
\sum_{j=1}^r h_j u_j^2+2 t a\,u_{r+1}=1-c' s,
\qquad h_j\ne0.
\tag{52}
$$
The linear term is absent if there is no such coordinate or $a=0$. The total number of $u$ coordinates is the dimension of the zero-$t$ space, including any unused coordinates.

* For $ta\ne0$ every right-hand side is possible. Choose all other coordinates freely and solve for $u_{r+1}$. There is one solution if this is the only coordinate and infinitely many otherwise.
* If $ta=0$, the range of the square sum is $\{0\}$ at rank zero, a closed half-line for one sign of coefficients, and all real numbers with both signs. Intersect $1-c's$ with that range. These assertions follow by taking a single nonzero coordinate of the appropriate sign. Every unused coordinate is free. With no free coordinates, rank zero gives one solution when feasible. A definite form at right-hand side zero gives one; at a nonzero feasible value it gives two in rank one and infinitely many in higher rank (divide the value between two squares). An indefinite form gives infinitely many, since increasing a positive and a negative contribution by opposite amounts keeps the sum fixed.

This is an interval test: if $a\ne0$ every positive $s$ is allowed and zero is tested separately, unless $t$ was forced to zero. Otherwise there is just a linear equality or inequality in $s$ or no restriction. All coordinates are recovered by undoing the changes. These instructions include the cases $r=0$ and zero linear space.

**Bipartite part.** Write $T_f$ on even vertices and $T_f^*$ on odd vertices. Conditions (35) are complex-linear in these variables by orienting even-to-odd. The first diagonal entries are $it$ on even and $-it$ on odd vertices. Temporarily solve with a complex scalar $t$ and then restrict it to be real; at any permitted real $t$ these substitutions are reversible. At the even root the projected pair of off-diagonal entries has the form
$$
(b,c)=(\beta t,\gamma t)+U,\qquad U\subset\mathbb C^2\text{ a complex linear subspace},
\qquad bc=1+s .
\tag{53}
$$
Here the sum with $U$ denotes an affine space. If $t$ is forced to zero take $\beta=\gamma=0$. Retain also the dimension of the kernel of this projection on the zero-$t$ space: any positive such dimension gives infinitely many lifts for every feasible pair. With zero kernel each pair lifts uniquely by the linear equations.

* Dimension two for $U$ allows every permitted $s$ and infinitely many pairs, by arbitrary nonzero $b$.
* Dimension zero requires $(\beta\gamma-1)s=1$. This is possible only at one strictly positive $s$ with $\beta\gamma-1$ real positive.
* In dimension one take a generator $(v,w)$ of $U$ and write $(b,c)=(\beta t+v z,\gamma t+w z)$. Solve
$$
v w z^2+(\beta w+\gamma v)t z+(\beta\gamma-1)s-1=0
\tag{54}
$$
over the complex numbers. If $vw\ne0$, every permitted $s$ works; there is one pair at a zero discriminant and two otherwise. This follows by completing the square. If $vw=0$, one of the two factors in (53) is constant in $z$ and proportional to $t$. It must be nonzero, which either excludes the whole part or requires $s>0$. When nonzero it determines the other factor uniquely.

These are again interval or singleton tests. A discriminant is an affine function of $s$, even though its coefficients can be complex. Free lifts, if any, are obtained by the homogeneous solution basis. The bipartite reduction also covers isolated vertices.

**Global count.** Intersect all intervals, since a single $t$ must serve the entire receiver. Negating each tuple within a part gives a bijection between its fibers at $t$ and $-t$. An empty intersection means mismatch. More than one allowed $s$ gives inequivalent projectors by (50). At a singleton $s_0>0$ take $t=\sqrt{s_0}$; identifiability holds exactly when **every part has one solution** there. A global exchange would take that choice to negative $t$, not to another solution at the same $t$. At the singleton zero, identification holds exactly for **one connected part with exactly two solutions**. Indeed each part then admits at least the two signs and the sign action is free. All failures with nonempty intersection give two witnesses by the displayed parameterizations, using two different magnitudes, two choices in a multiply-valued fiber, or one partial sign exchange. In the zero singleton case with more than two choices in a single part, choose two from distinct sign pairs (a free real coordinate or a varying division of squares provides more than two). H6 realizes every such choice. This proves the iff independently of the computational bound.

#### Linear work implementation

A dense kernel computation is optional, not necessary. Propagate six real coordinates along each individual-invertible-edge tree of I9. A piece with no external contacts is already a whole connected part. All internal equations and the common diagonal requirement are linear on these six coordinates and one scalar, so all the above reductions have bounded dimension per such part. In the bipartite case the tree expressions are complex-linear in the three root entries after the parity substitution. More precisely at an odd child of an even parent the parent-to-child map for the new variable is similarity by the inverse adjoint of the edge; at an even child of an odd parent it is similarity by the edge. Thus the three-complex-coordinate calculation with a parameter has the same work bound.

For any connected part with external rank-one contacts between pieces first run the anchored affine and sign tests of I9 on that part, ignoring (50). On success fix the propagated piece signs up to the one remaining sign of the whole connected part. For that orientation add (50) to the signed affine equations of each piece. Every such system still has at most seven real unknowns. Its projection onto $t$ is empty, a single **signed** scalar, or the entire real line. Moreover at any fixed $t$ an anchored piece has at most one solution. An anchored line would have to be an eigenline with its chosen sign. If it lies on an axis then the first or second diagonal entry equals $\pm1$, impossible. Otherwise its slope $z$ fixes $b_f=(\pm1-it)/z$ and $c_f'=z(\pm1+it)$ at that vertex; the inverse tree fixes the piece. Hence intersect these affine projections at one orientation and include the overall negative orientation by reflection. This yields either the empty set, a singleton magnitude, or the full nonnegative half-line for $s$. At each $t$ there is one or two feasible orientations, never synonyms since they give different signs on the anchor. For example if the oriented projection is the whole line, there are two at each fixed $t$ and they differ by the global sign **only when $t=0$**. This count agrees with the global fiber rule and avoids a dense solve entirely.

All intersections need only a maximum lower and minimum upper endpoint with open/closed flags, or consistency of signed affine projections. For rational data the scalar coefficients, pivots and interval endpoints are rational. A nontrivial interval supplies two rational interior samples by division or integer offsets. At rational $s$ all count tests are rational, and recovery uses arithmetic and square roots, including complex ones as in I9. Only two global solutions need be constructed, so the work bound follows from the same traversal and incremental elimination as I9. $\square$

**Equivalent affine propagation used by the reference program.** If a whole connected part has even one rank-one block, pick its first endpoint, require eigenvalue $+1$ there and start with the unique matrix just given as an affine function of signed $t$. Propagate to unassigned neighbors. Across an invertible edge use the tree formula. Across a rank-one block require preservation of the indicated column line at the assigned endpoint. The determinant condition is a complex affine equation in real $t$, allowing either no value, one signed value, or all values. On the remaining set the eigenvalue is constant by (46) and continuity, since the assigned matrices square to identity throughout the real line. Propagate that sign and the corresponding column of the adjoint to recover the unique affine matrix at the new endpoint. A line on an axis is impossible. Finally check **every** original block and every first diagonal for the propagated affine expressions, retaining the intersection of the signed affine constraints before reflection. All generated matrices are involutions for all real $t$ by construction; no untested normalization is hidden. Conversely any solution with the first chosen sign must follow every propagation, by the uniqueness of the affine matrix at a given sign and parameter. This justifies the alternative in `oneport.py`. The mathematical counting rule describes entire fibers. The program reports a three-way decision, the feasible parameter range and up to two witnesses, identifying the global sign at zero; it does not expose a general fiber-counting interface. For parts with only invertible edges the root determines all variables, so the extra projection kernel at fixed $t$ in (53) is zero.

#### A decisive difference from arbitrary two-view steering

On three nodes take just two off-diagonal CAF blocks
$$
L_{01}=\begin{pmatrix}1&0\\-2i&1\end{pmatrix},
\qquad
L_{02}=\begin{pmatrix}1&i\\0&1\end{pmatrix}.
\tag{55}
$$
Write $T_0$ with entries $(it,b;c,-it)$ in row order. At a child $j$, $T_j^*=L_{0j}^{-1}T_0 L_{0j}$ must have first diagonal entry $-it$. The two first diagonals are $it-2ib$ and $it-ic$. Hence $b=t,c=2t$, and (51) becomes $t^2=1$. Both signs propagate and (50) holds. The lines are thus unique up to one exchange despite a CAF tree, impossible in the larger model by I10. Two disjoint copies of (55) remain globally ordered by their common nonzero $t$. Replacing the common hardware by separately adjustable column directions would invalidate this comparison.

In contrast, two individually determined isolated vertices with $t=0$ on both permit independent exchanges. One can realize them by a self fourth block on each with both source coefficients nonzero, using the lines $(1,1)^\top,(1,-1)^\top$. The ambiguity is not determined by cochannel intersection size or by a count of the sensors alone.

<!-- source: stages/M3_physical_stability.md -->

### I12. Quantitative one-port stability and a sharp failure of differentiability

The geometry of I11 can turn a unique physical solution into a **double root**. A differentiable inverse at *every* identifiable population in this narrower model is impossible. Here are explicit stability bounds, regular cases and a realizable counterexample.

#### Stability for any bounded candidate

Let $L$ be an identifiable H6 list and $\|\widehat L-L\|\le\delta$ in stacked Frobenius norm. Take any trace-free candidate $\widehat T$ satisfying (50) at a common real parameter and $q(\widehat T_f)=1$, with $\|\widehat T\|\le M$ and $\|\mathcal A_{\widehat L}(\widehat T)\|\le r$. In particular an exact fit to a perturbed compatible list has $r=0$. Constants here are at the true population, not a data-only test. Projectors receive half the involution error after one common choice of order.

**Theorem I12.** At fixed $L,M$ the candidate is within $O_{L,M}(\sqrt{r+2M\delta})$ of the unique tuple up to global sign, for small residual and error. The bound improves to $O_{L,M}(r+2M\delta)$ at the regular points specified below. Here is an explicit recipe.

Restrict the real map $\mathcal A_L$ to trace-free tuples satisfying (50), with the common scalar read from the first matrix, not counted separately in the norm. Write $K$ for its kernel and $\sigma$ for its smallest **positive** singular value. Project $\widehat T$ orthogonally to $V\in K$. Put
$$
e=(r+2M\delta)/\sigma,\qquad a=(2M+e)e .
$$
If the restricted map is zero take $e=0$. By I6's perturbation bound and the singular basis, $\|\widehat T-V\|\le e$. At every root $o$, $|q(V_o)-1|\le a$, since $q(T)=\operatorname{tr}(T^2)/2$ and normalized trace of a matrix product is bounded by the product of Frobenius norms.

Let $s_0$ be the singleton magnitude squared in I11. If $s_0=0$, the linear projection of $K$ onto $t$ must be zero: otherwise every part admits all $t$ linearly and by (52)–(54) each part feasible at zero admits all sufficiently small positive $s$. Finiteness contradicts uniqueness. Thus $V$ already has parameter zero.

If $s_0>0$, orient $V,\widehat T$ together so that $t_V\ge0$. Use the **whole connected part** reductions (52)–(54), not the optional sparse shortcuts. All parts admit all $t$ linearly. Their interval intersection is $\{s_0\}$, so a closed positive lower bound and a finite upper bound at $s_0$ must be active (an equality counts as both). Each is of the form $c s\ge1$ or $c s\le1$ with $c=1/s_0$:

* In (52) a positive lower bound needs a nonpositive square sum and no surviving linear term in a null direction. An upper bound needs a nonnegative sum and no such term. A zero sum gives equality.
* In (53)–(54) only a dimension-zero projection can impose a positive endpoint. Then $c=\beta\gamma-1$ is real positive.

The other interval types cannot impose these endpoints. At $V$ the same two inequalities hold with additive error at most $a$ since only the root quadratics were normalized approximately. Hence
$$
|t_V^2-s_0|\le s_0 a,\qquad |t_V-\sqrt{s_0}|\le\sqrt{s_0}a .
$$
Choose any $D\in K$ with parameter one and add $(\sqrt{s_0}-t_V)D$ to $V$ to obtain $U\in K$ at the exact parameter. For the zero case just set $U=V$. Thus
$$
\|\widehat T-U\|\le E,\quad |q(U_o)-1|\le A,\qquad
E=e+\sqrt{s_0}a\|D\|,\quad A=(2M+E)E ,
\tag{56}
$$
omitting the term with $D$ at zero.

Use each part's coordinates from I11 at fixed $\sqrt{s_0}$. Let $B_j$ denote the operator norm of the lifting map on coordinate **differences** back to the tuple on part $j$, after the indicated linear changes, using Euclidean norms on the real or complex variables. Affine shifts cancel. For each part set $d_j$ as follows.

* At $s_0=0$ there is only one connected part. In the real case (52) must have just one variable and $h_1>0$; in the bipartite case (54) must have $vw\ne0$ and no extra lift kernel. In either case the equation is $\lambda z^2=1$. Take $d_j=A/\sqrt{|\lambda|}$ after choosing the closer sign: the larger distance to the opposite roots is at least $1/\sqrt{|\lambda|}$ by their separation.
* At $s_0>0$ every part has a **single** solution at this parameter. With no free coordinates set $d_j=0$. The only other unique real possibilities of (52) are a single linear equation $\lambda z=\nu$ with $\lambda\ne0$, or a definite square sum with zero right-hand side and no unused variables. In the linear case take $d_j=A/|\lambda|$. For the definite case take $d_j=\sqrt{A/\min |h_i|}$.
* The remaining unique bipartite possibilities of (54) have no extra lift kernel. For a linear equation take the same linear bound. For a double root $z_0$ take $d_j=\sqrt{A/|vw|}$ since the polynomial equals $vw(z-z_0)^2$.

All these estimates follow by applying the scalar inequalities with residual at most $A$ to $U$. Thus for a true normalized tuple $T$,
$$
\boxed{\displaystyle
\min_{\pm}\|\widehat T\mp T\|\le
E+\left(\sum_j B_j^2 d_j^2\right)^{1/2}.}
\tag{57}
$$
For no free coordinates the corresponding term is zero. In the zero case choose order at the single part; in the positive case the parameter fixes the common choice. For $e\le1$ one has $E\le C e$ with $C=1+(2M+1)\sqrt{s_0}\|D\|$ and $A\le (2M+C)C e$, with the same omission at zero. This proves both orders with explicit constants when the regular cases are defined by the absence of square-root steps. As in (37), multiply the projector error by the signal norm for its contribution to separation error and add the projected sensor-noise term. $\square$

#### A physical double root and the optimal Hölder power

Take three vertices and fix the global order by requiring $t>0$ when possible. At vertex 2 give a self fourth tensor with both coefficients nonzero and columns in the lines of
$$
T_2=\begin{pmatrix}i&1\\2&-i\end{pmatrix}.
$$
For instance use both coefficients one and the two columns $(1,\pm1-i)^\top$ in (27). By I2 this fixes $T_2$ up to exchange, hence $t=1$ in the chosen order. On the two other vertices give just
$$
L_{01}=\begin{pmatrix}1&h\\h&1\end{pmatrix},\qquad
h=\frac1{\sqrt2\cosh x},\qquad x\ge0.
$$
Also supply $L_{02}$ as specified below, zero at $x=0$. With $b$ the upper off-diagonal of $T_0$, the lower is $2/b$. From the first diagonal of $T_1^*=L_{01}^{-1}T_0 L_{01}$ one needs
$$
h(b-2/b)=-2i .
\tag{58}
$$
Indeed that diagonal is $(i(1+h^2)+h(b-2/b))/(1-h^2)$ and must be $-i$. Its two solutions are $b=-i\sqrt2 e^{\pm x}$. They coincide at zero, so the center is identifiable **despite disconnection**.

Take the solution $b(x)=-i\sqrt2 e^x$ and supply
$$
L_{02}(x)=x^2 a_0(x)a_2^*,\qquad
a_0(x)=\binom{1}{(1-i)/b(x)},\qquad a_2=\binom{1}{1-i}.
$$
For $x>0$ the prescribed plus eigenline at vertex 2 forces the plus eigenline $a_0(x)$ at vertex 0 by (48). Hence the solution is unique there too. The remaining involution at vertex 1 is given by the invertible link, has the required diagonal and squares to identity. All constraints are met. These are actual H6 populations, with the order-four zero-cycle contribution assumed clean. The finite-frame interpretation alone suffices; the periodic spectral version can use distinct positive representative frequencies differing by integer period harmonics, so all requested cycles are permitted.

The measured-list change is at most $C x^2$ for $0\le x\le1$, by the Taylor formula for $\cosh$ and boundedness of $a_0(x)$; it is also at least $x^2$ by the bridge. Yet the change of the upper off-diagonal in the first projector is $(e^x-1)/\sqrt2\ge x/\sqrt2$. The global reverse sign stays a fixed distance away at vertex 2. All tuple norms remain bounded on this path. Thus (57)'s square-root power cannot be increased in general, even on compatible identifiable lists. A differentiable map of measured entries returning the exact projector pair on every such list would be locally Lipschitz **relative to this center** by the definition of derivative, a contradiction. Nor can an algorithm hide this failure by returning the two noiseless contributions for every input: applying it at two fixed basis inputs would recover both projector columns. The obstruction is singular inverse geometry, not an FFT complexity lower bound.

<!-- source: stages/M3_physical_chart.md -->

### I13. A differentiable sparse chart for the regular one-port inverse

I12 identifies a reason not to demand a differentiable exact inverse globally. This chapter supplies a positive algorithm at regular populations, including those not identifiable in the unrestricted model. It does not require differentiating through an equality test, a choice of eigenline or a graph search.

**Parameters.** Use $x=(t,(\operatorname{Re} b_f,\operatorname{Im} b_f)_f)$ of real dimension $d=2F+1$, with the convention
$$
T_f(x)=\begin{pmatrix}
it& b_f\\ (1+t^2)/b_f&-it
\end{pmatrix},\qquad b_f\ne0.
\tag{59}
$$
All constraints except the pair equations now hold identically. Fix the global sign and a population $x_0$ for which I11 identifies the projectors.

**Rank lemma.** The derivative with respect to $x$ of $\mathcal A_L(T(x))$ has full column rank exactly in the regular cases of I12.

**Proof.** The infinitesimal variables in the kernel correspond precisely to $V\in K$ such that $dq_{T_o}(V_o)=0$ on each part. Indeed differentiation of (46) along the line $T+\lambda V$ in the linear kernel propagates this equality. At every vertex the equation $dq=0$ uniquely gives the derivative of the lower off-diagonal in (59) since $b_f\ne0$. At $s_0=0$ the linear projection onto $t$ vanishes; the remaining scalar roots are simple. At $s_0>0$ an active bound in I12 forces the infinitesimal change in $t$ to vanish: in (52) with an active bound the contributing squares are all zero there, so the first variation of $q$ is $2 c'\sqrt{s_0}\,\dot t$, and in (53) for a zero-dimensional projection it is the same expression with $c'=\beta\gamma-1$. This coefficient is nonzero. With $t$ fixed the linear and simple-root cases have injective derivative, whereas a zero definite square sum on at least one variable or a double complex root has a nonzero homogeneous tangent. Such a tangent extends by zero on other parts. This proves the equivalence. $\square$

#### A square system with linear-work Newton steps

Carry out the following selections once at a regular solution. Freeze all choices, including the column numbers, signs, order and selected real equations, throughout the chart. A practical implementation needs a reference solution or a sufficiently close initialization as in I3. The continuous input to the chart is the **measured** list.

1. Use the individual-invertible trees of I9. Within each such piece, if any nonzero rank-one block touches it (internal or external), root the tree at one such endpoint $f$. Orient the block $L$ out of the root, taking the adjoint when necessary. Choose a nonzero column $a$ there. Its first and second components are both nonzero by H6. Record the corresponding eigenvalue $\lambda=\pm1$. Select two real equations from the single complex scalar
$$
(it-\lambda)a_1+b_f a_2=0
\tag{60}
$$
with entries numbered one and two. Use the same column of the measured block in (60), without testing whether it still has rank one. Such pieces are called anchored. An unanchored piece is an entire nonzero connected part.
2. At each nonroot child $f$ with parent $p$, orient $L=L_{fp}$ accordingly. Select the first-row complex entry of $T_f L-L T_p^*$ at a column $j$ with $L_{2j}\ne0$. The coefficient of $b_f$ is $L_{2j}$. Thus each differential step from (60) or from a parent equation solves the two child or root coordinates by a single nonzero complex division, conditional on the parent increment if present and on $\dot t$.
3. Substitute these tree increments, leaving two real root coordinates per unanchored part and one global increment $\dot t$. In each unanchored part select two independent remaining real residual rows on its two root columns at fixed $\dot t=0$. After eliminating all these pairs select one remaining real row with a nonzero coefficient on $\dot t$. These last rows are taken from the original pair residuals.

Here is why step 3 cannot get stuck. For a rank-one contact $a b^*$ the homogeneous derivative of the original equation implies that $\dot T_f a$ lies on the line of $a$. Since $T_f\dot T_f+\dot T_f T_f=0$ and $T_f a=\lambda a$, the coefficient on that line is zero. Thus any kernel direction of the original derivative satisfies the derivative of (60). Appending all the chosen anchor equations preserves full column rank. The anchor and child pivots are independent by their triangular structure. On the remaining variables each unanchored root occurs only in its own component. Failure of either required real rank would contradict full column rank, first at fixed $\dot t=0$ and then on the last column. This proves the selection is possible. All selected equations vanish at the true parameters.

For perturbed inputs the square system retains its sparse pattern: even when a formerly rank-one contact becomes invertible, (60) still contains only one root. Zero blocks at the center have zero differential and are not selected. Every unused row considered for a final pivot involves only boundedly many remaining variables (a constant per tree). Accumulating the affine dependence of tree increments, scanning rows for pivots, solving and substituting back cost $O(F+B)$ arithmetic and storage per step, not the cost of a dense inverse. The pivots stay nonzero on some neighborhood by continuity; equivalently a square nonsingular system with this pattern and nonzero tree pivots can use fresh row pivoting **within its selected equations** without changing the mathematical solution.

#### Explicit bounds and convergence

Write $\Psi(x,L)$ for the selected $d$ real residuals and $\sigma>0$ for the smallest singular value of $\Psi_x(x_0,L)$. On a closed ball of radius $r_0$ around $x_0$, choose $|t|\le U$, $0<m\le |b_f|\le V$ by taking $r_0<\min_f |b_f(x_0)|$. Put
$$
\begin{split}
H_0&=2U+V+(1+U^2)/m,\\
H_1&=3+2U/m+(1+U^2)/m^2,\\
H_2&=2/m+4U/m^2+2(1+U^2)/m^3,\qquad
C_j=2\sqrt d(1+H_j).
\end{split}
$$
The per-vertex Frobenius bounds on $T_f$, its first and its second directional derivatives on unit directions are $H_0,H_1,H_2$, respectively: differentiate $(1+t^2)/b$ using $(1/b)'=-1/b^2,\ (1/b)''=2/b^3$ and use triangle inequalities. Hence the $j$th $x$ derivative of $\Psi(x,E)$, linear in the data $E$, is bounded in norm by $C_j\|E\|$ for $j=0,1,2$ by multiplying the two terms of each entry, also covering (60). For a perturbation of stacked size $\delta$, write $D=C_2(\|L\|+\delta)$ and impose
$$
C_1\delta+D r_0\le\sigma/2,\qquad
D r_0\le\sigma/4,\qquad
C_0\delta\le\sigma r_0/8 .
\tag{61}
$$
For the sparse implementation take the ball and data error small enough to keep the specified tree pivots nonzero; e.g. $\delta$ below half the minimum used column magnitude for the pivot entries $a_2,L_{2j}$ suffices. The two-row root minors may also be checked in the chosen elimination. A singular pivot outside a chart is an abstention.

**Theorem I13.** Under these conditions the selected system has a unique nearby zero $x_*$ in this ball. Newton from any $x^{(0)}$ within $r_0/2$ of $x_0$ satisfies
$$
\|x_*-x_0\|\le 2C_0\delta/\sigma,\qquad
e_{j+1}\le (D/\sigma)e_j^2,\qquad e_j=\|x^{(j)}-x_*\|.
\tag{62}
$$
At every vertex the operator error of either projector is bounded by
$H_1(e_j+2C_0\delta/\sigma)/2$.
This and (33) or (45) bound the error of the separated contributions **on the selected signed bands only**. For the one-port variant project the target, observation and noise onto the union of the selected representatives and their negatives, and put zero in every other output bin. Pairing each retained coefficient with the conjugate of its negative preserves the Euclidean norm, so the same bound follows by Parseval. Adding an arbitrary unmeasured DC component shows why no full-band conclusion follows.

**Proof.** Let $J_0=\Psi_x(x_0,L)$. The derivative of $x\mapsto x-J_0^{-1}\Psi(x,\widehat L)$ has norm at most $1/2$ by (61) and the line integral of the second derivative. Its shift at $x_0$ is at most $r_0/8$. It maps the ball to itself, successive differences decrease geometrically and the limit is its unique fixed point. Summing the differences from $x_0$ gives the first bound in (62), at most $r_0/4$. Throughout the ball the measured Jacobian has gain at least $\sigma/2$ by the triangle inequality. Taylor expansion from a Newton iterate to $x_*$ gives a remainder at most $D e_j^2/2$, proving (62). Initially $e_0\le3r_0/4$; the estimates keep every iterate in the ball and give quadratic convergence. The projector bound follows by integration of the first derivative.

Every finite unrolling from a fixed initialization is real differentiable where its divisions are nonsingular. The zero itself is differentiable: applying the $1/2$ fixed-point comparison at two nearby data sets bounds the change in the zero by $2 C_0$ times the data change divided by $\sigma$. Expand its two equations to first order, use this Lipschitz bound in the remainder and invert the measured Jacobian. The derivative on a data direction $E$ is $-\Psi_x(x_*,\widehat L)^{-1}\Psi(x_*,E)$. A zero of the selected rows need not fit the discarded rows on noisy input. The chart is an error-controlled estimator about its center, not an exact inverse for arbitrary rank changes. $\square$

For $B=O(F)$ supplied moments or an equal number of tuples formed across aligned repeats, the FFT and moment computation of I5 followed by a fixed number of these steps and application to the data costs $O(N\log(2N))$. The estimate does not include blind enumeration of all fourth tuples. Regularity, a branch and an initialization radius are real hypotheses. At the double root of (58) no chart can have the asserted differentiable exact-inverse property on all nearby compatible identifiable lists.

#### A frozen sparse inverse that is exact across nearby rank changes

There is a useful alternative to the anchor substitution when one requires a genuine local inverse on **all** nearby compatible parameter points. It trades quadratic iteration for geometric iteration. Keep the other chosen equations but replace every (60) by two real equations from
$$
\ell\,(T_f L-L T_g^*)e_j=0,\qquad
\ell=(-a_2,a_1)/\|a\|,
\tag{63}
$$
where $a=L_{fg}e_j$ is the chosen **center** column and $L$ in the residual is the variable data block. The row $\ell$ is frozen; it annihilates the entire rank-one image at the center. This equation is now a true linear combination of original residuals even for a measured block of rank two.

At the center the differential in the parameters is $\ell\,\dot T_f a$. By anticommutation $\dot T_f a$ lies on the opposite eigenline, of finite slope $z'$. Thus the differential equals $\ell(1,z')^\top$ times the differential of (60), with nonzero multiplier because the lines are distinct. Hence the **center** Jacobian has exactly the same triangular row structure and is nonsingular. In particular it still uses just one root variable and the common increment per anchor. At a perturbed list the actual Jacobian could couple many roots; directly refactoring that matrix would not justify the same linear-work claim.

Write $\Psi$ now for the new selected rows, recomputing $J_0,\sigma$ at their center. The bounds with $C_j$ are unchanged since $\|\ell\|=1$. Use the iteration
$$
x^{(k+1)}=x^{(k)}-J_0^{-1}\Psi(x^{(k)},\widehat L)
\tag{64}
$$
starting at $x_0$. Only the fixed sparse elimination is required, with $O(F+B)$ cost per step. The contraction proof of (62) gives the same bias bound and
$$
\|x^{(k)}-x_*\|\le 2^{-k}\,\frac{2C_0\delta}{\sigma}
$$
under (61). The finite unrollings and the nearby zero are differentiable by the same argument as above. Any exact physical tuple in this ball at a nearby list solves all the chosen rows, so equals that zero, without a condition that weak contacts stay weak. This proves the local inverse assertion. No uniform statement over changes of root chart, vanishing column slopes, uncontrolled line angles or the singular examples of I12 follows.

#### An identifiable regular center can still have escaping solutions

The parameter neighborhood in I13 and the bounded-candidate qualification in I12 matter even if the differential is injective. In particular, the full data-space inverse on the set of identifiable lists need not even be continuous at a regular list. Here is an example using only off-diagonal CAFs.

Place (55) on vertices $2,3,4$ so that $t=1,b_2=1$ after ordering. For $0\le h<1$ add
$$
L_{01}(h)=\begin{pmatrix}1&h-h^2/2\\1&1\end{pmatrix},
\qquad L_{02}(h)=h\binom{-ih}{1-i}(1,\ 1+i).
\tag{64a}
$$
Write $u=h-h^2/2$. This first link is invertible. Comparing the first diagonal of $L_{01}^{-1} T_0 L_{01}$ to $-i$ gives $b_0-2u/b_0=-2i$. At $h=0$ there is just the one nonzero solution $-2i$; in (53) the upper off-diagonal is fixed and the lower one is determined linearly by (51). The component (55) fixes $t$ regularly, so I13 applies. For positive $h$ the two roots are $-ih,-i(2-h)$. Since $(1,1-i)^\top$ is the plus line at vertex 2, the rank-one bridge requires $(-ih,1-i)^\top$ to lie on the plus line at vertex 0, forcing $b_0=-ih$. This choice solves the first link, with the second vertex determined by similarity and adjoint as in (58). It satisfies all constraints. All lists are thus realizable and identifiable by H6 and I11.

The lists converge to the regular center, but the lower off-diagonal $2i/h$ diverges, also after any global sign change in magnitude. The measured solution selected by a local chart near the center stays bounded; it cannot fit the full perturbed population. This is a reason to output or check the residual on **all** blocks even after the selected equations have converged. A small nonzero residual alone cannot exclude an escaping exact solution. Neither example requires a small-overlap limit or constructs arbitrarily large source power at a fixed power calibration: the powers here are unobserved and unconstrained.

<!-- source: stages/M3_device_group.md -->

### H7. What every universal device invariant must discard

A physical IQ image map followed by a scalar filter has fewer free parameters than independent two-by-two mixing at every node. Is it possible to keep more information by requiring invariance only to that physical hardware? The distinction between a **single stage** and the transformations an invariant has to ignore gives a sharp answer. This also explains why the structural information in H6 is not obtained by first quotienting out all hardware on unrestricted inputs.

**Domain and hardware.** Use a finite collection of non-mirror representatives as in H6, or in continuous frequency take a compact interval $I$ disjoint from its negative (also a finite union of disjoint compact intervals with no mirror identifications). A smooth function here extends smoothly to a neighborhood. Let $Z$ be an unrestricted augmented dataset, for instance a panel of spectral amplitudes per frequency, or a collection of clean second and fourth arrays transformed on each leg as in (23). Channel composition acts by multiplication of the two-by-two matrices at each frequency. The domain for a universal statistic must be closed under all the following changes of coordinates and their inverses. This is true of arbitrary arrays, and of moment arrays for arbitrary input laws closed under the changes of observation coordinates. We are not imposing invariance just on a noninvariant codebook, a calibrated training pair, or the two-real-source steering family.

Assume the scalar response can take arbitrary smooth nonzero complex values on $I$ and $-I$, or arbitrary nonzero values at the finitely many signed nodes. Use after-image filtering. Even a single fixed imbalance
$$
M=\begin{pmatrix}1&r\\r&1\end{pmatrix},
\qquad 0<r<1 ,
$$
suffices. Thus the actual stage may be only $D(f)M$, with $D=\operatorname{diag}(H(f),\overline{H(-f)})$. For the forward implication it is enough that these stages are included, not that the hardware knows $r$. For equivalence we also require that all admitted stages act by invertible changes, smooth in the continuous-band version. Extra nonsmooth stages could force further invariance, e.g. a nonsmooth nonvanishing multiplier can destroy smoothness of a constant panel.

The response freedom holds, for example, for H1's arbitrary finite tap interpolation at finite nodes. On a continuous signed band it can hold even for a smooth **band-limited** filter. Prescribe the two entries on their two disjoint bands, extend to neighborhoods and multiply by smooth cutoffs equal to one on the bands and zero outside the neighborhoods (as in G8). The resulting $C^\infty$ compactly supported function $H$ is the transform of a finite-measure filter. Indeed $h(t)=(2\pi)^{-1}\int H(x)e^{ixt}dx$ is bounded and $O((1+|t|)^{-2})$ by two integrations by parts. To check its transform, insert $e^{-\sigma^2t^2/2}$, integrate first in $t$ using the Gaussian integral, and obtain $H$ averaged against the variance-$\sigma^2$ Gaussian centered at the requested frequency. This tends to $H$ by uniform continuity and the Gaussian tail. On the time side use dominated convergence by integrability of $h$. This example does not require a nonzero filter outside the analyzed bands, nor assert exact causal ideal band limitation.

**Theorem H7.** Universal invariance to all these single stages is **equivalent** to invariance under arbitrary independent $GL(2,\mathbb C)$ changes at the representative nodes, or arbitrary smooth pointwise invertible matrix functions on the stated band. No continuity of the statistic is needed. Quantitatively, if a statistic into any metric space changes by at most $\eta$ for every admitted stage and every dataset in the domain, its change under any of the latter matrix functions is at most $62\eta$, independent of the number of nodes. If diagonal-only and both $M$ and $M^{-1}$ stages are admitted directly, $31\eta$ suffices. These are upper bounds, not claims of optimal word length.

**Proof.** An inverse stage has the same bound by applying the forward estimate at its inverse image. Since $M$ is included, any $D=(DM)M^{-1}$ costs at most $2\eta$. Hence it suffices to bound the length in diagonal functions and $M,M^{-1}$. Their products need not be single physical stages.

Put $C=M\operatorname{diag}(r^2,1)M^{-1}$. Direct multiplication gives
$$
C=\begin{pmatrix}0&r\\-r&1+r^2\end{pmatrix},\qquad
C\operatorname{diag}(u,1)C^{-1}\operatorname{diag}(1,1/u)
=\begin{pmatrix}1&0\\ (1+r^2)(1-u)/r&1\end{pmatrix}.
\tag{65}
$$
For any desired lower shear with coefficient $w(f)$ take a positive constant $B$ large enough that $u=1-rw/((1+r^2)B)$ never vanishes. Conjugate (65) by $\operatorname{diag}(1,B)$. Both $C$ and $C^{-1}$ use three factors, so this shear takes at most ten. The same is true of upper shears: interchange both axes in **every factor** of the identity, which preserves $M,M^{-1}$ and the diagonal class. No swap operator is required as a primitive. Zero coefficients are allowed.

For a given invertible matrix function $A$ choose a common scalar $z$ such that the first pivot of $(I+zE_{12})A$ never vanishes. At finitely many nodes exclude only finitely many values. On the continuous bands restrict $|z|\le1$. At a bad point one must have $|A_{21}|\ge m/\sqrt2$ where $m>0$ is the minimum norm of the first column. On this closed subset the ratios $-A_{11}/A_{21}$ are Lipschitz by the difference formula for quotients, the bounds on the entries and their derivatives, and the denominator lower bound. Divide each compact interval into $k$ equal pieces. The bad values from each piece fit in one disk of radius $O(1/k)$ by choosing one point of the subset there, if any. The sum of the disk areas is $O(1/k)$ and cannot cover the unit disk for large $k$. This proves existence without assuming a common pivot was available.

For the resulting matrix with entries $(a,b;c,d)$ and $a\ne0$, use the factorization
$$
(I+(c/a)E_{21})\operatorname{diag}(a,d-cb/a)(I+(b/a)E_{12}).
$$
Both diagonal functions are nonzero, and all functions are smooth when appropriate. Undo the preliminary upper shear. There are at most three shears and one diagonal, giving $31$ factors. Triangle inequality proves the claim. The converse is immediate since every admitted invertible stage belongs to the larger action. $\square$

**Weak hardware freedom.** For the exact statement, a neighborhood of the identity in the diagonal group also suffices, for example all sufficiently small deviations in any fixed finite number of continuous derivative sup norms on the signed bands. Each nonzero smooth scalar $h$ on an interval has a smooth logarithm: fix a log of $h(f_0)$ and add $\int_{f_0}^f h'/h$, then compare exponentials by differentiation. Use one choice on each interval. Thus $h$ is a product of $k$ identical factors $\exp((\log h)/k)$ that tend to one with the fixed number of derivatives, by the chain rule. Use the same argument on the other diagonal entry, or arbitrary roots at finite nodes. The number of factors needed can now depend on the response, so the numerical $62\eta$ conclusion is not claimed under this weakening. The fixed nonzero image parameter in (65) can be arbitrarily small but the diagonal factors need not be well conditioned.

#### Exact consequences and the single-stage contrast

For a panel $X_f$ of two rows and any number of aligned recordings at each finite node, its **row space** is a complete invariant of the generated group at that node. Left multiplication preserves it. Conversely, if the row spaces agree, regard the maps from row coefficients to linear combinations of the two rows. Choose in each coefficient plane preimages of a common basis of the image and complete by a basis of the kernel. Sending one such basis to the other is an invertible change of row coordinates. This works also at ranks zero and one. In particular on **one raw realization** the zero/nonzero mask of the augmented vector is the whole invariant in this unrestricted finite-node sense. A universally invariant statistic of single raw pairs cannot distinguish two records with the same nonzero support. Protocol statistics that use a common device over many repeated samples or continuous bands with extra restrictions are different experiments. For exact moments in the identifiable unrestricted model, H4's complete list quotient thus loses no discrimination that a global invariant on this domain could retain.

In the full-row-rank panel case compute the invariant as
$$
P_X=X^*(XX^*)^{-1}X .
$$
It is the orthogonal projection onto the conjugate row space, by multiplication and self-adjointness. If $Y=X+E$ and $\|E\|<\sigma_{\min}(X)=a$ then
$$
\|P_Y-P_X\|\le \|E\|/a+\|E\|/(a-\|E\|).
$$
Indeed $(I-P_Y)X^*=-(I-P_Y)E^*$ and the inverse basis map on the rows has norm $1/a$ by the singular-value decomposition. Bound $(I-P_Y)P_X$ accordingly. Reverse the roles using $\sigma_{\min}(Y)\ge a-\|E\|$ (test $Y^*$ on unit vectors) and add the two bounds using $P_X-P_Y=(I-P_Y)P_X-P_Y(I-P_X)$.

**Known input/output pairs at one stage.** Equality of those row spaces is not a single-device explanation. Suppose the input $X_f$ and output $Y_f$ are measured in exact correspondence, without additive noise, at finitely many non-mirror nodes. Here allow *unknown* constant $\alpha,\beta$ of H1, not necessarily the fixed $r$ of (65). A common single stage exists exactly under the following conditions.

* Row spaces must agree at each node. Rank zero imposes nothing further.
* At rank two compute $A_f=Y_f X_f^*(X_f X_f^*)^{-1}$. Both diagonal entries must be nonzero. Every such node requires the **same** ratio
$$
u=(A_f)_{12}/(A_f)_{11}
=\overline{(A_f)_{21}/(A_f)_{22}},\qquad |u|<1.
\tag{66}
$$
* At rank one write $X_f=(x,y)^\top v$, $Y_f=(x',y')^\top v$ for the same nonzero row $v$. Require $x+u y=0$ exactly when $x'=0$, and $\bar u x+y=0$ exactly when $y'=0$. These tests force or exclude at most one value each, with constant equalities checked directly. Use a common $u$ in the open disk satisfying all tests, excluding zero too if a nonzero image is required.

In fact on the rank-two part $Y_f=A_f X_f$ by equality of row spaces and the projection formula. Factoring out the first and second diagonal entries of $D_f M$ gives precisely (66); take $\alpha=1,\beta=u$ for sufficiency. On a rank-one node the two zero equivalences are precisely the conditions for nonzero diagonal factors to give the prescribed pair. Undetermined factors may be chosen arbitrarily nonzero. The finite filter interpolation realizes all choices simultaneously. A shear with only one nonzero off-diagonal entry can preserve the complete invariant yet fail (66). This does not contradict H7: matching one particular stage is a directed relation, not invariance under compositions.

At a rank-two node with true relation $Y=A X$, input perturbation of size $\epsilon_X<a$ and output perturbation of size $\epsilon_Y$ in operator norm give a fitted $A$ error at most
$$
e=(\epsilon_Y+\|A\|\epsilon_X)/(a-\epsilon_X),
$$
by subtracting $A\widehat X$ from $\widehat Y$ before multiplying by the right inverse. Either fitted ratio differs from its true value by at most $e(1+|u|)/(|A_{jj}|-e)$ if $e<|A_{jj}|$, by subtracting quotients. Neither this bound nor agreement of approximate ratios is a universal causal attribution of protocol differences.

<!-- source: stages/M3_device_metric.md -->

### H8. A complete stable moment distance without first separating the emitters

H4 used exact identified lines and logarithms on a fixed support. There is a complementary signature even for ambiguous lists, with a different resource: assume the noise-clean **positive definite** two-view powers at every vertex are known. These may come from a separate calibration. Unsubtracted additive noise does not transform by the same congruence as the signal.

Take any finite list of complex CAF and balanced fourth blocks, with matching frequency and sensor slots in the two datasets being compared. No two-emitter model is assumed. Include the powers $C_f$ as auxiliary blocks and whiten with $W_f=C_f^{-1/2}$, the positive Hermitian inverse square root obtained by unitary diagonalization. Apply a $W_f$ to each positive slot and $\bar W_f$ to each negative one, as in (23), and let $X$ denote the list of whitened blocks. Write $Y$ for the other whitened list, using its own powers. Denote by $\mathcal U$ the corresponding action of one unitary $U_f$ per vertex and define
$$
d(X,Y)=\min_{(U_f)\in U(2)^F}\|X-\mathcal U Y\|_{\mathrm{stack}},
\tag{67}
$$
where the norm is the square root of the sum of squared Frobenius norms.

**Theorem H8.** This is a metric separating all classes on the quotient of lists with their powers by arbitrary independent invertible view maps. It is invariant to independent unknown devices on the two input lists. Its use requires neither a nonzero CAF at any particular cycle nor nonzero fourth-order cumulants.

**Proof.** Under invertible $G_f$ the power becomes $C'_f=G_f C_f G_f^*$. The resulting normalized action is by $C_f'^{-1/2}G_f C_f^{1/2}$, a unitary by multiplication with its adjoint. Conversely any unitary match lifts to $G_f=C_f'^{1/2}U_f C_f^{-1/2}$ with the two power sets in the matching order. A finite product of unitary groups is closed and bounded in a finite-dimensional Euclidean space, and the objective is continuous, so the minimum is attained. The action is isometric on all the tensor legs; composing matches and using the triangle inequality proves the triangle inequality on classes. Taking inverses proves symmetry, and attainment plus the converse lift characterizes distance zero. Combined with H7 this is a complete **universal invariant** in that unrestricted setting, not necessarily a one-stage device match as in (66). $\square$

On **formal arrays** this metric space is also complete in the Cauchy sense. From a Cauchy sequence choose a subsequence with consecutive distances below $2^{-j}$, successively aligning its whitened representatives by minimizing unitaries starting at the first. They form a Cauchy sequence in a finite-dimensional Euclidean space and hence converge entrywise, preserving any closed slot symmetries. Use this limit list with identity powers. The original sequence then converges to its class by the triangle inequality.

This last assertion should **not** be imposed on realizable moment lists. In a finite aligned-frame moment experiment, let $G$ be a standard proper complex Gaussian two-vector and let an independent circular $R_\epsilon$ have modulus $1/\sqrt\epsilon$ with probability $\epsilon^2$ and be zero otherwise, $0<\epsilon<1$. Take $Z_f=G$ and $Z_g=((G_1+R_\epsilon)/\sqrt{1+\epsilon},G_2)^\top$. Their powers are both $I$, and their cross block tends to $I$. But their first-coordinate self fourth cumulants are zero and $(1-2\epsilon^2)/(1+\epsilon)^2$, respectively, by the second and fourth moments of $R_\epsilon$. All selected entries of the two self tensors converge by independence. The limiting cross block and powers force $Z_f=Z_g$ almost surely by taking the mean square difference, contradicting the limiting fourth entries. No equivalent limit can be realizable, since applying the inverse view maps would then realize this one. Thus one has an invariant separating orbits on actual lists but need not have Cauchy completeness there.

**Error budget.** For one list suppose the true and estimated power eigenvalues are all at least $a>0$ and the largest power-block Frobenius error is $e_0$. A verified lower bound for the true matrices may alternatively come from the measured minimum minus $e_0$ by testing unit vectors. For a raw block $K_i$ of order $p_i=2$ or $4$, bound its Frobenius error by $e_i$. Define
$$
D_X=\left[\sum_i a^{-p_i}
\left(e_i+\frac{p_i e_0}{2a}\|K_i\|_F\right)^2\right]^{1/2}.
$$
Then $\|\widehat X-X\|_{\mathrm{stack}}\le D_X$, so the distance error is at most $D_X+D_Y$ by the triangle inequality. One may replace $\|K_i\|_F$ by the measured norm plus $e_i$.

Indeed for two such powers $C,\widehat C$, the difference $V=C^{1/2}-\widehat C^{1/2}$ satisfies $C^{1/2}V+V\widehat C^{1/2}=C-\widehat C$. In eigenbases on the left and right the denominators for entries are at least $2\sqrt a$, so $\|V\|_F\le e_0/(2\sqrt a)$. Subtracting inverses gives inverse-square-root error at most $e_0/(2a^{3/2})$. The norm of each whitening operator is at most $a^{-1/2}$. Acting in one tensor slot multiplies the Frobenius norm by at most the operator norm, by fixing all other indices and summing squared vector bounds. Perturb the raw block, then telescope the leg operators one slot at a time. This gives the displayed estimate. In particular the constants depend on signal power conditioning, not on small nonzero higher-order support values or a tensor eigenvalue gap.

**Finite comparison with a certified search tolerance in exact arithmetic.** Every two-by-two unitary has columns
$$
v=(e^{i\phi}\cos\theta,e^{i\psi}\sin\theta)^\top,\qquad
e^{i\chi}(-\bar v_2,\bar v_1)^\top,\qquad 0\le\theta\le\pi/2 .
$$
The first column determines the magnitudes and phases, and the second spans its one-dimensional perpendicular. Use $k$ equally spaced points on each of the three circles and $k+1$ on the closed quarter interval. By changing one angle at a time, the first-column change to a nearest choice has norm at most $3\pi/k$ and the second at most $4\pi/k$, so the matrix error is at most $5\pi/k$. Thus the minimum $d_k$ on the product grid satisfies
$$
0\le d_k-d(X,Y)\le (20\pi/k)\|Y\|_{\mathrm{stack}}
$$
by the same slot telescoping. The conclusion does not assume convexity of the search. A sufficiently separated positive distance, after deducting both estimation budgets and search and arithmetic errors, certifies inequivalence even under the enlarged hardware group. Equality of partial signatures or failure to prove a positive gap need not do so. The exhaustive grid has $[k^3(k+1)]^F$ points; this optional complete comparison is **not** part of the near-linear separation algorithm. It classifies the supplied lists, not entire protocol laws.

<!-- source: stages/M3_closure.md -->

### I14. Stable mismatch versus zero-distance mismatch

An incompatible list in I9 can have **distance zero** from the two-emitter model. Then no positive measurement radius certifies mismatch, even with perfect arithmetic. We give a criterion separating these boundary cases, prove that a family of strictly positive quadratic certificates is complete for *some* positive rejection radius, and in I15 compute the exact rate of divergence of the required demixing gain.

#### Input and signed constraints

Use I9's unpowered, unrestricted, finite, selected lists in I1 or I8. Write $X$ for the **moment blocks**, not their repeated slices. Work in the Euclidean space of symmetry-consistent lists with one presentation per symmetry orbit and the stacked Frobenius norm. Only allowed cycles are included. Conflicts with required real-linear symmetries or required zeros lie at positive distance from that closed linear subspace (project onto a basis for its orthogonal complement to measure this distance). Let $\mathcal M$ be the set of exactly compatible lists. There are no upper bounds on unmeasured powers, filters or scalar moment coefficients.

View a block of order $p=2,4$ as a tensor with $p/2$ positive and $p/2$ negative positions. The sensor dimension of each position is two. For a subset $S$ of vertices call the positions whose vertex is in $S$ **active**. On an active position $j$ at $f$ let $D_j(T)$ act on that leg by $T_f$ if positive, $\bar T_f$ if negative, with identity on all other legs. Use a traceless complex $T_f$ at each vertex of $S$. Define the **real linear** map $A_S(X)$ by stacking
$$
(D_j(T)-D_k(T))X_i,\qquad j<k\text{ active in block }i.
\tag{68}
$$
Keep every sensor index of the other legs. In particular when removing a vertex, **do not discard a whole fourth block** and do not omit comparisons between two positive or two negative positions. Both are important when the signs of the remaining positions need not be balanced. Write $K_S=\ker A_S(X)$.

Join the vertices of any two active positions of a nonzero block, allowing loops. Each comparison gets a bit $e=0$ at equal signs and $e=1$ otherwise. On $K_S$ the vertex quadratics of (46) are equal across bit zero and conjugate across bit one: square the equality of the two leg actions using commutation on distinct positions, and use $X_i\ne0$. This applies even if the vertices coincide. Call a component **balanced in bits** if one can give vertices bits so that their XOR across every comparison equals its edge bit. This is not the notion of balanced cumulant order.

A normalized tuple means $T\in K_S$ with $q(T_f)=1$ on $S$. On a connected component the I9 test applies: in the balanced case a complex root multiplier $z$ at color zero and $\bar z$ at color one preserves (68), since both leg multipliers agree. Thus a nonzero quadratic value normalizes. Otherwise along a cycle of bit sum one the root value equals its own conjugate. Such a cycle exists by propagating bits along a spanning tree and inspecting a failed edge. In this case one tests positivity of the real form. In particular on a component with **no** normalized tuple,
$$
q(T_f)=-b(T)\quad\text{for every }f,\qquad b\ge0\ \text{a real quadratic form on that kernel}.
\tag{69}
$$
In the balanced case it is identically zero. In the other case it is nonnegative by the absence of a positive direction for $q$. The zero set of $b$ is a linear space: if $b(v)=0$ then the linear term of $b(v+t w)$ is zero for all $w$ by nonnegativity for both signs of $t$. Thus $v$ lies in the kernel of the symmetric matrix of $b$. These are exactly the tuples of square-zero matrices, here called nilpotent tuples.

For all vertices active, a normalized tuple is equivalent to compatibility. Necessity follows from (26)–(27) because on each summand all the leg actions have the same real eigenvalue. The opposite-sign comparisons already suffice by I9. Equivalently, in eigenbases of a normalized tuple with columns ordered by $+1,-1$, using conjugate bases on negative legs, the only nonzero coordinates of a block have a common label on all active positions. This last observation holds for **any** $S$, allowing arbitrary other coordinates.

#### The closure test

**Theorem I14.** The following are equivalent.

1. $X\in\overline{\mathcal M}$.
2. For every nonempty vertex subset $S$, $K_S$ contains a nonzero tuple with all $q(T_f)$ real and nonnegative (zero matrices are allowed at some vertices).
3. The following removal algorithm succeeds. Starting on the entire set, treat each connected component separately. Finish a component having a normalized tuple by keeping that tuple on it. Otherwise take **all vertices on which some nilpotent tuple is nonzero** as a layer, and remove them. Fail if that layer is empty. Recompute components among the remaining positions by (68) and continue to exhaustion.

The algorithm needs at most $F$ removals or terminal components along any branch. No enumeration of subsets is needed. The test in 2 can also be restricted to connected subsets.

**Necessity.** Take a convergent sequence of exactly compatible lists and their normalized tuples. On a fixed nonempty $S$, divide each restricted tuple by its own stacked Frobenius norm (at least one, by the eigenvalues) and take a convergent subsequence on the real unit sphere. The limit satisfies (68) by continuity, is nonzero and has nonnegative real quadratics by homogeneity. This works for every subset. Conversely, tests on connected subsets imply the tests on arbitrary subsets by extending a tuple from one component by zero. This extension is valid because a block involving two different active components would have to be zero. When the recursive algorithm cannot normalize a component, condition 2 applied there and (69) imply a nonzero nilpotent direction. The set removed is nonempty. Choose a **single** nilpotent tuple $N$ nonzero on every vertex of the layer: its space is linear by (69); successively add multiples of directions nonzero on a new vertex, avoiding the finitely many scalar choices that zero out an already covered vertex. Record this tuple, extended by zeros on the remaining vertices of the component.

**Sufficiency: a path back to the physical model.** Use any sequence of removal layers with such recorded tuples (even if not maximal), ending with normalized tuples on the remaining components. At the moment of removal each tuple must solve (68) on the current component with zero on vertices to be retained for later. For a removed vertex choose a basis $v_f,w_f$ with $N_fw_f=v_f$ and $N_fv_f=0$: choose $w_f$ not in the kernel. At a terminal vertex use the two normalized eigenlines, in common order. Assign a positive exponent $a_f$ to each removed vertex, equal within a layer, larger on earlier layers of a branch, with successive differences at least one. Take all $a_f\ge1/2$ and require $a_f\ge1$ if the layer has a terminal descendant. For instance one can start with the integer $F$ at the first layer and subtract one per descent. Put
$$
v_f^\pm(h)=v_f\pm h^{a_f} w_f,\qquad 0<h<1 ,
\tag{70}
$$
and keep the two terminal columns unchanged. These pairs always give invertible steering. Use conjugate vectors for negative positions throughout.

Fix a nonzero block. The still active positions of this block always belong to a single component while any remain. If some positions are removed before others, the tensor is killed by the corresponding $N_f$ on each earlier position: compare that position with one still retained, whose matrix is zero in that layer. Thus the block already factors by $v_f$ on every such earlier leg, since the kernel is exactly that line. This can be seen by expanding in the $v_f,w_f$ bases. There are only two cases.

* **A terminal position remains.** In the terminal eigenbases all terminal labels are equal, with either label allowed on a singleton. The block is a sum of two products with those common labels on the terminal positions and the fixed $v_f$ on the earlier legs. Replace each earlier $v_f$ by (70) with the corresponding label. Every resulting error term has a factor $h^{a_f}$ with $a_f\ge1$, so the error is $O_X(h)$.
* **All positions are removed.** Let $J$ be the last positions removed in this block, $a$ their common exponent. On those legs the actions of the elementary matrix sending $w$ to $v$ and $v$ to zero must all be equal. In the product basis this forces every coordinate with at least two $w$'s to vanish: lower one of them to $v$ and compare with lowering one that must still show $w$ in that output. The single-$w$ coefficients must agree by comparing their contributions to the all-$v$ output. This description also holds for one position. Write $V$ for the all-$v$ product on the full block and $W_j$ for the same product with $w$ at position $j$. Thus the block is $c V+d\sum_{j\in J}W_j$. For $V^\pm$ the two products of (70), use the exact-model approximation
$$
X_i(h)=c\,\frac{V^++V^-}{2}
           +d\,\frac{V^+-V^-}{2h^a}.
\tag{71}
$$
The first expansion retains only even numbers of $w$'s; any nonconstant term costs at least $h^{2a}$. In the second the single-$w$ terms on $J$ are exact, other singletons cost at least $h$ by exponent separation, and terms with three or more $w$'s cost at least $h^{2a}$. Since $2a\ge1$, all errors are $O_X(h)$.

Leave zero blocks zero. The construction respects all required permutations and adjoints: it uses the same real $h$ and bases on repeated vertices with conjugation on negative legs; the unique basis coefficients permute or conjugate accordingly. Alternatively average the approximations over these finitely many symmetries; their real-linear fixed space contains $X$ and averaging preserves each diagonal representation. The per-block coefficients can be arbitrarily large, which is why unobserved powers matter. I1's realizability proof, or I8 at the allowed nodes, gives actual independent source laws **for each** $h$. This proves closure. $\square$

#### An exhaustive family of positive-margin obstructions

Use real coordinates, metric $G_S$ and root form $Q_o$ as in (49), restricted to $S$. Then $X\notin\overline{\mathcal M}$ if and only if for **some** $S\ne\varnothing$, $o\in S$, $w\ge0$ and $\delta>0$,
$$
A_S(X)^\top A_S(X)-16\delta^2G_S-w Q_o\succ0 .
\tag{72}
$$
The displayed test excludes the entire closed raw-block ball of radius $\delta$. It need not decide feasibility at a **given** radius.

Indeed for a block error $E_i$ with $m$ active positions put $u_j=D_j(T)E_i$. Expanding the squares gives
$$
\sum_{j<k}\|u_j-u_k\|^2=m\sum_j\|u_j\|^2-\Big\|\sum_j u_j\Big\|^2
\le16\|E_i\|^2\max_{f\in S}\|T_f\|_F^2 .
\tag{73}
$$
This includes repeated vertices. Apply (73) to the restricted normalized tuple of any exact model in the ball. It contradicts (72) since $q(T_o)=1$, proving exclusion. Conversely if closure fails, use the failing component as $S$. Its kernel is zero or the real quadratic $-q(T_o)$ is positive definite there by (69) and the absence of nilpotents. In the first case take $w=0$. In the second, the same kernel/complement argument as for (49) gives strict positivity with small $w>0$ at $\delta=0$. Then take sufficiently small positive $\delta$. For example one can try $w=2^{-j}$ until the zero-radius matrix passes, then try $\delta=2^{-j}$ until the strict test passes. Rational data allow exact inertia as in I6e. The existence and success of these searches are asserted **after** the algebraic failure, not as an unbounded search for a negative on a compatible input.

<!-- source: stages/M3_gain_law.md -->

### I15. A half-integer law for the price of forcing two components

A data analyst can fit an incompatible list to arbitrarily small error when it lies on the boundary detected in I14. What is the smallest possible noise amplification of such a fit? This question differs from I12's local error at a compatible list.

For the same lists and orderings define
$$
\Gamma_X(\delta)=
\inf_{\substack{Y\in\mathcal M,\ \|Y-X\|\le\delta\\
                T\ \mathrm{normalized\ for}\ Y}}
\max_f \|T_f\|_F .
\tag{74}
$$
An empty infimum means $+\infty$. This quantity is equivalent up to absolute factors to minimizing the worst operator norm of either demixing projector over vertices. Indeed $P_f^\pm=(I\pm T_f)/2$ have rank one, equal operator and Frobenius norms, and
$\|P_f^\pm\|_F^2=(2+\|T_f\|_F^2)/4$ by tracelessness. Each $T_f$ has norm at least one. The projector norm is the worst output from unit additive noise for the **linear demixer at that fit**. This is not a lower bound on the risk of a Bayes estimator under a prior.

**Theorem I15.** Off the closure $\Gamma_X(\delta)$ is infinite for all sufficiently small $\delta$. On the closure use the following recursion from I14.

* A union of components takes the maximum of their values. A normalized component has value zero.
* On an unnormalizable component remove the **maximal** nilpotent layer of I14. If nothing is left, assign $1/2$. Otherwise assign one plus the value on the remaining positions, including the case of a normalized remainder.

For the resulting number $\nu(X)$,
$$
\boxed{\displaystyle \Gamma_X(\delta)\asymp_X\delta^{-\nu(X)}
\quad (\delta\downarrow0).}
\tag{75}
$$
In particular the exponent is zero exactly for exact compatibility. Every nonnegative integer and positive half-integer occurs for finite lists, using just a path of CAFs and one self fourth block for the positive values. I10 alone or a count of overlapping frequency bins cannot give the exponent.

**Proof: the upper bound.** For a terminal component use a fixed normalized solution. Otherwise use the assigned value as the exponent in (70) throughout its first layer and recurse on its remaining components. The gap to any later layer on that branch is at least one, and any layer with terminal descendants has value at least one. In the $v,w$ basis the involution for (70) has entries
$$
\begin{pmatrix}0&h^{-a_f}\\ h^{a_f}&0\end{pmatrix},
$$
by acting on the two columns. Each basis change is fixed, so the largest norm is $O_X(h^{-\nu})$. Equations (70)–(71) give $\|X(h)-X\|\le C_X h$ for $h\le1$, with a finite constant, for instance by summing the norms of the finitely many error coefficients. Choose $h=\delta/(1+C_X)$ and use realizability. If $X$ itself is exactly compatible use it unaltered.

**Proof: the lower bound.** Consider a connected part $S$ in the recursion with no normalized tuple. For an exact nearby fit $Y$ take its normalized matrices on $S$ and put $M=\max_{f\in S}\|T_f\|_F$. By (73), $\|A_S(X)T\|\le4\delta M$. Orthogonal projection to $K_S$ gives $U$ with
$$
\|T-U\|\le \xi=C_S\delta M .
$$
Take $C_S=4$ divided by the least positive singular value on the real Frobenius spaces. If the map is zero the part is normalizable, so this case does not occur. The constant is attached to $X,S$, not to $Y$. By (69) write $q(U_f)=-r^2$ throughout $S$ with $r\ge0$. The formula $q(T)=\operatorname{tr}(T^2)/2$ and Cauchy–Schwarz give at **each** vertex
$$
1+r^2\le \xi (2\|U_f\|_F+\xi).
\tag{76}
$$
Since $\|U_f\|_F\le M+\xi$, this already gives $M\ge c_S\delta^{-1/2}$ for small $\delta$, including a layer consuming the entire part.

Now suppose a vertex $f$ survives the maximal layer. The linear projection $U\mapsto U_f$ vanishes on the whole radical of $b$ in (69). On its orthogonal complement $b$ is positive definite, hence $\|U_f\|_F\le C'_S r$ by compactness of the unit sphere there; if the complement is zero take $C'_S=0$. Thus
$$
1+r^2\le 2C'_S\xi r+\xi^2\le r^2/2+(1+2(C'_S)^2)\xi^2 .
$$
Consequently $r\le C''_S\xi$, and all surviving vertices satisfy
$$
\max_{f\ \mathrm{survives}}\|T_f\|_F\le C'''_S\delta M .
\tag{77}
$$
The same nearby fit satisfies the exact active-position equations at every descendant, irrespective of new edges present in $Y$. On a terminal component its maximum norm is at least one. Starting there or with (76) for a last layer, (77) charges one further inverse power per step towards the root. Taking maxima proves the lower bound for every fit and therefore for the infimum. Off the closure use I14. $\square$

#### Sharp examples with arbitrarily many levels

Let $e_1,e_2$ denote the two standard sensor directions. On vertices $0,\dots,m$ put the $m$ off-diagonal CAF blocks
$$
X_{j,j+1}=e_1 e_2^*,\qquad 0\le j<m,
$$
with a possible change to the final one specified below. Include one self fourth block at $m$, treating negative legs by conjugation. Write $V=e_1^{\otimes4}$ and $W_j$ for this tensor with the $j$th leg changed to $e_2$ ($1\le j\le4$). All entries are real.

* For exponent $m+1/2$, use $\sum_{j=1}^4 W_j$ at $m$ and the unchanged path. The self equations at $m$ force precisely $T_m=t E_{12}$, $t$ real, where $E_{12} e_2=e_1$, $E_{12}e_1=0$. Indeed comparing legs 1 and 2 on an output with $e_2$ in legs 1 and 3 forces the lower off-diagonal to vanish. Comparing on just $e_2$ at leg 1 forces opposite diagonals to agree, hence zero. On the all-$e_1$ output comparison with a negative leg forces the upper off-diagonal real. These conditions also suffice. Thus the last vertex never normalizes.
* For exponent $m\ge1$ replace the last incoming block by $e_1(e_1+e_2)^*$ and use $V+e_2^{\otimes4}$ at $m$. The self equations force a real traceless diagonal: on an output with exactly one changed leg compare that leg to an unchanged one to kill each off-diagonal, then compare opposite signs. A normalized such matrix cannot preserve the incoming line $e_1+e_2$. When that edge disappears this last vertex is normalizable.

Indeed across a rank-one edge a nilpotent must annihilate the indicated line at both ends by (48), since its only eigenvalue is zero. While at least one edge remains, the first vertex admits the direction $E_{12}$ supported only there. Every interior vertex must annihilate both coordinate lines, and the last vertex permits no nonzero nilpotent respecting its incoming line. Only the first is removed. After $m$ removals the isolated final vertex gives exactly the specified base case. The zero exponent occurs at any compatible list. These examples concern the cost of fitting an exact model to a **limit of populations**; they are not themselves exact two-source laws at the incompatible endpoint.

<!-- source: stages/M3_peeling.md -->

### I16. A near-linear exact implementation of the closure and gain tests

A naive implementation of I14–I15 could recompute a large real kernel after every removal. Long paths in I15 make this undesirable. The following procedure computes the same answer with bounded-size linear algebra. The complexity concerns **exact arithmetic operations**, not bit lengths, statistical estimation or a prescribed-radius nearest-model problem.

**Theorem I16.** From $F$ vertices and $B$ pair slices of (68), counting even input zero slices for reading and output, after assembly, one can decide closure in $O(F+B)$ arithmetic operations and storage. One can also find $\nu$ on the closure and a path as in (70)–(71) with that exponent in $O((F+B)\log(2F))$ arithmetic operations, still using linear storage. The path can be specified symbolically by its layers, vertex matrices and the rule for the supplied blocks. For Gaussian-rational data all decisions including the exponent use rational arithmetic. The optional positive-radius certificate (72) with an explicit weight is a separate, potentially dense postcheck.

#### Signed slices and bounded linear systems

Fix the sensor indices except at a compared pair. If its first sign is negative, conjugate the slice. Then (68) is just
$$
T_f L=L T_g^{\# e},\qquad
T^{\# 0}=T^\top,\qquad T^{\# 1}=T^* ,
\tag{78}
$$
using the comparison bit $e$. Reversing the edge applies the same transpose or adjoint to $L$. A rank-one link has $L=a b^{\# e}$ for two columns $a,b$, and its equation is preservation of these lines with equal eigenvalues if $e=0$, conjugate eigenvalues otherwise. This follows as in (48). In particular normalized signs must agree, and nilpotent endpoint matrices must annihilate the lines.

On any active subgraph the *normalized* test of I9 still works in linear arithmetic work. Use trees of **individually** invertible slices, now propagating by $T_f=L T_g^{\# e} L^{-1}$. The propagation is invertible and real-linear on six coordinates. Assign bits by tree XOR, using the actual bit of each slice. Internal comparisons give homogeneous linear equations in the six coordinates. For a piece without external contacts, a failed color check on any internal edge means the real quadratic test; otherwise use the complex scaling of I14. A real basis and pair sums still suffice to test identical vanishing of the complex form. With rank-one contacts, preserve each line and anchor one eigenvalue at $+1$ just as in I9. The bounded linear systems, sign consistency and final recovery are unchanged since $+1,-1$ are real. The construction applies in each connected component and can report which components fail, not just the result of the whole test. Isolated vertices without constraints are normalizable.

#### Removing many layers without repeated factorizations

Fix the invertible-slice pieces once. Any nilpotent tuple nonzero at one vertex of a piece is nonzero at **every** vertex of it by invertible propagation. Thus whole pieces are removed at a time. The remaining signed graph is always induced: every slice with two remaining endpoints is still used regardless of inactive positions elsewhere in its tensor. In particular the invertible pieces never split.

For each piece form the Gram sum of its internal linear equations on the six root variables, using real and imaginary parts. For each external rank-one incidence, add to the endpoint piece the Gram matrix of its own equations
$$
T_f a=0
$$
on that endpoint's propagated column line, using the corresponding $b$ at the other end. All these are $6$-by-$6$ matrices. A Gram sum and its generating rows have the same kernel by the sum of squares.

* With at least one active external incidence, a nontrivial kernel is necessary and sufficient for that piece to be in the maximal nilpotent support. Indeed a nonzero root gives nonzero propagated matrices. Annihilating a nonzero vector forces determinant zero, hence square zero by tracelessness, which propagates throughout the piece. Extending by zero on all other pieces now solves every external comparison. Conversely any nilpotent on the component must satisfy all these annihilation equations. Independently chosen local witnesses work **simultaneously**.
* With no external incidence the piece is a component. Test normalization once. Leave it in place if normalizable. Otherwise (69) applies: remove it exactly if the radical has a nonzero vector, obtainable by a bounded linear kernel calculation. With no such direction it is a failing component.

Run simultaneous rounds of these deletions, even on components that might already normalize while they have external contacts. Initially inspect every piece. For the next round subtract the departing incidence Grams from surviving neighbors, update counts, and inspect only changed pieces. Keep each round's selections fixed before performing its deletions. A queue and a mark per piece per update batch prevent duplicates. Each deletion charges only its incident edges and each inspection after initialization can be charged to an incidence just lost. Nonzero directions may be stored with the round numbers. Total cost is linear, including constructing and updating all fixed-size systems.

When no further deletion is possible run the signed normalized test on what remains. If some component fails, it has no nonzero nilpotent by the two rules, so is an obstruction $S$ in I14. If all pass, the deletion records and these terminal solutions give exactly the sufficiency construction of I14. Deleting in a normalizable component never creates a new obstruction: its normalized tuple restricts to every remaining subset. Thus this is a complete test, not just pruning sufficient cases.

#### Extracting the sharp exponent

On closure, let $l$ be the first number of full rounds after which all remaining components are normalizable. Existence follows from the previous paragraph. The predicate is monotone under restriction and can be tested at any round by the stored removal indices and the linear-work signed test. Binary search needs at most $O(\log(2F))$ such tests. At $l=0$ the exponent is zero. Otherwise test the components just **before** round $l$. Then
$$
\nu=
\begin{cases}
l,&\text{some failing component has a survivor after round } l,\\
l-1/2,&\text{every failing component disappears in round } l .
\end{cases}
\tag{79}
$$
Indeed the removal on every failing component is precisely the maximal layer of I15, even though extra deletions may occur in normalizable components. Just before round $l$ the failing components therefore have values $1$ or $1/2$ exactly as stated. At each earlier step a positive maximum in the next forest necessarily descends from a failing component. By the recursion the previous maximum is that value plus one: no component that disappeared has value greater than $1/2$, and a normalizable part contributes zero. This proves (79).

For a path of optimal order, keep all deletions before round $l$ and in that last round delete only in **failing** components. Normalize all survivors. On a layer removed in round $d$ assign exponent $\nu-d+1$. Consecutive exponents differ by one. If the last exponent is $1/2$, it is used only in whole components that disappear, so no such vertex shares a nonzero block with a terminal descendant. I14's path proof and I15's gain estimate apply. Recovery of terminal eigenbases is constant work per vertex, by applying $I\pm T_f$ to the two coordinates and selecting a nonzero column. All coefficient changes take constant work per block. The symbolic output need not expand powers into dense polynomials in $h^{1/2}$. $\square$

**Interpretation.** I9 decides existence and uniqueness at zero error, I10 asks about the design and sufficient exclusion gates, I14–I16 characterize positive distance and ill-conditioned approximation. None treats measurement uncertainty as a source of extra exact constraints. The path computes nearby model examples with controlled order, not a nearest fit at a fixed radius. Once a particular regular identifiable model has been selected and its conditioning justified, the differentiable separation charts apply under their own hypotheses.

<!-- source: stages/M5_reproduction.md -->

## M5. Reproduction and interpretation

### Two commands from the release root

```powershell
python -X utf8 -B repro/run_all_umt3.py
python -X utf8 -B repro/build_umt3_monograph.py --check
```

The first command includes the second. It requires Python with assertions enabled. It launches one fresh child per check, with deterministic seeds, single-thread numerical settings, no bytecode writes and UTF-8 input/output. The exact file list and SHA-256 values are in `repro/verification.json`; normalized external baseline hashes are separately in `stages/M0_sources.json`. The saved numerical outputs are a reference run. New runs check tolerances rather than matching platform-dependent least-significant bits. Exact book bytes and input hashes **are** checked. This detects accidental drift, not malicious replacement of both the code and its receipt.

The supported reference environment is CPython 3.12 with NumPy, SciPy, Numba, SymPy and mpmath versions in `repro/requirements.txt`. No notebook, GPU, ML weights, antenna, network request, or additional source tree is required. The full-duration Numba check uses no disk compilation cache. The reference code does not automatically install packages. In a maintained copy, after reviewing changes one may assemble with `python -X utf8 -B repro/build_umt3_monograph.py` and explicitly refresh the receipt with `python -X utf8 -B repro/run_all_umt3.py --record`. Refresh the optional reader after assembling the book and before recording if any inputs to the reader have changed. Neither rebuilding nor recording is necessary for verification; ordinary verification is read-only as to project artifacts.

### Proof-to-test map

| File under `repro/` | Observable, finite evidence | Does not establish |
|---|---|---|
| `check_archive.py` | U1 quadrature, binary bridge, type counts, heat and adaptive regression identities, ranks, global recovery and W6 polynomial checks | A proof by simulation of an asymptotic converse |
| `check_gauge.py` | Cocycle and chart, exact integer aliases, signed pilot tests, dyadic lifting and a serial noisy finite-ADC pilot stream | Real clock acquisition |
| `check_mixing.py` | Adaptive Gaussian energy and posterior quadrature, conditional unread variance, signed interpolation through 32,768 modes, packet packing and four-reference correction | A typical band-limited receiver or uniform convergence in aperture |
| `check_rotation.py` | Within-cell KL chain split, overflow curvature and projected moments, ordinary two-mode calibration over 65,536 groups and a separate flag-conditional test | A uniform finite-resolution equivalence between full and raw records |
| `check_nyquist.py` | Unitarity and Lipschitz bound of $U_n(w)$, three-convention interior KL convergence, zero-exterior nonzero-shift `(13ac)` $3m$-halo inverse, Laguerre $w=3s$ restoration, finite G11 adaptive tree coupling, $K_0$ partition, cross-zero ADC binning and list contraction | A polynomial-time encoder or an unrestricted linear-range aperture $U_n=\Theta(n)$ |
| `check_blind.py` | CRT reserve geometry, adaptive finite phase masking, conditional high-amplitude draws and raw-ADC anchor fits | A literal archive with an astronomical number of rows |
| `check_orbit.py` | Gaussian validation, additive configurations, adaptive load pinning and independent completion comparisons | Uniform probe costs from finite simulations |
| `check_quantization.py` | Rational slope algebra and direct Gaussian cell quadrature, including the $a=1$ endpoint, G6 saturation, and G2s raw three-chip design | A uniform remainder valid for every ADC |
| `check_clearance.py` | Reversible grid perturbations, predictive differences, finite clock ranks and half-reveal dependence | Numerical solution of every finite WZ program |
| `check_edge.py` | Oscillatory sign kernel, polynomial energy, padded paths, exact finite list sums and Erlang tail quadrature | A matching converse for arbitrary adaptive depth in the shrinking band |
| `check_packets.py` | Truncated Gaussian energy derivatives through dimension 512 and a history-dependent packet information decomposition | A chain rule for overlapping local trees |
| `check_gaps.py` | Sparse phase characters, direct exponent oracle, attenuation and Gaussian rank-dependent fade integrals | Finite-bit completeness or pathwise maxima without a floor |
| `check_stream.py` | Matrix exponential hold, complex flux, eight-layer covariance and contraction, comparison with a separate ODE solver, large-angle reduction, mixed precision, blind triplet completeness and text bypass | Text or RF performance of a checkpoint |
| `check_integer.py` | S9 rational error budgets, BF16 words, carrier at tick ten million, high-precision cell comparisons and two integer storage modes | A ten-million-step integer replay, all-BF16 compute or measured device speed |
| `check_long_stream.py` | Two-scale, eight-layer, $10^7$-tick state-only replay, compensated BF16 storage versus binary64, with a short independent implementation comparison | An all-BF16 execution or a hardware timing measurement |
| `check_hardware.py` | Full finite probability product law, both filter orders, stationary colored noise, loop and tensor invariants, perturbation and null examples | Complete invariance of a classifier |
| `check_population.py` | Exact Gaussian-rational graph tests, disconnected-label ambiguity and explicit alternative factorizations | Validation that empirical moments are exact population inputs |
| `check_decision.py` | Unpowered three-way classification, exact alternatives, odd/even contacts, bad designs and strict rejection | A statistical decision from nearly equal coefficients |
| `check_oneport.py` | Physical interval test, one-port finite law, (56)–(57), sparse inverse over 1,027 nodes, singular and escaping branches, signed-band FFT | Continuity on all nearby data or recovery outside the chosen bands |
| `check_devices.py` | Symbolic shear identity, simultaneous factorization, exact rank-one and rank-two stage tests, whitening budgets, unitary mesh | A calibrated device model or a fast global minimum over many nodes |
| `check_peeling.py` | Signed fourth-order comparisons, positive-radius inertia, 50 independent dense subproblem comparisons, exact approximating paths and a 513-vertex gain exponent | A nearest fit at a prescribed radius or a measured-data power bound |
| `check_separator.py` | Rank-two cyclic slices, weak links, noncommuting complex pencils, full-rank Jacobians, local error bounds, FFT separation and derivative checks | Recovery of arbitrary transmit waveforms from one scalar channel |
| `check_sparse.py` | Structural cycles, complex lift, derivative, Newton basin, noisy and exact full-band FFT with up to 2,048 vertices | Uniform conditioning as bandwidth grows |
| `check_certificate.py` | Graph enumeration, integer inertia and upward bounds, unstable pivots, integer signature and angular registration regressions | Correctness of the supplied budget or exact support from noisy data |
| `check_scan.py` | All-bin off-grid CAF and fourth-only scan; cochannel single-complex-port real-source fixture through imbalance, filtering and colored noise | Decoding every unknown protocol |
| `check_trajectory.py` | Single linear FIR record, phase-staggered cumulants, exact time-state enumeration, pulse interpolation and crop terms | Unqualified consistency on nonstationary, nonergodic or unregistered data |
| `check_contract.py` | Assertion, scope, chapter and acceptance cross-checks | Mathematical correctness of the prose |
| `build_umt3_monograph.py --check` | Byte-for-byte reconstruction | External peer review |

### Reading the long-record results

There are two different duration checks. The S4 replay updates the 8-layer, two-scale system for $10^7$ consecutive ticks; it does **not** store an output sequence of that length or execute a language model. H5 uses a different $1{,}341{,}100$-tick synthetic record. It has a period-four power envelope on independent sign streams in two complex directions, with both emitters present at every tick, a conjugate image, a length-four noncircular complex filter, stationary colored noise and a deterministic periodic mean during calibration. For estimation it uses two staggered scales, not the unobserved true spectra. It freezes the orientation of the CAF loops at known branch references, not at a label inferred without registration.

In the latter fixture the maximum operator-norm projector error at twelve measured nodes was about 0.03982. On an interior length-4,093 crop, nearest-node projection had stacked relative contribution error about 0.05136. This uses the whole record for estimation and a subrecord for application; it is not a held-out evaluation. On the same physical fourth-order tuple, the relative operator error at $B=4$ was about 0.248; at $B=12$ it was about **1.143**. The latter empirical fourth spectrum was less accurate than returning zero. Larger windows change variance and are not monotonically better: in this example both population tapers already cover the whole filter span. The separation check uses the CAF pencil, not this noisy fourth-order block. No automatic confidence acceptance for that capture is claimed.

### Code map and failure behavior

* `stream.Stream.step`, `stream.BlindStream.step` and `gapcode.GapCode.step` are the bounded online APIs. `precision="feedback"` simulates a BF16 cast with higher-precision residuals. Raw mathematical models with ideal coefficient evaluations are explicitly separated from S4's additional binary32-work hypothesis.
* `integer_stream.IQStack` is a separate bit-specified implementation of S9. Use one stack per carrier. `Emission.row` gives remodulated interleaved real/imaginary numerators over $CD$ in (21i); `resonant` and `vernier` return rational pairs. Four BF16 words per real state are a **logical** storage format, not the physical memory usage of Python integers. A 576-tick three-scale fixture checks both modes and an 8,192-step single-cell trial demonstrates a stagnation floor. The ten-million-tick error statement for this code follows by proof, not extrapolation.
* `rank2.sample_moments`, `blocks`, `init_bases`, `Chart.solve` and `separate_frames` implement the I2–I3 pipeline. Arrays have axes (repeat, frequency, view) in spectral coordinates; `separate_frames` takes time-domain frames. A fixed local chart uses a fixed row ordering and a fixed number of differentiable Newton steps. `Chart.derivative` differentiates the selected root equations implicitly, not a discrete graph choice. Positive separation error accounting is in (31)–(33).
* `sparse_pair.separate_sparse` is the growing-graph alternative in I5. `SparseChart` stores the selected complex rows. Its path is a diagnostic history at a fixed number of iterations. The linear-time inverse uses a structural leaf and cycle plan; the Python grouping dictionaries use ordinary hash-table costs. Sorted grouping gives the deterministic count in I5.
* `intertwiner.diagnostic` implements I6's optional dense measured-data test, conditional on the model and an input budget; `signature.signature` computes H4 on a declared support. Floating singular-value proposals are not interval computations: the positive decision and any offered error bounds go through `rigorous.postcheck` using I6e. `registration.py` implements angular parity on already identified parts. The integer operations in `signature.reduce_integer` are exact, but evaluating logs and complex phases is numerical.
* `population.classify` is an exact linear-algebra auditor for Gaussian-rational pair lists. Use only on consistent, complete selected population blocks as defined in I1. Passing a common mixing witness checks simultaneous diagonality; without one the answer is explicitly conditional on compatibility. `scan.collect` and `scan.scan` implement the different flat-steering contract of I4.
* `decision.moments(n, caf, fourth)` and `oneport.moments` are the three-way I9 and I11 interfaces. The latter uses H6's common physical constraint. These take exact off-diagonal CAFs and selected fourth blocks **without** a steering witness or measured powers. Integer vertices count from zero. A fourth block is a four-by-four matrix in positive-pair by negative-pair order. Non-rational data are not rounded into a classification. `portchart.Chart` implements (63)–(64) with a supplied regular center and rank choices. It outputs a residual over **all** pair equations relative to the center input scale. Floating cancellation and conditioning guards can abstain and are not proofs of rank. `split_real_port` returns only the projected signed bands.
* `devices.single_stage` is the finite Gaussian-rational input/output match of (66), not a transitive classification. `devices.whiten` and `grid_cost` handle the different problem (67); search tolerance does not include floating error. The non-grid tensor products preserve the exact dyadics of the working maps and arrays until final output rounding; the eigensolver and batched grid search remain numerical. The number of trials is capped before allocation.
* `peeling.classify` takes the I9 input with **one** presentation per symmetry orbit. It gives the exact, zero-distance incompatible or positively separated case. For the first two, `point(z)` constructs the (70)–(71) path at rational $0<z<1$ with $h=z^2$. The separated case supplies an obstruction subset for `excludes(w, delta)` or the optional capped dense search `certificate()`. No floating rank tolerance is used. Exact path evaluation can involve radicals even when the decision uses only rationals.
* `trajectory.estimate` processes one (time, 2) array on a specified period and spectral grid. `trajectory.loop_projectors` uses supplied H2 loops with local root references. `pencil.oriented` checks numerical branches and defects, not statistical confidence. `trajectory.split_crop` accepts globally ordered projectors on a uniform periodic grid and applies (45) with nearest-node extension.
* The exception `rank2.Unresolved` means insufficient or incompatible **numerical** information. No heuristic rank tolerance is a proof of equal laws. A noisy empirical interpretation requires an externally justified error budget. I3 assumes known centering and independent repeats for its probability bound. H5 allows estimated means and a different dependence contract. They are research references, not an automatic RF deployment decision.
* The spherical archive uses potentially exponential tables. Its rate and probe bounds do not imply an efficient encoder. Arithmetic complexity claims concern the stream and the stated separation operators, not the general coding existence proofs.

### Offline reading and transport

The canonical text is `UMT3_CONTINUOUS_GAUGE_MONOGRAPH.md`. Its companion HTML is an offline, script-free reader with embedded MathML, equation numbers and linked contents. Long displays scroll on narrow screens. It can be regenerated with `python -X utf8 -B repro/build_reader.py` or compared with `--check` using Pandoc 3.8.3. Pandoc is **not** needed by the main verifier, which checks the archived reader bytes and its embedded book digest. Public reference links are optional, not dependencies. The deterministic portable ZIP consists of the receipt's inventory plus the receipt itself, without local launch logs or upstream files. `python -X utf8 -B repro/package_umt3.py --check` checks that outer archive beside an original release; the unpacked tree needs only the main verifier.

### Context and provenance

The original [Gated Delta Networks](https://arxiv.org/abs/2412.06464) motivate the gate-plus-delta terminology; (14)–(15) specify the exact family analyzed here. The fixed external baseline is enumerated in M0. Public background for Gaussian side information, the information–estimation derivative, spectral correlation and non-unitary diagonalization is linked next to the relevant chapters. None supplies a black-box proof of the new model-specific conclusions. No global priority, external blind review, Lean verification, training outcome or over-the-air test is claimed. The three independent review rounds below are **AI referee checks** of derivations and code, not independent experimental replications.

<!-- source: stages/M4_audit_pass1.md -->

## M4. Independent skeptical audit · pass 1

**Method.** Three separate read-only AI reviewers (`audit1_m1`, `audit1_m2`, `audit1_m3`) were asked to reconstruct the arguments, try to break them and check the relevant programs. The same three reviewed additions to their tracks in follow-up passes. They had no editing role. A preliminary locality review (`preflight_w`) is **not** counted as a second round. This ledger is the author's synthesis of the returned findings and dispositions. Results of ad hoc reviewer calculations are distinguished from the durable scripts. These are not votes on the truth of a theorem, outside peer review or a proof assistant certificate.

### Reader 1 · baselines, coding and physical statistics

* **Hypothesis leak.** A tap angle serving as “metadata” might encode the entire source. A random spreading design could invalidate an averaged chip bound. G1 now fixes clock spacing, mask and ancillary law, prohibits source-dependent side advice and uses independent questions and erasure directions. W uses a deterministic chip envelope across the design. The encoder/decoder access distinction is explicit in J, J0, W and the later blind experiment. No unfinished binary or checkpoint tail is used.
* **Core calculations.** The reviewer rederived the W1 heat factor for a proper complex noise convention, W2's adaptive martingale sum, W3's enhanced conditional comparison, the W4 rank-repair bound and the W5 Gaussian bridge. The conservative constant 9 is sufficient. An independent nonlinear sign archive at $s=0.8$ gave enhanced mismatch $0.0154751$ below the bound $0.0561923$. Checks include `check_archive.py`, not just a Gaussian test-channel substitution.
* **Critical band.** W6's gamma energy is for the **conditional augmented** experiment, not a likelihood after marginalizing the latent word. Dummy variances also change. The review checked the complex second moment, shifted Legendre endpoint factor, choice of damping before approximation degree and time-sharing depth. Independent polynomial checks included degrees through 31; switched-path complex quadrature discrepancy was about $3.4\times10^{-16}$. W6 now specifies the real interval, and J0 requires iid copies. No claim of matching logarithms throughout the shrinking band follows from the exponent.
* **Mesh and archive.** Q1 states the variance scope of the cutoff and fixes $P,u$ before taking the ADC limit. Q3 now centers the residual under the original within-label law **after** matching, not conditionally under the auxiliary matched Gaussian. The $a=1$ boundary coefficient is separate. `check_quantization.py` evaluates Gaussian-cell quadratures and the independent joint-law algebra.
* **Physical resources.** G2 originally needed a growing pilot stock for full decoding, including the final baseline outside the data interval. This is specified, not a free reread. Perturbation moments are block averages with one calibration per block; a single nuisance-blind map is assessed uniformly. G2s removes the replica bank in a *different* serial design. Its review checked the last-lag aperture, disjoint edge coloring, within-group cube-root ambiguity, midpoint bias and synthetic variance. The source centroid remainder is included in the common bound; full and local decoders share all index parts. Independent three-chip quadrature led to a durable raw-ADC slope check approaching $0.145761$ and the serial test in `check_gauge.py`. No finite-$\Delta$ equality with the uncalibrated minimax endpoint is inferred from asymptotic agreement.
* **No pilot port.** The G5 review independently tested the disjoint modular layout, triangular phase cancellations, activated row paths and pre-ADC conditioning. The repair now conditions on both reserved source labels and reserved observations, *not* the entire archive; correction noises are integrated out when comparing the law seen by the W rule. The local phase fit now has an explicit power event, clipping and the same normalization as `check_blind.py`. A separate-residue selection option reduces simultaneous flag requirements.
* **Global orbit loss.** The reviewer verified the held-out Gaussian copy, $l\cdot n$ harmonic normalization, conditional mean smoothing and additive-configuration rare-event argument of O1–O2. An independent two-coordinate parity-label heat calculation had derivative discrepancy below $2\times10^{-13}$. The final ADC proof uses a conditional eighth-moment estimate even for unbounded output words. `check_orbit.py` checks the validation splitting coefficients, single-label heat identity and additive configurations against spectral moments.
* **Inside the clearance layer.** Follow-up review of Q4 checked the conditional total-correlation identity, extreme-source-near-compact bound in the reversible perturbation, and passage to both orders of the centered limits. In an independent five-row parity example the normalized total correlation was about 0.0981083, and the half-reveal information 0.0977695. At a source magnitude of 100 the tested localized chi-square divided by the step squared was below $10^{-4973}$; global replacement need not be safe that far into the tails.
* **Recoding and noncompactness.** In O3 a nine-row load test caught a fixture whose terminal maximum was four with threshold three. The stop rule and target touches now have an explicit regression, with recomputation after each reveal, terminal maximum three and sampled-pair TV about 0.0617284. In G6 the cutoff, timing guard and minimax order are explicit. The reviewer checked the saturation entropy obstruction and the source-only slope independently.
* **Shrinking improvements.** The W7 reviewer checked the scalar estimate with 320-node quadrature down to slack $10^{-18}$ and required explicit conditioning across both races. W8's plant makes the list and auxiliary jointly singular; the proof uses neither their mutual information nor an exact lossless transmission of real values. An independent Gaussian list experiment with $m=18,N_0=34$ found $D_*/m\approx0.04236$, gain with the half statistic 0.02699, Bayes gain 0.08299 and block leakage 0.18408 below the Jensen bound 0.30787. A 200,000-trial finite clock check including support holes gave empirical joint TV 0.00163. These are ad hoc simulations, not proof. Both independent reviewers found an ineffective double-precision comparison of the rate margins at tiny slack. `check_edge.py` now compares **scaled** excess rate and distortion, using `expm1`.
* **Dimension and packets.** The W9 reviewer verified the Gaussian score and generator signs, the entropy penalty for large inputs and the backward argument **only at high logarithmic slope**. Independent integration on five atomic mixtures, including an atom at 150 of mass $10^{-6}$, gave derivative and strip-identity discrepancies below $9.1\times10^{-13}$. A positive slope derivative in a low-slope example rules out the shortcut of unconditional log-convexity. The review prompted the conditional example showing sharp dimension dependence.
* **Branch quadrature.** A 15-node Hermite rule put an atom at the decision boundary in the numerical packet example. This biased the gain by about 1.05% despite an accurate chain KL. The corrected `check_packets.py` splits **only** the branching variable into two half intervals with 26 Legendre nodes each. Its relaxed history-dependent packet gain changed from about 0.0012666984 to 0.00128014017. It is not asserted to be a hard depth-two code. The corrected result and W9 text were rechecked.
* **Mixing and shared references.** G7's masked energy, prediction and energy replacements were checked also with a threshold-sign archive: posterior discrepancy $9.1\times10^{-16}$ and seven sampled residuals within 1.29 standard errors across 162,000 trials. The reviewer supplied the scalar projection append argument now proving the W lower order at every fixed unitary. An adjacent-bit sign construction through 1,024 gave at most 0.4363 column mass in the strongest quarter. In G8 both reviewers found an overbroad TV statement: it is false if the independently generated correction noises are included in the joint transcript. At exact gain two the KL against independent standard synthesis and ideal noise would be $\log4$. The comparison now integrates out these draws, separates the shortage event, and fixes the row count before taking the length limit. The large-flag proof is asymptotic: the review estimated only $7.1\cdot10^{-7}$ expected successes among $\sqrt q$ triples at $q=2^{40}$ in that example.
* **Growing-unitary ADC.** The reviewer checked the conditioning in (13u) and obtained discrepancies below $4.6\cdot10^{-15}$ in a four-real-axis integration. The Q5 projected-moment lemma now states independence of the calibration from ordinary symbols, labels and all ordinary noises explicitly. Both reviewers requested actual payload phase extrapolation in G9. It is proved for both fits and tested in `check_rotation.py`, including both modes from the same noisy pair. A separate 131,072-group calculation including guard endpoints and a stationary group ramp produced maximum payload phasor error 0.06292. The review found that an unweighted quadrature-array norm shrank with increasing quadrature order even for the same posterior. We now check the posterior mutual information, about $7.1594\cdot10^{-7}$ in the selected two-real-axis rectangle, with two quadrature orders.

### Reader 2 · causal operators and precision

* **Actual contract failure.** The numerical stream accepted complex row weights such as $(0.7+100i,0.3-100i)$, outside the convexity proof, and a reviewer fixture reached row norm above five. It now rejects complex, nonfinite and nonstochastic matrices, copies and normalizes permitted rows and validates clock grids. `check_stream.py` includes the rejected case and a caller-mutation check.
* **Clocks and readouts.** A nested pair of clocks alone did not test a fractional origin. A second nonnested $\sqrt2$-ratio fixture compares off-tick samples against an independently integrated trajectory. S2–S3 now separate matched histories, missing prehistory and continuous carrier representatives. Sparse bank work and the actual dense scale implementation are costed separately; a bilinear error with two perturbed factors retains the product of errors.
* **Rounding.** Keeping a BF16 word with a higher-precision residual is not all-BF16 execution. The split binary32 check and an explicit coefficient/work interface were added separately from the long binary64-work comparison. The review checked the absolute subnormal term, rotated residual, the slow-cell charge (about 0.02446 before propagation in the stated example) and the strict inactive native call. `check_long_stream.py` computes the full duration, not a theorem by extrapolation.
* **Blind front end.** Raw continuity need not imply piecewise continuity after zero normalization; $\sin(\pi t/a)e^{i/t}$ extended by zero at the origin gives a counterexample for lag $a$. S1 permits bounded measurable driving and absolutely continuous solutions. S6 states exact-arithmetic completeness, same-unit noise accounting and a unit bound per feature. The reviewer found that taking a Python maximum over component scales could ignore an imaginary NaN and mutate the ring. The repaired code rejects before mutation. Tests include NaNs, the underflow collision at relative magnitude $10^{-200}$, reconstruction using only the invariant for the second magnitude and an independently indexed ring oracle.
* **Product reduction.** Independent high-precision evaluation of 3,010 parameter pairs put the largest tested preconversion phase discrepancy near $2^{-253.1}$. The analytic statement is the weaker uniform bound $2^{-241}$. Clipping roundoff just above one is charged separately and the decay exponent is capped above 800 to avoid overflow inside the faster pole.
* **Gaps and fades.** For S7 the reviewer independently injected a $2\cdot10^{-6}$-radian bias per phasor operation over 1,500 random streams. The worst weighted error was about $3.84\cdot10^{-6}$ below $4\cdot10^{-6}$. The arithmetic and support contract now makes the amplitude roundoff exclusion explicit. Both reviewers found a fragile strict quadrature comparison in S8: at rank 3 and $q=10^{-7}$ the analytical gap of about $8.33\cdot10^{-23}$ is far smaller than the quadrature uncertainty. The checker now compares the analytic integrals at 75-digit precision, treating ordinary quadrature only as a tolerance test. In reviewing (21f), the reviewer also corrected a denominator in the rank-two/three lower example: at noise amplitude one the perturbed total can reach 24, not 17.
* **Bit-specified backend.** S9's first reviewer independently checked 3,960 row updates per format against high-precision laboratory coordinates (maximum discrepancy 0.002003 rounded up). The raw clock product, turn and squared clipping numerator are bounded by 4,352, 2,307 and 4,324 bits respectively. Ten million modular clock updates alone at extreme parameters gave final phasor error below $0.851/C$. This is not a ten-million-step integer neural replay. A counterexample using an integer subclass bypassed the exact-integer input check. The scalar types are now restricted before conversion. The stationary example specifies $v=+1$.

### Reader 3 · hardware, moment geometry and inversion

* **Population versus samples.** H1 now spells out process measurability, finite filter measure, augmented stationarity and the pseudo-cycle counterexample. H3 distinguishes a point null, loss on positive measure and loss of a bounded inverse. I3 requires repeat-level independence for its probability bound. I4 includes the missing-wrap MA(1) leakage $|\rho|/F$ and uses accumulated raw moments before subtracting pair products. No colored PSD assumption is promoted to a fourth-order guarantee.
* **False positive in exact mode.** Two independent identified triangles were spuriously linked by the algebraic zero $1-i+i(1+i)$. `population.py` now reduces exact real and imaginary parts before structural tests. `check_population.py` covers that case, a true $10^{-60}$ contrast, rotation/shear alternatives and disjoint labelings.
* **Continuity failure.** A unique best bin did not prevent the principal square root of $(x+i/4)^2$ from flipping the ordered sources at $x=0$. I4 and `scan.py` now use a reference root in a half-plane chart for ordered results. `check_scan.py` verifies both sides. The root derivative of I3 is distinguished from finite unrolled iterations.
* **Sparse system.** The reviewer checked complex row pairing, two-edge cycles, structural rather than thresholded endpoints, and reversal. A 36-edge ill-conditioned cycle admitted finite pivots but had relative residual about 0.114. `sparse_pair.py` now checks rowwise backward error on every solve, including derivatives; `check_sparse.py` contains the case. This is not a bound on conditioning.
* **False zero error bar.** An approximate projector $\operatorname{diag}(1+h,-h)$ is a scalar perturbation of the corresponding traceless involution, invisible to a homogeneous residual. I6 and `intertwiner.py` now subtract the trace and pay for the squared-involution defect. A three-vertex incompatible input with a positive *smallest* singular value is rejected, not treated as a passing list. Necessary compatibility checks are not sufficient. Repeated fourth slices count four times in squared error.
* **Large integers.** A 55-vertex incidence list produced the phase exponent $-2^{53}$, for which evaluating $(-1)^n$ via a floating complex logarithm corrupted an exact sign symmetry. The repaired H4 evaluator handles axis phases by integer arithmetic, uses integer squaring otherwise and abstains on excessive exponent sensitivity. `check_certificate.py` verifies this example, the I6 repairs and a four-vertex enumeration: out of $5^6$ lists, 15,104 were connected, 7,260 identified by both the pencil graph and linear nullity tests. The reviewer also cross-checked 535 random connected graphs. These are finite diagnostics, not interval arithmetic.
* **Irregular bands.** The I7 reviewer tried 1,200 irregular angular registration cases (810 incompatible, 166 unique, 224 ambiguous). Integer coordinates translated beyond $2^{53}$ exposed a loss of node spacings. `registration.py` now differences exact rational coordinates and rescales whitening inputs; the numerical comparison still does not decide a mathematical tie.
* **Positive gate repair.** In the I6e stress example two products rounded to the same result when their *difference* had to be retained. It gave a zero residual but nonzero projector error. The replacement positive check uses exact integer Gram forms and inertia, rational square-root bounds, and upward final conversion. The reviewer independently cross-checked 32 complex Gram forms and 96 inertia evaluations. A second issue was an underflowed input `Fraction(1,2**1076)` silently becoming zero. Interfaces now enforce the binary64 scalar contract, not implicit conversion of a budget. Negative tests and exact thresholds were retested.
* **Single trajectory.** The reviewer independently verified the staggered-window identity, noise cancellation, full preceding-time terms and power-constrained countermodels. A physical rotation example preserved the required spectra to about $1.54\cdot10^{-15}$ with projector difference 1.567. In 280 crop tests the worst ratio to (45) was below 0.185. Both referees caught that the median confidence condition is a **lower** bound on the group count. Choosing as many groups as windows destroys every centered statistic. H5 now specifies the smallest admissible odd count for the stated growth rate, and the implementation rejects singleton groups.
* **Numerical square roots.** Squaring a NumPy integer reference of 5,000,000,000 overflowed before the loop branch was evaluated; one returned matrix had idempotence defect 0.18446744. The branch now uses the phase of a converted scalar, scales the pencil before squaring, screens near-scalar cases and checks the result. The same chart logic is used for the all-cycle scan. This is a numerical rejection rule, not the positive population proof of I6e.
* **Integer ADC arrays.** The follow-up caught an integer product formed before adding to a complex accumulator. In a two-tick int16 model the last diagonal of the CAF should be −19,750, not 4,826. `scan.collect` now converts per batch before contractions; `rank2.sample_moments` converts the supplied spectral sample array before forming any products. `check_scan.py` compares both paths with a complex128 reference.
* **Three-way test.** For I9–I10 a separate dense real-kernel calculation agreed on 255 exact lists (200 incompatible, 46 ambiguous and 9 unique). The referee also checked 60 quadratic-gate cases and 354 fourth-order designs including repeated slots. Perturbing a Jordan example by $10^{-100}$ could make the list identifiable: incompatibility alone does not imply a positive radius. Exact mode had accepted a floating zero after conversion. Gaussian-rational parsing now rejects approximate and Boolean scalars before algebraic simplification.
* **Physical one-port restriction.** H6, I11–I13 were rechecked with 625 single CAFs, 125 Hermitian self constraints and dense fixed-parameter calculations on 130 other lists (81 unique, 49 ambiguous). At a diagonally rescaled double root with $k=5\cdot 2^{-23}$, cancellation had given a spurious root pivot with inverse about $1.07\cdot10^9$ despite an exactly zero tangent residual. The revised `portchart.py` checks scales **before** cancellation and screens tiny dense singular values. A follow-up tested 2,408 other double-root scalings. The referee supplied the escaping-parameter counterexample (64a); `check_oneport.py` also verifies (56)–(57) at a double root, and now uses a range-safe all-block residual including a $2^{-600}$ bridge.
* **Device domain.** The referee checked H7's word factorization and 500 one-stage problems (182 feasible). H7 now requires extra stages to be smooth invertible for the reverse implication. Both reviewers caught that reusing an exhausted iterator could set H8's mesh allowance to zero at a strictly positive trial distance for equivalent lists. Budget evaluation also lost a true $2^{-40}$ radius to intermediate underflow. We use the materialized pairs, range-safe norms and rational scaling between floating norms, check shapes and reject nonfinite whitening output. `check_devices.py` includes these failures. The heavy-tail Cauchy example contributed by this reviewer explains why completeness for formal arrays is not asserted on the realizable subset.
* **Closure and growth.** Reviewing I14–I16, the referee formed real equations from full tensors, enumerated nonempty subsets and tried *all* supported deletion layers on 92 small cases rather than assuming the maximal layer. The outcomes (33 separated, 24 exact, 35 boundary) agreed, as did 60 signed quadratic postchecks (24 positive). A 14-node mixed example included four levels in one tensor, repeated vertices and an independently normalizable long chain. The two variants had exponents $7/2$ and $3$. Slice counts now include zero inputs; exact arithmetic work is not symbolic simplification time.
* **Follow-up on H8.** A rank-one power with diagonal $1,81$ and cross entry 9 passed a scaled numerical positivity test. A power contrast from $2^{900}$ to $2^{-1022}$ zeroed a nonzero fourth-order output by intermediate underflow. We now screen near-zero eigenvalues and check the whitening residual. The non-grid action uses the exact dyadic products of its **numerical** maps before final rounding. These tests are in `check_devices.py`; they do not certify exact whitening by eigendecomposition.

### Disposition

Pass 1 changed hypotheses, proofs, numerical rejection logic and test coverage. The remaining qualifications concerning limits, observation lists, noise models, arithmetic and real captures are substantive; a green test output does not remove them.

<!-- source: stages/M4_audit_pass2.md -->

## M4. Independent skeptical audit · pass 2

**Method.** A second set of AI reviewers, `audit2_m1`, `audit2_m2` and `audit2_m3`, inspected the derivations and programs independently of the first reviewers. Each worked read-only, provided objections and test results, and had no editing role. Supplements went back to both sets for review. The following is an editorial record of findings and changes, not a transcript. Some reviewers' calculations used independent test programs in memory; numerical values here are their reported stress cases. The reproducible, assertion-enabled regressions are mapped in M5. The two rounds share the same underlying AI model family. They are not independent scientific peer review or formal verification.

### Independent reader 1 · archive and gauge

`audit2_m1` rederived the permutation count, heat derivative, W2–W3 adaptive and rare-event changes of measure, W4 global rank repair, bridge simulation, W6 analytic lower bound, Q coefficients, gain and timing results and the two global-orbit reductions. The review explicitly checked that the O2 selector was not inserted into the W2 background. Ad hoc checks included 50,000 adaptive cross-group paths with direct versus predictive log-likelihood discrepancy below $9\times10^{-15}$, 4,950 rational J coefficient tests and 117 polynomial-versus-sampling configurations.

* **Estimator mismatch in a certificate.** With two rotated correlated chips the old script used two marginal centroids rather than the *joint* cell centroid of Q1. For the $.35$-wide example the real-axis means are about 0.172269 and 0.182681, respectively. Agreement of the final risk slope did not test every intermediate formula. The marginal calculation is now explicitly an alternative. Direct bivariate rectangle integration for the joint centroid checks its energy deficit and regression before testing the risk expansion.
* **Saturating cutoff.** G6 requires a finite cutoff at each mesh, independent of the gain range but growing on refinement. At a permanently fixed ±1 clipping level a nonvanishing tail loss can dominate even the source-only frontier. The formula now states the lower growth requirement explicitly.
* **Order of the orbit test.** A four-position pair with one shared zero has *zero* degree-two additive discrepancy but positive degree-three discrepancy. This is now a regression in `check_orbit.py`. The order in O1 must be chosen for a specified separation; no single fourth-order statistic is claimed to distinguish all ramps.

* **ADC and aligned frontiers.** A 24-point per-axis two-chip integration agreed to about $1.31\cdot10^{-14}$ on the joint-cell quantities. At mesh 0.08 the fitted risk coefficient was 0.1237704 against a limit about 0.12403. Follow-ups tested Q4 on 12 finite channels and 384 subsets (entropy discrepancy at most $3.11\cdot10^{-15}$), 30 reversible grids and 240,000 clock trials. The O3 simulation and stop rule were checked on 81,920 biased noisy states, 320 stops and 15,680 pair-law comparisons. The degree-three separation in the shared-zero regression is $9/128$.
* **Critical gain.** W7 was challenged with 36 posteriors, 1,920 paths and nine finite-partition rate tests. In W8 an independent gamma–normal mixture integration recovered 18 list quantiles through $p=10^{-40}$ and a maximum normalized softplus of 1.32202715 in the shipped settings. A small-correlation stress case showed why the fixed compact correlation range matters. The reviewer also verified 48 finite list laws (4,176 outcomes) with repeated decoys. The minimum Bayes gain was $0.663D_*$, compared with the proved $0.5D_*$ for those scalar tests. The review contributed the absorption step combining W7 with the list construction in (12p).
* **W9.** A separate audit checked the constants for real versus proper normalization and the conditional chain rule for a single predictable disjoint schedule, not for overlapping per-question trees. The reviewer tested 50 input laws and 250 parameter combinations, obtaining maximum derivative discrepancy $2.60\cdot10^{-11}$ and curvature discrepancy $3.97\cdot10^{-8}$. A point input at four with $t=0.2$ gave $H''\approx-6.5893$ using the program's taper, reinforcing the need for a high-slope condition. This reviewer independently located the weight 0.3182595 on the old quadrature's branching tie. Half-line quadrature and an independent power series now agree on the packet gain about 0.00128014017 (KL 0.00119092885, full gain 0.00150418022).
* **Adaptive mixing.** G7's fresh-measurement argument and G8's shared-reference calibration passed a separate 140,000-query complex stress (largest standardized residual 1.64) and 24 shared-reference double-packet cases (largest conditional noise covariance residual $2.89\cdot10^{-15}$). The reviewer found the same synthesis-tape error: at exact gain two retaining the draw gives real-axis correlation $\sqrt3/2$, not independence. This is now an explicit regression. The two originally duplicated equation tags were separated. Optimizing the enhanced-noise split in G7 as suggested gives the coefficient $b^2/(\sqrt b+\sqrt s)^2$; this is optimal within that calculation, not an asserted optimal constant over all converses.
* **Rotation and quantization.** The reviewer checked (13v) in 1,469 ordinary and 1,469 one-sided overflow examples. In G9 the earlier calibration by very rare constant-label runs is replaced by two bounded cross moments from **ordinary** short pairs. The review checked this normalization, the order of conditioning, the dependence-graph variance and the hard cap. An independent 131,073-group example with four carriers differing by $\pi/2$ gave payload chord errors at most 0.04061 locally and 0.05798 on full fits, even though the group ramps coincide. The explicit tick-2 and tick-3 formula and regression now guard against choosing a fourth root from the ramp alone.

### Independent reader 2 · streams, baseline and release

`audit2_m2` checked the exact hold, contraction, reference-free triplets, work/rounding interface and actual replay. An independent bit-pattern oracle covered 65,278 signed BF16 interior halfway cases and neighboring values; 300,000 sampled binary32 residuals were exactly binary32 representable. Additional nonzero-history and alias tests reached about $1.4\times10^{-14}$ error. The M0 internal inventory had 23 EM records and two binary records; this reviewer did not consult the upstream checkout.

* **Missing hypothesis.** The bound in (18) is not true for an arbitrarily large common initial state even if the initial *discrepancy* is zero. With initial row $(0,10^8)$, $T=1$, $h=.001$, carrier difference $.001$ and no input, the first difference is about 99.90 rather than at most .010003. S2–S4 and S6 now specify the reference-history norm contract.
* **Finite arithmetic.** At $h=1.5,\nu=2^{53}+2$ the ordinary product has an exact one-radian error. This is not a violation of exact covariance; it violates the coefficient interface. The implementation now avoids an inexact large product in this path and explicitly separates supplied rotation error from the BF16 bound. The input clip was also repaired to avoid overflowing before clipping, with explicit rejection of complex-valued real parameters and type-erasing object arrays. Returned state ownership is documented. The short tests include these adversarial inputs.
* **Reproducibility.** A malformed historical receipt containing `DID NOT PASS test` and incorrect arguments could pass a substring check, although the independent live rerun still failed closed. The receipt check now validates argument lists, version metadata, literal assertions and anchored success lines. Package verification checks file list, bytes and CRC, not a claim of cross-compressor identity. Baseline comparison, the exact monograph rebuild and the portable run remain distinct checks.

* **Regression follow-up.** At 875-digit working precision the reviewer checked 856 extreme phase products with maximum preconversion discrepancy about $6.47\cdot10^{-77}$. The earlier carrier problem had a state discrepancy about 0.308; after repair it was about $7.24\cdot10^{-15}$ in that trial. The per-suite receipt prefixes are now bound to the actual task and a separate failure line is rejected even next to a valid success line.
* **Silent gaps and deep fades.** An integer oracle for 6,859 additional shifted-support characters and a $10^{-6}$-radian injected product error test agreed with (21c). For S8 the reviewer obtained the sharper coefficient $16/81$ and suggested matching rank-two and rank-three examples. These now have explicit proofs in (21f) and its sequel. Independent continuous-angle integration gave normalized rank-one power loss 0.1973196585 at log inverse noise amplitude 115.
* **Integer arithmetic follow-up.** Independent S9 tests checked 40,192 BF16 points and midpoints, 30,000 residual encodings, 4,000 radial clamps, 420 rational cell comparisons, 840 lower-layer drives, 1,335 phases and 1,116 decay values. In 8,320 extreme-coordinate comparisons, the maximum row, Hermitian and Vernier errors were below 0.00191, 0.00114 and 0.00029. Both readers caught an integer-subclass coercion. Radius sharpness is now explicitly for the ideal unlimited horizon. The second reviewer improved the four-word lost-row bound from $(2/5)2^{-32}$ to $2^{-36}$ by the sequence of absolute half-spacings. This lowers the corresponding worst-case bound from 0.00624 to 0.00527, with a rational test in `check_integer.py`.

### Independent reader 3 · moment laws, sparse inference and smooth bands

`audit2_m3` reviewed H1–H4 and I1–I7. Ad hoc checks included 175 symbolic rank comparisons, 958 random nonempty CAF graphs (630 passing), 350 true mixed second/fourth-moment fixtures and 100 integer-geometry trials. In 700 angular order trials with all point pairs, 447 were inconsistent, 97 unique up to global swap and 156 ambiguous. The parity algorithm agreed on all.

* **False numerical bridge.** Squaring large numbers in a Frobenius norm turned a $10^{155}$ contact into infinity beside $10^{160}$ self blocks and a $10^{156}$ error budget. Residuals near $10^{-180}$ could become false zeros. The revised diagnostic uses range-safe norms and rejects unsafe intermediates. Both cases are regressions.
* **Notch order.** With $D=\operatorname{diag}(0,1)$, $DM$ hides $M^{-1}e_1$, but $MD$ hides $e_1$. H3 now specifies the support including the mirror leg. A notch at the original carrier alone need not remove the image.
* **Selected versus full rank.** In a three-node example the full lifted Jacobian had least singular value about .702, while a first-encounter subset had about $7.1\times10^{-9}$. An entry perturbation of $10^{-8}$ could give order-one projector error. A small linear residual is not a model-fit certificate. I5 requires (31) on the **selected** system; the code distinguishes an unscreened candidate from acceptance with an external budget.

* **Exact postchecks.** Follow-ups checked 834 inertia results using characteristic signs, 80 Gram forms, 48 spectral thresholds, 2,500 rational root cases and 130 realizable tests at scales from $2^{-920}$ to $2^{900}$. An input budget $1/2+2^{-54}$ silently rounded down could certify an unjustified bridge. Complex, array and inexact scalar coercions are rejected; 18 independent invalid-input tests and the original exact certificate fixtures were rerun.
* **Long records and physically realized spectra.** New H5/I8 tests included 96 off-grid filtered cases (maximum discrepancy from the independent lag sum $6.21\cdot10^{-14}$), 288 full plug-in blocks and 119 signed-delay crop tests. The continuous pulse test now actually crosses a period boundary. A prehistory spike in a triangular filter gives both contribution errors exactly $N^{-1/2}$ even with exact full-grid projectors, so (45)'s crop term cannot be discarded.
* **Two silent numerical failures.** With a periodic mean of $10^{16}$ and no fluctuation, transformed phase centering gave false terms of order one. The within-group common-window subtraction cures that fixture. With the diagonal loop entries $2^{53}$ and $2^{53}+2$, subtracting half a rounded trace produced a spurious projector of trace about 0.293. The code forms opposite diagonal entries from a half-difference and rejects insufficient relative separation or malformed shapes. The crop and both failures are now in `check_trajectory.py`.
* **Unsigned lag arithmetic.** The second review of the repaired scan caught a separate pre-roll overflow: negating a narrow unsigned one or the signed minimum can change the lag. Both moment orders now take Python integer remainders **before** negation. `check_scan.py` tests eight integer types as well as huge signed Python integers. The repaired loop charts were independently exercised on 600 scaled cases and 272 continuous pulse tuples at a period crossing.
* **Unpromised compatibility.** For I9–I10 independent calculations on 136 lists gave 60 incompatible, 43 ambiguous and 33 unique; the reviewer checked 53 quadratic gates (33 exclusions) and 83 acquisition designs (42 possible). The stronger exact radius $1/6$ with weight $(1,0,0)$ in (47) was added. Seven NumPy scalar coercions, including a floating zero, now fail the exact API instead of masquerading as integer inputs.
* **One physical receiver.** Independent H6 and I11–I13 calculations matched 113 exact inputs (48 incompatible, 40 ambiguous and 25 unique). Of 100 local graphs 99 were regular and the rejected one had Jacobian rank two rather than three. Eight even/odd frame cases checked the signed-band restriction. DC and unselected frequencies really are lost. An extreme complex division had returned a finite zero lower off-diagonal, violating involution normalization. The revised chart rejects unsafe values and uses homogeneous scaling. Upon retest the scaled gain diagnostic for (64a) was about 0.389 from $10^{-270}$ to $10^{275}$. At $h=10^{-10}$ the true lower entry had magnitude $2\cdot10^{10}$ despite a small local residual. The code reports at most two exact witnesses, not the whole fiber.
* **Group and distance.** For H7–H8 the second reviewer checked 160 single-stage problems (97 feasible), 24 analytic one-CAF distance comparisons and 24 whitening perturbations. The exhausted-iterator mesh failure was independently reproduced with an exact zero quotient distance but trial cost about 0.424. A fourth-order budget with power floor $10^{100}$ should be $2\cdot10^{-100}$, not zero. Both are regressions after the fixes. Completeness is now stated with its domain, and the floating grid tolerance explicitly excludes arithmetic error.
* **Boundary classification.** For I14–I16 the reviewer independently compared 140 rank-line/order graphs (55 separated, 45 exact and 40 boundary) and all 55 fourth-slot orbits on four vertices at 15 nonempty subsets each. In all 825 cases the full-leg and signed-slice Gram matrices agreed. The reviewer tested negative and complex radical branches, a kernel with negative and null directions, and 15 strict gates. The survival factor in (77), the terminal half-power and the correction to the final round in (79) survived the review.
* **A second range witness.** H8 originally treated conjugate presentations of the same fourth array differently at power scales $10^{300}$ and $10^{-300}$, returning zero on only one. The revised dyadic action recovers both, and the code rejects unrepresentable final coordinates. This numerical safeguard is separate from the mesh and measurement budgets.

### Disposition and remaining uncertainty

The review altered several mathematical hypotheses and exposed implementation errors that otherwise survived favorable numerical examples. In particular, no tolerance has been assigned the meaning of an exact nullspace or a proof of non-identifiability. The timing guard, known labels, source and sensor model, powers, compatibility, centering, dependence and work precision in each theorem are part of the claim. Removing them changes the problem.

The critical-band logarithmic gap for unrestricted adaptive trees is not resolved here. The compact physical calibration statements do not give a uniform unknown-gain finite-ADC local constant through every boundary. The hardware experiments use synthetic data and explicit priors; no trained host, real RF capture, universal protocol classifier, or guaranteed finite-data ambiguity detector has been validated. A clean reproduction of the finite fixtures is useful evidence, not an extension of those scopes.

<!-- source: stages/M4_audit_pass3.md -->

## M4. Independent skeptical audit · pass 3

**Method.** After adding `G10–G12` (`stages/M1_nyquist.md`, `stages/M1_delay_range.md`, `stages/M1_delay_growth.md`, and `repro/check_nyquist.py`), three fresh read-only AI subagent referees (`audit3_m1`, `audit3_m2`, `audit3_m3`) audited each track independently against the prose, derivations, and reproduction scripts. As in passes 1 and 2, the referees had no editing role during inspection; this ledger synthesizes their findings, the code fixes and regressions applied in response, and the pipeline-sync items handed to release assembly. These are AI subagent audits, not external human peer review or a formal proof-assistant certificate.

### Independent reader 1 · archive, gauge and Nyquist delay (`audit3_m1`)

`audit3_m1` audited `G1–G12`, `J/J0`, `W/W4–W9`, `Q/Q2–Q5`, and `O/O3`, focusing on `stages/M1_nyquist.md`, `stages/M1_delay_range.md`, `stages/M1_delay_growth.md`, and `repro/check_nyquist.py`. All mathematical proofs and numerical claims in `G10–G12` held under line-by-line reconstruction and independent stress checks.

* **Ideal Nyquist boundary comparison (`G10`).** Verified strict unitarity of $U_n(w)$ for both odd and even $n$ and the sharp Lipschitz bound $\pi|w-w'|$, together with the circular tail bound $|p_n(t)| \le \min(1, 1/(2\|t\|_n))$ and uniform interior $O(1/H)$ orthogonality tail for $n > 2H$. Checked $o_n(1)$ convergence and KL equivalence across all three exterior conventions (periodic, independent-exterior, and zero-exterior) once boundary guards exceed $\lceil\sqrt n\rceil + \lceil U\rceil + 4m + 10$.
* **Layout-conditional W4 repair and 3-way initial selector (`G10`).** Confirmed single-block Q5 evaluation at deterministic true parameters requires no independence between reference triples and target halos, while global log-rank concentration conditions strictly on layouts (never on reference labels), yielding $O_m((1+H)/\sqrt q)$ footprint collision probability and $O(1/H)$ cross-covariance. Confirmed the dependent 3-way selector union over $\{d:|u-d|\le 1\}$ (at most 3 integers) charges $D_*$ once and bounds the error-event second moment via $g\ge 1$. Checked quadrant orthogonality $\zeta = 2/\pi$, the `(13ac)` no-restoration-noise variance inequality $1+(s+d_\Delta)/g^2 \le 1+s+d_\Delta$, and nonnegativity of $(f/d_{\mathrm{W4}}-\lambda\theta)^2$ in `(6)`.
* **Sublinear delay-range converse (`G11`).** Verified the Laguerre generating identity $P_j(Z)=L_j^{(k-1)}(\|Z\|^2)$, conditional variance restoration at $w=3s$ ($E[F_z(E/\sqrt s)\mid (N+E)/\sqrt w=Z] = F_{sz/w}(Z)$), the $a=2/3$ finite truncation $K(E)$ with fixed quantifier ordering ($\delta_0$ small before $A$ large), the pre-hit coupling variance bound `(13ab4)`, and all three collision mechanisms: the ADC envelope $B_\Delta$, the adaptive analog $2^k$ disk-threshold recursion, and greedy independent bad-delay subset extraction ($\Delta$-graph degree $\le k^2$). Independent 4D Gauss–Hermite quadrature verified the conditional truncation identity to $<10^{-8}$ with exponential $m$-convergence ($<10^{-3}$ by $m=30$).
* **Acquisition, windowing, and cross-zero ADC binning (`G12`).** Rederived the exact partition-of-unity normalization $c=3/32$ for $K_0(t) = c\,\operatorname{sinc}(t/16)^4$ via $2\pi c \cdot \frac{16}{3\pi}=1$ and exact band-limited Whittaker–Shannon interpolation on $\nu\in[-\pi/2,\pi/2]$. Confirmed $3A+5<T_\Delta$ holds automatically across all Q1 regimes since $g_{\max}\ge 1$ and $T_\Delta \ge \sqrt{200\log 2}\approx 11.77>8$. Checked the regime transition at $\frac{1}{2\sqrt\pi}\approx 0.28209$: small-$\mu$ sign biasing on $[0,\frac{1}{2\sqrt\pi}]$ and grouped intervals of width $w_{\text{grp}}=\Delta\lceil 1/\Delta\rceil\in[1,2)$ whose cross-zero pair $([-w_{\text{grp}},0),[0,w_{\text{grp}}))$ brackets $(\frac{1}{2\sqrt\pi},c_{\text{pos}}]$ with zero gap ($c_{\text{pos}} > \frac{1}{2\sqrt\pi}+0.14$ across 200 tested widths). Confirmed `(13ab10)` list contraction and stage scaling $\mathcal A_n$, plus an independent 12-frequency $W_0$ recovery test.
* **Added regression and pipeline-sync handoff.** Responding to `audit3_m1`'s coverage note on `check_nyquist.py` (which originally tested finite-sample `demod_fit` only on periodic `d_shift=0`), a dedicated `zero-exterior` end-to-end `(13ac)` $3m$-halo inversion and triple-extrapolation regression with nonzero `d_shift=3` and negative fractional offset `w=-0.65` was added to `repro/check_nyquist.py` and verified passing. `audit3_m1` also flagged blocking release-pipeline synchronization gaps (to be applied during release assembly rather than inside this audit): registering `M1_nyquist`, `M1_delay_range`, `M1_delay_growth`, and `M4_audit_pass3` in `repro/build_umt3_monograph.py`, registering `check_nyquist.py` in `repro/run_all_umt3.py` and `repro/check_contract.py`, updating `STATUS.json`, `UMT3_ACCEPTANCE_MATRIX.md`, `stages/M5_guide.md`, `stages/M5_reproduction.md`, and `README.md`, and rebuilding the monograph, HTML reader, and `repro/verification.json`.

### Independent reader 2 · streams and integer arithmetic (`audit3_m2`)

`audit3_m2` audited `S1–S9` across `stages/M2_streaming.md` through `stages/M2_integer.md` and `repro/stream.py`, `repro/gapcode.py`, `repro/integer_stream.py`, `repro/check_stream.py`, `repro/check_gaps.py`, `repro/check_integer.py`, and `repro/check_long_stream.py`. Verdict: **`PASS`** with zero mathematical, algorithmic, boundary, or prose-versus-code defects.

* **Suite and 10M-tick replay checks.** All four Track M2 certificates exited zero with assertions enabled, including the full-duration $10^7$-tick `check_long_stream.py` (`8 layers x 2 scales x 2 modes`, `max row drift=0.0013833`, `virtual max=0.2940310`, `final-layer first-coordinate mean power=0.034439`).
* **Exact rational (`Fraction`) precision budgets.** Independent exact `Fraction` evaluations confirmed the S4 layer-7 BF16 transported-residual bound `0.016399834072 < 0.01641` and S9 $10^7$-tick row-error bounds `0.00508928 < 0.00509` (`bf16_i32`) and `0.00526904 < 0.00527` (`bf16x4`), along with worst-case `bf16x4` power-of-two remainder bounds $\le D/2^{37}$.
* **3100-bit `mpmath` phase reduction and 200-digit oracle.** Verified S4 `reduced_phase` / `turn` arithmetic at 3100-bit precision with turn discrepancy `1.25721e-692 < 2^-2289` and maximum preconversion phase discrepancy `6.46633e-77 < 2^-241` across 204 extreme binary64 pairs (`DBL_MAX`, `subnormal_min`, $2^{53}+2$, and canceling dyadics). An independent 200-digit `mpmath` 150-tick multi-scale oracle at $\omega = 2^{40} + 0.123456789$ matched `IQStack` within `0.0017422` for both storage modes.
* **Fade logarithm (`S8`), gap codes (`S7`), and `bypass` (`S5`).** Rescaled log-radius quadrature at $L\in\{10,40,100,1000\}$ converged smoothly toward the S8 rank-one fade coefficient $16/81 = 0.19753086$, while importance-sampled Monte Carlo confirmed logarithmic growth for $d=1$ versus $O(1)$ bounded scaling for $d\in\{2,3\}$. Checked S6/S7 causal `GapCode` under an injected $10^{-6}$ chord bias and $\sigma=2\times10^{-5}$ perturbation (worst character error `2.588e-05 <= 8.100e-05`), and confirmed `bypass` guarantees exact inactive identity (`byte_equal=True`, `max_abs_diff=0.0`) prior to allocation or mutation.

### Independent reader 3 · hardware, one-port and peeling (`audit3_m3`)

`audit3_m3` audited `H1–H8`, `I1–I16`, and `FINITE` across all 22 `stages/M3_*.md` sections and the 11 Track M3 verification modules. All mathematical proofs in `stages/M3_*.md` and all 11 baseline suites passed, while adversarial probing uncovered one genuine numerical-boundary bug in `repro/rank2.py`.

* **Bug 1 in `repro/rank2.py` (fixed).** When two strong-link components were joined by a rank-1 intercomponent weak link `v` at `1e160` complex128 scale, `init_bases` formed `v @ star(v)` and `star(v) @ v` directly before normalizing, overflowing `float64` (`1e320 -> inf + nan*j`) and inserting `NaN`s into `hs`; `_pencil` then called `np.linalg.svd(h, full_matrices=False)` without a finiteness guard or `LinAlgError` catch, crashing with an unhandled `numpy.linalg.LinAlgError: SVD did not converge` instead of normalizing `u = v / frob(v)` or raising `rank2.Unresolved`.
* **Complete fix in `repro/rank2.py`.** Updated `init_bases` to normalize weak links `u = v / frob(v)` before forming `u @ star(u)` and `star(u) @ u`, normalize spanning-tree edges and component bases (`edge / edge_scale`, `bi / frob(bi)`, `bf / col_norms`), scale `same_hs` and `weak_hs` entries prior to stacking, and guard every intermediate matrix product and inverse with finiteness checks and `LinAlgError -> Unresolved` conversions. Hardened `_pencil` and `_full_combination` so nonfinite stacked pencil arrays, overflowed combinations, and singular `svd` / `right_ratio` / `eig` / `smin` calls cleanly raise `Unresolved` (or skip defective candidates).
* **New regression and post-fix re-verification.** Added `scale_and_overflow()` to `repro/check_separator.py` under `warnings.simplefilter("error", RuntimeWarning)` (`-W error` strict warning discipline), testing `1e160`-scale two-component recovery across weak links, nonfinite `_pencil` matrix rejection, `1e308` combination overflow, rank-deficient weak components, and `1e-12` tiny-scale fallback to `Unresolved`. Post-fix re-verification passed cleanly across `repro/check_separator.py` (`-W error`), all 11 baseline M3 suites, 120 `I9` differential graphs, 100 `H6` one-port models, 40 `I14–I16` SymPy peeling oracle checks, 100-vertex alternating chains, and `1e307`-scale weak-link probes.

### Disposition and remaining uncertainty

Pass 3 confirmed the mathematical soundness of `G10–G12`, `S1–S9`, and `H1–H8`/`I1–I16`, closed an unhandled overflow path in `repro/rank2.py`, strengthened regression coverage in `repro/check_nyquist.py` and `repro/check_separator.py`, and logged the remaining monograph/registry synchronization items for final release assembly. The core epistemic scope boundaries remain unchanged: `synthetic_cpu: true`, `hardware_experiment: false`, `formal_proof_assistant: false`, and `unrestricted_single_mixture_demixing: false`. Open frontiers remain:

* Sharp logarithmic corrections across the full shrinking `W6` critical band.
* Uniform sharp local constants beyond fixed-design `Q4` for general nonflat arrays and unknown-calibration uniform ADC experiments.
* Practical polynomial-time encoder complexity for the `W4` and `G10–G12` spherical/windowed codebooks.
* Linear-range aperture regimes where delay uncertainty grows as $U_n = \Theta(n)$ rather than $o(n)$.
* Empirical validation against real over-the-air RF captures and physical front-end hardware.
