# From common-suffix obstruction to audit design

## 1. Physical experiment and the obstruction

This is a controlled extension of the [finite-read gluing example](https://github.com/20171806011/EM-FloatFormer/commit/7a4d0c2e887582ec761d1db3f169c47ba837d19f). Keep its noisy routing branch and late queries, but introduce a fixed unknown *interaction* in its masking branch. The nuisance parameter is part of the unknown plant, not a fresh random draw at each trial.

Use $\oplus$ for XOR and $[u]=(-1)^u$ for signed bits. Fix a payload width $n\ge2$, an integer $d\ge1$, a mode $g\in\{0,1\}$ and a mask $s\in\mathbb F_2^{2d}$. There are $N=4^d$ masks. A new trial has independent fair hidden bits $U,V$ fixed **before** the reads.

1. Read zero returns a uniform $n$-bit vector $A$, a fair bit $C$ and a first routing cue $Z_0$.
2. Each of the next $d$ reads returns an independent uniform block $(H_i,X_i,Y_i)$ and a routing cue $Z_i$. Write $H=\bigoplus H_i$ and $P=(X_1,Y_1,\ldots,X_d,Y_d)$. These pad fields are independent of the hidden targets and of the route branch.
3. The last read returns a fresh uniform address $J\in\{1,\ldots,n\}$, a noisy bit $F$ and a noisy bit $D$. Given the hidden target and earlier fields, generate
$$
 F = U\oplus C\oplus H\oplus(s\cdot P)\oplus(g A_J)\oplus E,
 \qquad \Pr(E=1)=(1-\rho)/2,\quad 0<\rho\le1/2.
$$
The noise is fresh and independent. The terminal controller commits an answer vector before it learns which of $U,V$ will be requested.

There is a genuine feedback decision after receipt zero and after each block. For $i=0,\ldots,d$, the cue $Z_i$ is an independent crossover-$1/4$ measurement of a fresh fair beacon $W_i$. Choosing route $a_{i+1}$ affects the terminal $V$ channel:
$$
 \Pr(D=V\mid W,a)=3/4-\beta/8+\mathbf 1\{\forall i,\ a_{i+1}=W_i\}/8,\qquad
 \beta=(3/4)^{d+1}.
$$
Conditional on those inputs, the draw uses separate noise. Target channels are strictly noisy. All receipt paths have positive probability. Actions select routes; no return channel sends earlier pads back to the controller.

**Reference and online labels.** A matched, known-plant full-history reference has only the same physical probes. On any complete path with $m$ routing disagreements relative to the cues, the posterior success for the better $V$ answer $D$ is $3/4-\beta(1-3^{-m})/8$. Indeed, the posterior beacons are conditionally independent; the final $D$ is marginally fair because $V$ is. Hence the optimum on $V$ uniquely requires following every observed cue and reporting $D$. The corresponding optimum on $U$ requires reporting
$$
 f=F\oplus C\oplus H\oplus (s\cdot P)\oplus(g A_J).
$$
Its error is $(1-\rho)/2$, and the exact excess for any other policy is $\rho$ times the probability of disagreeing with $f$. At $\rho=1/2$ both reference risks equal $1/4$ as in the baseline. Neither reference may see the truth label during control.

At an intermediate cut, let $K$ be $C$ XOR all processed anchors and selected free bits. For each fixed current route cue, the residual at address $j$ is $K\oplus g A_j$. In mode zero both constant vectors occur. In mode one every binary vector occurs. Equal labels force equal commands; if two residuals within a cue differ at $j$, take **one identical continuation** for both (same remaining blocks, cues, $J=j$, $F,D$ and late request $U$). They then require different answers. This is an impossibility witness, not an assumption of identical random draws between experiments. Conversely maintaining the vector and cue suffices: complement the vector when the new block contributes one, then replace the cue. Thus exact intermediate widths in names are $4$ and $2^{n+1}$ at **every** cut, and the terminal width is four. This is free allocation of labels by route with one controller at all cuts.

**Why projection testing fails.** Summing an omitted intermediate block's fair $H_i$ cancels the U-dependent likelihood. Omitting read zero cancels it by the fair $C$ even if one also drops $A$. Omitting the terminal read cancels it by summing over $F$. The routing branch is identical. Every proper controlled projection therefore agrees across all $2N$ plants, even with audit truths. Causal controls in such a projection must depend only on fields it retains. The optimal route policy also satisfies the no-leakage condition for pad audits: it never uses a pad. Arbitrary logs of actions depending on omitted pads would be additional measurements. Complete **unlabelled** transcripts do not help either: $F,D$ are independent fair bits conditional on observed preterminal fields and the chosen actions. Independent access to audit truth is a substantive assumption.

## 2. What is an audit trial?

The lab independently repeats the experiment at one fixed unknown $(g,s)$. It may retain the common side information (in particular $C,A,J,F$, route and cue records) and a message of at most $b$ bits from the **pad blocks**, with $1\le b\le 2d+1$. The truth $U$ is disclosed to the lab only after logging. This is not a bound on the side information, evaluator memory, total record length, or compute. The constructive logger uses only $b$ working bits for this pad channel. The lower bound even grants arbitrary batch encoders, stochastic channels and different trial encoders; it includes deterministic streaming loggers. No discarded pad can leak into a logged side field by a control, timing, state or sketch selector. One may use the matched cue-following routes in all audits.

**Across trials the design is precommitted.** It can be randomized but cannot use previous audit outcomes to redesign later loggers, and no hidden state may communicate between trial encoders. All public and private test coins can be granted to the auditor as an independent seed. For the lower bound, grant the encoder all side fields independent of the pad vector and truth-contrast noise, even the terminal fields $J,F$. The apparent exception $F$ is uniform given pads, address and noise because of the fair $U$. Also give away $d-1$ anchor bits. Under this conditioning $H$ remains a fresh fair sign, independent of $P$ and the trial side fields. A deterministic channel can be written $T:\{0,1\}\times\mathbb F_2^{2d}\to O$ with $|O|\le 2^b$. Restrict $O$ to reachable messages. The terminal truth label **cannot** be an input to the logger. These conditioning steps do not assume access to pre-intervention counterfactuals.

Define the observable signs $L=[U\oplus F\oplus C]$, $Q=[A_J]$ and the hidden character $\psi_s(H,P)=[H\oplus s\cdot P]$. On a fixed trial, with its side fields and seed fixed, put
$$
 m_s(o)=\mathbb E[\psi_s\mid T=o].
$$
The conditional likelihood relative to a fresh fair label, at the reached message, is
$$
 1+\rho L Q^g\,m_s(o). \tag{1}
$$
There is no need to force random receipts, wait for two entire suffixes to coincide or query the model's hidden register. The lab samples a labelled contrast that detects the *logical need* for the common-suffix separation. For a pad-only design, split the trials by the two values of $Q$ at the *same* retained cell. The signed conditional responses in that cell agree across branches in mode zero and have opposite signs in mode one, unless that cell is blind. All unrevealed pad distributions are matched by construction.

**Exact intervention criterion.** Suppose the selected channels depend only on pads and independent design coins, not on $Q$; both address signs have positive probability, with identical pad/channel laws. Concatenate their columns $m_s$ over reached outputs and designs. The mode is point-identifiable with exact laws if and only if **no mask has the all-zero column**. A zero column gives identical laws for the two modes at that mask. Conversely any equality in law between $(0,s)$ and $(1,t)$ requires both $m_s=m_t$ at $Q=1$ and $m_s=-m_t$ at $Q=-1$, hence two zero columns. Learning the complete plant additionally requires within-mode columns to be pairwise distinct. With side-dependent encoders, compare the side-indexed columns $Q^g m_s$ directly; the simplified zero-column criterion does not automatically apply.

For affine channels over the bits a mask is either fully recovered or completely lost. On any affine fibre the character is constant if its functional is in the row span. Otherwise translation by a kernel vector reverses its sign without changing the message. Thus the Gram matrix below is diagonal and each channel exposes at most $B=2^{b-1}$ masks. The cap also follows from the energy argument below. Exactly $N/B$ pad-only affine designs suffice and are necessary for population coverage: retain the first $b-1$ free bits and one checksum of $H$ XOR a prescribed linear form on the rest, cycling over all $N/B$ tails. This counts distinct linear maps, not trials, and not the number of names for a randomized menu.

## 3. A sharp energy budget and an equalizer for all widths

Work in $L^2$ of the uniform raw pair $(H,P)$, conditional on all allowed exogenous side fields. The characters $\{\psi_s\}$ are orthonormal and odd under anchor flip. Let $\Pi$ be conditional expectation onto the retained-channel cells. Put
$$
 G_{sv}=\langle\Pi\psi_s,\Pi\psi_v\rangle
       =\mathbb E[m_s(T)m_v(T)].
$$
The squared sensitivity at mask $s$ is $G_{ss}$. Its observable interpretation is the conditional $\chi^2$ distance to the fair-label experiment divided by $\rho^2$, by (1).

**Claim.** For every single channel, $0\preceq G\preceq I$ and
$$
 \sum_{s,v}G_{sv}^2\ \le\ \operatorname{tr}G\ \le\ |O|/2\ \le\ B.
 \tag{2}
$$
The spectrum bound is compression of an orthogonal projection; alternatively, Bessel applied to $\Pi\psi_s$ proves the first scalar inequality. For the sharper half-budget, use the normalized nonnegative cell indicators $e_o$. The odd component of each under the anchor-flip involution $R$ satisfies
$$
 \|(e_o-e_o\circ R)/2\|^2=(1-\langle e_o,e_o\circ R\rangle)/2\le 1/2.
$$
Only this component contributes to $\langle e_o,\psi_s\rangle$. Bessel and summing over cells give (2). In particular the minimum directional energy cannot exceed $B/N$. The same average bound applies when conditioning on encoder coins, even if the channel would otherwise be randomized.

**One logger attaining the maximum of the minimum exactly.** Retain the first $b-1$ free bits of $P$ and the single bit
$$
 Z=H\oplus\bigoplus_{i=1}^d X_iY_i.
$$
This runs online by one XOR update per block and copying the allotted prefix. Each pair is simultaneous in one receipt. No stored real parameter or raw history is used. The independent anchor makes $Z$ fair at every fixed $P$. For a uniform pair,
$$
 \mathbb E_{x,y} [u x\oplus v y\oplus x y]=\tfrac12[uv].
 \tag{3}
$$
This is the two-bit flat Walsh spectrum; multiplying the independent factors gives the same absolute response for all masks. Remove the known ANDs of fully retained pairs from $Z$ to obtain $Z'$. Write $p=\lfloor (b-1)/2\rfloor$.

- If $b=2p+1$, the conditional signature of each mask has magnitude $2^{-(d-p)}$. Its energy is $4^{p-d}=B/N$.
- If $b=2p+2$, the split pair $(x,y)$ leaves $x$ known and $y$ hidden. Its averaged factor at mask $(u,v)$ is $[ux]\mathbf1\{x=v\}$. Accordingly the squared conditional signature averages to $\frac12 4^{-(d-p-1)}=B/N$.

This proves a population optimum simultaneously in every direction. A previously unavailable *joint statistic*, rather than extra full raw windows, resolves the ambiguity. At $b=1$ every projected column is the single checksum sign times one of two coefficients $\pm N^{-1/2}$. There is enough information to decide the obstruction but not, in general, to identify the mask from that channel alone.

## 4. Constructive finite-sample procedures

Use natural logs. The modes have an accompanying free random sign $Q$, independent of $P,H$. Let $M=4^p$ so that $B/2\le M\le B$. Ignore any split-pair bit for the decision rule (it was useful to attain the exact per-channel energy). For each candidate mode $h$ and prefix mask $u$ on the first $p$ pairs, average the sign
$$
 L\,Q^h\,[Z']\,[u\cdot P_{\rm pre}].
$$
By (1), (3) and orthogonality, the only nonzero mean occurs at $h=g$ and $u=s_{\rm pre}$; its sign depends on the hidden tail but its magnitude is exactly $\kappa=\rho\sqrt{M/N}$. Choose the mode of the largest absolute empirical mean. This neither chooses the late question early nor reads any omitted pad in a later step.

A bounded independent sign average deviates by $\kappa/2$ with probability at most $2\exp(-T\kappa^2/64)$ in $T$ trials. For example centre the sign, so its absolute value is at most two. For $|z|\le1$, $e^z\le 1+z+z^2$. At $t=v/8$, $0<v\le1$, the centred moment is bounded by $e^{4t^2}$; multiply across trials and use exponential Markov at $v=\kappa/2$ for both signs. Thus
$$
 T=\left\lceil\frac{64 N}{M \rho^2}\log\frac{4M}{\alpha}\right\rceil
$$
suffices for error at most $\alpha$. The use of all $2M$ scores needs no independence **between** scores in a trial.

For the affine partition in §2, each group of $B$ masks is tested by a fixed tail checksum. Correlating it against the retained prefix and the two mode weights gives one nonzero mean of size $\rho$ at the true group, mask and mode; all other means are zero. Allocate $\lceil64\rho^{-2}\log(4N/\alpha)\rceil$ independent trials to each of $N/B$ groups. The largest absolute score now identifies **both** the mode and mask. Compiling the controller from §1 learns the matched optimal response. No mask search over controller implementations is needed; the audit evaluates correlations.

## 5. Why a better nonadaptive procedure cannot remove the logs

The bound concerns worst-case error at most $1/4$; it does not assert optimal dependence on a vanishing confidence parameter. Condition on an entire record of design coins and ancillary fields as in §2. Its distribution does not depend on either plant parameter. Lift the observed message to an auxiliary raw atom uniform in its cell under each law, independently per trial. This is a proof device: its likelihood depends only on the message, so it gives no extra information. The lifted null law $\mathbb P_*$ has independent uniform atoms and fair labels. For each fixed $g$ and $s$, let $\Lambda_{g,s}$ be the likelihood product of (1) across trials. Put $r=\rho^2$, and let $G^t$ be the single-trial Gram matrix, $K=\sum_t G^t$. Then
$$
 \mathbb E_* \Lambda_{g,s}=1,\qquad
 \mathbb E_*[\Lambda_{g,s}\Lambda_{g,v}]
 =\prod_t(1+rG^t_{sv}). \tag{4}
$$
The known side sign squares to one. The product uses **nonadaptivity between trials**. By (2) and Cauchy,
$\operatorname{tr}K\le TB$, $\sum_{s,v}K_{sv}^2\le T^2 B$.

Take $\tau=16TB/N$ and $I=\{s:K_{ss}\le\tau\}$. Its size $m$ is at least $15N/16$. On $I\times I$ one has $K_{sv}\le\tau$ by positive semidefiniteness. For $T=0$ the impossibility is immediate, so take $T>0$. The unnormalized centred mass of the light mixture at each mode is
$$
 V=\mathbb E_*\left(\sum_{s\in I}(\Lambda_{g,s}-1)\right)^2
   =\sum_{s,v\in I}\left(\prod_t(1+rG^t_{sv})-1\right).
$$
Every product factor is nonnegative since $|G^t_{sv}|\le1$. The term is bounded above by $e^{rK_{sv}}-1\le e^{r\tau}r|K_{sv}|$, including for negative cross terms. Therefore
$$
 V\le e^{r\tau}r m T\sqrt B. \tag{5}
$$
For affine logs, all off-diagonal terms vanish, improving this to $V\le m(e^{r\tau}-1)$.

Here are explicit, deliberately loose constants used in the formal checks. If $8192rTB\le N\log(2B)$, then $V\le(m/8)^2$. Indeed $512z\le\log(2B)$ at $z=r\tau$, so $e^z z\le\sqrt B/64$ (use $u=\log(2B)/4$, $z\le u/128\le e^u/128$). Substitute in (5), using $N\le 2m$. In the affine case it suffices that $8192rTB\le N\log(2N)$: $e^z-1\le ze^z\le\sqrt N/64\le m/64$ since $N\ge4$.

For any test $a\in[0,1]$ for mode zero, the sum of its acceptance advantages between the two worlds over $I$ is at most $2\sqrt V\le m/4$, by subtracting its common null mean and applying Cauchy twice. The heavy part contributes at most $N-m$. Thus the average advantage over **all** masks is at most $19/64$, less than $1/2$. This bound survives averaging over the conditioned side record even though the light set can depend on that record; the prior before trimming is always uniform over all masks. Worst-case error $\le1/4$ on both modes would force advantage at least $1/2$. This proves the two stated lower bounds. No assumption that all candidates have equal information, or even positive information, per trial was used.

## 6. Identification is cheaper than implementation

Consider learning a single deployed controller, with no access at deployment to the calibration labels or the unknown mask except through its learned parameters. Success means excess risk **strictly below** $\rho/4$ for U on a fresh trial, with success probability at least $3/4$ over training samples and the learner's coins; one may additionally request matching V. There is sufficient deployment label capacity for §1. The acquisition budget $b$ is not the deployed memory budget.

Even grant the mode. Distinct masks have canonical answers disagreeing on exactly half the raw paths by Walsh orthogonality. The marginal raw transcript distribution is common under any prescribed controller, since the targets are fair and a controller's chosen routes do not change that marginal. Hence a controller with U-excess $<\rho/4$ is within disagreement distance $<1/4$ of exactly one canonical mask. This also holds for a randomized controller by coupling its internal coins on the same raw path. Such a learner implies a successful mask decoder, with no bound on the cost of this decoding reduction.

For completeness a finite second-moment argument avoids invoking information-theoretic asymptotics. At fixed mode and ancillary record write $p_s\in[0,1]$ for the conditional chance the estimator chooses $s$, $\sum_s p_s\le1$. Use $\Lambda_s$ as in (4). If $8192rTB\le N\log(2N)$, then on the light set
$$
 \mathbb E_*\Lambda_s^2\le e^{r\tau}\le 1+\sqrt N/64 \le N/3.
$$
Pointwise, $p_s\Lambda_s\le N p_s/4+\Lambda_s^2/N$ by completing the square and $p_s^2\le p_s$. Sum over light masks to obtain at most $N/4+m/3$ total success; each heavy mask contributes at most one. Since $m\ge15N/16$ this is at most $31N/48$ (a loose upper bound), less than $3N/4$. The bound survives averaging over side records. This proves the learning lower bound, while the affine construction supplies its upper bound. At $b=1$ the two statistical tasks therefore differ by a factor $\Theta(\log N)$ for fixed confidence, even when both permit arbitrary nonlinear encoders.

## 7. Boundaries and verification

- Fixed-design trials are essential to the proof of (4). The within-trial feedback policy is genuinely adaptive, but it affects **V only**; the new audit is about the U branch. It optimizes the observation/logging channel, not the physical route schedule. A fully coupled model with controls changing the interaction channel is not covered. A sequential auditor might use labels from earlier trials to select later loggers; that statistical experiment is **not** asserted to have these rates.
- The result assumes iid trials, the specified strictly noisy finite source, a common mask across repetitions, and an independent trustworthy post-trial U label. Even the first old payload alphabet grows with $n$. The number of raw fields in one pad block is fixed. The audit does not learn general physical laws, handle arbitrary mixtures of interactions, or provide performance guarantees for radio hardware.
- The non-identification statement applies to proper **read-block** projections. The checksum observes a feature of every block, not a missing block inferred from noise. It is not a contradiction that every proper projection fails while one global bit succeeds. The exact finite-law test requires the model promise; misspecification is not excluded by success on this test.
- At $b=1$, circuit simplicity does not imply a small sample budget: one still needs order $4^d/\rho^2$ labelled trials. The larger-budget equalizer is an energy optimum, not a proof of optimal trial constants.
- The nonlinear equalizer draws on the flat Walsh spectra of [Rothaus, *On “bent” functions* (1976)](https://doi.org/10.1016/0097-3165(76)90024-8). The conditional Gram / second-moment argument is related in method to [Acharya, Canonne & Tyagi, *Inference Under Information Constraints: Lower Bounds from Chi-Square Contraction* (COLT 2019)](https://proceedings.mlr.press/v99/acharya19a.html). A close precedent is [Steinhardt, Valiant & Wager, *Memory, Communication, and Statistical Queries*, Theorem 11 (COLT 2016)](https://proceedings.mlr.press/v49/steinhardt16.pdf#page=11), which already gives spectral one-way testing lower bounds with noisy parity applications. That one-way model and its null-versus-random-alternative comparison should not be conflated with our precommitted, label-after-logging, two-mode decision. The receiver and routing comparison are from the [pinned finite-read example](https://github.com/20171806011/EM-FloatFormer/commit/7a4d0c2e887582ec761d1db3f169c47ba837d19f). All calculations used here appear explicitly above. No claim of novelty over all of noisy-parity learning or communication-constrained testing is made.

### What is and is not formalized

The attached Lean source is a single replayable module with ten namespaces. It is not a formalization of an entire lab apparatus or one end-to-end universal theorem.

- **Pad** proves XOR cancellation, noisy-answer penalty, same-suffix injection, Walsh orthogonality and bent point responses, including the exact signed classifier spike.
- **Frame** proves the finite Bessel, projection and conditional-likelihood identities, including the single-trial Gram formula. **Half** proves the sharp mandatory-anchor half-cap on trace and squared Frobenius norm, the split-pair identity, and exact energy formulas for both parities of the retained-bit budget.
- **Mix**, **Trials**, **Budget** prove the light-mask bounds, likelihood product identity, centring, decision advantage and constants. **Probes.audit_converse** instantiates the lower bound for arbitrary finite pad channels with the lifted signed likelihood and for the diagonal specialization. **Columns** proves the no-zero-column equivalence and the zero-or-recovered dichotomy, including Gram diagonality for translation-invariant fibres.
- **Learn** proves the finite second-moment mask recovery bound, canonical squared separation and the pointwise disagreement inequality. **Tail** proves an independent finite-trial exponential deviation inequality and the numerical union budget. All listed kernels are checked in the attached log.
- **Written assembly** remains for the causal probability model and label-count application, independent seed and ancillary conditioning (including augmenting all but one anchor), the interpretation of the lifted likelihood as the experiment, counting and realizing the affine partition and checksum bit layout, controller-to-mask decoding, statistical union over coordinates and final minimax/asymptotic statements. The Lean budgeted likelihood bound is conditional on the stated finite model, and the general-channel theorem does not automatically cover redesign across trials.
- **Exact CPU** enumerates small physical projections and route posteriors and checks the direction energies, affine cells, signatures and coupled likelihood products. For $d=1$ all 256 one-bit functions on the eight raw atoms are checked. The finite tests are independent checks, not substitutes for the proofs or a report of a real measurement.

