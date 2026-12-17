# Gluing finite-horizon noisy feedback under a fixed stage library

## Result in brief

For **every finite number of sequential reads**, prescribed causal behavior can be compiled into one deterministic finite-label controller if and only if each stage has enough labels **of the prescribed command type** to hold the distinct residual response trees reachable at that stage. Terminal labels must cover the distinct complete late-answer vectors. It is the entire residual tree, not a list of pairwise stage scores, that must agree when histories are merged. This is a constructive theorem for prescribed behavior; meeting a risk constraint implies that behavior only when a separate uniqueness/forcing argument applies.

We give strictly noisy examples at **every horizon $R\ge3$** in which even *all proper controlled marginals* agree, including the hidden targets, but required feedback labels differ exponentially. The examples have the same full-history benchmark and both need real feedback to attain it. The first failure of identification by complete adjacent controlled laws is exactly three reads: for two reads, the adjacent controlled law is already the entire law. The memory difference persists at fixed nonzero error, not just at exact optimality.

## 1. Shared-library compilation for any finite horizon

Let a prescribed tree start with one fixed read/command. For each partial read transcript $h$, its residual $S(h)$ contains (i) the action prescribed now and (ii) one child residual for each next receipt; at the end the leaf is the vector of answers to all possible queries. The query is not an input before the leaf. Receipt alphabets, action alphabets and name budgets may vary by stage. We use finite alphabets in the counting theorem. Full-support emissions are sufficient to put every transcript in scope; more generally define the tree on receipts reachable under its own prescribed action (equivalent nodes have the same receipt domain).

A fixed library assigns each allowed label at stage $t$ a command $a$, written $L_t(a)$; at the terminal stage it assigns each label a query-answer vector. It does **not** include label updates, which the compiler constructs once, and no auxiliary access to earlier receipts is allowed. Let $S_t(a)$ be the set of distinct reachable residual trees at stage $t$ whose root command is $a$. The exact conditions are
$
|S_t(a)|\le |L_t(a)| \quad\text{for every nonterminal stage and command,}
\quad
\text{each reachable terminal answer vector occurs in the terminal library}.
$
When command storage is freely allocatable, summing the fibers gives the minimum number of names at a stage. When the library is fixed, a surplus in one fiber cannot repair a deficit in another.

**Necessity.** If two prefixes have the same label then the fixed library gives the same action. Feeding the same next receipt gives the same successor label, so induction down the remaining tree forces all successor actions and late answer vectors to agree. A controller representing all prescribed residuals supplies an injection into each corresponding label fiber.

**Sufficiency.** Inject distinct residuals into the matching fibers; at each receipt send each assigned label to the assigned label of its child. Equality of residuals is propagated by restriction to a child, so the update is well-defined. Start with the root label. Terminal decoding is already provided by the fixed library. Unused labels may have arbitrary otherwise legal transitions. Thus there is one controller, not one per suffix or query. A family of possible initial roots (e.g. roots emitted by an already certified old-history compressor) uses the union of their reachable residuals; a formal dummy parent can select among roots, without adding a physical read. The Lean theorem proves the single rooted-tree version and hence the dummy-parent version by instantiation.

Signatures can be computed by bottom-up hash-consing: name equal terminal vectors together and name nodes by their command and the ordered child IDs. The theorem is not exhaustive strategy enumeration, but the tree itself can still grow exponentially. If multiple actions/answers are admissible under a loss threshold, choosing compatible requirements is a further optimization problem. The theorem does not assert that arbitrary feasible policies must share a unique prescribed tree or that local feasible policies can generally be combined. A loss gate with a strict positive minimum violation penalty is one legitimate way of reducing the risk problem to this compiler; the specific reduction follows below.

## 2. Controlled experiments identical on every proper projection

Take $R\ge2$, a finite cyclic coordinate group $\mathbb Z/n$, and independent fair binary targets $U,V$. The first read is fixed. At each read $i<R$ there is a fresh hidden fair routing beacon $W_i$. The receiver gets $Z_i$ through a BSC of crossover $1/4$, and its next probe chooses a binary route $a_{i+1}$. That action is a function of the intermediate label, not of a saved raw transcript. The early receipts also contain independent fair pads $P_i$, plus a uniform $n$-bit vector $A$ in the first read and a uniform index $B_i\in\mathbb Z/n$ in each subsequent read. The early pads/indices are raw random outputs of the probes, not extra registers. The last read contains $B_R,P_R,D$. The hard plant can be finite: keep A, the running index sum and pad parity, the previous hidden beacon and an all-routes-correct flag. It does not require any hidden real number or a plant-side transcript. None of these plant registers is an extra controller register. The raw alphabets are finite at every n but are not held fixed as n grows (notably the first receipt contains the n-bit payload).

Define the two experiments' canonical targets for the U answer by
$
f_{\mathrm{easy}}=\bigoplus_{i=1}^R P_i,\qquad
f_{\mathrm{hard}}=\bigoplus_{i=1}^R P_i\oplus A_{B_2+\cdots+B_R}.
$
Causally, $P_R$ is generated by an independent BSC of crossover $1/4$ on the value that makes $f=U$, given the earlier pads/indices and the current $B_R$. This uses U as a pre-existing hidden target, not a target chosen after the experiment. It ensures $P(U=f\mid\text{complete received transcript})=3/4$.

Let $\beta_R=(3/4)^{R-1}$. In either experiment the V observation $D$ is a noisy binary read with success
$
P(D=V\mid W_{1:R-1},a_{2:R})=\frac34-\frac{\beta_R}{8}+
\frac18\,\mathbf1\{a_{i+1}=W_i\ \text{for all }i<R\}.
$
This draw is independent of the U draw given its inputs. Both early routing beacons and the final informative probes are noisy, with all possible receipts having positive probability. The physical V success probabilities lie in $[5/8,7/8]$. Neither target nor the query is available during read decisions. The terminal library reports one component of its stored answer-vector after the query asks U or V.

**Correctness of the common benchmark.** After any prefix, the posterior beacons are independent conditional on their cues, with $P(W_i=Z_i\mid Z_i)=3/4$. Actual actions are functions of those raw observations, so they do not add hidden beacon information to the full transcript. The raw $P_R,D$ are marginally fair, independently of previous observed history and of the actions, because $U,V$ are independent and fair before the final read. In particular conditioning on the marginal last observations does not reveal either beacon. With $m$ disagreements $a_{i+1}\ne Z_i$, probability of all *physical* routes matching is $\beta_R3^{-m}$. Therefore the posterior success of the V answer $D$ is $3/4-\beta_R(1-3^{-m})/8$, always strictly better than guessing the other bit. The complete-transcript reference using the same probes and late query chooses the observed beacon at every step and gives $f,D$. Its risk is exactly $1/4$ separately for U and V in both experiments. It is allowed to keep the raw transcript, unlike the candidate. It is not given the hidden beacons or extra reads. Ignoring an observed routing cue and keeping that action fixed cannot attain the V benchmark: a positive-probability disagreement costs at least $\beta_R/12$ on that path.

**Indistinguishability.** Fix any proper subset of read receipts to retain. Allow causal controls measurable with respect to retained earlier receipts, including any fixed action sequence, and compare jointly held retained receipts, targets, action transcript, and even the actual latent beacon values for audit. Conditions with externally fixed action paths are included. Omit one pad $P_i$. If $i<R$, that pad was independent fair, does not affect any action using only the retained receipts, and appears once as an XOR in the final U likelihood. Conditional on everything else, averaging the two equally weighted choices cancels the entire U-dependent term in both experiments. The remaining V likelihood is common and has no dependence on that discarded pad. If $i=R$, simply sum the final U emission over both possible pads. Additional omitted fields can be marginalized afterwards. Thus every proper controlled projection agrees. In particular this statement also applies to all proper projections of the correct full-route policy because its actions use only cues, never pads.

The last statement does **not** assert equality after arbitrary actions transmitting discarded pads to the projection. Such an action log is an additional observation, not a proper projection; allowing one to encode omitted data in the conditioning would refute the stated hypotheses.

**Sharp first failing horizon.** At $R=2$ one exact complete adjacent controlled law is the whole joint law. If it agrees for each fixed route, it agrees for any deterministic adaptive policy: for each raw transcript evaluate its fixed-action probability at the route the policy would choose on that transcript. This follows by causal factorization, and includes policies that retain only labels. The same pathwise argument works with exact full open-loop transcript laws at any horizon. Hence this specific identification property cannot fail at one or two reads, and does fail at three and every later horizon. This is not a guarantee about two stagewise *scores*, or about adjacent local feasibility certificates that did not establish equality of the complete controlled law in the first place.

## 3. Exact separation, no degenerate route or early query

The raw tuple of all receipts is uniform for every deterministic policy after marginalizing the hidden targets and beacons: the first $R-1$ receipts are uniform and the final $(P_R,D)$ is uniform conditional on all preceding received fields and $B_R$. Its cardinality is $N=(4\cdot2^n)(4n)^{R-1}$. With positive path probabilities, exact optimum forces every route $a_{i+1}=Z_i$, all late U answers equal $f$ and all late V answers equal $D$. More precisely a wrong route on one path costs at least $\beta_R/(12N)$ in V. An incorrect U answer costs $1/(2N)$; an incorrect V answer (with any route) adds at least $1/(4N)$ on that path relative to the best V answer at its actual routes. Each of these penalties is independent of query choice because the score requires separately meeting both late queries. With worst-query excess strictly below $\beta_R/(12N)$, canonical behavior is thus forced. This is a finite positive loss margin, not an assumption of observing noiseless beacons.

At each nonterminal layer of the hard experiment, after $t\ge1$ reads, define the vector
$
D_t(j)=\left(\bigoplus_{i\le t}P_i\right)\oplus A_{j+\sum_{i=2}^{t}B_i}.
$
The root command of its residual is $Z_t$. Next, update
$D_{t+1}(j)=D_t(j+B_{t+1})\oplus P_{t+1}$.
At the last read return the specified coordinate with its last pad, and also the received V bit. Thus $(Z_t,D_t)$ is a sufficient residual and provides a constructive label assignment. Every vector is reachable for each beacon at each stage: choose the previous shifts and pads zero, and use the arbitrary vector in the first receipt. Two vectors that differ at index $j$ cannot be represented by the same name of a given route. Choose the **same** remaining indices ending with total shift $j$, all same pads and route cues, and request U. The required answers differ. Every route fiber therefore has exactly $2^n$ distinct residuals. In the easy case the vector is constant and only the two possible constants matter in each route fiber. All four U/V pairs are possible at the last receipt; late queries require four terminal labels. A fixed library that offers only one of those answers can be an obstacle even if its total label count is four.

So at each step $1\le t<R$ the minimum total intermediate names, with an allocatable library, are $4$ versus $2^{n+1}$; the terminal number is $4$ in both. For a given fixed library the exact counts apply to *each* route fiber, independently of unused tags. This is a sharp constructive result for any finite horizon, not a search over all possible online strategies. It preserves the strict late-query condition: in particular storing just the favorable one of U/V in a terminal bit is not allowed merely because that query performed well in a projected experiment.

## 4. Fixed positive error: sharp leading memory, with an explicit gluing repair

Here require excess at most $0<\varepsilon<1/4$ on each late query and let $\rho=2\varepsilon$. For fixed $\varepsilon$, the easy experiment still fits two intermediate bits with exact risk. In the hard experiment the optimum at every intermediate stage has
$
n(1-h_2(\rho))+O(\log n) \quad\text{bits}
$
with two routes and a four-name terminal decoder. This is a joint upper bound achieved by one controller, and a lower bound for each stage separately. The leading order and the stated additive order hold for the examples, not arbitrary feedback systems. The hidden beacons and late targets are unchanged and the oracle is still the same one; this section does not assume that approximate-optimum routes are forced, a stronger claim that need not hold as $R$ increases.

**Lower bound.** At any intermediate stage $t$, $D_t$ is a uniform binary vector, regardless of the actions. Give the decoder *all* pending receipts, beyond what its real finite labels permit. They are jointly uniform and independent of that vector and its label $L_t$ under the marginal physical law even for adaptive policies, as in Section 2, and at least one uniform index remains. Their total shift $J$ is uniform on $\mathbb Z/n$. Given the observed future pad parity, U excess $\le\varepsilon$ means the decoder estimates $D_t(J)$ with average error $\le\rho$: the conditional Bayes gap for a wrong U answer is exactly $1/2$. Any extra future randomness independent of the vector cannot improve the Bayes bit estimate at a given index and label. Let $e_j$ be that best estimate's error for coordinate $j$. Thus $n^{-1}\sum_j e_j\le\rho$, and each $e_j\le1/2$. Binary entropy, conditioning and concavity yield
$
\begin{aligned}
\log_2 |L_t| \ \ge\ I(D_t;L_t)
&=n-H(D_t\mid L_t)\\
&\ge n-\sum_j H(D_t(j)\mid L_t)
\ \ge\ n-\sum_j h_2(e_j)
\ \ge\ n(1-h_2(\rho)).
\end{aligned}
$
No response policy recognizing the requested query earlier is used in this lower bound: the upper bound must work for both queries, and the lower derives from the U requirement alone.

**Constructive ongoing upper bound.** Let $r=\lfloor\rho n\rfloor$ and $B(n,r)=\sum_{j=0}^r\binom{n}{j}$. Choose a deterministic greedy Hamming cover of the $n$-cube. Every point belongs to $B(n,r)$ such balls, so each greedy step can remove at least fraction $B(n,r)/2^n$ of the currently uncovered set. Thus
$
M\le 1+\left\lfloor n\ln 2\cdot 2^n/B(n,r)\right\rfloor
$
centers suffice (if a ball already covers the cube take one). Close that center set under cyclic shifts and complement, multiplying its size by at most $2n$. **Use the same closed set at every stage.** Approximate $D_1$ by a chosen radius-$r$ codeword, and transfer it through the exact digital shift/complement updates, not by repeatedly requantizing. Every such operation is a Hamming isometry, so the original error bound holds at every stage with no accumulation in $R$. The route beacon is stored separately, maintaining V optimum. At the last read the random remaining index hits an erroneous position with probability at most $r/n$, giving U excess $\le r/(2n)\le\varepsilon$. With the four-name terminal decoder the tag cost is at most $2(2n)M$ per intermediate stage. If the command dictionary is prescribed one needs this many codeword slots distributed as $2nM$ in each of its two route fibers.

To estimate the cover size, the probability mass at $r$ of $\mathrm{Binomial}(n,r/n)$ is maximal (verify by ratios of adjacent terms), so it is at least $1/(n+1)$. Consequently $B(n,r)\ge \binom nr\ge2^{n h_2(r/n)}/(n+1)$, including the trivial $r=0$ endpoint. For fixed $0<\rho<1/2$, $nh_2(r/n)=nh_2(\rho)+O(1)$. This yields the claimed $O(\log n)$ overhead. No randomization is required online or for choosing the code. The code is an explicit example of **when** separate approximate stage summaries glue: one common set must be closed under operations transporting the residual target. A fresh code that discards a different distortion direction at each stage would not justify the no-accumulation argument.

## Verification and limits

- Lean 4 source checks the arbitrary-depth fixed-library iff (with an explicit compiler and every fiber bound), the arbitrary-depth address-vector injectivity and per-command lower bounds, terminal output coverage, shift/complement equality of distortion, positive noisy beacon penalties, missing-pad cancellation, and the path-substitution identity. The complete causal probability assembly, entropy bound, covering size and application to all proper interventions are written; the code does not claim these entire statements as Lean theorems. The proof is independent of particular real devices.
- Independent exact CPU verifies finite controlled marginals by summing integer joint path weights (with hidden beacons and target labels as part of the key), route budgets using explicit hidden-state sums, canonical residual fiber counts and deterministic covers and their transported errors. These are replayable finite checks, not substitutes for the universal proof.
- Not a theorem choosing optimal behavior for every noisy sequential decision problem with nonunique plans. Not an identification claim from finite real data or a universal result about full-history causal sufficient statistics. No raw measurements, private data, GPU results or payments are part of this work. No priority claim.
