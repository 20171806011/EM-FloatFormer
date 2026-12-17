# Trading old bits for fresh evidence under a fixed probe repertoire

All logarithms are base two unless written $\ln$. These are discrete information-theoretic results, not an empirical claim about hardware. They do not require a unique optimal policy. An arbitrary number of *finite* read stages is allowed. The project’s [prescribed-behavior gluing theorem](https://github.com/20171806011/EM-FloatFormer/commit/7a4d0c2e887582ec761d1db3f169c47ba837d19f) addressed compilation of a given tree. Here the only required behavior is a risk bound. The action set, noise law and order of information are declared first.

## 1. Model and the common converse

An old observation is $x\in\mathbb F_2^n$. Encode it once in an arbitrary label of at most $B$ bits (at most $2^B$ values). Thereafter the controller's only data are its current label and the new receipt. Each read selects an allowed probe before seeing its receipt. At each stage the updated label is finite. The stage number and static protocol tables are free. No old raw record, discarded receipt, parameter updated from the record or physical action log is available separately. We minimize **old** bits, not peak temporary memory or program size; see §2 for a simultaneous label result. Until stated otherwise a finite controller may keep its old label and the entire finite read prefix in its stage label. For $k$ binary reads this costs at most $B+j$ bits after read $j$ for deterministic policies (append any additional finite pilot symbols). Actions are reconstructible from these labels and the fixed code. At the end a label holding the decoded word or an erasure flag suffices. No hidden analogue storage is used.

A late test asks for **one bit**, $a\cdot x$, where $a$ can be *any* binary mask and becomes available only after all reads. Require error probability at most $0<\varepsilon<1/2$ for every fixed pair $(x,a)$, averaging the plant noise and any finite private coins, not a postselection on those coins. The same controller must work for all pairs. The zero mask is trivial and may be included when averaging. Write $s=1-2\varepsilon$ for required signed bias. The complete-history reference sees the same $x$, not the future noise; with exactly the same legal probes and query timing it retains $x$ and has risk zero. Allowing all finite nonlinear encoders, adaptive actions and arbitrary terminal answer tables is important in the lower bounds.

**Positive-risk version.** If a nonzero reference risk is desired, take a pre-existing hidden target $\theta=x+U$ where independently $U=0$ with mixture weight $1-2\rho$ and is a uniform word with mixture weight $2\rho$, $0<\rho<1/2$. Future instruments probe the physical record $x$ and do not observe $U$. Equivalently start with uniform $\theta$ and apply this noise to form the old observation $x$. For every nonzero mask the common full-history Bayes risk given $x$ is $\rho$. The candidate's excess for this mask is exactly $(1-2\rho)$ times its error in predicting $a\cdot x$, since $a\cdot U$ is an independent bit of flip rate $\rho$. Use the same results with this rescaling. This is an explicit model assumption, not a reduction of arbitrary noisy lenses to a binary one.

**The late test is a Fourier experiment.** In a converse, average over uniform $x,a$ and fix the random tapes at an average signed success at least $s$; alternatively average the bounds over tapes. All conditional distributions here exclude the hypothetical future random tapes. A terminal history $(m,y)$ specifies signs $g_{m,y}(a)\in\{-1,1\}$ for the answers. Define
$$
b_{m,y}(x)=2^{-n}\sum_a g_{m,y}(a)(-1)^{a\cdot x}.
$$
Even if these answers are mutually inconsistent, $\sum_x b_{m,y}(x)^2=1$, by cancellation of unequal Walsh columns. In particular $b\le1$. Signed success averaged over masks is exactly $b_{m,y}(x)$. Hence, with $P_x(y)$ denoting the true receipt law under the chosen message $m=m(x)$,
$$
2^n s\ \le\ \sum_{x,y}P_x(y)b_{m(x),y}(x).
$$
This step uses the query timing; it would fail if $a$ could change the probes or the old message.

**Envelope lemma.** Split $P_x=H_x+L_x$ into nonnegative parts. If the average mass of $H_x$ is at most $u$ and
$$
L_x(y)\le \sum_{j\in J} T_j Q_{j,m(x)}(y),\qquad \sum_y Q_{j,m}(y)=1,\quad Q_{j,m}\ge0,
$$
then
$$
s\ \le\ u+\sqrt{2^{B-n}\sum_j T_j}.
\tag{1}
$$
Indeed, the high part contributes at most $2^n u$. Weighted Cauchy–Schwarz bounds the square of the remaining sum by $(\sum L)\sum Lb^2$. The first factor is at most $2^n$; in the second group by message and receipt, insert the envelope, and bound each squared trace over a message class by one. The result is at most $2^B\sum_j T_j$ for that second factor. In particular each low path may be covered by a **different** null experiment; there is no union over controller trees. The roots of (1) are ordinary Walsh orthogonality and change of measure, not Fano's inequality.

A useful exact floor: if all allowed future experiments factor through a fixed $r$-bit projection $u(x)$, then for every message, averaging its transcript law over the $2^r$ possible projections gives a null envelope of height $2^r$. Thus
$$
2^{B+r-n}\ge s^2. \tag{2}
$$
At $\varepsilon< (1-1/\sqrt2)/2$ this forces $B\ge n-r$ by integer rounding. Indefinite remeasurement cannot recover a missing provenance direction. For example, all even-weight masks identify at most $x$ modulo its global complement. Even with infinitely many repeated measurements, losing that one independent coordinate is fatal at small error. With only finite strictly positive channels and *zero* tolerance, any old-message collision admits a common positive-probability continuation, and some late parity disagrees. Hence exact performance instead costs $n$ bits. Randomness does not help this zero-error statement: condition on tapes simultaneously correct on all finitely many inputs, masks and positive paths.

**When the same price applies to non-parity questions.** Let $f_a(x)\in\{-1,1\}$ be any finite family of binary tests, with a distribution $\nu$ used only for the lower bound. Put $K_{xx'}=\mathbb E_\nu f_a(x)f_a(x')$ and $\Lambda=\|K\|_{\rm op}$. For every answer table, $b(x)=\mathbb E_\nu g(a)f_a(x)$ now satisfies $\sum_x b(x)^2\le\Lambda$: apply the matrix with entries $\sqrt{\nu(a)}f_a(x)$ to the unit vector $\sqrt{\nu(a)}g(a)$. The squared trace in (1)–(2) is multiplied by at most $\Lambda$, costing at most $\log_2\Lambda$ bits in these converse bounds. Every construction recovering the entire word or erasing with a fair terminal guess works unchanged; the specialized error symmetrization in §4 is an exception. For instance composing all parity tests with an arbitrary fixed bijection of the old words still gives $\Lambda=1$ by orthogonality. The leading prices for $m$ cells persist whenever $\log_2\Lambda=o(m)$, and the pair-graph square-root correction below is unaffected to logarithmic accuracy if $\Lambda$ grows at most polynomially. This extension uses the zero-risk reference for evaluating $f_a(x)$, or the same uniform-innovation rescaling for balanced tests. It is not a claim that a few selected coordinate queries force the same cost.

## 2. A feedback law: the value of choosing what to remeasure

### Fixed physical cells and finite menus

There are $m$ independent trials of the instrument, one per two- or more-bit cell $x_i\in\mathbb F_2^d$, $n=md$. The old encoder can mix *all* cells arbitrarily. In each trial a fresh cue $S$ identifies a subset of useful slots among the same $q$ slots. Its known law $\mu$ has positive mass on its stated finite support and $|S|\le d$. A slot may be used at most once in its trial; at most $j$ slots may be read. Each command specifies the slot and any one binary linear form on that cell. On $S$ its answer is the parity passed through an independent BSC$(p)$, $0<p<1/2$; outside $S$ it is a fresh fair bit. Every permitted cue and every binary answer has positive probability for every old word. The cue reveals no bit of $x$. It indicates which sensor slots are useful, not the useful bits themselves. Trials occur in order; a controller may use all its retained results when entering the next one.

An $L$-menu controller programs up to $L$ schedules **before** receiving the current cue. Each is a set of at most $j$ slots and one assigned row at each selected slot. After the cue it selects one schedule; no further within-packet choices are made in this restricted class. The menu and cue-to-schedule map may depend arbitrarily on the current label (including the old code) and earlier trials. The decoder can use the cue. The unrestricted comparator may choose slots and rows after the cue and adapt them further after individual answers. These are two declared action disciplines, not a change of instrument. $L$ counts **program options**, not total storage: a selector wire of $\lceil\log_2 L\rceil$ bits addresses the programs while the recorded cue can separately be retained in the stage label.

Write $C=1-h_2(p)$ and let $A$ be the matrix of a schedule's useful rows for realized $S$, of height $t$. For uniform cell $X$ and a $t$-vector $Z$ of independent BSC noise define
$$
J(A)=H(AX+Z)-t h_2(p)=t C-\big[t-\operatorname{rank} A-H(DZ)\big],
\tag{3}
$$
where $D$ has independent rows and kernel $\operatorname{im}A$. Indeed $AX$ is uniform on its image; given $DZ$, the answer is uniform on the corresponding coset. The bracket is nonnegative and is zero **exactly** for full row rank. Otherwise any nonzero parity of the syndrome has positive bias $(1-2p)^w$ for some $w\ge1$, excluding the uniform distribution.

Define the two invariants
$$
J_L=\max_{\text{menu of size}\le L}\mathbb E_S\max_{\text{schedule in menu}}J(A),\qquad
J_* = C\,\mathbb E_S\min(j,|S|).
$$

**Theorem 1.** For fixed instrument and fixed $0<\varepsilon<1/2$, as $m$ grows the optimal old budgets are
$$
B_L=m(d-J_L)+O(\sqrt m),\qquad B_*=m(d-J_*)+O(\sqrt m). \tag{4}
$$
Thus the two leading rates agree iff there exists one menu covering each positive-mass cue with some schedule capturing $\min(j,|S|)$ useful slots with independent rows. The equality criterion follows term by term from (3) and the finiteness of the menu family. In particular each additional allowed read in the unrestricted model saves $m C\,\Pr(|S|\ge j)$ old bits to first order when raising the allowance from $j-1$ to $j$. The instrument is the same throughout. This gain falls to zero after all usable slots are covered.

**Converse.** Fix a message and deterministic policy tape. Define a normalized null transcript law sequentially: use the real cue law and unused-slot fair laws, but in a programmed trial average its chosen useful matrix's channel over a fresh uniform cell irrespective of the message and past. For each actual fixed cell value, the log likelihood ratio increment has the same distribution as for a uniform cell: output translation by its matrix image cancels in the null and shifts the true law. Conditional on the previous transcript and on the entire fixed $x$, its conditional expectation, including the fresh cue, is at most $J_L$. For unrestricted controls the null may simply make every binary answer fair. Then the expected increment of each actually useful read is $C$, regardless of the preceding answers, and at most $\min(j,|S|)$ such reads occur. These define normalized null experiments even if past actions depend on the message. In either case increments per trial are uniformly bounded since physical alphabets are fixed and the noise is strictly positive. The sum of the centered increments has second moment $O(m)$: cross terms vanish by successive conditioning. For any fixed $\delta>0$, by Chebyshev, log likelihood exceeds $mJ+K_\delta\sqrt m$ with probability at most $\delta$ uniformly in $x$, where $J$ is the relevant invariant. Apply (1) off this exceptional event with a single height $2^{mJ+K_\delta\sqrt m}$, taking $\delta<s$. Rearranging gives the lower half of (4). This allows nonlinear caches and randomized policies; the law used in the likelihood ratio is **not** a mistaken independent posterior for cells given the cache.

**Construction.** Use one maximizing menu independently in every trial, selecting the maximizing schedule after each cue. Unrestricted controllers choose independent rows on $\min(j,|S|)$ useful slots. No within-packet feedback is needed for that bound. For the resulting fixed product channel let $P_x(y)$ be the transcript law and $Q(y)=2^{-n}\sum_x P_x(y)$. Store a linear syndrome $Hx$ of $B$ bits. Keep the finite receipts in the label and decode the unique same-syndrome word satisfying $P_{x'}(y)/Q(y)\ge 2^{mJ-K\sqrt m}$; declare failure if nonunique or missing. The true candidate fails this threshold with probability at most $\varepsilon/2$ for a sufficiently large constant $K$, by the same second-moment estimate and now exact mean. Since $\sum_{x'}P_{x'}(y)/Q(y)=2^n$, there are at most $2^{n-mJ+K\sqrt m}$ candidates. A uniformly random binary matrix $H$ retains any nonzero difference with probability $2^{-B}$. The expected collision probability is therefore at most $2^{n-B-mJ+K\sqrt m}$. For every fixed matrix, the event that a competing difference survives depends only on cues and additive noises: subtracting the true word's response from the transcript translates candidates by that word and leaves $Q$ invariant. Thus the collision probability is **the same for every $x$**, not merely small on average. A single fixed matrix attains error at most $\varepsilon$ with $B=\lceil n-mJ+K\sqrt m+\log_2(2/\varepsilon)\rceil$, or store the word if this is cheaper. The same recovered word supports all late questions. This proves (4) and constructs a finite strategy, without claiming fast decoding.

**A streaming refinement.** One controller can match the first-order law at *all* trial boundaries simultaneously. With $i$ complete trials the stage lower bound is $n-(m-i)J-O(\sqrt{m-i}+1)$: grant an arbitrary stochastic old encoder equal to the current label and repeat the converse for the remaining fresh trials (the completed cells have no remaining probes). For the construction break $m$ into batches of length at most $h=\lceil m^{2/3}(\log(m+2))^{1/3}\rceil$. Store separate syndromes and decode each batch once. Fixed-design increments are independent and bounded, so a threshold slack $O(\sqrt{h\log(m+2)})$ makes the threshold-miss probability at most $\varepsilon/(2m)$ by the exponential bounded-difference inequality; adding $\lceil\log_2(2m/\varepsilon)\rceil$ syndrome bits controls collisions equally. Short batches can be stored verbatim. Previously decoded words, future syndromes and at most one batch of receipts yield $n-(m-i)J+O(m^{2/3}(\log(m+2))^{1/3})$ bits uniformly at all boundaries, with a union bound over batches. This is a single deterministic stage algorithm; its leading simultaneous result is weaker than the $O(\sqrt m)$ *old-only* refinement in (4). The confidence constants depend on the fixed instrument. This does not assert a universal optimal peak workspace.

### Pair graphs and an exact feedback price

Let every cue name an edge $\{u,v\}$ of a finite graph on the $q$ slots, all weights positive, $j=q$, $d\ge2$. Filling every slot with a nonzero row is without loss: a blank or zero row supplies no information, and replacing one by an informative row cannot decrease the joint mutual information. Two distinct nonzero rows are linearly independent over the binary field, yielding $2C$. Two equal rows give a repeated noisy bit; the first output is fair and independent of the XOR of the two outputs, whose flip probability is $2p(1-p)$. Hence their information is $1+h_2(2p(1-p))-2 h_2(p)$, with deficit
$$
D_p=1-h_2(2p(1-p))>0.
$$
Write $\omega_K$ for the minimum total weight of monochromatic edges under a $K$-color vertex labeling. Concatenate the $L$ assigned row identities at each slot to form a color word over $2^d-1$ colors. The selector can avoid duplicate rows on an edge exactly when its endpoints have different color words; conversely every such coloring decomposes into $L$ schedules. Thus
$$
J_L=2C-D_p\,\omega_{(2^d-1)^L},\qquad
J_L=J_*\ \Longleftrightarrow\ \chi(G)\le(2^d-1)^L. \tag{5}
$$
The graph formula is an invariant of the instrument, independent of the old encoder. Efficiency of graph optimization is not claimed.

### Which feedback penalty survives at second order?

For the pair graph with $j=q$, (5) gives more than the mean threshold. Put $\omega=\omega_{(2^d-1)^L}$ and let $Z=(Z_1,Z_2)$ consist of two independent BSC flips with joint mass $P_2$. Define a **single-trial** random score $V_1$ by the following independent mixture:
$$
V_1=\begin{cases}
\log_2(4P_2(Z)) &\text{with weight }1-\omega,\\
\log_2\!\left(2P_2(Z)/(P_2(Z)+P_2(Z+(1,1)))\right)
 &\text{with weight }\omega .
\end{cases}
$$
Its mean is $J_L$ and its variance $v$ is strictly positive for $0<p<1/2$. The first case is the likelihood ratio in a useful full-rank pair, the second in a duplicated pair, relative to the uniform-cell output law. For unrestricted feedback take $\omega=0$ and $J=J_*$. Write $S_m$ for a sum of $m$ independent copies, using $J$ for the appropriate mean. Then in either case
$$
B=m(d-J)-\sqrt{m v}\,\Phi^{-1}(2\varepsilon)+O(\log(m+2)),
\tag{5a}
$$
where $\Phi$ is the standard normal cumulative distribution function and $B$ is the optimal old budget. This refinement is for the old budget, not a second-order simultaneous streaming claim.

**Why earlier outcomes cannot create a different optimum fluctuation law.** For fixed $x$ and any fixed tape, at each trial entry the controller specifies a deterministic rule on that trial. The log likelihood increment $I_i$ is the one in the preceding converse. The possible conditional distributions are a finite set independent of $m$. Every rule attaining the best mean has the same distribution $V_1$. In the menu class an optimal rule cannot leave a chosen useful row missing or zero: adding a nonzero useful row would strictly increase information even conditional on the other one, since all posterior cell values have positive probability. A row changed from zero or missing cannot decrease information for any other cue using that program. Thus exactly the optimal duplicate mass remains. In the unrestricted class, equality forces both useful slots to be read with probability one. The fair-output null then gives the first law regardless of the order, row choices or other answers; fresh flips on those slots remain independent.

Enlarge the probability space only for the proof. Couple a shadow increment $V_i$ by setting $V_i=I_i$ when the conditional rule is optimal, and otherwise drawing it independently with the optimal law. Given the entire prior history and shadows, $V_i$ has that same law, so the shadows are independent. For each strictly suboptimal distribution the conditional expected difference $I_i-V_i$ is strictly negative; for optimal rules it is identically zero. Boundedness and the finite number of rules give one $c>0$ such that $\mathbb E[2^{c(I_i-V_i)}\mid\mathrm{past}]\le1$ throughout: for every suboptimal distribution the derivative at $c=0$ is negative, and one takes the minimum of finitely many positive neighborhoods. Iterating conditional expectation and applying Markov gives
$$
\Pr\bigg[\sum_i I_i>S_m+u\bigg]\le2^{-cu},\qquad u\ge0,
$$
uniformly in the fixed word. This is why a simple claim about equal means alone would not have justified (5a).

**Finite bounds.** By (1) with threshold $2^{n-B-\tau}$ and the preceding coupling, any achieved bias $s$ satisfies
$$
s\le\Pr[S_m\ge n-B-\tau-u]+2^{-cu}+2^{-\tau/2}.
$$
Conversely the independent maximizing design, syndrome construction and a fair answer on erasure give bias at least
$$
\Pr[S_m\ge n-B+\tau]-2^{1-\tau}.
$$
For this last inequality a different candidate passing the threshold has expected collision count at most $2^{-\tau}$; without any such candidate one either answers correctly or erases, and the bound is uniform in $x$ by translation symmetry. Taking $\tau,u$ sufficiently large multiples of $\log_2(m+2)$ makes the slack $o(1/\sqrt m)$. The uniform normal approximation for the bounded i.i.d. scores has error $O(1/\sqrt m)$, including for strict tails by continuity of the normal cdf. Its inverse at a fixed interior quantile consequently moves by $O(1)$ in unnormalized units. Rearrangement gives (5a). This argument also works for finite instruments where the relevant best one-trial rule has a unique likelihood law and positive variance, *provided* the same additive, threshold-coding construction realizes that law. Neither condition is assumed automatically for general controlled experiments.

### Four slots, two bits, one selector bit

On $K_4$, use three fair cue bits, with edges $01,23$ each appearing twice and $02,03,12,13$ once. Each slot has useful probability $1/2$. With $d=2$ the information per cell is

| Read budget $j$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Precommitted ($L=1$) | 0 | $C/2$ | $C$ | $3C/2$ | $2C-D_p/8$ |
| Fully adaptive | 0 | $C$ | $2C$ | $2C$ | $2C$ |

For $j\le3$ assign distinct nonzero rows to chosen slots; maximal expected useful count is $j/2$. With four slots and three nonzero rows some pair must duplicate, and one low-weight duplicate suffices. Two schedules, e.g. binary row IDs $(1,1,2,2)$ and $(1,2,1,2)$, separate all pairs. Thus one bit of *schedule selection* saves $(D_p/8)m+O(\sqrt m)$ old bits relative to a precommitted schedule at the same number of probes. Full cue storage remains charged to intermediate labels. There is no claimed exchange of a single total physical bit for unbounded data.

**Exact one-cell result.** With $p=1/256$ and $\varepsilon=1/64$ the old minimum at four reads is **zero with two schedule choices and one bit when precommitted**. In the former choose a separating schedule and invert the useful outputs; the worst parity error is $2p(1-p)=255/32768$. With no old bit a fixed schedule necessarily has some rank-deficient pair, even permitting zero rows. On that cue there is a nonzero invisible difference; for uniform words and masks, half the masks distinguish aliases and on those the error is at least $1/2$. Thus average error is at least $(1/8)(1/4)=1/32$ even with randomized presets. Conversely retain one bit and assign the other bit's row to every slot. Decode it from the first useful slot, costing error $p$. The exhaustive rational check additionally finds the optimal zero-old *average* preset error $36473/1048576$; this figure is not asserted to be the minimax error.

**What to test.** Log the cue, which slots it announces, the schedule actually selected, and whether each useful pair receives independent rows. Precommit every schedule before the cue in one arm; in a second arm allow a selector on the same two schedules. Keep the same cue in the final decoder of both arms, and replace only the selector input by an independently sampled cue from a separate trial in a third. The theory predicts that improvement due to steering vanishes in the swapped arm: its choices are independent of the true edge, hence no better than a mixture of presets to first order. This separates information useful for *choosing* a probe from information useful merely for interpreting a response. It is a proposed negative control, not an observed RF result.

## 3. Arbitrary finite probes with overlapping ranks and correlated noise

The next class has a different physical action constraint. The old word is again $x\in\mathbb F_2^n$. Fix $g$ banks of linear forms $W_i\subseteq(\mathbb F_2^n)^*$, each a subspace: any linear combination **within** that bank is an affordable command, including zero. Bank $i$ can be read $k_i$ times, from a pre-existing noise tape $Z_i\in\mathbb F_2^{k_i}$. The full tape $Z$ has arbitrary known strictly positive joint law $P$, independent of $x$ and of the controller's coins. An action consumes the next coordinate of its bank and reports the chosen parity plus that noise bit. Actions may adaptively choose both bank order and row. Unused reads may be padded with dummy commands whose outputs are ignored. Each bank's internal tape order is fixed.

For $S\subseteq[g]$ write $r_S=\dim\sum_{i\in S}W_i$, $K_{\bar S}=\sum_{i\notin S}k_i$; $P_S$ denotes the retained marginal. Form the **random cut score** in bits:
$$
U(z)=\min_{S\subseteq[g]}
  \left[r_S+K_{\bar S}+\log_2 P(z_{\bar S}\mid z_S)\right].
\tag{6}
$$
It accounts for the fact that a noise-only reference may reveal the noise affecting another bank. Counting its own signal dimensions alone would value it at zero.

**Theorem 2.** Let $s^*(B)$ be the maximum worst-pair signed bias using at most $B$ old bits. For any $\tau\ge0$,
$$
\Pr[U\ge n-B+\tau]-2^{g+1-\tau}
  \ \le\ s^*(B)\ \le\
\Pr[U\ge n-B-\tau]+2^{(g-\tau)/2}.
\tag{7}
$$
Clamp the numerical bounds to $[0,1]$ when desired. In particular one can compare the frontier at $s\pm\delta$ using offsets of order $g+\log(1/\delta)$ in the **same** cut law. No uniform fixed-quantile memory estimate is asserted for arbitrary distributions with large gaps or atoms. A bank definition is part of the model: the result does not replace a sparse list of rows by its linear span unless those combinations actually are affordable.

**Converse.** Fix the controller tape. For fixed $x$ and message, the map from noise tape to chronological receipt word $y$ is a bijection: reconstruct each next probe from earlier $y$, then recover the next noise bit by XOR. For each $S$ consider a null experiment retaining $Z_S$ with marginal $P_S$, replacing other tapes by independent fair bits. At a fixed message its transcript law depends only on the $r_S$-bit projection of $x$ seen by $S$. Indeed the probability assigned to path $y$ is $P_S(z_S)2^{-K_{\bar S}}$, and the implied $z_S$ uses only this projection and the actions on that fixed path. Average uniformly over the $2^{r_S}$ possible projections to obtain $Q_{S,m}$. The true path satisfies
$$
P_x(y)=P(z)\le 2^{r_S+K_{\bar S}}P(z_{\bar S}\mid z_S)\, Q_{S,m}(y).
$$
On $U<n-B-\tau$ at least one of these envelopes works with height $2^{n-B-\tau}$. Apply (1) with at most $2^g$ envelopes. The event probability outside this region is the probability in (7) for every $x$, even though the path order can change.

**Construction.** Independently sample a binary $B\times n$ linear hash $H$ and each row of each bank uniformly in its own space; the final strategy will fix a single good design. Retain $Hx$ and ask the rows in a predetermined order. At decoding, for each word of that syndrome subtract its predicted outputs from the observations. Keep candidates with implied tape $z'$ satisfying $U(z')\ge n-B+\tau$. Use the unique candidate if there is one; otherwise issue an independent fair late answer. This last random bit is drawn only after learning the question and uses no old storage.

For each nonzero word difference $v$, let $S=S(v)$ be the banks annihilating it. A competing word must have $Hv=0$, probability $2^{-B}$. For fixed true $z$, the competing tape agrees on $S$, elsewhere it is uniform because a random linear form on a nonannihilating bank has a balanced evaluation on $v$, independently for every row. Acceptance at this cut demands
$$
P(z'_{\bar S}\mid z_S)\ \ge\ 2^{n-B+\tau-r_S-K_{\bar S}}.
$$
The number of eligible outside strings is at most its reciprocal. Including the hash probability gives at most $2^{-n-\tau+r_S}$ for this competitor. For each $S$ at most $2^{n-r_S}$ differences have this tag, by dimension of the annihilator. Sum over tags to get at most $2^{g-\tau}$ expected conflicting candidates, then average over $z$. For a fixed design, the list of surviving differences depends only on $z$, not $x$. Choose one design achieving the average bound, simultaneously for every old word. Its signed bias is at least the probability the true word is eligible minus twice the probability of any conflict, giving (7). This is a nonadaptive upper construction opposite a converse allowing arbitrary causal control; neither part enumerates the possible controllers.

**When additional measurements really exchange for bits.** For independent BSC banks with fixed flip rates $p_i\in(0,1/2)$, write $C_i=1-h_2(p_i)$ and $k=\sum_i k_i$. At fixed $g$ the cut expressions concentrate around $r_S+\sum_{i\notin S} k_i C_i$ within $O(\sqrt{k+1})$ with arbitrarily high fixed probability, by a second-moment bound and union over finitely many cuts. Taking $\tau$ a sufficiently large constant in (7), with fixed $0<s<1$, yields
$$
B^*=n-F(\mathbf k)+O(\sqrt{k+1}),\qquad
F(\mathbf k)=\min_S\big[r_S+\sum_{i\notin S}k_i C_i\big].
\tag{8}
$$
This extrapolates to **adaptive budget allocation** when every realized count vector belongs to a specified finite feasible family $\mathcal K$ with total size at most $k$ reads per path. Here use independent sequential BSC noise. Replace $F$ by $\max_{\mathbf l\in\mathcal K} F(\mathbf l)$ for the initial memory. Achievability takes the best fixed vector. For the converse use the null experiment at each cut as before with the actual stopping and control rules. Off-cut BSC contributions to log likelihood minus the sum of their corresponding capacities are bounded martingale differences over at most $k$ steps (zero after stopping); on-cut contributions vanish before mixing over projections. With high fixed probability every cut incurs at most $O(\sqrt{k+1})$ upward deviation. On each such path choose the minimizing cut for **its own** actual vector. The envelope height never exceeds $2^{\max F+O(\sqrt{k+1})}$. Equation (1) applies without a union bound over possible count vectors. This extension assumes a pathwise budget, not merely an expected expenditure. It does not apply when the pilot announces a current slot's quality as in §2.

**Rank-zero reference, exact prices.** Give each of $n$ coordinates an independent fair common disturbance $H_i$. The first bank returns $H_i+E_i$; the second returns a parity of the old word plus $H_i+E'_i$, with independent flips of probability $1/64$. Each isolated receipt is fair. With correct pairing the XOR costs only $p=2(1/64)(63/64)=63/2048$ in crossover probability; the reference alone is independent of both $x$ and the effective flip. With independent disturbances on the two banks instead, all future receipts are uninformative. At $n=4$ use the four coordinate probes: $1-(1-63/2048)^4<1/8$ makes zero old bits feasible. With mismatched reference, (2) and $s=3/4$ force all four bits. For $n$ pairs and the full signal bank, the properly paired experiment is equivalent to $n$ BSC reads with extra independent coins (a simulator releases the fair reference and the corresponding masked BSC reply, in either order). Thus its leading old cost is $n h_2(63/2048)$, versus $n$ for the mismatched reference at that tolerance. If the signal must be read before the paired reference, an analysis of the extra revealed fair mask must not inadvertently reveal the noise early: for a converse one can simply use (6) with the reference retained, while the nonadaptive XOR construction works in either order.

A practical falsification is to preserve both single-channel marginal distributions and the number of acquisitions, yet break only their common disturbance identity by permuting reference episodes. A true paired gain should then disappear. The finite synthetic construction is not evidence that actual receivers possess this disturbance mechanism.

## 4. One bank, sharp to a bounded number of old bits

For one bank of rank $r$ allowing all of $W$, $k$ fresh BSC$(p)$ reads, fixed $p\in(0,1/2)$, fixed $0<\varepsilon<1/2$, let $t$ be the least integer with $\Pr(T\le t)\ge s$, $T\sim\mathrm{Bin}(k,p)$ and $V(k,t)=\sum_{i=0}^t\binom{k}{i}$. Then, uniformly over $0\le r\le n$,
$$
B^*=n-\min\{r,\ k-\log_2 V(k,t)\}+O_{p,\varepsilon}(1).
\tag{9}
$$
Here the question can be any fixed mask after the reads; a symmetrization in the construction requires that it not be chosen after seeing the controller's random multiplier or the outcomes. The earlier coarse constructions recover the entire word or declare an erasure and do not need this refinement.

**Finite converse.** For a fixed good tape of controller coins, let $y_x(z)$ be the permutation of the length-$k$ noise cube induced by the adaptive controller at old word $x$. Let $f(z)=2^{-n}\sum_x b_{m(x),y_x(z)}(x)$. Then
$$
f(z)\le1,\quad \sum_z P(z) f(z)\ge s,\quad
\sum_z f(z)^2\le2^{-n}\sum_{x,z} b_{m(x),y_x(z)}(x)^2\le 2^{B+k-n}.
\tag{10}
$$
The last step uses the permutation for each $x$ followed by Parseval at each message and chronological transcript. The least squared norm $A_s$ of a profile with those first two properties is reached at $f_*(z)=\min(1,\lambda P(z))$, where $\lambda$ makes its mean exactly $s$. Existence follows by continuity; for optimality sum $f^2\ge f_*^2+2\lambda P(f-f_*)$ pointwise. Thus $B\ge n-k+\log_2 A_s$. This is computable from the noise spectrum without policy search.

For the BSC, set $w_j=p^j(1-p)^{k-j}$. The indicator of the radius-$t$ ball proves $A_s\le V(k,t)$. Conversely for sufficiently large $k$ put $j=t-1$. The mass still needed outside the ball of radius $j-1$ is at least $\binom{k}{j}w_j$. The squared probabilities over this tail sum to at most $\binom{k}{j}w_j^2/(1-\lambda_0)$ for a constant $\lambda_0<1$, since the ratio of consecutive terms is at most
$$
\frac{k-j}{j+1}\bigg(\frac p{1-p}\bigg)^2 \longrightarrow \frac p{1-p}<1
$$
using $t/k\to p$. Cauchy–Schwarz forces $A_s\ge(1-\lambda_0)\binom{k}{j}$, a constant fraction of $V(k,t)$ by the reverse geometric ratios of binomial coefficients below $t$. Combining with (2) proves the converse in (9). All bounded small $k$ can be absorbed in the additive constant.

**Finite construction.** Omit $d$ independent observable coordinates of the word, completing them to a basis and storing all other components. For now $d\le r$. One may pad to $D\ge d$ input bits with known zeros. Choose a fixed injective binary linear code from $D$ to $k$ bits with translation-invariant minimum-distance decoding (a fixed coset leader for each syndrome). Its block error is independent of the input. For a uniformly chosen injection, any fixed nonzero difference maps uniformly to a nonzero $k$-word. The union bound over possible closer or tied words gives a deterministic code with error at most
$$
R_D=\mathbb E_{T}\min\left(1,\frac{(2^D-1)(V(k,T)-1)}{2^k-1}\right).
\tag{11}
$$
Before probing, generate a fresh uniform nonzero multiplier in $\mathbb F_{2^D}$, multiply the padded omitted word by it and read the $k$ encoded bits through the probe bank. Each bit is an allowed linear combination of the $d$ unknown coordinates. The controller needs only the old label, $D$ bits for the multiplier and its finite read prefix; the multiplier arises *after* old encoding. Undo the multiplier on the decoded word and project to the unpadded coordinates. Conditional on a nonzero decoding error the inverse multiplier makes that error uniform over the nonzero $D$-words, because the coset-leader error depends on noise only. Every nontrivial parity of the omitted part is then wrong on exactly $2^{D-1}/(2^D-1)$ of the errors. Thus it suffices that
$$
R_D\le 2\varepsilon(1-2^{-D}).
\tag{12}
$$
The trivial case $D=0$ needs no multiplier. This is a finite existential code, not a claim that the exact CPU audit decoded a 1,024-bit word.

**Why the gap is bounded.** Set $a=t+1$ and $D=\lfloor k-\log_2 V(k,a)-K_0\rfloor$ for a sufficiently large fixed constant $K_0$, and $d=\min(r,D)$. For all large $k$, $D$ is positive and linear in $k$. The binomial point mass at $a$ is at least $c/\sqrt k$ and the largest point mass is $O(1/\sqrt k)$, by the central quantile estimate and Stirling's formula. For $j\le a$, $V(k,j-1)/V(k,j)\le j/(k-j+1)$ by summing the adjacent binomial ratios, uniformly below one. In (11) the contribution through $a$ is at most $O(2^{-K_0}/\sqrt k)$ by a geometric sum. The rest contributes at most $1-s-c/\sqrt k$. Take $K_0$ large enough, absorbing the exponentially small multiplier correction in (12). Since $V(k,t+1)/V(k,t)$ is bounded and padding allows $r<D$, the constant is uniform in rank and $n$. This proves (9).

Equivalently, with $\Phi$ the standard normal cdf and $\mathcal V=p(1-p)\log_2^2((1-p)/p)$, the second argument of the minimum in (9) is
$$
kC+\sqrt{k\mathcal V}\,\Phi^{-1}(2\varepsilon)+\tfrac12\log_2 k+O(1).
$$
Indeed the binomial quantile is $kp+\sqrt{kp(1-p)}\,\Phi^{-1}(s)+O(1)$ by the uniform normal-approximation bound and positive normal density at the fixed quantile. Taylor expansion of $k h_2(t/k)$, with the binomial prefactor and the geometric volume bound above, gives the formula. The classical BSC blocklength expansion is not being claimed as new. It is the effective tail **$2\varepsilon$** and the robustness of this old-memory comparison to arbitrary feedback and inconsistent one-bit late decoders that the reduction establishes.

## 5. Why equal rank does not imply equal exchange

Here the allowed bank is **not** a subspace: it contains all rows of weight at most $w$. All $n$ coordinates are therefore individually observable for $w\ge1$. Nevertheless, for any adaptive policy with $k$ BSC$(p)$ reads and any finite $n\ge1$,
$$
B\ \ge\ n \log_2\!\left(1+\lambda^{kw/n}\right)+2\log_2 s,\qquad
\lambda=p/(1-p).
\tag{13}
$$

For a fixed initial label $m$ define the law $L_m(x,y)$ of any path even at words $x$ which would not have sent this label. Each such law is normalized over transcripts. Along fixed $m,y$, the chosen masks are fixed. Let $t_i$ count masks touching position $i$, so $\sum_i t_i\le kw$. Flipping the positions of $x$ in $D$ decreases that path's likelihood by a factor no smaller than $\lambda^{\sum_{i\in D}t_i}$: rows touched an even number of times are unchanged and other rows incur at most one penalty. Sum the inequalities over all $D$ to obtain
$$
\sum_u L_m(u,y)\ \ge\ L_m(x,y)\prod_i (1+\lambda^{t_i})
  \ \ge\ L_m(x,y)(1+\lambda^{kw/n})^n.
$$
The final inequality uses convexity and monotonic decrease of $\log(1+\lambda^z)$. Average $L_m$ over all words to get a normalized message-dependent envelope, apply (1) with zero high mass, and rearrange. This is valid even when the old message is nonlinear and the mask choices exploit prior receipts.

**Finite witness.** For $p=1/10$, $n=1024$, $k=2048$ and $\varepsilon=1/8$, the exact integer test of (11)–(12) certifies existence of a dense code needing zero old bits. For the same noise, budget and rank, even fully adaptive coordinate probes require at least $\lceil\log_2[(3/4)^2(82/81)^{1024}]\rceil=18$ old bits. This lower bound is not an asserted exact optimum of the coordinate bank.

**Order-sharp transition.** Fix $k/n\to\alpha>1/C$ and $0<\varepsilon<1/2$. The least allowable row weight for zero old bits is $\Theta(\log n)$. Necessity follows directly from (13), since $(1+\lambda^{kw/n})^n$ must remain bounded. Here are details of a construction with no adaptive actions. Generate a $k\times n$ binary matrix with independent Bernoulli entries of parameter $u=c\ln(n)/n$ for sufficiently large fixed $c$. With probability tending to one every row has $O(\log n)$ ones by a binomial upper-tail bound and union over rows. Use nearest-word decoding, treating ties as failures for the bound. For each true word, the bad-difference event depends only on additive noise and the linear matrix. For a fixed nonzero difference of weight $t$, each projected bit is one independently with probability
$$
q_t=[1-(1-2u)^t]/2.
$$
For a given projected weight $l$, the chance a competitor is at least as close is at most $\xi^l$ where $\xi=2\sqrt{p(1-p)}<1$: apply Markov's inequality to the square root of the competing likelihood ratio. Averaged over the matrix this is $(1-(1-\xi)q_t)^k$.

* If $t\le1/(2u)$, then $q_t\ge ut/2$, using $1-e^{-v}\ge v/2$ on $0\le v\le1$. There are at most $n^t$ competitors, summable to $o(1)$ after choosing $c$ large.
* For $1/(2u)<t\le\delta n$, $q_t\ge (1-e^{-1})/2$. The per-difference upper bound is exponentially small in $n$, dominating the $2^{n h_2(\delta)}$ possible differences for sufficiently small fixed $\delta>0$.
* For $t>\delta n$, every projected word has probability at most $2^{-k}(1+e^{-2u\delta n})^k=2^{-k+o(n)}$. Condition on a true flip count at most $k(p+\eta)$, its complement having vanishing probability. For each fixed noise pattern there are at most $2^{k h_2(p+\eta)}$ competitor outputs as close, and at most $2^n$ differences. Choose $\eta>0$ with $\alpha(1-h_2(p+\eta))>1$. The union probability vanishes.

There is thus a fixed matrix with the row bound and uniformly small error. Its action set is exactly within the declared bank; no cross-coordinate preprocessing of the physical state is free. The threshold concerns *worst allowed row weight*, not an optimal constant or a lower bound for every unrestricted linear sensor.

## 6. Evidence and limits

**Kernel-checked components.** The Lean files prove the finite Walsh construction, Parseval for arbitrary sign tables, binary adaptive path bijections, profile energy bound and dual-cap optimizer, a finite shell lower inequality, the cut-envelope/alias bounds, finite union and weighted design-selection lemmas, null-mass and syndrome-collision inequalities, pair-program/coloring equivalence with its weighted version, the $K_4$ duplicate minimum, finite toggle-product and overlap implications, nonzero multiplier cancellation, and several elementary noise identities. The full command transcript and all named axiom reports are provided. The finite theorems are stated at their actual abstraction level: for instance the cut theorem takes likelihood envelopes as hypotheses; it does not assert without proof that every physical experiment satisfies them.

**Written components.** The general test-family operator-norm extension, the construction of the physical cut envelope and the distribution of random binary-matrix differences, all log/entropy identities beyond the named algebraic lemmas, full martingale/normal/binomial concentration arguments, streaming assembly, finite-field code construction, asymptotic derivations and the model-to-Lean identifications are **written**, not end-to-end Lean proofs. The first-order and refined laws are mathematical derivations with kernel-checked cores and finite exact checks, not fully formalized universal theorems. No continuous observation regularity, nonadditive plant, noisy old encoder outside the stated model, fast decoder, or optimal energy/working-memory law follows.

**Exact CPU.** The standard-library audit exhausts the $K_4$ presets (including zero) with optimal average late MAP error, checks all ordered pairs of nonzero schedules and the two stated controllers on every positive path, and tests reference pairing by integer joint masses. It verifies a correlated three-bank example with adaptive order, every cut, all latent inputs, all noise tapes and several admissibility thresholds for all small linear designs. BSC profile and code bounds are evaluated with integers and exact rational comparisons, not linear-algebra simulations or sampled trials.

**Relation to existing work.** The following primary sources mark important neighboring results, not an exhaustive literature review or a claim of priority.

* [Permuter and Weissman, *Source Coding with a Side Information “Vending Machine”*](https://arxiv.org/abs/0904.2311) and [Simeone, *Source Coding with in-Block Memory and Causally Controllable Side Information*](https://arxiv.org/abs/1301.0926) study active acquisition of side information, including within-block causal control. [Asnani, Permuter and Weissman, *Probing Capacity*](https://arxiv.org/abs/1010.1309) studies controlled channel-state observation. Here the specific loss is worst old word and worst late one-bit parity, and the finite programs and slot structure are part of the statement.
* [Polyanskiy, Poor and Verdú, *Channel Coding Rate in the Finite Blocklength Regime*](https://people.lids.mit.edu/yp/homepage/data/finite_block.pdf) gives finite-blocklength channel results including BSC refinements. The random-coding calculation in §4 uses familiar finite linear-code counting; the old-memory comparison is not presented as a new BSC capacity theorem.
* [Chung, Lee, Kim and Hero, *Parity Queries for Binary Classification*](https://arxiv.org/abs/1809.00901) and [Kim and Chung, *Binary Classification with XOR Queries: Fundamental Limits and An Efficient Algorithm*](https://arxiv.org/abs/2001.11775) develop parity-query degree versus recovery tradeoffs under different observational assumptions. The locality question in §5 explicitly allows a nonlinear old cache and adaptive masks, and tests only one unknown future parity.

The intended operational conclusion is limited: matching the rank or isolated success of sensors is not enough. Specify which combinations can actually be read, when a cue can change a schedule, and which measurements share physical noise. These are testable features, and their value can scale with the old record itself.

